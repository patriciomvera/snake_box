import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2544077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126454441230366) (lf 57349) (lf 57349)) (lf 99517413531813) (lf 8486466157489704943750) (lf 2072701)) (node (node (lf 110510650499207) (lf 15772074038) (lf 110510650499207) (lf 110510650499207)) (lf 11879686309) (lf 5436448841) (lf 3227925)) (node (lf 29139004465157) (lf 34638307581975) (lf 69825498701915) (lf 3293511)) (node (lf 720660063086346376) (lf 8523341883) (lf 1892521) (lf 83572547584016))) (node (node (node (lf 1409359877) (lf 13423108168) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 745549) (lf 1720444884026638398)) (node (node (lf 24740957921293) (lf 16644595832) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 1761491) (lf 3227941)) (node (lf 10537312389) (lf 101717107974297) (lf 123710025162959) (lf 3473751)) (node (lf 33537050976269) (lf 140200551833759) (lf 8389501005) (lf 136349106503696))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 10920688686960707141640) (lf 7315496973) (lf 141304291852512)) (node (node (lf 96217938911367) (lf 15772336214) (lf 96217938911367) (lf 96217938911367)) (lf 3288719401) (lf 118211661586583) (lf 3260715)) (node (lf 84023517438318590189256710) (lf 12685107355) (lf 193520556818512) (lf 3539303)) (node (lf 105014031999119) (lf 1630403) (lf 140203773452463) (lf 10201423896))) (node (node (node (lf 7305658333200028598407) (lf 109963242962996) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532077) (lf 14027448519) (lf 3383707)) (node (node (lf 1204243) (lf 16644923512) (lf 1204243) (lf 1204243)) (lf 12550856883) (lf 15101288605) (lf 3326271)) (node (lf 118209782210711) (lf 8389107757) (lf 1941669) (lf 3375481)) (node (lf 725166411895472272) (lf 56629748359175) (lf 1859763) (lf 126454307012636)))) (node (node (node (node (lf 1106053) (lf 138549069316126) (lf 1106053) (lf 1106053)) (lf 11342749829) (lf 12101424440460528091144) (lf 16980599021)) (node (node (lf 84122371432581) (lf 13422362691) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 53331750363153) (lf 3375385)) (node (lf 86321931657363) (lf 170427993604118) (lf 53332690001951) (lf 3457353)) (node (lf 828750302635262088) (lf 4228243487) (lf 2039977) (lf 10939924496))) (node (node (node (lf 2483200005) (lf 15033720928) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 1794253) (lf 140204578824415)) (node (node (lf 86321394720901) (lf 17047249022) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 14430134419) (lf 3227943)) (node (lf 1237015) (lf 136901614297241) (lf 123710025097375) (lf 3318163)) (node (lf 1279055281468375052) (lf 1144019321196232862) (lf 16980484269) (lf 86871619387416))) (node (node (node (lf 2617319431) (lf 109962437656616) (lf 2617319431) (lf 2617319431)) (lf 1333091880732491784) (lf 1679557) (lf 3195139)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 401453) (lf 118211594469526) (lf 3375413)) (node (lf 118207768879251) (lf 12550824091) (lf 23623114832) (lf 3162479)) (node (lf 8191210140627843072142) (lf 1459208065340948484) (lf 1144045712696787118) (lf 139648178307096))) (node (node (node (lf 40133852209159) (lf 12080472116) (lf 40133852209159) (lf 40133852209159)) (lf 1925295) (lf 14966972615) (lf 3326217)) (node (node (lf 10134659219) (lf 17047576702) (lf 10134659219) (lf 10134659219)) (lf 33538661720085) (lf 1843405) (lf 3440961)) (node (lf 1253401) (lf 68723570745373) (lf 61029808136231) (lf 3506553)) (node (lf 1335331) (lf 98531217785703672605851654) (lf 991285) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 12080021539) (lf 1204359) (lf 1204359)) (lf 6641602578041397330052) (lf 13490512069) (lf 16980484285)) (node (node (lf 110511187370117) (lf 15033172035) (lf 110511187370117) (lf 110511187370117)) (lf 15906218125) (lf 123709085573321) (lf 3490073)) (node (lf 10537312403) (lf 105015777091735) (lf 52232909938719) (lf 3195211)) (node (lf 87421711769747) (lf 69823216672815) (lf 1925227) (lf 9664225296))) (node (node (node (lf 10000343173) (lf 1335403) (lf 10000343173) (lf 10000343173)) (lf 100616656707719) (lf 1794243) (lf 1153061708313116862)) (node (node (lf 112711552835717) (lf 13422649416) (lf 112711552835717) (lf 112711552835717)) (lf 12819226791) (lf 1761367) (lf 3408169)) (node (lf 30238650343447) (lf 136901614182553) (lf 140202699612319) (lf 3473761)) (node (lf 10537312397) (lf 21475344444) (lf 8523735143) (lf 98966247473176))) (node (node (node (lf 10134560903) (lf 11275165736) (lf 10134560903) (lf 10134560903)) (lf 11342749833) (lf 1695823) (lf 3293443)) (node (node (lf 114909770817679) (lf 138553498501216) (lf 114909770817679) (lf 114909770817679)) (lf 401425) (lf 1827035) (lf 3522869)) (node (lf 100615582834823) (lf 4094124085) (lf 141302345490593) (lf 3375473)) (node (lf 123705863954589) (lf 1679557) (lf 202317522370640) (lf 92369446043676))) (node (node (node (lf 22541666230281) (lf 139650057355316) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 16040714383) (lf 3326221)) (node (lf 14161240211) (lf 103916265447573) (lf 16980385949) (lf 3547567)) (node (lf 1261021641035644936) (lf 103915996946589) (lf 1612349146650951718) (lf 3391869)) (node (lf 1368227) (lf 113812943986823) (lf 17249018041) (lf 92369580261406)))) (node (node (node (node (lf 1597587) (lf 1597475) (lf 1597587) (lf 1597587)) (lf 30239321546759) (lf 13490512009) (lf 210015244632158)) (node (node (lf 110512261177481) (lf 1925187) (lf 110512261177481) (lf 110512261177481)) (lf 4228259887) (lf 123709085556881) (lf 3522845)) (node (lf 10537345173) (lf 828762948696850582) (lf 105784551419033653416149022) (lf 3359055)) (node (lf 981871590655615122) (lf 140200551866551) (lf 1958123) (lf 123154966773776))) (node (node (node (lf 11074117765) (lf 16912449571) (lf 11074117765) (lf 11074117765)) (lf 6715398561535624495238) (lf 5436448837) (lf 141304358969569)) (node (node (lf 9961593105864873598982) (lf 139651399532616) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040452239) (lf 188022327394326) (lf 3522857)) (node (lf 47832447000599) (lf 1116994424494424216) (lf 140202699514015) (lf 3359079)) (node (lf 10551960982613777367054) (lf 1597507) (lf 69826438291535) (lf 109961363914776))) (node (node (node (lf 13355835527) (lf 139649252048936) (lf 13355835527) (lf 13355835527)) (lf 368675) (lf 6375989319) (lf 3449251)) (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318457409680) (lf 16846151899) (lf 3506487)) (node (lf 118208171532435) (lf 4094074925) (lf 1153045214564843680) (lf 3482023)) (node (lf 88521223381137) (lf 1630279) (lf 2056419) (lf 13087506460))) (node (node (node (lf 79790579942186610048679940) (lf 117659958689846) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094009381) (lf 5436465225) (lf 3457297)) (node (lf 29139004465171) (lf 828761849185206420) (lf 16980222109) (lf 3342661)) (node (lf 88520954929289) (lf 1135011022429847708) (lf 131407143297191) (lf 3441023)) (node (lf 29140078370853) (lf 118211393151111) (lf 16980598971) (lf 13087522846))))) (node (node (node (node (node (lf 286725) (lf 10604077086) (lf 286725) (lf 286725)) (lf 95119098552453) (lf 1646665) (lf 208915598770236)) (node (node (lf 92919001325703) (lf 136351656640566) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 6510223437) (lf 3277077)) (node (lf 83417800140907063963435012) (lf 1396149973036613654) (lf 53332690034719) (lf 3342663)) (node (lf 828750302635278484) (lf 4228309039) (lf 16711999689) (lf 85771570872336))) (node (node (node (lf 2483101701) (lf 14362001443) (lf 2483101701) (lf 2483101701)) (lf 56628540137479) (lf 12175328519692063703106) (lf 141304358985951)) (node (node (lf 42333143965709) (lf 16912449603) (lf 42333143965709) (lf 42333143965709)) (lf 4228243471) (lf 1794259) (lf 3309861)) (node (lf 12147990677) (lf 136901614297269) (lf 140202833862871) (lf 3490135)) (node (lf 10478020865789331144716) (lf 140200551768223) (lf 8389500973) (lf 138548129792016))) (node (node (node (lf 7231862348606289805445) (lf 100066832859176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1333091880732508196) (lf 1712333) (lf 141304157634784)) (node (node (lf 113810124955783) (lf 136353804124246) (lf 113810124955783) (lf 113810124955783)) (lf 401455) (lf 122609976533143) (lf 3309867)) (node (lf 84023517546408279781031942) (lf 16845873339) (lf 23623114846) (lf 3178861)) (node (lf 8191075032088930599054) (lf 1728707) (lf 131407143362735) (lf 15771828248))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 14966989007) (lf 3178761)) (node (node (lf 1543675923) (lf 16912449643) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 2072795) (lf 3350935)) (node (lf 118209782145159) (lf 8389107741) (lf 1613989) (lf 3424633)) (node (lf 1008894837821505688) (lf 56630687948871) (lf 1728691) (lf 10469859356)))) (node (node (node (node (lf 1204357) (lf 139648580960286) (lf 1204357) (lf 1204357)) (lf 12148121765) (lf 1477220814650114056) (lf 139105067180221)) (node (node (lf 92918464454789) (lf 13423370312) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 5436416017) (lf 3408153)) (node (lf 99516071190675) (lf 1396149973036613654) (lf 69825498701903) (lf 3490121)) (node (lf 1269787) (lf 8523341871) (lf 1646761) (lf 92368640737296))) (node (node (node (lf 4630683653) (lf 15435874339) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 1695939) (lf 1153061709118554334)) (node (node (lf 95117487743109) (lf 117661166649416) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 1728661) (lf 3309863)) (node (lf 30238247673875) (lf 101716973658265) (lf 140202833862815) (lf 3375457)) (node (lf 10805813403) (lf 4228358193) (lf 15906480301) (lf 10200834072))) (node (node (node (lf 2617434119) (lf 117659019165736) (lf 2617434119) (lf 2617434119)) (lf 11342766245) (lf 1941709) (lf 3227907)) (node (node (lf 10035389090457605750792) (lf 15033262176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3288670225) (lf 122060220711062) (lf 3391797)) (node (lf 87421443301511) (lf 16845856923) (lf 15101321425) (lf 3211631)) (node (lf 8191210140077751713934) (lf 13758963909) (lf 7449976913) (lf 86871887822876))) (node (node (node (lf 22541666164741) (lf 15772057652) (lf 22541666164741) (lf 22541666164741)) (lf 1532067) (lf 16040714439) (lf 3178765)) (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (lf 1387141674136010772) (lf 2072801) (lf 3473729)) (node (lf 13745439023113) (lf 95509714816837451367415836) (lf 196819964190790) (lf 3539321)) (node (lf 303139) (lf 98531217821735768159698950) (lf 1024053) (lf 139648446742556)))) (node (node (node (node (lf 1335431) (lf 12080930868) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 110514274869385) (lf 1153060609606910140)) (node (node (lf 110512261111941) (lf 15033983072) (lf 110512261111941) (lf 110512261111941)) (lf 8707709976289488437388) (lf 114912858284177) (lf 3522841)) (node (lf 12147925139) (lf 101717107859607) (lf 69825364418639) (lf 3244363)) (node (lf 102815008792731) (lf 69823216672799) (lf 893035) (lf 13087408144))) (node (node (node (lf 11074084997) (lf 1925283) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 1925339) (lf 1148555359906676926)) (node (node (lf 918828892453707908) (lf 15772221512) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 52232641372183) (lf 3424553)) (node (lf 47830836387863) (lf 833265998702641304) (lf 140202699579599) (lf 3490145)) (node (lf 12684861581) (lf 175926021685296) (lf 7449927759) (lf 100065759117336))) (node (node (node (lf 11208302727) (lf 15771959336) (lf 11208302727) (lf 11208302727)) (lf 12416589993) (lf 5436465223) (lf 3318163)) (node (node (lf 114909770817673) (lf 139653010145376) (lf 114909770817673) (lf 114909770817673)) (lf 97318524493969) (lf 1794259) (lf 3359031)) (node (lf 118207768879239) (lf 4094124061) (lf 17248821457) (lf 3408241)) (node (lf 88521357598865) (lf 13758931077) (lf 202317522370608) (lf 98966515908636))) (node (node (node (lf 40133852274697) (lf 12214362166) (lf 40133852274697) (lf 40133852274697)) (lf 3288703013) (lf 8781650092566125265038) (lf 3211535)) (node (lf 7748434236364146507923) (lf 101716973625493) (lf 2072781) (lf 3178821)) (node (lf 153933305790472) (lf 139100905971885) (lf 16040911047) (lf 3416479)) (node (lf 1466531) (lf 127008023060679) (lf 17181909176) (lf 98966650126366)))) (node (node (node (node (lf 873787397950718084) (lf 1335363) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540153895) (lf 14027399305) (lf 210015244632126)) (node (node (lf 110512261243017) (lf 1597547) (lf 110512261243017) (lf 110512261243017)) (lf 3288719375) (lf 1008921229322191048) (lf 3490079)) (node (lf 99516071190661) (lf 855785096552431766) (lf 123710025195735) (lf 3178833)) (node (lf 981886983952629915) (lf 140200551866527) (lf 1925347) (lf 126453501706256))) (node (node (node (lf 13221601413) (lf 16912769148) (lf 13221601413) (lf 13221601413)) (lf 8486322024707362447522) (lf 7315529805) (lf 141304224751841)) (node (node (lf 87420906365063) (lf 123159664394326) (lf 87420906365063) (lf 87420906365063)) (lf 8781505959783715618958) (lf 1540282755446259734) (lf 3162411)) (node (lf 47832446984211) (lf 4228358203) (lf 8265145767599913156766) (lf 3424615)) (node (lf 105014166282391) (lf 565315) (lf 69826438291503) (lf 117657945423896))) (node (node (node (lf 11208417415) (lf 100067638165556) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 5302181903) (lf 3482023)) (node (node (lf 7674638256168252850316) (lf 138553901154406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282405043) (lf 16846119067) (lf 3522871)) (node (lf 118209782145171) (lf 4094074909) (lf 1892579) (lf 3506545)) (node (lf 123705863938201) (lf 47834058006599) (lf 2056403) (lf 109961632350236))) (node (node (node (lf 79791760605864921497911300) (lf 123157516910646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234853) (lf 6510223439) (lf 3490065)) (node (lf 15944596496389) (lf 846776247694688404) (lf 1135030266031079580) (lf 3162439)) (node (lf 101715631349911) (lf 1564735) (lf 1071983720075411622) (lf 3473791)) (node (lf 29139809902597) (lf 127008023044231) (lf 17114816731) (lf 109961766567966))))) (node (node (node (node (node (lf 286739) (lf 15771877406) (lf 286739) (lf 286739)) (lf 99517145063557) (lf 44535120453641) (lf 17249050875)) (node (node (lf 110511187370119) (lf 138550679928886) (lf 110511187370119) (lf 110511187370119)) (lf 11879686285) (lf 53331750395921) (lf 3277079)) (node (lf 10182728842672787832836) (lf 170428463505446) (lf 53332690001999) (lf 3375433)) (node (lf 828746454143238280) (lf 4228309023) (lf 16711999657) (lf 86871082516496))) (node (node (node (lf 4630585349) (lf 14362632278) (lf 4630585349) (lf 4630585349)) (lf 88858040197222780681601030) (lf 1695949) (lf 141304358985919)) (node (node (lf 9887797121270329483268) (lf 16913031292) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449600047) (lf 1728659) (lf 3326245)) (node (lf 12147925125) (lf 101717107875993) (lf 123710025162911) (lf 3539287)) (node (lf 1279055281468424212) (lf 860289795624386718) (lf 13429788191944845393964) (lf 139647641436176))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 1333088032240467976) (lf 15906513101) (lf 3162371)) (node (node (lf 113811198828687) (lf 138552827412566) (lf 113811198828687) (lf 113811198828687)) (lf 3288703017) (lf 122060220809414) (lf 3326251)) (node (lf 87421443301523) (lf 12819325083) (lf 193520556818512) (lf 3309933)) (node (lf 8191210140627843104918) (lf 1859779) (lf 140203773255855) (lf 136349643374616))) (node (node (node (lf 22541129293831) (lf 123157382692916) (lf 22541129293831) (lf 22541129293831)) (lf 1433763) (lf 16040730831) (lf 3211529)) (node (node (lf 1812111379) (lf 16913358972) (lf 1812111379) (lf 1812111379)) (lf 6863008549520194945170) (lf 1794205) (lf 3375425)) (node (lf 6715326495144419672198) (lf 33538661785629) (lf 129757540286628) (lf 3449251)) (node (lf 1008894837821505680) (lf 56630687883271) (lf 137454121795762) (lf 15771861020)))) (node (node (node (node (lf 1335429) (lf 11274616867) (lf 1335429) (lf 1335429)) (lf 11611185285) (lf 1477224663142154248) (lf 17249050861)) (node (node (lf 110510650499205) (lf 14362001475) (lf 110510650499205) (lf 110510650499205)) (lf 12684992653) (lf 6510223377) (lf 3424537)) (node (lf 10268876947) (lf 1396149973036613654) (lf 69825498701855) (lf 3539273)) (node (lf 32437673631771) (lf 8523341855) (lf 16711753897) (lf 98965710602256))) (node (node (node (lf 4630814725) (lf 15436374118) (lf 4630814725) (lf 4630814725)) (lf 96218610196615) (lf 1794255) (lf 1153061709118554302)) (node (node (lf 112709673787525) (lf 123158724870216) (lf 112709673787525) (lf 112709673787525)) (lf 11879702671) (lf 1613973) (lf 3326247)) (node (lf 47830433718291) (lf 136901614280873) (lf 140202699612375) (lf 3408225)) (node (lf 10537361549) (lf 175926021685296) (lf 1135037413930401964) (lf 10939990040))) (node (node (node (lf 4764917767) (lf 123156577386536) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 1679501) (lf 3252619)) (node (node (lf 10035389090457605734408) (lf 15772418144) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 401449) (lf 999917328870719638) (lf 3473717)) (node (lf 100615985504407) (lf 9224227824150620029082) (lf 17248821471) (lf 3285391)) (node (lf 88521357631641) (lf 1646789) (lf 7449747505) (lf 10469269532))) (node (node (node (lf 40133852209157) (lf 136351522422836) (lf 40133852209157) (lf 40133852209157)) (lf 1925307) (lf 13893165199) (lf 3244301)) (node (node (lf 12013723795) (lf 139654620758136) (lf 12013723795) (lf 12013723795)) (lf 103915996995749) (lf 1843357) (lf 3506497)) (node (lf 1261021641035644936) (lf 103916399665309) (lf 196819964190758) (lf 3187075)) (node (lf 319523) (lf 118211393167559) (lf 2039929) (lf 10603487262)))) (node (node (node (node (lf 1597575) (lf 12214255651) (lf 1597575) (lf 1597575)) (lf 30239724216359) (lf 14027399367) (lf 2089087)) (node (node (lf 92919001391241) (lf 15435874371) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 123709085573265) (lf 3391773)) (node (lf 86321931657349) (lf 855785096552530086) (lf 52232641437727) (lf 3293515)) (node (lf 120407194837147) (lf 96114251522628260181950494) (lf 909419) (lf 109960827043856))) (node (node (node (lf 13221568645) (lf 16643981347) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 1053962173398220994) (lf 141304359002361)) (node (node (lf 1171471) (lf 136352864600136) (lf 1171471) (lf 1171471)) (lf 16040452263) (lf 188022797295686) (lf 3457321)) (node (lf 30238247673863) (lf 1116994424628740264) (lf 122609976598687) (lf 3514795)) (node (lf 1302559) (lf 21475344432) (lf 7449927727) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 136350717116456) (lf 13355786375) (lf 13355786375)) (lf 6789194545579406164104) (lf 6376005711) (lf 3326211)) (node (node (lf 6493974569610265067656) (lf 15435915366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318390276241) (lf 2056411) (lf 3424567)) (node (lf 118209782161559) (lf 8389107771) (lf 15101206689) (lf 3441009)) (node (lf 123705863954585) (lf 13758931077) (lf 202317522141232) (lf 100066027552796))) (node (node (node (lf 40134926016521) (lf 13087719478) (lf 40134926016521) (lf 40134926016521)) (lf 4094042157) (lf 1712209) (lf 3293455)) (node (lf 1220629) (lf 846777897163571364) (lf 1679517) (lf 3227973)) (node (lf 153933305774088) (lf 139100905971869) (lf 16040911015) (lf 3359103)) (node (lf 1859747) (lf 118210990497927) (lf 17114833147) (lf 100066161770526)))) (node (node (node (node (lf 1089541) (lf 1597603) (lf 1089541) (lf 1089541)) (lf 56627600613383) (lf 936859236700815496) (lf 210015244501054)) (node (node (lf 7379454313395251101828) (lf 1925315) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 1008921229322158224) (lf 3522847)) (node (lf 10268876933) (lf 855784546461073558) (lf 140202833862875) (lf 3359063)) (node (lf 981886983818403986) (lf 105015642808479) (lf 2056427) (lf 9664552976))) (node (node (node (lf 11074183301) (lf 17046683683) (lf 11074183301) (lf 11074183301)) (lf 8486285992611741450374) (lf 5436448781) (lf 141304291885304)) (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 1540282755446259734) (lf 3195179)) (node (lf 47832447049751) (lf 4228341787) (lf 9371954918371161129118) (lf 3457383)) (node (lf 122606352326807) (lf 581699) (lf 110621361574202983892762670) (lf 123155503644696))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 7449862223) (lf 3514795)) (node (node (lf 7674638256168252850312) (lf 139653412798566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550840499) (lf 1843419) (lf 3277117)) (node (lf 100615985488007) (lf 8389107765) (lf 1859781) (lf 3539313)) (node (lf 123705863938193) (lf 56630687899719) (lf 2056371) (lf 117658213859356))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 53331750412305) (lf 3522833)) (node (lf 29139004497941) (lf 846777897163456660) (lf 1826911) (lf 3211591)) (node (lf 101715094462601) (lf 4228341815) (lf 2040039) (lf 3506559)) (node (lf 10773096719422698307588) (lf 7896134315035445444742) (lf 17114816699) (lf 117658348077086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136350046027806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148088997) (lf 1477224663142154308) (lf 141304224768189)) (node (node (lf 110512261111943) (lf 139650191573046) (lf 110512261111943) (lf 110512261111943)) (lf 15906250925) (lf 6510223433) (lf 3293463)) (node (lf 10182836931262867980292) (lf 170428463505430) (lf 69825498701911) (lf 3424585)) (node (lf 828750302635278472) (lf 8523341879) (lf 2040009) (lf 9663963152))) (node (node (node (lf 2483134469) (lf 15033172003) (lf 2483134469) (lf 2483134469)) (lf 88859811084653856798556166) (lf 1679555) (lf 141304358756543)) (node (node (lf 9887797121271134789636) (lf 17046683715) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 91277957943850287122137102) (lf 14698602707) (lf 3211559)) (node (lf 6641530511650192507012) (lf 136901614297257) (lf 140202833862863) (lf 3211615)) (node (lf 1279055281468424204) (lf 1144019321196298414) (lf 16980484301) (lf 85772107743256))) (node (node (node (lf 1006706695) (lf 13087604776) (lf 1006706695) (lf 1006706695)) (lf 1333091880732508168) (lf 14027432077) (lf 3187075)) (node (node (lf 927837191354310790) (lf 139652339056726) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288703017) (lf 122060220809366) (lf 3522863)) (node (lf 100615582834835) (lf 16845889723) (lf 193520556818512) (lf 3342701)) (node (lf 8191210140627843104910) (lf 1613893) (lf 1076488969238724782) (lf 138548666662936))) (node (node (node (lf 22541666164743) (lf 126455917625396) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 14027448463) (lf 3227913)) (node (node (lf 1812127763) (lf 17046683755) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 16980336797) (lf 3408193)) (node (lf 7896026205551422750854) (lf 68723570810909) (lf 1892455) (lf 3473785)) (node (lf 1008894837687255184) (lf 98530627489893313900199942) (lf 1024121) (lf 136349911810076)))) (node (node (node (node (lf 1597573) (lf 11275624488) (lf 1597573) (lf 1597573)) (lf 12148056197) (lf 1477224663142137864) (lf 17249050813)) (node (node (lf 92919001325701) (lf 14362894422) (lf 92919001325701) (lf 92919001325701)) (lf 15906349229) (lf 101553310987325458780586000) (lf 3473689)) (node (lf 99516339626131) (lf 101717107957911) (lf 69825364451415) (lf 3162443)) (node (lf 50029859676187) (lf 69823216705591) (lf 136354878521512) (lf 100065222246416))) (node (node (node (lf 9463472261) (lf 1925155) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 1925327) (lf 1153061709118423230)) (node (node (lf 95118293082253) (lf 126457259802696) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 14094467220) (lf 3375401)) (node (lf 17044108140551) (lf 136901614280857) (lf 122610245099679) (lf 3440993)) (node (lf 12684894365) (lf 175926021685296) (lf 1957999) (lf 92369177608216))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 11342766217) (lf 15906480269) (lf 3260675)) (node (node (lf 114908697059465) (lf 136354475212896) (lf 114908697059465) (lf 114908697059465)) (lf 3288670225) (lf 1794139) (lf 3506485)) (node (lf 118208171548823) (lf 1548349) (lf 15101321377) (lf 3309935)) (node (lf 88521357631633) (lf 13490495621) (lf 7315529777) (lf 10940022812))) (node (node (node (lf 40134925950981) (lf 138550545711156) (lf 40134925950981) (lf 40134925950981)) (lf 1053944579064430754) (lf 16040845519) (lf 3260685)) (node (node (lf 12013756563) (lf 139654889193596) (lf 12013756563) (lf 12013756563)) (lf 103916265447589) (lf 15101173917) (lf 3522881)) (node (lf 153933305790484) (lf 139100906021045) (lf 196819494158374) (lf 3219847)) (node (lf 1351843) (lf 127007486189767) (lf 3080313) (lf 10940039198)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 114912455614601) (lf 69826438225983)) (node (node (lf 110511187435657) (lf 15436636262) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 123709085556937) (lf 3490077)) (node (lf 99516339658901) (lf 855785096552530070) (lf 69825364418591) (lf 3342667)) (node (lf 120407194820755) (lf 105015911309471) (lf 1941739) (lf 117657408552976))) (node (node (node (lf 10000375941) (lf 16644333688) (lf 10000375941) (lf 10000375941)) (lf 127005875298439) (lf 1679437) (lf 141304359002337)) (node (node (lf 9961593097067841052678) (lf 138551887888456) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 16040583343) (lf 188022797295638) (lf 3506473)) (node (lf 47830433718279) (lf 1116994424628641944) (lf 140202699579551) (lf 3539297)) (node (lf 10551960982613777399830) (lf 21475328048) (lf 8523735119) (lf 13087473688))) (node (node (node (lf 11208351879) (lf 138549740404776) (lf 11208351879) (lf 11208351879)) (lf 385069) (lf 7449747535) (lf 3350935)) (node (node (lf 7674566190327676371080) (lf 15772467302) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318457409704) (lf 1794203) (lf 3473719)) (node (lf 100615985488019) (lf 33539064504349) (lf 17248821409) (lf 3457393)) (node (lf 123705863954577) (lf 1613957) (lf 202317387923504) (lf 10469531676))) (node (node (node (lf 40134926082057) (lf 109963377180726) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 53331750412361) (lf 3440913)) (node (lf 15944596496403) (lf 846777897163571348) (lf 2072733) (lf 3293509)) (node (lf 101715094462613) (lf 851282596235411612) (lf 15503777959) (lf 3383707)) (node (lf 1351717) (lf 127008023109831) (lf 16980599003) (lf 10603749406)))) (node (node (node (node (lf 872488965) (lf 13422362659) (lf 872488965) (lf 872488965)) (lf 30239724199943) (lf 647245) (lf 1720444884026638398)) (node (node (lf 7379454317793297612932) (lf 16643981379) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4228243495) (lf 1008921229187940496) (lf 3178789)) (node (lf 12147957909) (lf 101717107974313) (lf 123710025195679) (lf 3424599)) (node (lf 1286173) (lf 140200551833775) (lf 1941613) (lf 15771762704))) (node (node (node (lf 13221666949) (lf 17046986878) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 7315497029) (lf 141304291885280)) (node (node (lf 113810124972175) (lf 14362173526) (lf 113810124972175) (lf 113810124972175)) (lf 3288719401) (lf 122609976631495) (lf 3244331)) (node (lf 47832446984199) (lf 12819341499) (lf 1843297) (lf 3506535)) (node (lf 122608365609119) (lf 1614019) (lf 140203773452495) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 13087703092) (lf 13356032135) (lf 13356032135)) (lf 1417379) (lf 100949364644900102929432590) (lf 3547567)) (node (node (lf 7674638256168252833928) (lf 16643981419) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 16980386011) (lf 3277119)) (node (lf 118208171532423) (lf 4094009373) (lf 1859749) (lf 3252619)) (node (lf 123705863905425) (lf 47833655336967) (lf 1859795) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 12214689846) (lf 92918464454791) (lf 92918464454791)) (lf 7315234829) (lf 53331750395977) (lf 3178773)) (node (lf 29138736029701) (lf 1499191) (lf 53332690034775) (lf 3227975)) (node (lf 6789122479188201341064) (lf 4228341791) (lf 1892553) (lf 3539327)) (node (lf 10773132750418740527108) (lf 8486430125394151096454) (lf 9372081034554964132026) (lf 123155906297886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12d2478c3850761 0x141425a48f387ba 0x13dc3f348f587c6 0x1cba47cc35b11ef) (w 0x23f634688fb8eca 0xb6c18b48ff8a86 0x240e10282fc9203 0x12ea482c3930c39)) (q (w 0x5cc34486610e3a 0x12ea484c509120f 0x14cc262490b8a12 0x243e3bb871c921b) (w 0x1cf42b749118e0a 0x12ec32dc7210cb6 0x1b4a489c3dd0436 0x245e34489158eee))) (q (q (w 0x241248cc16f060e 0x1dcc3b8491b8a1a 0x247e2d8861a923b 0x1a22490c5db0c55) (w 0x249625b8923921e 0x1c7c32c87790c39 0x14a428f84348cb3 0x24a609e8306924f)) (q (w 0x1dd2495c14f098d 0x52c00d492d8eee 0xfb4265492f828a 0xf3c25749318a42) (w 0xb840ce4933824a 0x4cc485493585c6 0x24de0ea81869217 0x1b9a34ac7730d29)))) (q (q (q (w 0x1dbc38849398ee6 0x24f63bb872a9277 0x25062a3893f8eea 0x250e195832f10a9) (w 0x21c42508537098d 0xc6a4a2c8630fe6 0xe8418b49478742 0x252e2c387c49293)) (q (w 0x24f438e494d8f72 0x1cce39a8732929f 0x254e2a389518dda 0x1ccc2a249558766) (w 0x256629284c692af 0x250c420833110d9 0x256e2fa86129287 0x132a4aec2db1291))) (q (q (w 0xe1c30e495f87ea 0x258e3bb86e492c3 0xc144b2c9150dc9 0x8041374967876a) (w 0x25ae08f87d292d3 0x21824b6c11f1081 0x1ddc3a8496f823e 0x216a4b9c73912e3)) (q (w 0x194c3434975823e 0x1a1e4b283b48ca7 0x21ba34bc65d0d2d 0x47c4384977823e) (w 0x25ee395854692f3 0x108c36187290e29 0xb7c17b497d84b6 0x6a4c0c11312ff))))) (q (q (q (q (w 0x116c25a49838226 0x26161fa801a88b7 0x1b1612d86570d89 0xed24c3c2310635) (w 0x14dc495498986f6 0x25ae08c896a9257 0xbda4c5c1cd0fe1 0x25441da498d85b6)) (q (w 0x216a4c8c547131f 0x210a4c9c841064a 0x264e4c9832b0642 0x6a4cac7730d95) (w 0x1322450c8371142 0x8ac18d499787ea 0xe661cc826e9333 0xed44b1c9630ee9))) (q (q (w 0x26161e089849337 0x1ffa4cec5e30991 0x1d8a4cfc1db039a 0x268637487638eca) (w 0x1ce24d1c5250995 0x178c18c49a58eee 0x1b3c34b81a2934f 0x1b0c12d469785d6)) (q (w 0x75429585588d87 0x1dd64b887748d9f 0x247a4b8c3a10391 0x1c7425b49a992c6) (w 0x26b639589ab8cc2 0x6a4d7c1170311 0x5243fcc7ef0ff2 0x1ff24d8c14f02a6)))) (q (q (q (w 0x26c4412888f125e 0x7cc18c8816925f 0x51c00d49b183e2 0x26ce454888702a2) (w 0xc224dac9650761 0x260a4dbc6610da6 0xf342574983824a 0x26ee25084c69373)) (q (w 0x1eca181c9650605 0x216a4dec7b10646 0x26f64de8329065e 0x17924dfc5eb0f8d) (w 0xe1c18249c18c0a 0xe1c4da83049387 0x1dc649c8770936b 0x24e635987650dd1))) (q (q (w 0x19844e2c72b0a85 0x271e25a871d8e3a 0x1b6432e87230969 0x19761c38507060a) (w 0x1c7a4e4c363076d 0x272e3bc871f8eca 0xe341da49cd896a 0x27463b28706939f)) (q (w 0x275620689d38e5e 0x17d431549d78a8e 0x1b563b286d493b3 0x187418289db8ef2) (w 0x1afc3af864a93bb 0xdcc13749df800e 0x278e3b286b293c3 0xbdc4f0c36f13c1)))))) (q (q (q (q (q (w 0x72c0e7893493cb 0x1b4a4f3c3170392 0x14241868547127a 0x25a417c430d870a) (w 0x25a616d82f8927b 0xed24f4c5070969 0x24fc30e49eb870e 0x27b61c6850d0a8e)) (q (w 0x3ca32ac6570ca9 0xa24137465785be 0x240417c82f7072e 0x14344a049ef85b6) (w 0x1cd439149f19236 0x25fa4f9c6d90e47 0xb84137497f821e 0x27de4a883b093eb))) (q (q (w 0x121c2a449f98a86 0x27f62fe826e93f7 0x24224f9c9f30611 0x1cd438549098266) (w 0x10344ffc6b70e17 0xb342438a01848e 0x1a4e32f86929407 0x4a40b94a0582ea)) (q (w 0x28262468546940f 0x192e326864b000d 0xc5a326c12902dd 0x27d60f8823513ea) (w 0x1aca505c2db05e9 0x197c35c46b391f6 0x1b6e32f86da8d73 0x186a47dc22f04dd)))) (q (q (q (w 0x121c2064a0d86f6 0x1b42508c077141f 0x277c12d46d18cbe 0x284e1058a0a93bf) (w 0x152250ac32312d1 0x121c2034a1793a6 0x1afe35f825a9433 0xc1450dc37b0c65)) (q (w 0x287e03b840a943b 0x9ba389c7130845 0x24f21b6c37106da 0x24f62ce85dd0686) (w 0x1cc43abc7590ead 0x288e2a485d71443 0x9ba512c9d3080d 0x1dcc3454a2785aa))) (q (q (w 0x197c3ae46cb8d96 0xbda32fc6ef0bae 0xa2417b4773807a 0x1c263ac87089453) (w 0x3bc1724a2b8d1e 0x28b6515817481df 0x198633086d31385 0x28be243848d0f29)) (q (w 0xed2518c3231415 0x1cc3c54a338dd2 0x28b45074a3580ee 0x23f42a44a2d80ee) (w 0xc8c4804a3782ea 0x28ee098830a9473 0x1a48bc91702e5 0x28ea322c6470c8a))))) (q (q (q (q (w 0x1d6435a46478726 0x12e251ec68f0d6b 0x16744fe49f393e6 0x28fe09a817293fb) (w 0x1a32520c1950869 0x290e374868d8eca 0x3d40b74a4582de 0x29261c2830a948f)) (q (w 0x5d2525c5f50c59 0x17342a34a4d80da 0x8e416d89e4949f 0x290c0b9423983e2) (w 0x1dc528c3b713cb 0x295603b817294a7 0x295e147834306f1 0x131a52cc3a10c65))) (q (q (w 0x17ac4424a5b89fa 0x131c094830894bb 0x12ec4a7854694bf 0x28ae515817294c3) (w 0x1872531c1330ff5 0x141c42c4a658a1a 0xb8c2f24a679096 0x6440794a69894a)) (q (w 0x29b61cd863294d7 0x1522502ca050e6d 0x22406b4a6f92a2 0x29ce3bb86ae94e3) (w 0x4f418646d38da6 0x29d616587a2861b 0x13ea4b3c38512cd 0xc1253bc425085a)))) (q (q (q (w 0x26ec4604a79870a 0xd2c1a485e494f7 0x108c49d87268697 0x24ee2fe8a6c8e4f) (w 0x12e2536c09b0311 0xb441d94a7d8252 0x2a0616583b694ff 0xed2541c28906f1)) (q (w 0x11b452043038606 0xf0449381c9038a 0x29062f588ee88db 0xeda542c4ed0fd5) (w 0x12842574a45948a 0x145c1c6861c950f 0xca40a683169513 0x4c448b8a3a9517))) (q (q (w 0x28f40ba4a3b870e 0x91a546c077048e 0x122c2064a8f80ee 0x2a4e2d886189523) (w 0x2a560c6818f12f9 0x186454bc7750ba9 0x2a6e3b287789533 0x2a7612e82610751)) (q (w 0x131254fc5c104dd 0x1dcc5184aa18a42 0x12a4264477385b6 0x1322552c15b1547) (w 0x128c0ce4aa78942 0x2aae295862e9553 0x2ab602e805f0631 0x15aa4c1c3c11305))))))) (q (q (q (q (q (q (w 0x1d52557c5d312e6 0xac411e4ab18eca 0x2ace2f189a7062e 0xe3c1c8850f12f9) (w 0x186422a843b0b46 0x1de42ea85d30c36 0x1cec3bb87650ea2 0x16c410d85710e72)) (q (w 0x2ade3a885d4956b 0xbe255cc053030d 0x2aee08d81890066 0x1882482c5171209) (w 0x188639d87650ef2 0x15b255ec11f05f1 0x10142ea4abf8c42 0x2a6e54d873a9583))) (q (q (w 0x217c43589270fe5 0x1cf63ac873c924f 0x1ce2561c5250ab1 0xf642bd473994e6) (w 0x23bc28b880894e7 0xc40c14ac5918a 0xd42574ac7830e 0xbdc19f8a829593)) (q (w 0x47c17b4a8385f2 0x1c1e55887069597 0xd32558c3d90add 0xcc17e4acd8326) (w 0x16c55c4acf8062 0x2b4630988e49573 0xbd2569c11f095d 0x178417c4ad58bc2)))) (q (q (q (w 0x2b662508ad295af 0x2a5232ac655000d 0x2860d281a90142 0x159254ac5230995) (w 0x1d42074287850e 0x2b7619f83a895b7 0xde21ccc39f0731 0x83c17c4adf84ce)) (q (w 0x2b8e2d7862c95c3 0x18b4572c2b50629 0xc62573c5f5073e 0x2ba616d89010562) (w 0xecc575c9630c3d 0x1c1c2064aed8b62 0x2bbe24585b10baa 0x2b764808ae915b9))) (q (q (w 0x131a514ca2905f1 0x240b34af18a46 0xb345764af38016 0x145c1c68aec95eb) (w 0x2bde2d885d295db 0x18ca2a8c551030d 0x155c0c44af98b5e 0x1bbe37886ee95f7)) (q (w 0x240257ec37b0629 0xf742b74aff8732 0x2a244e584b69603 0x27bc56e49cb8a2e) (w 0x2b7616d82f715d2 0x11ca581c2cf0f01 0x2b9c4f04b05817e 0x16c18a4ae785b6))))) (q (q (q (q (w 0x16c43108570960f 0x1d9439d462187ba 0x1a76378869c8e77 0xed23b2c14d0305) (w 0xd8c3ea4b099342 0xd8c3f04b0b910a 0xd8c3ed4b0d91b6 0x1bbc1da4b0f916e)) (q (w 0x2c4e1c6899a9623 0x5344a44b159512 0x17642b24b1785b6 0x9bc1cd862e9633) (w 0xb7c0b34b1b93fa 0x145c30e416785b6 0x8ee0f8823a963b 0x17fa172c1f305c9))) (q (q (w 0xf0420045ff8b3a 0x171e2cc85c68803 0xff21ffc3c107fd 0x7c411e43fd8782) (w 0x17262cc85c8847b 0x8422d6c5970b59 0xd24077421183de 0xd263058a5681df)) (q (w 0x1692305c321162d 0x7b411245a58b26 0x8a60f68228844b 0xf22113c1ed044d) (w 0xef41f343c98776 0xfae1de83ea87cf 0x16f21f4c3bd07d1 0x7ac0fe45bd8b2a)))) (q (q (q (w 0x7fe0f581fe83fb 0x1dca4d9c83f1365 0x4f452447738646 0x11b60e8846c9493) (w 0x27ba22dc51308b5 0x194400349ef95d2 0x192632480068ca3 0x96a003c64f000d)) (q (w 0x1af412d464f8d76 0x96e360825a8d77 0x108a153c6c7054d 0x1c4421146bd8e1e) (w 0x1b1e38a84228d83 0x117a211c7170845 0x19e222fc7770e32 0x1cd433d46798eb2))) (q (q (w 0x1a4639a86908cf7 0x1a6234dc7350d35 0x1bc433e46998de2 0xa9e37882a68cfb) (w 0x1d22378c76d0df5 0x1db432746fb8eda 0x1af63b686bc8c9f 0x1aea324c76f0c91)) (q (w 0x1dbc36046bb8ede 0x199e3af86668d83 0x1a82340c75f0d01 0x1d7c35446a18ebe) (w 0x1bd63af86f48d53 0x19ba37fc75f0dfd 0x1d34003466f8e9a 0x96e3a6825a800f)))))) (q (q (q (q (q (w 0x1bda33ac7290ce9 0x1ca438046f78e52 0x194639486508e03 0x1b82363c7290d8d) (w 0x1b8c35246e18dc6 0x1ab637186ac8d4b 0x19c2334c6e30cd1 0x227400d46718dc6)) (q (w 0x10ae215801a8dc7 0x6a1e1c3c30035 0x206400d43bf877e 0x1c4644d801a8e1f) (w 0x6a1dcc3b90035 0xf1400d43c18782 0x109e213801a878b 0x6a218c4310035))) (q (q (w 0x222c00d4715908e 0x1c66452801a8e2f 0x6a394c8a90035 0x21d400d4735911e) (w 0x1d3644b801a8e93 0x6a3acc7b70035 0x217c00d475f9126 0x1dbe3c9801a8edb)) (q (w 0x10d200dc7d90035 0x207421a40198032 0x3e00784348eef 0x1dda00ac0150869) (w 0x20cc37144359066 0x3be0f980ee8dc7 0x1c42387c1e90e1d 0x206c1dc47119062)))) (q (q (q (w 0xf160fa83c48773 0x1c5a38ac80f0e29 0x20ec38c47179042 0x1ca641f87288e33) (w 0x1d2239ac8250e69 0x20b43a64749902e 0x1d663d687588e9b 0x1db23afc8290ebd)) (q (w 0x1e243b7476d9026 0x6e3e7801a8edf 0xeb23bbc9f50635 0xeb61c2892912ca) (w 0x1e261ad835d0fd1 0x3c00a80191141 0x51c1df479391c2 0x51c45047b782a2))) (q (q (w 0xe1449447cf82a2 0x205e36d83068fb3 0xe4c48288198efe 0xde417b481d827a) (w 0x20ce2ee85fd1452 0x211e10382df05f1 0x1c5242fc399062d 0x219a43ac10d023a)) (q (w 0xe92445c86107ba 0x17d44ec862f056e 0x145428886c6911f 0x224e2d888668a2b) (w 0x225e1c68385110d 0xb6c44dc20505f1 0xd741b187d2913b 0x269c11883c2914b))))) (q (q (q (q (w 0x1fec1c288769153 0xeb61ad83ac920b 0x13224fac131100d 0xf417a4a578252) (w 0x2c7e243840e962f 0x1332590ca17081d 0x8744ef4b2389fa 0x17d431749df842e)) (q (w 0x2c9e095864a964b 0x108a594c5010c39 0x187a595c47b0906 0x3ec0ba4b2d8b9a) (w 0x2b3616e8acc965f 0x2cc60b98301048d 0x2cce2ea86170a8d 0x174a59ac2cd076d))) (q (q (w 0x90a59bc5930b2a 0x1d7259cc1ed03d6 0x5640794b3b8d26 0x43c0c882df0952) (w 0x1ae43498b30821f 0x1cdc3ae8b329663 0x50c00386849667 0x1b1c3a285a48287)) (q (w 0x1d1649f85428d0b 0x1d9a59ec12b060d 0x14042a14b3f8d6a 0x2d0e29b8b249683) (w 0x1b725a2c52d0f25 0x1a0a1b5c36b04b6 0xfcc2624007800e 0x2d1e2d8856c8dbb)))) (q (q (q (w 0x187a5a4c21b0add 0x10725a5c3930a1a 0xfb44864b4d87e2 0x14d42978792969f) (w 0x2d4e07b865096a3 0x1ca25aac2190611 0x2d5e474800f002a 0x17425acc0af01a9)) (q (w 0x2c9a5adc5930b2a 0x7b452f4b27826a 0x4c41834a5f8942 0x257e0af895e96bb) (w 0x15225afc92d0c39 0x57c4cb45cf8b9e 0x2d8e29a84ca96c3 0x22825b2c0f5095d))) (q (q (w 0x186a5b3c15902be 0xcda5b4c299053a 0x2dae17e82fb05b6 0x2c9238dc6bd0e35) (w 0x5844dd4b6d8742 0x2dc609489ba96df 0x7c42cc82b513c1 0x58c0ad871896e7)) (q (w 0x7b40f5824496eb 0x1e003810696ef 0x15ba5bcc1f716d5 0xa5c2b6404d809a) (w 0x11742b5429d853a 0x12c0264b7b88b2 0x2df6349876a809b 0x2dfe47785371011)))))))) (q (q (q (q (q (q (q (w 0x18725c0c0770489 0xa6c0dc4b838702 0x2df42f7429b8532 0x20225c2c17316fb) (w 0x1dc2064b878742 0x2e2e1c083b09713 0xefa5c6c0e3000d 0x19c51f4b8f8082)) (q (w 0x2e460148244947f 0x1c625c9c6430c5d 0x2df40b74b95824a 0x17bc59f8248972f) (w 0x5d451e8248967f 0x2e6e38587689733 0x17ba5c7c1ef171d 0x2e7e1db8b9d9342))) (q (q (w 0x132a5d0c1610639 0x2e960948ba389fa 0x2e8e09483d91745 0xc225d3c50b0c39) (w 0x112427d4ba98262 0x13dc3d14bab895e 0x84c18e4bad8f06 0x2ec600c83c0975f)) (q (w 0x2e2a5d9c8fd02e5 0xb143614b8b86aa 0x5439a4bb5857e 0x2ede4608019001e) (w 0x2ee62a389d3081d 0x1b925ddc6ef1715 0x1b7c1ca4b5f96be 0x2ef603b8a068dbf)))) (q (q (q (w 0xed45dfc939048d 0x2f0e08989b89783 0x2f161fa81630991 0x13325e3c6ef0761) (w 0x2f2e1ec8bc98942 0x9124eac9d50a91 0x1ba41d84bcd8426 0x24b44b04bcf8d1a)) (q (w 0x2f4e521817497a3 0xed25eac92d0c3d 0x24541834aeb95d6 0x2f66399854897af) (w 0x1e4a5e6c1f71799 0x245c1854bdb89e6 0x2f7635a8248922f 0x131236ec4a10db9))) (q (q (w 0x276c48d4bdf87da 0x1872323c6471237 0xe1c1834be18e8a 0x2f9636d874097c7) (w 0x2f9e28585010d8d 0x2fa628585010e25 0x2d5a5f5c6db0609 0x1caa5abc8e90032)) (q (w 0xf6452b4bd597aa 0x22e429b87fa94af 0x2fbe4a8854297db 0x2fc636c869102d9) (w 0x5ca5f9c63512b5 0x2fde1238bf5947a 0x2fe63778b310769 0x2fee16685470e6e))))) (q (q (q (q (w 0x15225fec4610935 0x18ac4744bff890a 0x7bc17a4c018b3a 0x16646004c0383e6) (w 0x30162ee82f89803 0x13321f5c6fd07d5 0x151a37ec12907b2 0x30260ba8c0791fa)) (q (w 0x6a605c3fb0991 0x2ec2606c123024a 0x1b925d8c3ed07ea 0x12844994c0f97ae) (w 0xfb429a84c49823 0x305639b85489827 0x2f5a606c1131819 0x1a345194c17870e))) (q (q (w 0x306637283b49467 0xed260dc387182e 0x188c2f24c1d96be 0x188e55284c5078a) (w 0xe1460fc21b0605 0x308e08984ae9843 0x2aca612c21b1781 0x309e17f84c11362)) (q (w 0xf0258bcb1705ed 0x12841fa84111846 0xadc2e344119822 0x30ae59289d91853) (w 0xc0a616c44b17e5 0x26a41da4c2f870a 0x30ce26a85fe9863 0x186261ac4a90785)))) (q (q (q (w 0x16c449fc543127e 0x30e657489e0986f 0x2baa61dc63f0be5 0x30fe2868c3d871a) (w 0x151a620c4ad05f5 0x116623b840708b2 0x1312621c06902e5 0xed2622c4a10822)) (q (w 0xe14183429d853a 0x2dec2a34c478262 0x312602783e696f7 0x6e609883850371) (w 0x312e1c182210609 0x114e22b84530ad5 0x101c444445796f6 0xc525bdc3bd0776))) (q (q (w 0x12842f24c4d8456 0x314629684c4989f 0x15ce2b9846b07fd 0x314e31283470bfd) (w 0x2ca62ac7330ed1 0xbe06d80dd005e 0x62206dc1290635 0x18ec2f94c57823a)) (q (w 0x316e31c85f298b3 0xdc22681b10165 0xde06b80dd050a 0x6c6048811b0311) (w 0xa160a2814b0e29 0x2b4a62ec77d0c3d 0x2aec01a8c5f8bc6 0x318e2b9862a98c3)))))) (q (q (q (q (q (w 0xffa577c3dd15dd 0x13242908c6580aa 0x53c4ac4c67898e 0x31ae1ee89d698d3) (w 0x31b618c80530309 0x150a637c4f70fa1 0x2ff406c49ad935a 0xea421480b30556)) (q (w 0x6fc29e8a9d03ca 0x164170831b0c4e 0x2f1455683f900be 0x6fe25084c9098e) (w 0x151a638c155098d 0x2240c44c7398aa 0x5544d384c898eb 0x31e604283c298ef))) (q (q (w 0x31ee168848d1445 0x131c63ec46907fd 0x32062548c7f8992 0x74c641c14b030d) (w 0x16c430f4c8580fa 0x17545108548990f 0x60c02881889913 0x32364b985709917)) (q (w 0x3172647c5e91081 0x317647985b10e46 0x2b92648c5090a8d 0x57438a4ae5856e) (w 0x44c38a4c9382ae 0x2c1c51c4c95824a 0x2a6c2b64b0785b6 0x326602d823c992f)))) (q (q (q (w 0x1fc264dc2130635 0x116c22f4c9d8a6e 0x116e48785b707b6 0x27f222fc7750ba1) (w 0xe64318862f15ca 0x327e0398aee8eeb 0x186a650c90f0971 0x1cc5484ca39536)) (q (w 0x284e1b88a12994b 0x329e1c685170c41 0x26b2654c163154d 0x7b41824cab89fe) (w 0x32be09c84b8995b 0x2e3a658c55b0bc9 0x32ce17e82f705be 0x196265ac0fd02dd))) (q (q (w 0x1c9232cc507070e 0xae40e44817902e 0x17a444f4cb78c62 0xeec1de8a189973) (w 0x32f62fa86329977 0x1f5a65fc20f05f5 0x81c17e4cc189ee 0x1d842f74cc38656)) (q (w 0x1da43998542998b 0x24aa664c5ef198f 0x2240c04ccb8942 0x333e5cd840a999b) (w 0xee2668c4eb1145 0x3342669c019001e 0x119c0e44cd18bce 0xef42054cd58ab2))))) (q (q (q (q (w 0x26c0c24cd78776 0x336e1de8b4899b3 0x335c5cdcb9b0bdd 0x32ba66ec07719af) (w 0x15aa66fc761121e 0x17ba651c5b11946 0x12542ac4ce18ec6 0x131c23484c899c7)) (q (w 0x74c04a817e99cb 0x33a631a8b2499cf 0x15762f2855d095d 0x2172675c449095d) (w 0x336c4224ced8bd6 0xfdc4864cef912a 0x33ce29984c699e3 0xed267acc0f0761))) (q (q (w 0x2a6c2b54cf78596 0x328e1de8ca29537 0x328c67cc57d1129 0x16c454d8a9299f7) (w 0xe1c67d4a9b877a 0x2d761c98b5c99f7 0x228a67ec387123d 0x75c2ac4cff8bd6)) (q (w 0x340e25084c49a03 0x3416262805d098d 0x2694683ccdb19f1 0x16244224d098e0a) (w 0x34361fc84ca9a17 0x12846824d0f82be 0x1a6e34d86d89a23 0x4c46238385036e)))) (q (q (q (w 0x328e1c38ca2836f 0x18ba54dc5171535 0x17ca614c62b1852 0x141c4b04d138662) (w 0x345e2838a929a2b 0xbda5cdcb9b1975 0x32ee56985e30c1e 0x2a1a68cc0b50391)) (q (w 0xfe42664d1b879a 0x347e2ed8d049a3b 0x334a690c9650fb1 0x3432669c899002a) (w 0xa442d64d0d82a6 0x349625289b89a47 0x349e23184650c61 0x306a694c32f0be5))) (q (q (w 0x341c4394d2b859a 0x342c4d28cd1113e 0x3402683ccd1113e 0x1e443fb8d2d8a56) (w 0x91c36d80711752 0x86c66d82cd0e82 0xcbc19687b5108a 0x29e436787f69a5f)) (q (w 0x1d0436d88730666 0x34bc11f821b19b6 0x227c68386af18b6 0x229c685887319a2) (w 0x227a683ccd1113e 0x341a697ccd10b12 0x1752651c8731946 0x33e2683c2d10916))))))) (q (q (q (q (q (q (w 0x328e668889f1946 0x229a698c28f0b59 0x21cc651863919f6 0x3412651ccd1113e) (w 0x4341dc4cfb894e 0x1d468484089a67 0x125444487910813 0xeec1de8cd30922)) (q (w 0x227c65184dd08ea 0x2112684c87319a2 0x2dea684cd091a5e 0x1ba239fc73f0e16) (w 0xef42044d2f93a2 0x21cc2c488450776 0x222423a8cd1113e 0x342424c8791092e))) (q (q (w 0x1cfc66d44099946 0x121c439857d112a 0x102444885871112 0xb342ea473f9a16) (w 0x23cc4888b7a9947 0x15ba488c889090e 0x138c6694cd1934a 0x336e1c3861a99a7)) (q (w 0x187a684c129060d 0x4746994d0b9282 0x197610d865c9a67 0xec269ac5e7113d) (w 0x13f42a14b9d973a 0x34e65be81749a6f 0x2e7a69dc1530991 0x11ac3154d3d86b6)))) (q (q (q (w 0x162c2bf8cee9a7f 0x22242f78761134a 0x227c20488911736 0x1072204c8730e7e) (w 0x132c042873f88c6 0x23c1dc487382a6 0x14242a14cef8106 0x350e1ff84c49a83)) (q (w 0x131a6a2c213048d 0x5544dd4d47894e 0x352e17183189a93 0x12a418c823318cd) (w 0x10240aa8cef05c6 0xca465c885c98cf 0xd6c1d84cb98642 0x35360868d2499df))) (q (q (w 0x353e0a88085030d 0x224445385071221 0x31b26a8cc590c6a 0x14244884c6d82a2) (w 0x2a6c4538c5b1122 0x31b4559814d0fee 0x12bc2f184a1111a 0x244644a84091036)) (q (w 0x2a6e16686ef076d 0x15340dfc1bf030d 0x5446548d1100aa 0x22346a88cfe8a9b) (w 0x4641dc885d0a9a 0x2444086811d023e 0x161c44a84090be6 0xbda2a6c5890afa))))) (q (q (q (q (w 0x217416d811f1872 0x206c2f385e91146 0x244644f84091132 0x6144d380531565) (w 0x24462a689109873 0x217408e82db15c1 0x51c1dc84090bd2 0x227c204891102a2)) (q (w 0x262418e454d8a9a 0x102465c854c9223 0x32e631a85f28a9b 0x61267fc05f1a65) (w 0x27201fc035007e 0x60c20981df18ce 0xfc1dc8aa5030a 0x104e204854d02aa))) (q (q (w 0x319e029805518ed 0x24b44468a890fed 0x2eac382841303aa 0x18c26b81ab0816) (w 0x12940c2818301e6 0xef41dc8d3305c6 0x22241eb84090776 0x2c42079c54d079a)) (q (w 0x1c3416681ab86f6 0x14c20588450636 0xef40c280630106 0x33b2209c4090776) (w 0x18040798413023e 0x3ce2a683cd1112 0x1024079832119d9 0x121c50b8b7a81e7)))) (q (q (q (w 0x3cc4538c5b1122 0x34d42a683cd1112 0x77c256818081e7 0x18c03a88910f22) (w 0x227c4228cd71736 0x10240798329064a 0x3ce2a683cd1112 0x2b72209c4c71119)) (q (w 0xc8408f8a2915fe 0x206c2f4885d05b6 0x334a50bc4091132 0x131c2648ceb08d2) (w 0x2c4607988a30942 0x225444683cd1aa1 0x17cc02f82370992 0x153401f82e30772))) (q (q (w 0x228c20483290bc6 0x141c2094b7b81e6 0xb44246895509fa 0xdec54e8c850f22) (w 0x1f5c1ad8b7b0636 0xb8c27b885d0772 0x153401f85e305b6 0x32e44538c591122)) (q (w 0x3cc45184090652 0x1cf42b78cf88827 0x84c1de89e90e42 0x132467f8b108e43) (w 0x2244390888d0942 0x228c65c88a718b2 0x285c44f832901e6 0x319c0df47218812)))))) (q (q (q (q (q (w 0xecc5968c90837f 0x1c8c377872b0efa 0x22344f48725121e 0xe743fb850d037e) (w 0x21741dc826f06b6 0xb8417184130fae 0xc6427b837b05b6 0x224445387210636)) (q (w 0x316465c85f3007e 0xef450b889f0652 0x153420488991036 0x1eda01fc0f31146) (w 0x102440d803f07ae 0x42c17c403f8a9a 0x148c31540f3840e 0xece3548228837f))) (q (q (w 0xbda1dcc3a10639 0x81c4b44413863e 0x33743da454d863e 0xd741d84721807e) (w 0x1ede046841c8f23 0x30d23ebc39b1599 0x285e26584c707f6 0x2a7610382dd05e9)) (q (w 0x15ac2b782a10449 0x2b362498b04844b 0xb6c191812305f1 0x184c2b08a30960b) (w 0x1d62588c5f515ce 0x1f0c00780150032 0x12940898656965b 0xd161a2819c96f7)))) (q (q (q (w 0x2e6e24884970029 0xc1a61ac3991495 0x334e48a8c778272 0x70a628c4a718a1) (w 0x46c5144cd7868a 0x33b62d5856499bb 0x1a8409f8b5503f9 0x2d5636186bf0ca2)) (q (w 0x33e615c84710b8d 0x2ce267fc507096d 0xf74166856f0e72 0x34ce0f6857d1056) (w 0x2b7269ac2411019 0x20426a8c82f03d2 0xca46a88d538bd6 0x141c4dd88229aa3))) (q (q (w 0x20541c389dd09fa 0x354630a81ed1aa2 0x1a1a6aac9ff081d 0x205416689c3070e) (w 0x7b41988329101a 0xb444c78a089aaf 0x1fb43c3838d131f 0x20426acc1cd03b2)) (q (w 0xd6c1bd88151472 0x1b6c1db83b51386 0x207a6adc1ed0dde 0x151c3c38487012e) (w 0x1f346ad87371412 0x355c0c281831ab2 0x2544064d598a0e 0x357616882cd0f0e))))) (q (q (q (q (w 0x1fb4406838d1781 0x18c0f681d3012a 0x23c640870e9abf 0x358604d85850106) (w 0x3341db81a10f99 0x1ad433d86eb09ee 0x358440682410d6e 0x7b46af8787091a)) (q (w 0x3574031818303d6 0x357e07a8d57030a 0x35746af8d591045 0x354441c8d57030a) (w 0x278c69a4d5181ea 0xd8c1db86e90b12 0x29a69ac1eb03da 0x1d7406685d70882))) (q (q (w 0xc35b86b90cf6 0x31ac415425984b2 0x203404d8585103e 0x142424682590482) (w 0x1a0c3f687870cde 0x1f3408281cd03b2 0x1400181ed1a6a 0x18c41c816903d6)) (q (w 0xd7408144419aba 0x1bac33683b70d02 0x123412086b504b2 0x7646b08787101a) (w 0x34d422087cd1046 0x1400181ed0306 0x20e40b480f503d6 0x354a001cd5d00c6)))) (q (q (q (w 0x20e40018005865e 0xe6a8883d0c6a 0x20e400180050309 0x3d46a8883d0c6a) (w 0x40e2be882a8007 0x356c1c6877f123e 0x76c0ea87cd0fda 0x355c0c281831aba)) (q (w 0xc4138639107a 0x1b941d7400381ea 0x1fb4653881e84b3 0x5540a685871046) (w 0x1dfc48f444183da 0x270c1c3866d8db6 0x20ac22088150cdf 0x18e441e81ed0afa))) (q (q (w 0x203435a82408883 0x1c3c184808f0dae 0x7b40a68145102a 0x144031812903d6) (w 0x29241c286868d07 0x9043598c908d0f 0x23c3c3880d091a 0x20540a3870f0112)) (q (w 0x18c0f581ed0d0e 0x90634187ed00a2 0xe140478bc11019 0x5540a488150e1e) (w 0x110441382411046 0x1fb4028806303da 0x2722120cd5d0d06 0x1e1c3e6844185a2))))))))) (q (q (q (q (q (q (q (q (w 0xcbc0c481d3039a 0x18d441c85eb1022 0x1b643918cff107a 0x7b418489150dca) (w 0x20e400281888d07 0x1a0c413863b03aa 0x5340a788151046 0x20f2002c2410252)) (q (w 0x17ac41c86351a56 0xcc4194880d102a 0x76416887868d07 0xed41d8835b0f9a) (w 0xe1418589150dca 0x188441546b383da 0x7b42c68585103e 0xed449c8b388c43))) (q (q (w 0x1884653c80d059a 0x20f4413850d071a 0x20e2310c6350c76 0x55441186210bd6) (w 0x9040c486b3102a 0x4a400287ed0d06 0xd3c481880c8d07 0x306c4da86b3859a)) (q (w 0x54c0a488150e1e 0x20f4310882302aa 0x1fb409481ed0c6a 0x1a0c408832f000a) (w 0xec435983b48c43 0xe1418589150dca 0x54c0a488150e1e 0x1fb409481ed02aa)))) (q (q (q (w 0x1a0c408832f000a 0x7641b187cc8d67 0xb4437287870762 0xe145248687122a) (w 0x83c387468783da 0x20540a88147142a 0x1fb435988230d0e 0x20e43418811000a)) (q (w 0x204419781890c42 0x3d400182410d06 0x9062a6880c800b 0x58c0ad8ae10e1d) (w 0x188619182db1046 0x1dcc17b80e90e1d 0x2c1c18a822b13c2 0xb6c41781e91472))) (q (q (w 0x162465346838646 0x16c4415468786f6 0x240e092870e8d67 0x1a1c51c8b0701d2) (w 0x2bb43f64d358646 0xb3441581570c42 0x2b841a782350e1e 0x20bc69a82f70472)) (q (w 0x203416d8315160e 0xc8c3438a390d06 0x20f431a8b108473 0xc8c41781e90472) (w 0x18865e7816e8473 0x1f341b180f50252 0xdec11c88390246 0x3a44818323160e))))) (q (q (q (q (w 0x1a1e19185f28d07 0x2c4603b8bf516ed 0x90634182410252 0x904341c587103d) (w 0x28f651e8b768483 0x2c462c38b11103d 0x242603b83dd1211 0x2a0a5bbc48713a9)) (q (w 0x20bc51c836d0226 0x90411c81e915d2 0x8c4481832305b6 0xb6c1b68a830632) (w 0x2ba40f48a390472 0x240e41783230482 0x207c03b8a3d02e9 0x3d4481880d0b0e))) (q (q (w 0x20bc0f4836d1506 0xc8c16d8ae90472 0x329a11cc2411472 0x8e417a83190496) (w 0x28e4191837b05b6 0x7b458042398482 0x324439589a50206 0x22a46134241890e)) (q (w 0x131c50b810b155a 0x189c5148cdd0996 0x7a40aa8a3915fe 0x1eac19182db105e) (w 0x1a0a125c6870472 0x1fb412588230482 0x90611c87ab0c16 0xc8c1208c5b104d)))) (q (q (q (w 0x1fb41bd8a8a8483 0x1cf43bd8a890c36 0x92e0f685b10ada 0x5543bd8a0d1471) (w 0x92c2b688230e7a 0x7b42be882b0b62 0x20f411c87ab05b6 0x55426442398482)) (q (w 0x15fc5a3882a8483 0x158c569424b83da 0x7ac0f68b809153 0x226e092889a9207) (w 0x8e4506c5e71069 0x95403f8786947b 0x2e7c11682bd05a2 0x44c1a789e10e1e))) (q (q (w 0x226c103854d05ea 0x20d416d882f03d2 0xc7c51e88390472 0x2c061668b38947b) (w 0x17bc5a3c76b0d72 0x20d451e8b81901a 0x46c38742398472 0x4cc4e54a3d8216)) (q (w 0xc7c16d889a979f 0x329e27e84b6984f 0x5d266ec56d1055 0x1b4c4e14d3580e2) (w 0x1b5c39e856c8da7 0x355e2f182f89aa3 0x17ca6acc9151989 0x1dc3414d5b865a)))))) (q (q (q (q (q (w 0x1b5c35a8d5f848a 0x7ac0f681390612 0x8e440a8d5b101a 0x358469487aa9ac3) (w 0xdec525883c9ac3 0x15b465685af0b62 0x2c445d18bfa9ac7 0x207c03b84871406)) (q (w 0xcbc3d58b118b0e 0x20346b088230be6 0x8e440a81ed1ab6 0x20f25d1c4eb104e) (w 0x270c3f6837b1686 0x1dac36d8ba9195a 0x20540f688230bde 0x2e8c41a87ab0472))) (q (q (w 0x35862c0880c9ab7 0x1ad41ee89031056 0x4e418486d713e6 0x8e440a81ed1ab6) (w 0x35641844d5b8f56 0x92c41e4d6583da 0x2694656837b1686 0x17bc3b587610db6)) (q (w 0x4e409888230fda 0x20546ad881f1aca 0x2e8c41a87ab0472 0x8e41c388148497) (w 0x1fb41bd8b429ab7 0x2d0e0f68ba9195a 0x20d4125832b1701 0x17bc41a424b9746)))) (q (q (q (w 0x2d1e5a38b819746 0x1e1c1168a3d19cd 0xaf46ae82d104aa 0x7a41a789e1173e) (w 0xc24094824b105e 0x2d1c406820703da 0x1b6c65683850fda 0x2e8c41a8b810ed6)) (q (w 0x330a116c239102a 0x2d1c406822d023e 0x4e45a18822845b 0x7b44e18309107a) (w 0x205411687ab1ab2 0x8b65d188350472 0x2032125c48d0a91 0x17bc41a832d1602))) (q (q (w 0x1b5c48a86b50ec2 0x2d0e0f6866e947b 0x2d1e16685851019 0x14dc266805f04a9) (w 0x5d4387882300c6 0x49408985e30272 0xbf417a87ab01ea 0x20343f6820703a6)) (q (w 0x2c043c383850252 0x1ccc1258cad0612 0x1da436d86930d72 0x17b42f786410ed6) (w 0x209c11c881503da 0xed25c0c22d09d6 0x20ac48a86e5168e 0x20f41c38b431386))))) (q (q (q (q (w 0x7b45c088350c6a 0x2d1e1168239102a 0x7b448f85b1192d 0xed44b28cac9703) (w 0x2e8e15e8239102a 0x1dac35c8b011ac1 0x20f431a88350bde 0x8e440a8ba3070e)) (q (w 0x289a5d1cb47045a 0x20343c38a9d05a6 0x1ae43998b010496 0x20d42f7876b0ed2) (w 0x209c41781e90c6a 0x20f2513c22d09d6 0x2e8c4158a271686 0x289e11c8815168e))) (q (q (w 0x19041c38b810205 0x13ac11c8815107a 0x14dc0e44103845a 0x1c3c09c80bb1046) (w 0x47c09281130f56 0x1e1c3f6820705fa 0xdec1c28129101a 0x32b41848b010496)) (q (w 0x1da436d86b90e66 0x18d441a85ef0ed6 0x20540f68a270206 0x8b427588270472) (w 0x16bc2e08cdc8207 0x17342a4470f83da 0xaec117882b0ada 0x1fb41bd80bd0e1e)))) (q (q (q (w 0x20343c388f10762 0xb4437789a50e66 0x1d843b482bd059a 0x20d42f78b9f0ed6) (w 0x20f205ec1ed0c6a 0xd3c4f080bd136a 0x20bc0f481ed0206 0x13ac4138239102a)) (q (w 0x14dc52f40bd845a 0xcac3d581391046 0x1dac35c8b01101a 0x20d41c285ef0fda) (w 0xc246ad883d0c6a 0x7b405e8a3d195a 0x2f61168239102a 0x4a441e83d91529))) (q (q (w 0x269418489c30ade 0x357a081c1ed122a 0x15f441581030d5e 0x8e440a81eb03da) (w 0xcbc3d5832d101a 0x209c0f68b108207 0x203419787ab0206 0x40e11c8815065a)) (q (w 0x7a62d784fd0c61 0xe1c116c9db0c35 0x8e440a81ed1386 0x121c2c1881e845f) (w 0x1d742b685d51056 0x2ce435786b9134a 0x203215dc1ed059a 0xaee15d870f8b12))))))) (q (q (q (q (q (q (w 0x14dc31985db098d 0xdec1c281290fda 0x1abc48a8cad0612 0x162440682cd1672) (w 0x20540f682bb0b5e 0x40c62d88270472 0x8bc2be86b28207 0x2c8a081c103107a)) (q (w 0x2a4a117c12907b2 0x34cc40f423989fa 0x40c41182bb8b0e 0xcac67341038e1e) (w 0x1e1e2528bc28d67 0x2f441c81031419 0x1aba081cd53017b 0x17a441a47ed936e))) (q (q (w 0x20be1ec8a7c903f 0x19a603d86691655 0x1f3241ac32918b1 0x33fa41ec35b09ee) (w 0x2032506c1390cb2 0x204215dc5890576 0xec241ec0bd107a 0x141c2a14a27871a)) (q (w 0x204415d881e947b 0x40c41c42bb817a 0x1dc6aa890294bf 0x13b44138683090e) (w 0x3f425787cd078e 0x128405e881101ea 0xed2341c2bb1046 0x20f417548279666)))) (q (q (q (w 0x40c41c81eb0d06 0x2c02081c0bd1022 0x1c3c08186cd0d6a 0x55400185f28207) (w 0x1eac15d88230652 0x358c40a40038206 0xbac001882b000a 0x24544d286cd0afa)) (q (w 0xd6c59c86af0d6a 0x1f342c4880d059a 0x20440f581ed09ee 0x297c08187ab017a) (w 0xe05e8811103e 0x348a002c03f0f69 0xc8c583403f889e 0x40e18f889c817b))) (q (q (w 0x3ca0f5c4a119e5 0x17d441940f38656 0xaee0088c8083db 0x116a227c5930d09) (w 0x109424e445b8a26 0xb7c079449d893e 0x116e23c845a81e7 0x127e42a80990f41)) (q (w 0x1a0e42a80871141 0x2d4a342c0e91545 0x912387c00301f6 0x27623d5c21d00ce) (w 0x86c18447b58c6e 0x20364918cae8f9b 0x20461ee812d0971 0x15aa40ac33b0609))))) (q (q (q (q (w 0x17d42f2481f87ba 0x20ae09684b69047 0x20ce0a981490e51 0x67241cc3dd0971) (w 0x20f60e481cb039a 0x16f244ec13b0611 0x9cc0ff49038542 0x297e34f81fe9247)) (q (w 0x238253ec11b18e9 0x231a54ac8e50bce 0x202a54ec50d0a12 0x2a7654e87fd0a0e) (w 0x2342551c5c10c65 0x179c4624b018bce 0x15ec2cc8a9e960f 0x2c4631a89d8953f))) (q (q (w 0x17442ea8277089d 0x2ce64a08a929647 0x211a209c2db0825 0x17c26548478226) (w 0x1542654b4380b6 0x2a5c30f4b4780a2 0xe4c09e830a952f 0x1ede1e787b696a7)) (q (w 0x12da5c0c50f0c31 0xfa2288c1330a22 0x125400747038e06 0x4cc0b94ba38932) (w 0x28600180a09753 0x277a55ac0031569 0xc32249df8006 0x192600186488c8b)))) (q (q (q (w 0x192a32ac0030ca9 0xc328464b8006 0x1b0e00186c28ca3 0x1afa362c0030d89) (w 0xc32746bf8006 0x1aee00186ba8c9f 0x50a12dc00304b5 0xc4be41438006)) (q (w 0x2ed60018bb492fb 0x1a1b5c00306d5 0xc5c640078006 0x2c9e0018b26971b) (w 0x2992001c00316a9 0x1aac1134a65871a 0x134429e4b558ca2 0x22dc24487a29787))) (q (q (w 0x2f1e5e3877e98eb 0x198a532c38d14ca 0x1a8a331c07b0c8a 0x121c2ea4c818ca2) (w 0x3c00a875e992f 0x108a656c8cd0032 0xdf45da4cdd8caa 0x131a5dac3b1076e)) (q (w 0x1072673c4a902b6 0x33ac0188cf38886 0x7c447d4d238796 0x3c60788aa891f7) (w 0x2aa612e826706ed 0x1c4a699c31f1415 0x2b826a9c50509fe 0x18ca6aac11b0642)))))) (q (q (q (q (q (w 0x25944784d598732 0x1de26adc385060e 0x84c5394d5d93c6 0x3586119857a9abf) (w 0x358e2cb859d0c25 0x317a6b2c5e711c9 0x47c64582f71966 0x1c4c37f83e898bf)) (q (w 0x1bfe2f4886a87d3 0x1c4e0c380e90311 0x22ca6b3c21b0609 0x123a6b4ca8f0b0e) (w 0x141c289843b0e36 0x2bdc25b85d51702 0x123e44c85910b62 0x144e68884a11a85))) (q (q (w 0x25f238dcbcb0ae1 0x1ce46b44bcb8b46 0xc5239cc5b10ae2 0x326418b4d69847a) (w 0xb6c6b44c99862a 0x1fb41234d69817a 0x35b61ee84069ad7 0xb6c2cd859d189d)) (q (w 0x35be2be88d6989f 0x1bfa381c6550e05 0x18cc4744d7185b6 0x2a41eb80429ae7) (w 0x35de1eb85649aeb 0x91a6bcc13b096d 0x46c3714d7b80ea 0x16441e4d7d8216)))) (q (q (q (w 0x20f26bfc01100ba 0x3606008805b00ae 0x142431983a11009 0x360e2cc859d09fa) (w 0x12ea60dc1391835 0x17ba32cc5070cb2 0xc8455e4d859612 0x98c16b4d8785b6)) (q (w 0x36144704d8984d2 0x363633086e49b17 0x16741bd83871ae5 0x16046c44d738b32) (w 0x269e4d384c69b1f 0xaf465083dd091d 0x363c46b892d121e 0x23a429b8632891f))) (q (q (w 0x51410286e29b23 0xe1c6c888049b27 0x16642ce837b070a 0x16642ce81be9b23) (w 0x365627b8376837f 0x23ca6cbc1610635 0x366e3728d99921e 0xbd417c811706f1)) (q (w 0x367603b8bc085eb 0x1b6c6cfc21b1385 0xd844be4da18ed6 0xdec1824da386aa) (w 0xf9409f84b89b4b 0x36a619485f29b4f 0x362a6d5c58911c1 0x98c16b8589057a))))) (q (q (q (q (w 0x17bc6d54d8b84d2 0x121c2a3872f0ec6 0x36ac27e86329b57 0x362c1bd85990b3a) (w 0x22cc131826905ae 0x9a413182d70b16 0x36b635086be9b57 0x233431c86371529)) (q (w 0xd3c1db4a959b56 0x1bbc6b282bd1ac6 0x36ae54a85ef0ed6 0x17ca6d7c3a11555) (w 0x4cc4834db184a6 0x23846d882d69b67 0x9a41318a951b56 0x36ae2c48d88952b))) (q (q (w 0xe1c4028d971101 0x36126cbc37b071a 0x2a544748387057a 0x9226d8cdab11c2) (w 0xd745684db580ee 0x2b462cb859d069e 0x22042f48c4f10d5 0x36c66d588e11b62)) (q (w 0xaf418a837b1b09 0xb5a6dbcdab11c2 0x36dc134826304a6 0x36e61bd80da9b6f) (w 0x36dc44083871b15 0x17ba6dbca9511d2 0x35c44404dbb9b42 0x235c42985ef1b42)))) (q (q (q (w 0x23a46d588e11b1e 0x22026b8cdb7152a 0xdec1c3848f01b6 0x1d5c16c8d8b0192) (w 0x98c2f787610ece 0x23a46d588e104d2 0x94c6d888c1152a 0x33443b040db9ae2)) (q (w 0x36c1268d8884a7 0x93602f83fe81b7 0xeda16cc5b512f9 0xb3412c42e985d2) (w 0x17ac4354259922a 0x1674295862a891f 0x121c59c4a958b32 0x187a6b8c50719a3))) (q (q (w 0x141c09c83871032 0x362e48788389b13 0x89611286510d55 0x141c32c856913b9) (w 0x196609c83871b12 0x144a4bdc48712f5 0x141c2a04d8989fa 0x25cc40f4541890e)) (q (w 0x12bc08c84fa9b1f 0x36ae2c488529b43 0xffc55683a71afd 0x53c26384cb0bc6) (w 0x9a427e850d100a 0x23a4219842f04da 0x2fbe5f783b68867 0x9226bfc507186d)))))))) (q (q (q (q (q (q (q (w 0x1cdc2b286b903ee 0x165c5dc8547078e 0x15a464b4bb98b36 0x1bac4e887571712) (w 0xdec6ce83b50dd2 0x235c5dc84fd0c66 0xb342cc859d0afa 0x22cc6d58077090e)) (q (w 0x1bac4134db18b0e 0x325a413c6b50d72 0xf1c2d8840f0e0e 0x7dc2be856511ae) (w 0x36c447488270492 0xb342cd859700ee 0x161c45984871b56 0x13f41a789548e0f))) (q (q (w 0x292c588895b06f6 0xb342cb85990c6a 0x161c45984871b56 0x1f940ec89ae904f) (w 0xd741b1879f10d6 0x2ee41db806300ea 0x1c1c3e18dab059a 0x1cdc377882711ca)) (q (w 0x161c45984870a8e 0xdec53783b4904f 0x167441384fd0c66 0x121c6d582cd0b32) (w 0x255a413c5871166 0x230464b875b0866 0xb3446b8d710b62 0x161c45984871b56)))) (q (q (q (w 0x209c47487070f86 0x316c46644338afa 0x258c54947078866 0x21ac472835d076e) (w 0xe1c4408d6918b2 0x23a42d88aeb06f6 0x2334166826918b6 0x235c6d5823f0866)) (q (w 0x18e461448278afa 0x10cc466842f0b3a 0x5cc650868892ab 0x30c41bd831b0252) (w 0x1ce4109821b1102 0x22cc03b82cd07ba 0x25544748dab0b0e 0x209c27e857d11ae))) (q (q (w 0x365c5a1823c8e73 0x9a439c88c11862 0x235c6d5823f059a 0x13f42be895511d2) (w 0x2f4c1db4739904e 0x26be31c8a9492ab 0x4e454ac81912c1 0xf744e68a929773)) (q (w 0x8f46a586e2939b 0x18c577879f190a 0x7540a68937158e 0x22044e68517100a) (w 0x164413483dd156a 0x1b8e46b823f1132 0x161c2178d89104d 0x1b8c459442f8afa))))) (q (q (q (q (w 0x23042be82cd0b0e 0x1f0c62c88e5085e 0x23a421988cd0e72 0x2642217cdab0e0e) (w 0xb342c388b3090e 0x300427e858910a6 0x17c4474862d06f6 0x10ce2cc859d085e)) (q (w 0x1b9446b8d8b1165 0x2b441d8857d0b0e 0xe94099832310d6 0x6fc4d788c1100a) (w 0x9b41348433119a 0x17c4474862d06f6 0x6fe2cc859d085e 0x1b9448a8d671add))) (q (q (w 0x10ce1668ad1075e 0xcbc440885310d6 0x6fc3e183290662 0x1674474862d06f6) (w 0x6fe21785f10b32 0x922371c3871849 0x28144fd47079272 0x209e3368d668e73)) (q (w 0x9b4131832d1b29 0x24de21785f11ac6 0x26be4fd8a21192d 0xddc19186e31101) (w 0x1dc4d788cd09e2 0x161c46b88b30b62 0x24dc42982cd0afa 0x17c413682631ac6)))) (q (q (q (w 0x98e3e181bf085e 0x86c48f8d5d151d 0xeba278c2cd070e 0x123a49bc91f12c6) (w 0x22cc27888810646 0x15f446b87c30b0e 0x98c472858910a6 0x10ca131c1bf085e)) (q (w 0x2204429886b070e 0x98c1948331065e 0x6fe21785f1037e 0x98e28585b90c31) (w 0x1522217c02b1719 0x2f643b4443388fe 0x186a278c5ef091f 0x13ac46645b98702))) (q (q (w 0x6fc4708d65119b 0x5d4035865092c7 0x103e03b840e935f 0x1862502c6c51655) (w 0x23822e5c5470b96 0x1f92568c1bf09e2 0x9f407a84f70352 0x22cc22789b904fe)) (q (w 0x226456884870906 0x1404472876b0d32 0x141c46084a10a16 0x24b43b487330b96) (w 0x6fc47085ef0ec2 0x2f342b2427f92c6 0x103c1ec83c70af6 0x15fc45980771712)))))) (q (q (q (q (q (w 0x16642e885b111ae 0x1dac35c859b0b2e 0x1d9c3ab87690e16 0x6fc47087c30bde) (w 0x6fc66488e08b2f 0x121c36e88b28b37 0x172e57b85d711ae 0x186c1c78b6f1101)) (q (w 0x165c24185cd12fa 0x20142e582c1058e 0x142c283850d1182 0x9fc2cd84fd0a02) (w 0x1d8449688990b22 0x258c2f787670eae 0x179c0df88e110a6 0xeba13fc1bf11c2))) (q (q (w 0x4e43e642c7859a 0x238466489628b2f 0x4dc32a459b837e 0x167450d45cb825a) (w 0x13f413f88e90b32 0x1dac37783b50b36 0xb340df88e10bde 0x10ec2d2427f90a6)) (q (w 0x58429289ba8fcb 0x233646688e49167 0x235e1b082c9075d 0x23962ea82770ba1) (w 0x286e2838d8311d1 0x2b4609c80490611 0x354c33389fb00f5 0x9fc11f88990b22)))) (q (q (q (w 0x152213fc0210b36 0x2b4413f46678906 0x4e40b781730496 0x1b6c2cd8a1b1102) (w 0x1ccc333876b0d26 0x6fc47085ef0ed2 0x26ea13fc8cd0f86 0x166c27e8d911a12)) (q (w 0x9fc4608c4f1102 0x23842f7876b0db6 0x6fc47086ff037e 0x9fe0df88e10bce) (w 0x1bfe1c583810d85 0x15c23e1c0350311 0x2a4a466c31b0426 0x2f363b08aef925a))) (q (q (w 0x17bc3b487331479 0x258c50d8542947b 0x23842f787690e66 0x13f46b94a1b837e) (w 0x17bc3b487330a86 0x6fc4708a1b1102 0x1bbc16683b512c6 0x6fc47085ef0ed6)) (q (w 0x2f662a1896297a7 0x2f6428284ff12f9 0xec414c82c906fa 0x1bbc44c8591173e) (w 0x1da439986670ed6 0x238450d88810bde 0xbf22c8c963037e 0x2ec6be86b31b26))))) (q (q (q (q (w 0xd3c2a4847501ba 0xcac0e980950b22 0x2f4c12588530f3e 0x1ccc435827f01b6) (w 0x1b6c3ec88050ed2 0x286c44085ef0ed6 0x36e4b181bf11c2 0x4122c8c34f1985)) (q (w 0x15b2082c6450cfe 0x36a33fc29f054a 0x36e0df88e10bd2 0x175a0dfc4750839) (w 0x167431946b384fa 0x16662cd84fd0b32 0x166c27e80db14f5 0x14342cc88e88b3b))) (q (q (w 0x9b41348805074a 0x53c0aa859b12c6 0x9fc06d88c10b3a 0x9a65d7824281b7) (w 0x9b622e84550ba9 0x12e213fc6371649 0x11562e5865507ca 0x91412482970451)) (q (w 0x117603882488453 0x202447782db0771 0x248c1234599910a 0x15a4185459b848a) (w 0x182c3fd459d8c36 0x21438c463790ee 0x20161668b368f3f 0x922429c0211721)))) (q (q (q (w 0x2212014c0210052 0xbaa435c7c70642 0x1592440c1f906b2 0x2ec03048998b52) (w 0xdfc1c486be9183 0x2386308856486ff 0x18ca151c2a30171 0x1f2a474c1c908e2)) (q (w 0x1424404492383aa 0x108c21f85d692c7 0x7c418a443f9656 0xd941754a1b83e6) (w 0x4ec25c4a7b83f2 0x2ebe10d85709723 0x51c5e9c1510e31 0x2b8451481ef15fe))) (q (q (w 0x23bc43582db12d2 0x36c43787c7110a 0x300609d830697b3 0x1dda137c0db04dd) (w 0x36c4f7477781b6 0xdb606d836c93df 0xe62236c0db08d9 0x36c4f0439981b6)) (q (w 0x2c6e06d8b1a93c3 0x2b9a56ec0db15b9 0x36c57f4ae781b6 0x217e06d885e95ff) (w 0x52007c0db001d 0x36c00c401581b6 0x2ec606d8bb08033 0x30d23bac0db0ee9))))))) (q (q (q (q (q (q (w 0x36c5cd4c3581b6 0x2e8e06d8ba29737 0x23ea627c0db1ab1 0x9ec0ff40db81b6) (w 0x16f416085d684f7 0x51438c48fb8ba2 0x91664d82449ab3 0xc6a6aec00f0ed9)) (q (w 0x85c1214d6382ba 0xb6c19082f69acb 0xb342eb4d6990f6 0x35ce1c186c29adf) (w 0x1c626becae5189d 0x2e6c0078d838032 0x1d326c4c4970922 0x36460078019002a))) (q (q (w 0x12e204cc0990839 0x546ae4d9387b2 0x4a40c14d5d8032 0x3c00c87149b2b) (w 0x36ae1d1826e9b2f 0x52c0618cd70391 0x3c00a8d828187 0xd441ac86c299af)) (q (w 0x360e1b187d086a3 0x36c60f981ef05f1 0x32da6dbccf90391 0xe8c3184cb78746) (w 0x35f62fa8d7c9b7b 0x2c6a551c3a31545 0x248c3ef4dbf996e 0x74c3c14923933e)))) (q (q (q (w 0x7643c24783839a 0x6223c1c7830f96 0x262c3e84dc1812a 0x31361cc8c4c9317) (w 0x20f24c3c151130d 0x370e67c85c7085a 0x9ba6e2c2071a65 0x6fa6e3c39d072e)) (q (w 0x6fe0ba854700c6 0x3c00c80150035 0x372e2a688649b93 0x373629885391959) (w 0x2a7a5e9cbd31109 0x9bc06d8aa30bb2 0x240c1c1830481b7 0x546cb4aa38b7a))) (q (q (w 0x373e2da85d49b2f 0x1d7a6b1c2311ac5 0x1d626e8c15702ba 0x371c6b1899902ae) (w 0x40c2098a2913c2 0x1ea416d87ad0f8e 0x34cc1008dc69ba7 0x372c43d4d3393c2)) (q (w 0x23361bd88cc9b97 0x37560a681d50305 0x375e0ae81571141 0x17526ecc03f0085) (w 0x20d438c4a219442 0x2bfa6edc151028e 0x52c4504ddd8f9e 0x12643c94ddf828a))))) (q (q (q (q (w 0x27f43eb4de1892a 0x196c65747d784de 0x378e09c816e8cb7 0x1e4a6f2c5290f25) (w 0x253c41c4de78a62 0x37a60a28748929f 0x37ae04780830e31 0x37b608b836d05f9)) (q (w 0x1d726f7c64b1aa5 0x253c4fd4df18dde 0xb74100826e929f 0x29826f9c2f705fa) (w 0x37d6282847b07c6 0x37de2da82210ad9 0x1db25e5c5a11795 0x37c41da4df9828a))) (q (q (w 0x37f628489ac9bf7 0x1cc1688a3302e5 0x37fe16183b49467 0x1a22700c5c50c65) (w 0x149c3c94d8b9b16 0x14e46f34e038a3a 0x205e40b88389bcf 0x37a26acc14b1ab1)) (q (w 0x5143944de98296 0x25441db4e058296 0x2ab41e04e078a92 0x55c0ae8718955b) (w 0x382e1ce831c9c13 0x3372706c1470631 0x17521f1c3e507c6 0xb441da4cdd891a)))) (q (q (q (w 0xb54169826e9c1f 0x35ce1be8d7285a7 0x256a708c38d190d 0x28845044e138b52) (w 0x27e270ac48d05a2 0x4cc0b74e17869e 0x386e2c388769c33 0x2c9270ec075141d)) (q (w 0x387e2fa862d08de 0x3572710c757192d 0x384c58d4e2389a2 0x2c6e59283a313c2) (w 0x282060c0c104dd 0xc22050c1a90146 0x5438b40a39aa2 0xbaa592c019001e))) (q (q (w 0x14a466a46cb8d96 0x90c6e38c9a99ab 0x35461cd8daa9937 0x292a32ec3dd0cb9) (w 0xab416b4dab8b8e 0x61a156c0df01ae 0x1d92709c329029a 0x14c46cb47658652)) (q (w 0x359c4ed8c869c4b 0x389e21d844e93b7 0x33a470f8c2d1c45 0xed41db837b069e) (w 0x38a603381729c47 0x328a6d5ce1f1b55 0x8d47054e279c4e 0x255603b89549c17)))))) (q (q (q (q (q (w 0x165459b8d8f11a9 0x38ae30b85d49b1f 0x11e422d85b7156d 0x2ade161835088b7) (w 0x2c7a669ccd30d11 0x27fe010802913fe 0xe141c483b306fd 0xb662d982d886ff)) (q (w 0xe840a68db714b1 0x2c7e4a983b68767 0x261a6aac2db1aa9 0x5346f44987864a) (w 0x1c0e1de87029b6f 0x37ca3ebc36d0fad 0x36c44f74de99806 0xfa61de83e893df))) (q (q (w 0x374a061c0110185 0x9746be4dd3863e 0x2f2e2c98bca9afb 0xb621f1c3bd07c5) (w 0x36c456e42d98b2a 0x10fe1dd843e9be7 0x35f2061c42d0185 0x4cc6fe4d7d84ca)) (q (w 0x10fe59b843e9bfb 0x223a59bc9e30485 0x25cc2b6488f9636 0x2c6e1098ca312e7) (w 0x2afa716c1d90311 0x7c44f04abf8b62 0x38c62c388b89c5f 0xc72719c5171c21)))) (q (q (q (w 0x147c6f24e358bba 0x38de13e85d29bcb 0x15ba71cc2131221 0x20f25f2c30517ca) (w 0x26dc344483d8746 0x6560ca81c49c77 0x36f2447c635111d 0x36f641b87d71bce)) (q (w 0x38f62468a6f1c1d 0x380629c83a31c01 0xb6c6aa8a291bb9 0xe926eec8370642) (w 0x2aa65548dab067e 0x18c2392cbeb0e49 0x2b440b94beb8556 0x1ba471fc9150d1a))) (q (q (w 0xb0c3624e418dca 0x27846f44e438592 0x39160ae87289bd3 0x5ba6fcc14b1bf1) (w 0x2cac4ab4925924a 0x391e096892492af 0x12da535c4a514d5 0x13dc3ed4e49826e)) (q (w 0x393627b87de9c97 0x393e349873713f5 0x22d4728c0770e71 0x13ac4674e538afe) (w 0x394e2be8e531cab 0x395e27184f31b2d 0x394e729857d10a9 0x1f1272cc4f70f4d))))) (q (q (q (q (w 0x151a729ce530afa 0x23f40b74a219442 0x142409985471cb7 0x1dc2438c089cbb) (w 0x386447e8d409813 0x398603b8d389cbf 0xc5c2ee85a90c25 0x5bc1bd81290eee)) (q (w 0xd3c3778693076a 0xb342f78b9f0ed6 0x398e2f4885a8eef 0x17b419c8c8f0eee) (w 0x17a43e947779ca6 0x399e2f487f29ccb 0x13f418b89350389 0x1ccc0b785430252))) (q (q (w 0x39a63b587690d26 0x2fc5ab85750c65 0x39a418d81e713ce 0x1a4c0b781290a7e) (w 0x1ccc2a184fd0ed6 0x33bc43849e78ed2 0x39944f3837b0742 0x13cc27b84e30a0e)) (q (w 0x1bbc19c86050a86 0x17bc3b587690e66 0x7c418c49e78bda 0x279c3bb4e6583e6) (w 0x394c72f8e671ca6 0x279e2f488708eef 0x1dde72987771cc5 0x1ec272fc23504dd)))) (q (q (q (w 0x394c3bb8e638bd2 0xec455b83b48eef 0x394a733c6ff156f 0x13ac4324e538bd2) (w 0x7223bbc7771ca6 0x39a62948e53817e 0x39ae2d383d10ac9 0x1b7a736c5e910c9)) (q (w 0x141c4d6425b84b6 0x26b62718bda8dbf 0x9ba3bbc5810eed 0x161443642ab8556) (w 0x39be15180ca97b7 0x39c627184f31b91 0x3572739c2c90dfd 0x14e42988e7589e6))) (q (q (w 0xd4c1af86c29cef 0xec473983b69cf3 0xd5c1b286c29ce7 0x39cc12b835086af) (w 0x1fc46043519cce 0x16bc53984b486cb 0x2df46f144b58c3e 0x4443b64a738eee)) (q (w 0x399e09c89aa96fb 0x33a273dc8f9076d 0x9cc1db4ca7994e 0x1dda139c35905d6) (w 0x13c65743599bc6 0x13e35f86a9044e 0x8fc2b388df04e6 0x1bb4487868b132a)))))))))) (q (q (q (q (q (q (w 0x31dc1c1837d0d22 0xd6434489150612 0x1aa63bb8a730272 0x2f8c18488e7009d) (w 0x31dc1c1837d0272 0xdec3548273194e 0x245448786ed18ee 0x1a2c3448691132a)) (q (w 0x8fc09c856706b2 0x141c733404f8eee 0x29cc0278bda86b3 0x1bb41668e7a809f) (w 0x4e442a816f0d22 0x29cc02787770afa 0x18d43768e228d53 0x306c0b788710d22))) (q (q (w 0x29cc4368139059a 0x1ddc02786a91082 0x1ec42f487c4809f 0x13e2be804f0d53) (w 0x10d400a8019077d 0x39323bbc3d707a2 0x17a447b4a7389d6 0x1902027c04f01fa)) (q (w 0x19f439b4bdb89d6 0x121c6394be3819a 0x28f44364c1b8bde 0x31ce02784eb10ca) (w 0x1f4a63bc1371c51 0x4e467f4ca789ee 0x388e60b8760995f 0x922001c1f90005)))) (q (q (q (w 0x1ad437682e985d2 0x38a60b9868f0d22 0x38a2639c57d18e5 0x10240014e29859a) (w 0x16fc3bb400385fe 0x38a603b8e289ccf 0x10244218ad10cc5 0xfbc24984729cf7)) (q (w 0x1ae417443ef817e 0x12cc2a342e98dde 0xba438687371422 0x1dc24382cd1c52) (w 0x38a627b87ea8967 0x13a603cc0702e5 0x16bc52c404f8afa 0x17bc62a89fa9cfb))) (q (q (w 0x39fc1f788609cff 0x18cc1bd8e3d0f1a 0x13cc6ae85bf0a72 0x13ac43285f509c6) (w 0x13c4368c7310e2 0x13ac6fe886487df 0xfbe02783ef0fe6 0xfba639c4e31ce9)) (q (w 0xd406b43ef8afa 0x1408240358076 0x4161f786a88077 0x4121f7c02b13fd) (w 0xb3469e41058afa 0x27fe1668b1e8d53 0xb443c54e81890e 0x2ec06b4e83859a))))) (q (q (q (q (w 0x3a1e2f488a09d0b 0x7f2744c5391359 0x3f449241fd804e 0x1caa745c139124b) (w 0x178c18a4e8d9b32 0x6660cc834c9d1f 0x1f621a6cc410ac9 0x1cc45a4c41922a)) (q (w 0x128c2f24e918f42 0x39607281b69d27 0x6de09e81390f51 0x3a5612e82610749) (w 0x3a5e1cd83a105c9 0xd6c07e86cb02e9 0x28ae515840c8d97 0xf744f9c21b13e5))) (q (q (w 0x3a6e1bd83069d33 0x2ea274ec4f316ad 0x32b274fc8b500ee 0x196a750c4e309e6) (w 0xf7432d4ea38436 0x3a40934ea58436 0x3aa627e88f29d4f 0x3862755c4350785)) (q (w 0x36ca669c38519a6 0x23cc4244db38a2e 0x2ed673c8bb49d5b 0xe0c757c2bf0769) (w 0x2db43ea4bb5976a 0x19fc73c4eb18fd6 0x1cac6a04eb3973e 0x391c4d74eb59882)))) (q (q (q (w 0xe2c75749af8e1e 0x3ade620872a9d5f 0x174a75cc37b1c3d 0x113c4be8ebb854a) (w 0x3afe60188129d7b 0x27e2051c21b0145 0x395a75cce571d72 0x1fc41d186310b8a)) (q (w 0x278475c84fd0a12 0x203c1a785e91082 0xb345cf4eb990b2 0x2812647cc8f1d83) (w 0x2e0c2a38b410592 0x1bbc4968733076e 0x17bc3b587610ed2 0x141c64789e1052a))) (q (q (w 0x211440788511d72 0x2faa502c34f1d82 0x39ea5c1c2d7055e 0x378c0b980fb01ee) (w 0xbc0e987af0272 0x11d424388431706 0x14e405f854916da 0x1e2c6a087d10fe2)) (q (w 0x16a42d384f71cae 0x1b6c42c895b0496 0x1da4399876b0d26 0x7a42a1402f8bde) (w 0x7a64ad859f0ba6 0x141427f84831d79 0x18041af85430a92 0x3b04453833b100a)))))) (q (q (q (w 0x1bbc1da837b03d2 0x1d9c3ab82cd0ed6 0x38a42f787690e66 0x1bbc1da837b03d2) (w 0xb343b487330ed6 0xbc2f787670eae 0x2e7a017ca3d140a 0xbc42682cd069e)) (q (w 0x16bc4c4862c83d3 0x1d9c37787570ba6 0x17bc16685f50ed6 0x234c4ad859f109a) (w 0x28a502c02f03d2 0x53456e40a38b62 0x361251ec11f0642 0x35a256ec387059a))) (q (q (w 0x39244d74b83823e 0xedc2e98e790c2e 0x243c3ab83b51d5e 0x1d843b386ef0d26) (w 0x2e0c3de85ef0ed6 0x232c448859f15ba 0xe1c5844617859a 0x1ae41344b098bde)) (q (w 0x1ffc3b58dc71ba2 0x2e0c3de8bcf0bde 0x82c1078b0910f6 0x17642ee834d03ee) (w 0x17a443286170c26 0xb3450281e91052 0xbc726802f109a 0x5f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,548888),(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,1333091880732368901),(23,9445872499601592754263),(26,7674732831760427630725),(27,7674566192526900969608),(29,1033125766064871882756),(31,16913375373),(38,196819493773319),(39,76473081297118850762317849),(76,7674750867053080813713),(80,47189743978921096183509524786616369169),(81,572013781216206870),(94,1121500773102297223),(96,6862963503626974257287),(97,67103020661321796974485639),(109,5172586444332014540822760685584543),(114,3468235600881009205267),(119,100067639189659),(120,116010960257179),(121,99517144965267),(129,824258248953725061),(130,1139537711398584407),(135,968373436358566035),(161,212945636025492529259076435972),(179,7896021713497137275014),(202,67103463518288104782012566),(204,5071142200200959281524266887250066),(213,29059702832),(216,7416419879479216906373),(219,711652309847171095),(220,10551960978765486694414),(223,7140101487663216031230540560670740),(245,140202162643094),(246,9408969982265559056532),(254,1315075283132653581),(255,1315079681447600132),(264,810742502202318980),(274,7261357674914027856799856716726276),(275,10847144907794660253702),(276,732949363068065805943653335046),(278,170982581846078),(279,968389374981496855),(284,210021687222375),(285,1035927981531660455),(286,1035923583082487942),(288,968389381894627481),(290,732917934022602877949127720968),(293,23623114769),(294,1035941177416278183),(297,207264854622246),(300,170978219360297),(301,311992928758686608703401328670),(305,1720444883556900943),(310,202316515500080),(311,102266259734690),(313,1441321209106374676),(317,1315111018065862660),(319,1148557008301703358),(322,6198822165229935296552),(323,1017921279804940452),(333,10551960975468025602070),(334,1612464595371802671),(337,9961593115210722435078),(339,130870278536229392593764366),(341,860289795288826018),(342,62870489056614781230874760),(349,1035946125218201747),(355,175926021685289),(361,837766848812695697),(364,33551491928950896100589612),(370,837769598330101906),(372,15975119085003753037832),(378,623978001639660807331530440857),(385,279253416688271382),(390,3579060207451390656543),(418,981889732597473426),(420,138004615635100),(421,124258908332187),(422,8707881119672935268516),(424,1819630179841818677),(427,14905446626656480772125),(428,15237582615368918556697),(434,59848063818106017361830023),(437,307041168527758110209454997532),(438,851279847053607069),(447,32040297639329678275895302),(460,1148522920622260386),(470,3209981195945246973981),(473,631424986385772028161695146137),(476,9408663734191356371094),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(484,178125984538628),(497,262474421489161483201370275844),(499,12027664488512367419398),(500,262474119257666047147497807878),(501,14462706768234515324934),(503,3578997139463481761797),(510,963883583378350214),(511,1035941177416278150),(512,1035945575865442438),(516,1491011),(519,12101424440460393652249),(520,968384434159394978),(521,846777347407683732),(529,15053020595190753755202),(531,923326993851793540),(533,932334193106534532),(535,20856405592772658254225414),(536,986377388634980484),(537,193520556679241),(538,119860593524899),(543,123324010841229073163264048),(544,175930249289745),(551,37480722203628425615786028),(553,196819494248527),(554,1012738319093439244299231444996),(555,1612482187558133839),(556,12987985061900918005828),(557,572004986734059568),(558,10920688686960572833809),(559,210563859578960),(566,68009604521225754697244822),(583,25300836432),(590,123159329702032),(591,9150490359409638965264),(601,29319661187915495556456469),(602,7748727289405614060789395989651518),(632,8120967248),(648,1540281106178498585),(649,1035949974515990728),(650,122407650373614628820762655),(672,1585336894333050953),(678,100617462030484),(680,77681785949476976015360136),(686,137453047791764),(697,131405062922374),(712,815244451555475517),(715,11437445244293988294681),(716,623976489818163862212545265694),(717,89471283784231328468238340),(718,945879886450987568304639893526),(722,1639378441399271468),(726,138554371571884),(732,210015244632123),(734,13503584176538181550126),(739,131407076245678),(740,139654017433774),(741,15089828501747556081668),(743,193521362149425),(767,1144052860663316666),(773,1148518522441425049),(784,279256163923705876),(785,5213210682546026171505261765771396),(795,77076400513297743734030366),(802,1751936540138848260),(803,4685909874125201203225),(804,1769950938648330244),(805,1787965337157812228),(806,153941761531924),(807,1751958533056086060),(808,1823994134176776196),(809,3318039),(810,1842008532686258180),(811,7748447747163028619411),(812,4685936918815998140441),(813,3800421130838347137049),(814,38387195238940657974698025),(815,176478864670768),(816,227057674412070),(817,178283314408939000453610389508),(819,23623114829),(820,144295842289544232991544265405298492096516),(822,170982581788734),(823,69825901027366),(824,3350797),(826,3318031),(828,3481873),(829,3514641),(830,3547409),(831,196819494101039),(832,3252501),(833,74960817064825511073480744),(834,118210788761747),(835,140754199961781),(838,3449113),(840,3514649),(841,3547417),(842,3416349),(843,18135842811236782081998860),(844,3547421),(845,2547999),(846,3547423),(848,3252517),(850,3350821),(852,66524010586141),(854,3350823),(857,1657368647431487533),(858,3481897),(860,3547433),(861,1769972931565568044),(862,14352044320389790793794),(863,1783483730447679532),(864,14499618272979467206722),(865,1819512527466643500),(866,1842030525603495980),(867,14942340130748496445506),(869,238710573406298120),(871,9445881507353287975065),(872,3547445),(873,163286000001062),(874,3449143),(877,3547447),(878,127008492937417),(879,69825498636310),(880,3350847),(881,4685936895723636596744),(887,3547457),(888,3187015),(890,3252549),(891,3318085),(893,3187055),(894,999917328869679127),(895,1819524075560099884),(896,3318087),(897,30830486416546749686530052),(899,1445681871416754184),(900,3481929),(901,3514697),(903,14942159953224739758086),(904,80273342496875),(905,828750302635253896),(906,756685010740740136),(907,900800198816596040),(908,1134987379439861884),(909,108207052178234428816678950),(910,23019135070),(911,3449175),(912,66525352976425),(913,3514711),(914,188570405363750),(915,12950091770787864870978),(916,1143994578694602878),(921,3514721),(922,963850593599782998),(924,436889297707237384),(925,3449191),(926,3481959),(927,8228180212511533465736),(930,25703489630),(932,819735405523927094),(934,1035908187637710950),(939,3481969),(940,684627416702812184),(943,1008886589873487968),(945,3449209),(946,9187302795410767290516),(950,810728206269186100),(951,657604719426961424),(952,3121473),(953,1121499673590669445),(954,633902377326298265033976938658),(955,14631420101),(961,725163654659670032),(963,13490364563),(964,138548934582325),(968,175930249560117),(969,1117012568181407864),(975,76169742915970285777748092),(981,10920936384940078211079),(986,1148557009174143198),(987,936859236700397701),(993,7268845915344198598789),(998,1396172513025007638),(999,9150409303414520447096),(1003,77075699505508196780597405),(1004,170430141227039),(1010,1639378441399312428),(1014,163281168023574),(1020,711649014467035166),(1026,24696938537),(1030,1265559328744988697),(1032,12618036865012607426579),(1034,1396149423549374502),(1035,3800421132488084480022),(1036,210560637919254),(1038,69824827285535),(1039,1612349146651091017),(1041,1148557008368713906),(1043,572013781686083625),(1045,1540282755445891091),(1047,188029844250711),(1049,9371914347487110922366),(1050,1139547610023387289),(1052,1540287703248609302),(1054,42373645600374282755757428710665502862),(1059,101167217844371),(1065,1333088032240345093),(1071,77075810226508334890238102),(1077,9297992278594801811480),(1081,64987400661665223802036359),(1082,756688860038086696),(1088,1387137825308483604),(1093,8486403092793753395252),(1095,631425893781113015585283154082),(1097,1035926878865449012),(1099,139650191056927),(1100,1139534963693428900),(1101,828761849185247365),(1102,1396163716931960851),(1104,1116972980930379896),(1106,98966516506685),(1108,115460868972697),(1113,123709488029855),(1120,59847953106111429574983815),(1126,886420685468218481171663208511),(1131,175930249560109),(1136,1139534963693559972),(1138,202317522141229),(1140,631424986090556572836222460054),(1144,175925887426591),(1145,1540287703718486089),(1146,1540287703919812687),(1147,139104864895004),(1148,1139547053220143157),(1149,911234490275600572310266429481),(1150,2892057),(1151,18858385502),(1152,855785096552554646),(1153,13503584176538181550119),(1154,900819991636017215),(1155,3468379737509561810952),(1156,31133418915280303409061913),(1157,12618009843414641926169),(1158,1148536116574019782),(1159,3383639),(1160,11806740463773598007344),(1161,31133308234815862091358230),(1162,3383607),(1163,2287643984011888607240),(1164,279253415144636436),(1165,1400689309610598431),(1166,3416445),(1167,210015244574782),(1168,1153061708313116883),(1169,725163659088871452),(1170,3468379728163981434902),(1171,8302039248048467902494),(1172,1396163717401862175),(1173,1148536116573626521),(1174,3383679),(1175,689133764974657566),(1176,1013428127551529110),(1177,115462211281029),(1178,981885336094474395),(1179,572013781686124592),(1180,2629929),(1181,1148548761762881695),(1182,621503028255454755554388623508),(1183,69826371133534),(1184,210562987049040),(1185,833250051756556328),(1186,6641503475754548494366),(1187,9408668240539762811030),(1188,9408668240540568117398),(1189,110511120121880),(1190,83570937364504),(1191,463924093772177430),(1192,2892097),(1193,176478126587984),(1194,2693494877130267500564),(1195,129672347174268019105546306),(1196,1013428127752511638),(1197,1153061709319864508),(1198,9408668240540769443990),(1199,999917328266420359),(1200,210015244501047),(1201,9297870650066969813079),(1202,2629943),(1203,30239791300639),(1204,828762948898160788),(1205,84122639171612),(1206,756688860037414952),(1207,900804048113434676),(1208,77077212179048040338997390),(1209,202867278143526),(1210,819739254820618292),(1211,1134991228737126452),(1212,1143998427991883828),(1213,226505905651785),(1214,262470492037476332793191841836),(1215,846777897163399315),(1216,103366442524819),(1217,896315842521899142),(1218,7933005284632488460420),(1219,855784545856987271),(1220,21476401200),(1221,6198831172421740118044),(1222,846777897297813652),(1223,53332622688273),(1224,436900846270660656),(1225,833250047327371304),(1226,3416373),(1227,968389382095683719),(1228,7010591510958125162646),(1229,25703202864),(1230,118210789007510),(1231,725165861937872926),(1232,3088705),(1233,1013428126947205270),(1234,3383655),(1235,8191322743814277611670),(1236,176480139927614),(1237,227055460081686),(1238,139104865599608),(1239,8215069164313893126325308689162246),(1240,101166009729078),(1241,9371635123209427206198),(1242,69823015346214),(1243,227052842434582),(1244,14094508180),(1245,14899929238),(1246,1121498015665127448),(1247,138548666081304),(1248,1157564207623454898),(1249,170432825581606),(1250,27649646686),(1251,53332622893126),(1252,175930249445405),(1253,69824827088918),(1254,572013783833829449),(1255,175930383663135),(1256,3449161),(1257,2892105),(1258,436893149219569672),(1259,3579091732649990471688),(1260,1153061709319880926),(1261,4685936917165052977193),(1262,572008833883758630),(1263,2150190453584585897409895756611588),(1264,1139514621721690274),(1265,3449129),(1266,176473294159880),(1267,139650057355385),(1268,1540300898059345990),(1269,175930383720496),(1270,69825498578975),(1271,6789226077373397647508),(1272,572010484359159839),(1273,3800421130838347161622),(1274,9150296695275450998807),(1275,23689936956),(1276,53332622688316),(1277,23623114825),(1278,1148555905367113890),(1279,436900846270644265),(1280,24181209932205710035435528),(1281,3578997151558109806600),(1283,153941761531912),(1284,193520556818449),(1285,846777897297813668),(1286,572010484828921881),(1287,1477234008990990344),(1288,12101501001654193168409),(1289,828762948898234525),(1290,1121496924677243028),(1291,8523395679379461947524),(1292,1477234008990990404),(1293,104465954168995),(1294,93701159985642116536000550),(1295,12101392913613734617113),(1296,495449291633590320),(1297,59380138115120),(1298,1589814653826416708),(1299,175930383761439),(1300,828761849185280148),(1301,2951807853050911178760),(1302,3578997151558109700116),(1303,109960827248721),(1304,1121499673590669476),(1305,328796859336409105),(1306,756683907134595081),(1307,436893145997934600),(1308,1121500773102297238),(1309,4685720713594532995080),(1310,9371770247692936274073),(1311,1261038134985170951),(1312,139654889193525),(1313,2629913),(1314,270242367599198228),(1315,153941627314198),(1316,1396163716931960863),(1317,1153061709319880894),(1318,1261048029516038149),(1319,1585328098240086065),(1320,270242367599198216),(1321,2693494877130267500566),(1322,1261048030589820950),(1323,118211593429015),(1324,9408965508355497320607),(1325,118211594076255),(1326,138550679355445),(1327,1747425245675167748),(1328,3579091736498750930966),(1329,7379409246058533036055),(1330,69825498415135),(1331,9371909852130196578344),(1332,137454121574547),(1333,6567757048903082606739),(1334,7416419872882147139732),(1335,21542740048),(1336,62870046267194771252543621),(1337,16979329052),(1338,1134986279256465449),(1339,138553499181212),(1340,170427993604127),(1341,11363433064927097757716),(1342,6789217058628868120709),(1343,175926021685265),(1344,175925887311889),(1345,76169374120719644240347284),(1346,139653077254172),(1347,14430011540),(1348,210015244443679),(1349,9187334333253817720985),(1350,2693440830086247030804),(1351,10920801280799883444249),(1352,1477220814649696264),(1353,210015244574814),(1354,572008833883758614),(1355,4685968442363652587568),(1356,572017632124469296),(1357,29058629673),(1358,1144031963700273247),(1359,631419243840446821342454792354),(1360,1013428127752904902),(1361,110628150043578852197384247),(1362,118210789040275),(1363,14430027926),(1364,5192928284427907616650293788524700),(1365,9445881521098324426911),(1366,60150848751903525773131908),(1367,495455339551440944),(1368,196825936879654),(1369,569516195697485668369336287366),(1370,21104029996760417319555382555177254953),(1371,1819630178432172085),(1372,828754151395762311),(1373,6789217068524942598277),(1374,828761849185206425),(1375,572013783833624614),(1376,13577299074346180280329),(1377,9445746393866908729503),(1378,9372081014208897974367),(1379,828750302635278469),(1380,115458654150789),(1381,846777897163571353),(1382,71939277553794800009076881),(1383,846777897163235461),(1384,11437373169105750794247),(1385,115461875736729),(1386,1022420481855627428),(1387,1022418282630906004),(1388,118210654806169),(1389,12101424440460393652241),(1390,69827108986921),(1391,1135011021691650204),(1392,828761849185075333),(1393,1153061709118161007),(1394,1076461478293684399),(1395,633902378470018916152197423266),(1396,828762948898250902),(1397,572017632124321840),(1398,4685936913316628004895),(1399,227057674805342),(1400,1148541614467727510),(1401,963870386419851397),(1402,4685936917165053018153),(1403,1657394489109307440),(1404,1148555358832672879),(1405,9482639864968206516360),(1406,828762948696850495),(1407,77075810226509984157679766),(1408,138553498476640),(1409,684626311486185496),(1410,1121496924677243037),(1411,138552827387990),(1413,1135007172124975158),(1414,1135033560404377661),(1415,1135017067729715261),(1416,1148557009912447198),(1417,210564999938079),(1418,69824827228191),(1419,846777897163571333),(1420,138004548583588),(1421,752161617823268905),(1422,1720444882482872351),(1423,436900846270644272),(1424,436893149219553288),(1425,911161349673136999998436245570),(1426,981897982156275784),(1427,14647012062339038109700),(1428,1720444883154198590),(1429,15053020599039849799746),(1430,981897982155882520),(1431,1261023840260128773),(1432,130868544510761266101559304),(1433,15938558890169411821616),(1434,21475328041),(1435,1896041834153820196),(1436,572013784035213392),(1437,3023129),(1438,1396149973036507155),(1439,544961945942654984),(1440,193522570109019),(1441,122060220457095),(1442,77078171589914098054824056),(1443,122060220211335),(1444,1612345296145539113),(1445,14093884489946423025695),(1446,7674777890300112208007),(1447,1148536116574019785),(1448,9150589481488032718968),(1449,11437553330685045162015),(1450,252559716987521837668862312452),(1451,1144034165945630846),(1452,53199119357155448965939336),(1453,24696938576),(1454,1396185707164459033),(1455,176480139853886),(1456,968389382095757447),(1457,968387732626989206),(1458,14094467093),(1459,9150553421901131186296),(1460,210015244132399),(1461,74960337607122626161082516),(1462,9445881522747390484639),(1463,122060220588191),(1464,14899929111),(1465,1139542110049312935),(1466,9298127387684947132540),(1467,53331213467656),(1468,74960337607122625355743269),(1469,99516138307731),(1470,6641535013599545688116),(1471,9298163434072474353694),(1472,1720444884026613847),(1473,8264988121267895533622),(1474,66522131382280),(1475,9408974489713611079710),(1476,12101424440460527869977),(1477,175930384293947),(1478,19949194611138482535448580),(1479,108312969494662),(1480,1540278906014588947),(1481,77078319285482020820205758),(1482,9297974246605583335548),(1483,66522131382292),(1484,1771072098453726330888),(1485,1013429776953188487),(1486,8120680508),(1487,8120664112),(1488,7932955736241568268447),(1489,1013429776952729733),(1490,118210788319255),(1491,1720444883154100286),(1492,1261055726500126728),(1493,9298167939327006572692),(1494,79173158928400),(1495,13208364209364596613161),(1496,65894390187793823386845316),(1497,194065480204296),(1498,14906410421715883859997),(1499,981902380337037398),(1500,4685896380920115945497),(1501,238052791263291),(1502,1261090913690918937),(1503,1445681871416770568),(1504,279249567927812104),(1505,1144037465621381278),(1506,968389382095954055),(1507,25703202876),(1508,122060220711062),(1509,37782953658532082238308398),(1510,207266465505374),(1511,69824827088921),(1512,227057674731575),(1513,76167972019532010070442038),(1514,1589840494832894014),(1515,227053312335894),(1516,76167787439489182427676696),(1517,141304291893496),(1518,1914056232663285768),(1519,999917328870793417),(1520,69825498693694),(1521,13023761630398553096200),(1522,463909248687333414),(1523,122408425186410819356295234),(1524,119688342092277903713206338),(1526,8228216240753963761694),(1527,53332622671920),(1528,1400633229484130312),(1529,1148557009912430780),(1530,163279154626568),(1531,1771072099553237975048),(1532,15975128092203007811592),(1533,29319919473858824393400328),(1534,1008921229187940551),(1535,193520556679185),(1536,1396163717401862163),(1537,103366442524835),(1538,1130504673687797908),(1539,3579091732646768853000),(1540,3579091728799551922196),(1541,1040449725516660871),(1542,99515802632220),(1543,176475777458198),(1544,118210990350469),(1545,968389382498754719),(1546,28991823952),(1547,227057674412054),(1548,27649359920),(1549,66526963810377),(1550,69825297104944),(1551,3800308532600855928854),(1552,3800277003554703794198),(1553,115461875736723),(1554,3800308532600855928840),(1555,100617462030469),(1556,9445881521098660233422),(1557,9445881522747927675086),(1558,1148557009912176828),(1559,247724370334834710),(1560,69825901084720),(1561,139654890217658),(1562,77380661434355418943291554),(1563,69825901371486),(1564,4665476675153802595281603067560084),(1565,1144052860529148088),(1566,572017632124207135),(1567,572017632325533727),(1568,227054990057503),(1569,1261048029516054535),(1570,999917328266600610),(1571,170427993546777),(1572,12027664488512367419431),(1573,170431214968879),(1574,631405037375556281070769217698),(1575,77078245444448234050519202),(1576,140202431144134),(1577,1157563659545428159),(1578,3088737),(1579,828750302635163781),(1580,139104932864184),(1581,140204444491960),(1582,4685936917166730846270),(1583,846777897163423897),(1584,6789217058628868055173),(1585,77380661420835825109229702),(1586,1035941177416278153),(1587,7932928714642126086279),(1588,1013428127752511641),(1589,31133418946813199999639560),(1590,6789226075723727536263),(1591,139099495530524),(1592,999917328870596761),(1593,139102046814260),(1594,9298059812248247607377),(1595,1261055727171215367),(1596,63778253305456582278062212),(1597,7248551953),(1598,1035950523265114246),(1599,8486470663288422318214),(1600,1319590975911280644),(1601,6789122482486937452679),(1602,828749752879423623),(1603,1720444883556876350),(1604,60479649742896),(1605,828750302635262087),(1606,1661888742552027174),(1608,1585320400987488287),(1609,6752265023136403062824),(1610,815243901531111464),(1611,1657385142522028080),(1612,69520245219352135872135336),(1613,49185168260547003370952711881441484836),(1614,9408843898517549547550),(1615,38387195193896963441631249),(1616,227054990180374),(1617,202317522141225),(1618,1477220814649761809),(1619,139100300935196),(1620,118210789040263),(1621,53332421566486),(1622,1008926177124515936),(1623,12618144956902162227225),(1624,137454457340082),(1625,7268863942938726662278),(1626,1261037034668236822),(1627,77380661294709194334920854),(1628,140204713124024),(1629,77682818845547915690320020),(1630,1148557009174118590),(1631,846776247694557317),(1632,16979091484),(1633,846776247090618516),(1634,3375225),(1635,25300836446),(1636,8120967262),(1637,140202162249881),(1638,5903647236803349586053),(1639,1697897196391268360),(1640,572013784035213385),(1641,391843406231576596),(1642,77379554422519023688474774),(1643,1135026966690889852),(1644,7416419872881677353108),(1645,210015244632119),(1646,1657385142521823249),(1647,1697904892972556313),(1648,3448953),(1649,9445746397715132317841),(1650,118211594543254),(1651,122060220588179),(1652,1148557009912316094),(1653,14094540948),(1654,1017926228882333860),(1655,175926021627933),(1656,1148544913002610895),(1657,923348437818704008),(1658,34088887443478),(1659,175926021529617),(1660,16040902799),(1661,122060489285767),(1662,210015244574775),(1663,1540300898059345942),(1664,9445746397715199418513),(1665,14899929286),(1666,122060220809351),(1667,202317522083857),(1668,170434436251703),(1669,4685968444013859700798),(1670,999917328669024391),(1671,999917328669073543),(1672,14899929223),(1673,140754199847065),(1674,1720444883154165815),(1675,1720444883556900951),(1676,8191210140627843072015),(1677,14430052500),(1678,8191322758109539254407),(1679,138003609215111),(1680,176477455179807),(1681,945868635180155013),(1682,13490094227),(1683,1153061706366836926),(1684,140754199945369),(1685,69822679687190),(1686,9445881507353287975057),(1687,2695489),(1688,138554371571901),(1689,626455392838612595821153370271),(1690,1261030437329993745),(1691,23624147041),(1692,66522131365896),(1693,968389381894381703),(1694,66524010643485),(1695,9445881521098123239623),(1696,193520556761119),(1697,69521425950599287018160262),(1698,1333157302144147464),(1699,122060489285782),(1700,122060220588185),(1701,828762947891413139),(1702,13490135187),(1703,7416419880578728534151),(1704,1148522919883980959),(1705,119687567288493311217205314),(1706,100617461899397),(1707,950360688592978068),(1708,9297875169613139968124),(1709,32989040074774),(1710,981897982156111924),(1711,1071983720074371111),(1712,8781690634857772146857),(1713,7010591510957722427527),(1714,10920936388789107236900),(1715,1396172513494884393),(1717,2029358043432703148040),(1718,12101528030949210136644),(1719,202317387923497),(1720,572013784035156041),(1721,1819512527802261548),(1722,6051239202691822452869),(1723,129757540024453),(1724,1540282755446136851),(1725,10920801280799883444241),(1726,77078356052834191549022383),(1727,69825901371479),(1728,549711270910478348705445650567),(1729,756690507694317608),(1731,100617461989529),(1732,9298172442926567202940),(1733,1265568125979009046),(1734,176480139534374),(1735,1035886744006369328),(1736,1035947774888738918),(1737,188029843726358),(1738,828750302635261975),(1739,981897982156013608),(1740,1860043277261791305),(1741,1445712111543705673),(1742,2693503884329522348057),(1743,1396185710385881129),(1744,76170591758966841065111705),(1745,309517049676330112222436499502),(1746,170437120548902),(1747,1540287703248461831),(1748,140754199961753),(1749,9445881522747927412910),(1750,1319612968828518444),(1751,9445881521098324369567),(1752,101167217795220),(1753,4685864846374794895368),(1754,10920801280799883427865),(1755,716156463525953590),(1756,828762947890700311),(1757,572023680042197033),(1758,42540468493656437207782447438632296568),(1759,633902377326244210292368334998),(1760,6789163015433339699345),(1761,39715351877986009869311789911239737490),(1762,103366375415977),(1763,860288145685758111),(1764,981897982155915292),(1765,8264902534729208086580),(1766,9408848406517640323168),(1767,1657381293090275375),(1768,8264965591174996852832),(1769,453140764507470868012605882392),(1770,8301863596116719902868),(1771,9150409306713055330424),(1772,76171071275208273185276037),(1773,75263934130086690006532220),(1774,77078171409751417705103480),(1775,9150301217023463555192),(1776,9150598490336890331256),(1777,1261055728110739476),(1778,9150598493085333971064),(1779,9408956492908697215096),(1780,76471347307691621823561876),(1781,9297920205609078169724),(1782,55617266207344130883035289),(1783,2150175607069896720337864199553028),(1784,3023169),(1785,9371774752393350267028),(1786,463924093772226582),(1787,196819494035503),(1788,6641544022998964535348),(1789,24763678768),(1790,53332152672281),(1791,21475344431),(1792,1148555357825917087),(1793,9408956494009484279928),(1794,9371662145907978174590),(1795,53331683147824),(1796,9297983259302731743356),(1797,8523220018653901873302),(1798,6789226075724599992467),(1799,21475344401),(1800,1720444883556876319),(1801,9187302795410767290504),(1802,60479649857553),(1803,103910359154750),(1804,1261055726500126740),(1805,136901412061238),(1806,12101501001654193168401),(1807,1153061709319626942),(1808,1914090321282146352),(1809,207266465112086),(1810,77077249176143169047486504),(1811,7464233776523039325297986289106985),(1812,139654956302364),(1813,13577375647635077586992),(1814,6789108968389184987272),(1815,1139514621721690279),(1816,139654687866952),(1817,1720444883556818975),(1818,1130507972356915350),(1819,1657385140105904173),(1820,11806740463772523429927),(1821,154485075001366),(1822,6510067729),(1823,127254679916888010556358663),(1824,11843201538727361036295),(1825,224857241894961),(1826,76773541770015293968515198),(1827,423386195406520339),(1829,139101643276316),(1830,139103254085660),(1831,18858385481),(1832,436889298781020180),(1833,67103020796430335752716433),(1834,139104864895072),(1835,139102046715944),(1836,139098421690392),(1837,194065480204308),(1838,3579060207449779937300),(1839,8523233532201361793186),(1840,544975689837912084),(1841,98966248038424),(1842,101167352012950),(1843,1148549312122929349),(1844,68009715161141307633746065),(1845,139103389196452),(1846,123157382897760),(1847,45199228305374108293393177623478206470),(1848,139102046617628),(1849,1819630179841818684),(1850,1139530566318063668),(1851,9408979010905223454772),(1852,1819512527667970077),(1854,9408965499556786856047),(1855,8120967241),(1856,436900845800882217),(1857,11275468849),(1858,62870046294216368882516103),(1859,1116972980930379829),(1860,9408979024652004483192),(1861,3468379729265103708185),(1862,1589827299619561545),(1863,950363987329343654),(1864,9150485859658302169097),(1865,137454121869490),(1866,105015575683230),(1867,9408699764088759378066),(1868,3800421132487614603286),(1869,170437120548886),(1870,1144053408204439678),(1871,693321382779867170222953979929),(1872,139103254986848),(1873,3800421130838347161625),(1874,3800421132487614603289),(1875,6641530511650326749316),(1876,1540353675020132425),(1877,65894242622850078675615876),(1878,103370537031341646814044200),(1879,175930383654953),(1880,633901772863275852881807720476),(1881,1000363755068032275456918421533),(1882,53332152868895),(1883,194069641224223),(1885,1657384040728494127),(1886,500916249291714355185123549393574305333292),(1887,103366442377268),(1888,8120664105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544077,get4 s2544077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc1d882c91ae5 0x5d400f81a283d3 0x29434c869301f6 0x5fa0d3c33d034e) (w 0x1ac2e5426980fa 0x28160358b2e8c2f 0xeda584c5cb0971 0xf22597c35f058a)) (q (w 0x121c507840700de 0x16f412b844e97d7 0x1d2c5f583dd11f6 0x165435e86c10de6) (w 0x1c2c39084871646 0x17bc3b387570ed2 0x19c22a870291f7 0x12e40b7817301ee))) (q (q (w 0x28143b0890f0b96 0x163a22ac76b0d26 0x167c0fb85650ab6 0x2b6c2eb8249078e) (w 0x1c0e20182cf00ea 0x219a56dc6450de5 0x177c2b24b238bd2 0x2bbe2838aee97d7)) (q (w 0x323e3b487331a81 0x150a6b4c73313f5 0x113c75d4d8589fe 0x21845da86369c93) (w 0x22e433386a90d8e 0x332428385050a12 0x1bbc73f88491162 0x36140b480050ed6)))) (q (q (q (w 0x1aa62f787690e66 0xb641618221054d 0xd7c1a98e791ae6 0x210c6d381e9016e) (w 0x19cc2bf83b3109e 0x1e2c36386c103a6 0x1437788510fe2 0x392473c40b782d2)) (q (w 0x1b1c153c3b506be 0x2dc40282cd1d82 0x19042fa86670496 0x331c27e85050a12) (w 0x17b43008d850d52 0x1dac377853f005e 0x1da43998761121e 0x142f787670eae))) (q (q (w 0x27ec72540b782d2 0x2dc2f787690e66 0xe45f584ae8d53 0x25c00d80d7006e) (w 0x1f2c24980c3017e 0x13dc3068e71175a 0x13f4284824b0f06 0x1aa41e68d4d198e)) (q (w 0x14fc0178601016e 0xde2f787690e66 0x2e7201cc2db1045 0xb2473c897d034e) (w 0x1b1c3b586990586 0x1ccc33386bd0cd6 0x2e7a05bc5ef0ed2 0x1ebc36380b7054e))))) (q (q (q (q (w 0x1bbc300884510a2 0x1ccc12586670ed6 0x17bc3b387570ed2 0x15ac2bf8894834f) (w 0x22243fb8a590b5e 0xd4c75e83bd0812 0x3b0447d83b506be 0x14240d38805059a)) (q (w 0x17d466484fd0a0a 0x361433386410c2a 0x14fc01785ed0c02 0x1d844d2876b0dde) (w 0x1d9c3ab87690e66 0x31bc01bc0370bde 0x174c10d8902834f 0x1b843a783950486))) (q (q (w 0x1b1c12b827904fa 0x120c19d8ebd1656 0x3b041da85491982 0x14240d382cd100a) (w 0x3324283850509fe 0x1ae43778601006e 0x1d5c3b487330ed6 0x1c5a01bc5ef0ece)) (q (w 0x541e141a78112 0xa9e2d88b8084af 0x21821cac32b1bd1 0xe0c6ff46378c6e) (w 0x1b1c0f48e790d53 0x1fbc08f83948d7b 0x39e40f443958fe6 0xf22411c6c70dc3)))) (q (q (q (w 0x23ee2068407004a 0x1fcc1ca82db1af9 0x2eb611f89930fea 0x1bd647d86f51aa5) (w 0x1e43328b910c91 0x369c203840d004a 0x208a012c00507ba 0xa543e580798cce)) (q (w 0x14401839509ee 0xa5403c439582d2 0xcac27b8de90fb6 0x22c4410886112de) (w 0x29b203cc169000a 0x1e7408f832b03a6 0x199c35e479d90d2 0x29b41958ca69047))) (q (q (w 0x1e74411896b0f06 0xdc1ca80790496 0x13fc2828169000a 0x1bbc73f8cc90a12) (w 0x17bc3b487330ed6 0xe844c340798bd2 0x47408689750eda 0x178c44d4395823e)) (q (w 0x5341e7885b15a6 0x26c1ca81851b6e 0x17a44c98bad0c6e 0x142427e8037047e) (w 0xe5603c8e7f1992 0x1ca45ce837b130d 0x474086897906b6 0x53427b81850fd6)))))) (q (q (q (q (q (w 0x22e4443809b064a 0x39fc03c8395153a 0xdc2588cc90a0e 0x26e1ee8cde80f3) (w 0x12ea1cac1391969 0x10cc6a98547080a 0x150c5ff8d528c6f 0x1924332863700f6)) (q (w 0x1ee01080f70c96 0xbfc2048d851045 0x1f0466485051cb2 0x1da4399876b0dde) (w 0x2d6a31bc0790bde 0x1ec3318665890e 0x1ccc3b0890f01ee 0x843b387570ed2))) (q (q (w 0x123c243866880f7 0x92c03d84f70fc6 0x2b440108cc909fe 0x18dc09c816f02e6) (w 0x1b6c2048037047e 0x1da4399876b0d26 0x278203dc2ff0bde 0xb6c18f8373189a)) (q (w 0x1eb431bcdc5091f 0x1ec03c87b3006e 0x1e7608987588cd3 0x1f8e4e6858b0f71) (w 0x1f243f185810f7d 0xdc2f487b10cd2 0x1e4731466980f2 0x374c6b1879c8fc7)))) (q (q (q (w 0xe843f1831f184e 0x141c28487c90f52 0x1ecc01b86010cd2 0x2be2334c07b00f2) (w 0x1fdc1d0856b0bea 0xef61de8409114e 0x1bbc05b8eb30769 0x17bc3b089a50ed6)) (q (w 0x13c42418ca70d8e 0xef42f488690496 0x1d843b489a50e66 0x141c27e86690bde) (w 0x332428484ff0a0a 0x1e603c81051646 0xdec4cc8e2f0635 0x371418f834f173a))) (q (q (w 0x39fc2c58876816f 0x286a1dec03700f6 0xd3c2478b9d06f6 0x193442f479d863e) (w 0x282c60180f50402 0xc7c16d879d0826 0x17bc3b58693077a 0xef6334803700f2)) (q (w 0x309c05b81571c89 0x141c1de8a9d110e 0x1ec01b84b11992 0x138c00a403780f2) (w 0x1ee08287be80f3 0xf0a05bcc410ec1 0xf7450f4105801e 0x104e01b8e6c877b))))) (q (q (q (q (w 0x207a326c0f51cc1 0x17b42c74669934a 0x1f8e2d8881e8f3b 0x1be2334c5b10cd1) (w 0x5cc1e4881f8b96 0x13ac42648fb940a 0x21924bac03712df 0x119450e49879a7a)) (q (w 0xfc448a841d08c6 0x90c3af86af010a 0x177c1a681f7041e 0x2e0c569821b0bc6) (w 0x1f7c1668641130e 0x3a84306860f0c0a 0x1ef41e68d4d09ee 0xbc4ba879d0bda))) (q (q (w 0x1eac4d7434d806e 0x11543a347ab89fa 0x328c2e9843b0b4a 0xedc1af87670eae) (w 0x11563b586ef059a 0x1a840ff87ab0c65 0x16bc2da8e790d7e 0xd4c1af837b08aa)) (q (w 0x34f450283b7076a 0x1f7c22882cd0c82 0x1ae427b8ea10c0a 0x17bc3b586ef0d26) (w 0x2244465802f069a 0x100c01b85ed0c02 0x1f221a6c9750f3a 0x57418e445592f2)))) (q (q (q (w 0xd36275834c8f3b 0xd343d5c4eb1191 0x3284662434d806e 0x261e092875892eb) (w 0x4e41c3859d19bd 0x1d84496876b0db6 0x26640898de88b3b 0x309c6b18dd10ebe)) (q (w 0x34ca3afc829063e 0x1d7e414875f073a 0x264e09b83e50975 0x26660b7870f0dc1) (w 0x8961ee88110449 0x3a824d7c3e31941 0x1f8c4694a1d9c02 0x269447887ff143a))) (q (q (w 0x17bc3b587610dde 0xbe46f4834f0bba 0xcac45682fd1b96 0x21942c58207023e) (w 0xd342f488290f7a 0x393250ec4eb006e 0x4e46d38df71332 0x232c448863710f6)) (q (w 0x1dac34986ef1052 0x17bc3b089a5121e 0x18de01b85e910ca 0x16743ff875f10f5) (w 0x219431b88d3179e 0x167601b85ef0bd2 0x1aac324870f1499 0x13ac2ce46378d4e))))))) (q (q (q (q (q (q (w 0xdc3d5834d143a 0x1176167845c869b 0x19422cec2cd1b69 0x1e72355c70f149a) (w 0x5441e1475f846e 0x27842f28a6915d2 0x355416d83210c0e 0x20a42ad887b1706)) (q (w 0x37344c486328c0f 0xb342df87d90ffe 0x13cc75086050c82 0xbc1a685ed0c0e) (w 0x1dac36d86ef0826 0xbe01b884d0bde 0xdc3de813902e5 0x8a44f08b788c0b))) (q (q (w 0x4a409b86371c16 0x17b4730817301ee 0x1dac35c86930ace 0x393416d80770bde) (w 0x2ea43ff860510f6 0xd3401787bd00ee 0x1a4c20988291122 0x22b442685ef0ed6)) (q (w 0x19343de402f806e 0x2134209802f023e 0xd342c08037115a 0xde1078d76805f) (w 0xd32017c4eb005d 0x2162017c02f0afe 0xe1c4ed4229939a 0x243c4d28224869b)))) (q (q (q (w 0x104e2598a2c844b 0x3242259c38112f9 0x28f440346059d6e 0x20dc1c3838d1106) (w 0xe1c421460791da 0x1e0c0c4463790b2 0x38e4547464d80c6 0x1a3c34886b50dda)) (q (w 0xe3c30e479d859a 0x15e423585c6871f 0x176c71a84cd056a 0x26ea2bcc62f0c62) (w 0x17ac47147ab8a46 0x28762f388e293b7 0x21a250fc12515c1 0x33a44ed4a4d8bd2))) (q (q (w 0x21a42918af10622 0xb6c50f49db8646 0x58c38885e910d2 0x29b645f887f02b6) (w 0x82c2f2837315a9 0x17d425082db15fe 0x179c2f488e310d2 0x29b44738ad19062)) (q (w 0x1d6a536c8bf10fe 0x22c42438b5b1ad2 0x15845f9475b8b0e 0x232a56acae71462) (w 0x29b446f8c5b0eb6 0x64388475b91ce 0x5d2536c015001e 0x2d6c3ae869305d2))))) (q (q (q (q (w 0x22c403b8487059a 0xc8c42888690b0e 0x1d5c40242e9864e 0xc7c42885ef0ece) (w 0xba446f85e910d2 0xba63e0887f0eb6 0x232a526ca4d11bd 0x179c46f4ae78f56)) (q (w 0x148c68184c113b6 0x9fc47144c190fe 0x148c57383110982 0x21fc3ad82e91196) (w 0x293213fc8e7117e 0xba643f83290642 0xba4260c15515a1 0x32e446f887f11ce))) (q (q (w 0x24023adc8e705d2 0x17ac2f988690c4e 0x130446f8d4902aa 0x9fc174875b11c6) (w 0x9fe45f887f11ce 0x187a174cce10ef1 0xc6c4d3837b09fa 0x1d6e2308d028983)) (q (w 0xc8c4c18ae10e21 0x21a46818d1105b6 0x287446f8ce70bd6 0x22fc41884eb11c6) (w 0x13a4536471190fe 0x22fc38885210a36 0x14345b788028e23 0x165449f483189fa)))) (q (q (q (w 0xb3455748319062 0x1c4441888ca934f 0x9fe43f88bf04fe 0x236a388c5eb10ad) (w 0x24546b388318afa 0x37c46b749db8dca 0x5cc37e840c943b 0x1dac3b486930e16)) (q (w 0x7cc0fa85e48dfb 0x29b602f831c949b 0x397a557c52117bd 0x2b462ad857b03e2) (w 0xffa573c5df0af5 0x338a57cc461002a 0x1dc5d94aff8a42 0x5cc010816e9647))) (q (q (w 0x88c1f2865a8043 0xb6c6eb831c87cb 0x2dbe1c38cf496b7 0x1a3459e80210ca9) (w 0x2de637286e9122a 0x1240dc869b1491 0x840b98007008e 0x3104669868901ca)) (q (w 0x13ea023c1390a12 0x1dba072c4af09a6 0x25c0488785028a 0x1e540a281a6812f) (w 0x60c64580970ff6 0x13b41a240978312 0x178c67541a789ae 0xa5e14b83048373)))))) (q (q (q (q (q (w 0xd161e083c30989 0x67421a85350389 0xde466584e3074e 0xefc135826504be) (w 0x1c620cec14f0892 0x6741ba83a78bce 0xdd61c28b9c833b 0x74c3b782cb173d)) (q (w 0xdd43fc834f033a 0x1d2438a8735069e 0x1a6e2458702833b 0x169636287470b49) (w 0xd3c1b1896b05ed 0xd6c532470385ce 0x2e0e6468c968e8f 0x2e4664885091d19))) (q (q (w 0x27ba5d6c2cd126d 0x5cc0ba812901ea 0x2ece6c5816e93df 0x14b46ae4bdf81fa) (w 0xbc4314bff8a66 0x2e1603b8b849807 0x31360fa81f10af5 0x20ea646c5eb0ed9)) (q (w 0x97c17a4ca78bd6 0xbd613581ef03e6 0x32d665c883b191a 0x8b61c3822d1acd) (w 0x4c00680171969 0x17d42508a4c996b 0x1db42f5883b1983 0x340098cb5065e)))) (q (q (q (w 0xca44d84cb5802e 0x4c00680170e92 0x3400b874902aa 0xcbc17a49b18026) (w 0xbd630085eb1026 0x7bc0f9832f1579 0x16c471086d6998b 0x1c543a68d67059a)) (q (w 0x3400b85890afa 0x316441483870026 0x340098717107e 0x15c2669c9b1002e) (w 0x1cf43ab82471582 0x86c6b386d70d6a 0xb342be874d0b62 0x1c544d8883f070e))) (q (q (w 0x5c009800d0662 0x32d417a883b19a6 0x3400b85870e2e 0x36dc1d442f58026) (w 0x1d241948a1b1cca 0x994009800d002e 0x162441b43a984d6 0x26c441387149363)) (q (w 0x4c30a83a9070e 0xea641b8017001a 0x2c42413c35d075d 0x16bc413883b1d52) (w 0x161c38b83dd0ae2 0x245439e87230dca 0x20946b386d70db2 0x1db41d4872905ea))))) (q (q (q (q (w 0xb3410d8837198a 0xbd6009800d002e 0x329c391c6351b55 0x99417a837b104f) (w 0x1db41d487290ace 0x5c3d68837198a 0x203a17ac013001a 0x20dc17a89b18b12)) (q (w 0x2b061948cb885eb 0x298265ac2cd0e29 0x329a669c3dd090e 0x1ca417a87491582) (w 0x20dc662876d0752 0x1eb400b800d0026 0xea62be882c85eb 0x1d2217ac83705ea))) (q (q (w 0x179c41d482d860e 0x1462653c02f1583 0xd8c5ce45198e4e 0x33162918d028e4f) (w 0x2af21f9c3f31899 0x31360f781f30656 0x1322653cca705e9 0x12840aa8d4918fa)) (q (w 0x337e276837898fb 0x313417d83210339 0x204c08f8abd15a6 0x7bc0f984a10bd2) (w 0x4c00680170e6a 0x31362d38564833b 0x1eb417a8ca70339 0x88c1f08570833b)))) (q (q (q (w 0x1eb623083fe85eb 0xb346518bf90eb9 0x67424389b100ee 0x35a43be49b18b5e) (w 0x325a5fcc387123e 0x34bc1da4ca79bf6 0x190a508c2cd1422 0x20fa65ec631197a)) (q (w 0x1bfa671c7351982 0x39fc4504ce797ce 0x34ce0098017001a 0xc9c69eccb5194d) (w 0x2fe43a481611cca 0x2fe6009800d002e 0x2c445b689b10e91 0x142441f87ef0c6a))) (q (q (w 0x4c00680170a0e 0x20dc67189b189fa 0x4c00680171cfe 0x14345fc87ee99c7) (w 0x1cd43a68ce30b62 0x3473f88371362 0x1c524d8c013002e 0x15ec2c283d91422)) (q (w 0x7c4009800d002e 0x34f20fac19d03ea 0x4c00680170b0a 0x26c40fac1f50b5e) (w 0x1cd24d8ce7f106e 0x20fc4798bf99982 0x24b40fa874d190e 0x26c42a3872b121e)))))))) (q (q (q (q (q (q (q (w 0x121c009800d002e 0xed20face7f106e 0x3400b832d196a 0x48c1bc49b18026) (w 0x26c465acebf05f2 0x1cdc37787911026 0x9ac0f781f304be 0x7d441d8e7f106e)) (q (w 0x1e46752871483eb 0x1fba0fac1f513f5 0xe1c1c687491742 0x4c00681f3002e) (w 0x34ca0f8c37b03e2 0x1e443a443a98752 0x3400b8323065a 0x97c4098cb50026))) (q (q (w 0x67413581ef03e6 0x20fc391883b0bd6 0x7d41bd8d331ae2 0x1e4613283a90ace) (w 0x1cd40f88827107d 0x4c00b800d0f22 0x159c0fa837b1a66 0x32d2413c2650752)) (q (w 0x7bc0f9825f065a 0x159c1bd872304d6 0x209c40982650752 0x7d469981f1107e) (w 0x5c00687910e6a 0x2cc460a41f18026 0x7c438a8077059a 0x5c006819d090e)))) (q (q (q (w 0x286a0f8c1f50026 0x204c0f887490646 0x7d41bd8d33104e 0x7c6009800d002e) (w 0x7d64098c0d05f5 0x144c526842d0bfd 0x30fa132c4a104d6 0x11bc36e432d8b62)) (q (w 0x13f449f43a987e6 0x20841d4874d0b62 0x4c006801703e2 0x7c441083ed098a) (w 0x1cd4660883f0942 0x4c00b800d005e 0xea427184348753 0x5c00688a109e6))) (q (q (w 0x31242b543a98026 0xea456043f38ada 0x4c00680171142 0x7c42c388208753) (w 0xb345cc41f18752 0xd741b181f48753 0x146c2ff41f5869e 0x1284526826b04ca)) (q (w 0x4c0f981f484cb 0x337c17d41f583de 0x9ac0f781f304be 0x7c4276882883df) (w 0x97e07e895483e7 0x7bc3b681f30036 0x1c5c2c48715059a 0x20ec0fa819d0b0e))))) (q (q (q (q (w 0x20a4009800d002e 0x278c547401b83e2 0xedc3a486e90436 0x3400b81270d0e) (w 0x32320f7c1690026 0x18e400d81ef0246 0x1c5c2be874d033a 0x162438a82cd0b0e)) (q (w 0x20ec0fa81f11052 0x6e009800d002e 0x6762878bcb134d 0x27341c0838b08b6) (w 0x20942d8893707ba 0x7d400d8265107e 0x1c5c2c48715059a 0x20a440d883b0b0e))) (q (q (w 0x5c2be874d03e2 0x20a42758013001a 0x13ac414401b83e2 0x6c4508ac103e2) (w 0x6e0098017001a 0x5c20f7c2d1076d 0x15ec3a641718092 0x53c4d141f18426)) (q (w 0x99600d834483e7 0x6c1e183c10991 0x24bc29b84cc84d7 0xf0466244358ff2) (w 0x11d404c47918036 0xefc4fd8549164a 0x17bc3b487330782 0x109c2158791195a)))) (q (q (q (w 0x1e4a04cc01b0862 0x383c3b780990b12 0x10ac1da82cd0e2a 0x26600d8431084e) (w 0xc3c0bb853702c9 0x17cc26284c9095e 0x17942f787930c6a 0xf1404c86e90ec6)) (q (w 0x10ac1e083bf0862 0x17d400d83c3084e 0xf0c1e082408133 0xd7467a42418036) (w 0x206e04c83a68ec7 0xec437289151059 0x188a413c12906ba 0x592311c68705b6))) (q (q (w 0x1314264853715b2 0xf0c1e083bf0c46 0x10c4215881b0f26 0x132240dc01b084e) (w 0x2d943104827904e 0x209c09481550eb2 0x206c3b6835d0992 0x1c641e183c1077e)) (q (w 0xd1204cc01b0132 0xe143fc881b8a6e 0x2282413c0990036 0x131431184fd1992) (w 0xf0c1e088270e92 0x109c2158791195a 0x188e646801b0862 0x32e44508b65172d)))))) (q (q (q (q (q (w 0x14dc0b285e5061e 0xefc1e2812904ca 0x1c642fa801b0786 0xf0426481690c46) (w 0x10d20b2c01b0786 0xf041208749070a 0x26400d84b10786 0x2640b287588133)) (q (w 0x5962be874c8133 0x1c52120c2cd1862 0x1fe41c682410b12 0x1322120c0990e52) (w 0xf0c1e0824102c2 0x16bc0f842418036 0xf145758661190e 0x1b94496801b0782))) (q (q (w 0xd120f8c387076a 0xb340f8830f89fa 0x1d2404c87290036 0x1b5418341f18482) (w 0xc3e00d830e868b 0x10d664385850e99 0x1de426481290689 0x7c438a830f086a)) (q (w 0xf041208749070e 0x264394801b0786 0x7c42f788a083e3 0x187c5278cac8483) (w 0x1fe426684fd0a4a 0xed418381290262 0x1bbc36d892d0e66 0x9043b587610ed2)))) (q (q (q (w 0x10ac1e08431070e 0x1ca400d83c3084e 0x16bc6b042418132 0xf14643861f0e9a) (w 0x1c54174801b0782 0x9aa174cc1d059a 0xba41c687f902c2 0x228404c8729061e)) (q (w 0x7c6120874903e2 0x3722120c4eb074d 0xd741b1876d022e 0xcc462c81890e32) (w 0x1dbc38a809503be 0xec41da82d1059a 0x10ac2188c170dca 0x9043c9801b084e))) (q (q (w 0x53c0aa853d0e92 0xf0c1e084c90252 0x7c459680990e52 0x6c218842b084e) (w 0x24bc264411784ca 0x7c45968117071a 0xf0421880990e52 0x6c1e184270856)) (q (w 0x1ccc12540998962 0x7c629184c4822f 0x10c459285871d0d 0x90600d84270856) (w 0x1c62132c12d0cc5 0xe9a135c4eb0bd6 0x1792174c8a1005e 0x161c3c9430f85b6))))) (q (q (q (q (w 0x10ac2188b250bce 0x1a1a1a2c01b084e 0x30a21d3c2db1382 0x17d431a84358b06) (w 0x150c27e85070e52 0x1d246f186930e6e 0x3d43ac8cad074e 0x1e4c2578ad309d6)) (q (w 0xf141a28719005e 0x2645db83c3077e 0x109c2158431164a 0x906120876d0036) (w 0x314c2ff82671931 0xb6c3438c5b0bca 0x159c75287490646 0x13ac0b28715078a))) (q (q (w 0xf0c56987590b12 0x2645db8241077e 0x6c21884270856 0xe9e5728ad0868b) (w 0x15f43a683dd13a9 0x1dc1a28cad090e 0xf0c1df8ad30eb2 0x109c2158099176e)) (q (w 0x1c54120801b0862 0xa0414343458b12 0xa1e1a28c8c8503 0x9ae1a2826b0ed9) (w 0x2edc3948d7102c9 0x10ac1358cad0132 0x90400d8431084e 0x36a4209875882cb)))) (q (q (q (w 0x3a5c391826705ca 0x1d3461483dd0a76 0x17d431a85e50afa 0x32b40b282870e32) (w 0x1db42c4871504d6 0x2edc1e183c5068a 0x10c4213842b0132 0x2edc17482410036)) (q (w 0x10c421584270132 0x75406141658036 0x148468242418a52 0xa1e28d8d0484d7) (w 0xfdc2f284db0031 0x10bc0ba42e58ab6 0x34c45b542e982e6 0x156c2a6820f006e))) (q (q (w 0xbbc1a48564868b 0x2dec252834a8693 0x2b442e189ac8697 0xf1641b85f904de) (w 0x26b430985bf17b5 0x228411b857b0ac2 0x83c2ad83c514d2 0x81c19b82ef0416)) (q (w 0x20dc6e38b5a878b 0x1a3c1668bdc885f 0x15fc45a8e9f00ee 0x14ee2fd8e928863) (w 0xb4481827b0ba5 0x2a3c20586a30e9e 0x1ad438487570a2a 0x12044838db308f2))))))) (q (q (q (q (q (q (w 0x1dc515868f059a 0x22d474f843105ce 0x16042bf88550672 0x5a42b3889f11be) (w 0x14561ec88c30266 0x5cc03b857f1169 0xedc374868d0f8a 0x179c3e3453d859a)) (q (w 0x4742574561805e 0x42c08d87348c3f 0x51c0a887348c47 0x22403e87348cc3) (w 0x20c04787348cc7 0xa7633f829c8dab 0x19fe373891d0c05 0x2cd23a4c4031c61))) (q (q (w 0xd8c3acc6030ee2 0x1dc62b184ae8edf 0x158c65d479185fa 0x18fa2b1c32f1a52) (w 0x12943948c8b0aae 0x381454e89128ff3 0x1fe445448278252 0x34a42b1832f041e)) (q (w 0x1b822b1c87112f2 0x8923fcc12b0d56 0x21c2112c06d00d2 0x1dc718482d840e) (w 0x22a637489e30492 0x1f240fb8b35059a 0x244e476834f10b2 0x301a49fcbf50491)))) (q (q (q (w 0x12843b849a380ee 0x23724d8c8c7134f 0x21642be8e311d4a 0xbcc4d88323110e) (w 0x27062be88dc9363 0x199c27f85050d79 0x26c43e44a1b8a86 0x38c24d8c8710ac6)) (q (w 0x23b44e088ed1d4a 0x13f46044a4d90b2 0x38c439480f51a22 0x231c250820f0f22) (w 0x1dc1d44a4f9302 0x3d447688591c62 0x293444382db05ee 0x21643e481f7149e))) (q (q (w 0x158c41689131362 0x24fa4d8c8ed10e2 0x4e47188a4d80ee 0xdec45483b4949f) (w 0x21643b98729017a 0x13a428d8b569153 0x128441f8aaf188a 0xd8c3758b349583)) (q (w 0x9243f58b258d6a 0x22e43c880770246 0x293c46384a11582 0x23bc16688a9110e) (w 0x22a642c898118b2 0x231c09c82cd1499 0x38c40fb87710942 0x22a419182f3110e))))) (q (q (q (q (w 0x26c4469885903ee 0x158c3e4882d1226 0x29022b1c8ed10e2 0x1dc36587eb09ee) (w 0x21640fb87491172 0x352365c8ed0f92 0x202a3a4c0df08ce 0x2a8c651482d9a82)) (q (w 0x221c3d2821b091a 0x1d2c416814d03a6 0x92407c80490c92 0x1d5c39982eb0486) (w 0x1bb448a899513c6 0x1b9437386e90dd6 0x3c1ad8451166a 0x18fc27b84f30fd6))) (q (q (w 0x7429f88a7059a 0x128425185f3118e 0x1042578189030a 0x1260fb811d0066) (w 0x3e646388271365 0x1dc2413c21b1405 0x18c41388871872 0x38c41ee80f9030a)) (q (w 0x1242be88dd107e 0x2cd207cc8c710b2 0xd6c17589950dce 0x216407a81190fd6) (w 0x3a7207cc1f701f2 0x26ec234863f09a2 0x3e441984a10992 0x17cc29f88590092)))) (q (q (q (w 0x1341ee81408093 0x13617580e30ade 0xd741ad8e2911dd 0x184c2ed877081f3) (w 0xbac07a85eb11de 0xa2c14480f903ee 0x90a07cc2e70422 0x1b3435a8141859a)) (q (w 0x15f446e821b01f2 0x38c207cc85903ee 0x13642c821b009a 0x194c026835b1c51) (w 0xc141848a791ae6 0x1abc4ca8915134a 0x18fc16682430d62 0x216410d816911ce))) (q (q (w 0x14bc6a3404d8a7e 0xa2e1668ca68513 0x9c407c804d1381 0x221c17381f70422) (w 0x2a02026c0490652 0x1e941ad848914de 0x3e60e681d30fd6 0x6040948e991381)) (q (w 0x221c42c8e3101f2 0x12bc25088c70652 0x33bc3f540f9823a 0x245447786e509ee) (w 0x202c44b87d90bd6 0x12bc25088c701f2 0x13408e80330082 0x1260248329110e)))))) (q (q (q (q (q (w 0x124026c4eb11a5 0xcc57d40499482 0x12436540f9823a 0x1424669404991da) (w 0x1262c480488adf 0x2982309c1391765 0x5ca329c50508ee 0x88e03482231c76)) (q (w 0x1284020803d095d 0x23b402485628083 0x158e39f84ca8093 0x13a426e8aaf16ad) (w 0x17bc02446b18942 0x6fc5d2816e8d97 0x1242f48454837f 0xfd40df44559a36))) (q (q (w 0x17a443881130e52 0x1ccc22a86b111a6 0x1b2c3b587690d26 0xf407a83cd0092) (w 0x3984024403d9a36 0x81c42c803d1172 0x1243e489e701ea 0x13742748af8807b)) (q (w 0x17a44bc41bf8ab2 0xf64d38049007a 0x132426884690eed 0x23ba22ac4a1142e) (w 0x11bc26546b18bce 0x12c0b946cb88d6 0xfdc550404b80d2 0x209e2528c228e53)))) (q (q (q (w 0xda61b485a30c05 0xf4463802f0d61 0x10e41e4403d8092 0xf2628d8d468093) (w 0x187a21cc52f0eed 0xca40c146b1879e 0x242bf8400905b 0x32e462d88d09067)) (q (w 0x234c62c88ee907f 0x1c9425e48a9907e 0x4f428b88570436 0x155c3e144bd87ba) (w 0x1cec3f14725895e 0x317446d47c38ef2 0x145c1c688b70afa 0x1542489cc591152))) (q (q (w 0x236a2a8c9bb18ce 0xed42be86e50cd2 0x20c1bd8857059a 0x353c0c3831b116e) (w 0x231429f88a91572 0x1c646d48ddb0aa2 0x25e662c811d021a 0x7542c389131011)) (q (w 0x376c2a888c512f2 0x43438c853f1b52 0xeba4bccc59023a 0x215c3c482cd13b6) (w 0x22a41c3858909da 0x20b24d3cc590a7e 0x236a4d8cda90aae 0x23144898aed0b06))))) (q (q (q (q (w 0x215c16689b102aa 0x202429f88a90f12 0x22144bc84ed1baa 0x31f2454cc59134e) (w 0x244c46281550aa2 0x202445485850b1a 0x22146d489791baa 0x154662c853f134e)) (q (w 0xefc07687711579 0x2b4c2ab81831916 0xf0c2ab8c8a9153 0x1c92454c8a9094a) (w 0x3e645480f91aae 0x154443789771a52 0x15ca2a8cc591076 0x7c418886310b0e))) (q (q (w 0x18e42ed8d1f15e2 0x26ea392cc5b0a46 0x316c392862f0622 0x1322392c5230c72) (w 0xfb400748a98292 0x131427189139762 0x35724bbc4a109e6 0x25e626884630886)) (q (w 0x2f024d3c387126d 0x12541bd878d00ea 0x13a426e8d5d1a4e 0x21c4367858710c2) (w 0x219c10d82cd134e 0x250c45285f10afa 0x5a44de84ed0bda 0x7fa4d8c4eb10de)))) (q (q (q (w 0x9e462583551b5a 0x91c12186030046 0x1d4c36d86b9123a 0x86c1668d6f0eba) (w 0x1a7c6fb864e8ea7 0x91c121802303fe 0x1d743a886b9134a 0x35724d9c21b059a)) (q (w 0x3324e0c499092a 0x29c12186b70cf6 0xe1473740a783fe 0x1adc48a867b1ace) (w 0x29c12380010d5e 0x21844e0878d00ea 0x19cc335869f0b0e 0x16d426786bb0c9e))) (q (q (w 0x26cc65182d90b66 0xb34434885d06aa 0x2a02000c4750436 0x1d412386b50dd6) (w 0x13844e040a7859a 0x161c43080a70f1a 0x1d4c2d085a30002 0x86c0cf886908ea)) (q (w 0x21c2000c57d10ce 0x35741c28527157e 0x13bc27084fd124e 0x219c10d80010ab2) (w 0x76c6d4885b0afa 0x1b941d78001914a 0x344c42082cd122a 0x15cc1fc8c28814f))))))))) (q (q (q (q (q (q (q (q (w 0x131c26585db1242 0xc2c43181290a46 0x86c1c280a71492 0x36a442d8d131082) (w 0x29e2c3857d10ce 0x316c05389b10fe5 0x21c400089a6814f 0x344c42082cd014e)) (q (w 0x15f44338da910b6 0x29e275886e8003 0x162442040018002 0x1dfc36d8d9f019b) (w 0x18e44388387123e 0x1f0c48f45a38002 0xc6c0a687f28b67 0x84c2d9837b071a))) (q (q (w 0xe2c1c08bca8b67 0x174c48f8b8108f2 0x1cf43a8877b1946 0x222c2d98571134a) (w 0x21842d8856710ba 0x178c63445b3859a 0xdec1c683170fe6 0x16cc4318c3102aa)) (q (w 0x161c2c48841059a 0x5a42d1885b137a 0x18ec437863910e2 0x13bc6ae40018002) (w 0x16ce2be88668b47 0xae406340018002 0xae633f89c8818f 0x1484335c4e91ab9)))) (q (q (q (w 0x54c0a4876c8ce7 0x19fe2008cf28cf7 0x16bc3f98e771621 0xb342438b831722) (w 0x250c430888b0436 0x42f988650b0e 0x18d42be88670bda 0x3a9406646bb90de)) (q (w 0x1ec42c3886710c2 0x39d235dc57d0d76 0x18d46748e1f0a5a 0xf64508475390de) (w 0x1c9418888650992 0xdec42087b10666 0xed42cf8a1c8f87 0x2194554848712b6))) (q (q (w 0x41948ccb09ee 0x1d4c1bd82cd0f86 0x16242c3884110c2 0x18d42f984a10afa) (w 0x1aec431475390de 0x142470b46bb8ea6 0xe842d487f317e6 0x219470f837b0732)) (q (w 0x18d440984eb18e6 0x1d4c43186bb10b6 0x53c3f946bb90de 0xf644ce831c8ea7) (w 0x1f0e2b6856b0426 0x1b92493c58710c1 0x35c4438495b97a2 0x26762d989270d76))))) (q (q (q (q (w 0x13f428687531375 0x4a41ec8a2a8ea7 0x26c625089bb098a 0x13f44d18a5713ad) (w 0x26ce03b84871362 0x162442084a1124e 0x2f824edc99d10c6 0x53c0aa87f3112e)) (q (w 0x218c4ed87b10ea6 0x1aee35d8871133a 0x31ca3a9c21b1369 0x21bc25086bb19ca) (w 0xcca35dc99d10c6 0x219244bc14f02c2 0x1562053c6bb014e 0x148413584c50f5a))) (q (q (w 0x138457f85a28d77 0x34043c644e183ba 0x328c683852508ea 0x1bac1c687570fe6) (w 0x1f4c45289c9126e 0x74468c45a3859a 0x19f43f980cb112e 0x1d741bd838d09fa)) (q (w 0x122c6838c311532 0x224c2d184e10f1a 0x1dc166872510e2 0x219c2c488410666) (w 0x43d880a70afa 0x13a45578d5c89c3 0x2c4c3f945a38942 0x149627e85251526)))) (q (q (q (w 0x35741fc85f11565 0xf24392c4c70996 0x7440b084ef0ab2 0x27243e989cf0fe6) (w 0x216c3bf84750dde 0x204c1a68a931532 0xb344338893014e 0x133c39248979082)) (q (w 0x14640b084ef0ab2 0x9b442d85a108ea 0x1d5c6cf85d30baa 0x21a442e88130ef6) (w 0x224c25880a70a7e 0x225c42082cd10ce 0x11b2136c7f303a2 0x216c0b084cb09de))) (q (q (w 0x9b2236c37b070e 0x11b448f877f0db6 0x1f0a136c7f310ce 0x216c1bd89a502c2) (w 0x27244d389370dca 0x1fcc13687d3114a 0xb344338893014e 0xe34618426d9082)) (q (w 0x219c166826d08db 0x15cc0f8426d9082 0x148c277c5db1a3e 0x1c962f3886e8a33) (w 0x26c23bdc1330fe5 0x1f0e03b89a309fa 0x10e244bc3d9175d 0x121c3e144398a6a)))))) (q (q (q (q (q (w 0x3d41e38a868f87 0x26c62838bb8933b 0x17924dac19f12d5 0x3a407584c709b2) (w 0x115407685e481d7 0x128407584af09aa 0x396c2a440eb8ab6 0x1156639872481db)) (q (w 0x128439484dd0cd5 0x3ae00580ea89b3 0x49c1fd867b0991 0x2ffc263466b8eda) (w 0x279e0948bc893b7 0xffe6288cfb07fd 0x133222acce508a9 0x336c42d4a1182c2))) (q (q (w 0x31e23880c6943b 0x293603680690c95 0x285c26584170f59 0x13ea20bc0110016) (w 0x37e40e181970322 0x293e2be888a8f5b 0x2184436847513aa 0x1eb43b64a5790ca)) (q (w 0x33c04480d300fa 0x295a067c44312f2 0x19ec20b40d380c6 0x1f4044876d1026) (w 0x105c0698862882f 0x105e43785e712f2 0x19ec1eb84a10c3d 0x13ac27888648c3f)))) (q (q (q (w 0x2d6406d467b88ea 0x37e40e140db85a6 0xb4e0ec80a9035a 0x1c923b6c9211219) (w 0x327c2d9467b8cf6 0x12443c6886105a2 0x1ec42218d5d1382 0x137433d886d0002)) (q (w 0x218427085f28f5b 0x218c26e8d5d0922 0x19ec43684430f5a 0x161c43647ad8aa6) (w 0x13744324a578cf6 0x1fcc1d0885a94f3 0xdec51981330272 0x1244693878d10c2))) (q (q (w 0x110c53c8d5d1382 0x21c400087b10aa6 0x19ec43688650f5a 0x1194230876c9383) (w 0x28ce20185728edb 0x18ac5198a5710c1 0x357426a8cfb18a2 0x21c44e088630eda)) (q (w 0x25e443285530f5a 0x10d424d47ad8886 0x1eb429f842d09aa 0x25e4221867b10da) (w 0x2dbc27288a4886b 0x27b43f9816110b6 0x25e423a8d470252 0x21b4053843510e2))))) (q (q (q (q (w 0x79a4e0c67b0f5a 0x7140e580d109ca 0x18741bd86df0252 0x27b439587f3125a) (w 0x270443185070a8a 0x14fc4bc847502d2 0x10d443884d70f5a 0x34546d4885a81a3)) (q (w 0x135e395892d0f62 0x216c0a789f10fe5 0x135c4318c711a8e 0x351a30ec7b10a92) (w 0x34430e49c1829e 0x11d4269843510e2 0x19ec43687ad12f2 0x21c44908da081a3))) (q (q (w 0x219c4458ab507ae 0x250c6fc857d057a 0xb4c0c4818101aa 0x21a442e80cf0926) (w 0x3574233846512f2 0x7346d4885b0232 0x1eb429f80d109f6 0x21b405386010886)) (q (w 0x33dc4a140cf8cf6 0x21c469385f306f6 0x357439b84d70dde 0x21b422187ad01a2) (w 0x11d42a487b10cf6 0x3ad43f942d38f5a 0x216c169878d019e 0x21b43d687b11b52)))) (q (q (q (w 0x340c43140cf8cf6 0x35742308979019e 0x103a067c44301a2 0x33403b8c7705d2) (w 0x67c42e849310c2 0x274439b869309f6 0x340c43185490e5e 0x11d44bc8d5d08c2)) (q (w 0x1eb429f80d1019e 0x21b405386010886 0x14fc24e40cf8cf6 0x21b406785870f5a) (w 0x8944ea40cf8cf6 0x25c2068c5490e56 0x18fc2338a77039e 0x1fcc221849b093a))) (q (q (w 0x1dc52a8ba90252 0x33c29f860112f2 0x11d42a487370d26 0x19ec43680a70f5a) (w 0x222c068422590c2 0x894420858510ce 0x11d442e8a5710c2 0x216c33d886d0f5a)) (q (w 0x34c716849c844b 0x14fc53b8119137a 0x21b405386010f5a 0x161c11287b10cf6) (w 0x126a069c67b10da 0x1eb429f84430b0e 0x34c112c67b10da 0xb4e6a881c681a7))))))) (q (q (q (q (q (q (w 0x24ec06d881110cd 0x1fcc4208007039e 0x5bc010806300d2 0x4e40b9804714aa) (w 0x11e0cf881310ba 0x4a42be883910cd 0x76408c84170302 0x1a4c48780470f62)) (q (w 0x12742a487370e56 0x11d431f8a5710c2 0x119406980cf12f2 0x89453b846708c2) (w 0x29c30087ad0a7e 0x340a023c67b10da 0x11c431844317fa 0x33e3d6853f12f2))) (q (q (w 0x134c06784150989 0x11c431875b1aba 0x144a023c9790886 0x247a067c42d0a36) (w 0x15fc44940d3925a 0x132c0b087f281b7 0x31ca112c4fd0a1a 0x21b460184a1169e)) (q (w 0x21c4174c601014e 0xfb463940db81b6 0x1804053886d1806 0x300c1128a1c881f) (w 0x186430080a710da 0x103c2f78761125a 0xba443880db10ca 0x13ac30080a710da)))) (q (q (q (w 0x8960488c7881b7 0xc62174c0470ab1 0x265a207c2e302b6 0x8432844178942) (w 0x2cf41b0829b0d86 0x1a741d883b51716 0x1dfc37286890db6 0x21741c98961182e)) (q (w 0x11406d886f10d2 0x4a43d88bc510b6 0x13f420b815f0fe6 0x11625088611a0a) (w 0x2ffc1e580470839 0x144682804510e2 0x128443083f5082e 0x218425083f51a76))) (q (q (w 0x11e06d8724808b 0x2b2206dc4eb0e49 0x11c430429b823a 0x105e1eb8a86808f) (w 0x10d62f384f310dd 0x115630f84a108a9 0x332269c48909e1 0x63c0c682d91946)) (q (w 0x24743ab81a506d2 0x1cdc39687310d32 0x219c02284870a8a 0x43433583c106c6) (w 0x3d408e896b0232 0x25144ed843719d6 0x12c4409885d10e2 0x187c4dd84fd0992))))) (q (q (q (q (w 0x29c00088650942 0x16ca0c6c45510da 0x17cc42d8943069a 0x13f4300863f1b52) (w 0x1854000861f1376 0x115443680a7031a 0x168c28d826c831b 0x138443085830b1a)) (q (w 0x1f0c066418f8be6 0x6343d8858710c2 0x63c43289bb0252 0x16cc668892685b3) (w 0x63c43282d909fa 0x63c26c863e831f 0xb6605386150c02 0x11561c3881919b5))) (q (q (w 0x63c31f858904d9 0xb6430a80a70c02 0xb6428d867285b3 0x29c30086150c7e) (w 0x4845be418f831e 0x26ec07483c085b3 0x2f8226bcd031a22 0x27ec43044d98a1a)) (q (w 0x17bc3b48733079a 0x12bc0c7886d10ca 0x63c43680db0942 0x63c21a886c8b47) (w 0x1ec45b88b96886b 0x168c0c7886d01ea 0x1ccc69b85a3831a 0x63c43685ef0ed2)))) (q (q (q (w 0x146c2908d5c831f 0x10d40c788650b46 0x10d61c38b9c831f 0x17ba28dc2750769) (w 0x2fa42a145a39c46 0x18762fd8c288b67 0x138662d863909c1 0x101a30fc5890665)) (q (w 0x1a4c4e8816f133a 0x27ec24387370e5e 0xf6409484e110ca 0x1ec44368d031376) (w 0x21840c78871031a 0x19ae1c38cf6880f 0x1f1a339c2b70b91 0xaaa33dc8570662))) (q (q (w 0x954155c33f0506 0x132420c8c648d3b 0x15843e2472599ca 0xe145ec475b8f76) (w 0x47c1738169071a 0x1f645448bd88f5b 0x1f0e3728915125a 0x5a43e187ad0769)) (q (w 0x215c166811f05ce 0xeb44624813805e 0xade15b831c9033 0x5924a2c11305f5) (w 0x333c2f74961841e 0xe642ff497180ee 0x10a41a385ab0b4e 0x3c1ea8c4c8b4f)))))) (q (q (q (q (q (w 0x2cd442443d5841e 0x25e64f28b348b57 0x16ae0b98a350b55 0x35541908e0d1559) (w 0x10c4403499785b6 0x15f446187c510aa 0x25c445544318b02 0x267642587bb1186)) (q (w 0x14563e28515100d 0xc7402e81570781 0xb6c107820b1b8e 0x23b403b8db293b7) (w 0x1f1442a88b5100e 0x1fc458e885893db 0x1bbc49683af059a 0x27b42f7876b0ec2))) (q (q (w 0x9741bd8399073a 0x15f44ba8514873b 0xc5400d899707b2 0xb6c2bb831d0252) (w 0xf5c470834492eb 0x10944ba81570782 0xbc4177805d07fa 0x156c1ce8315063a)) (q (w 0x16042be857f05b6 0x6c2bb899707b2 0x55c4ba439d869e 0xff421283450782) (w 0xc5418e82f100ba 0x265c2be857f05b6 0x6c1ce89e10aee 0x17bc4d083ae87fb)))) (q (q (q (w 0xebc697840a91c3 0x1f1442a88b500ee 0x1c9c3e848e191c2 0x2384166885510ae) (w 0x82c1478565078e 0xff41bd833f04de 0xd3c1ce836d13c2 0x16042be857f0ab6)) (q (w 0x6c2bb899707b2 0xe762f38856867f 0xb3442a83fd805e 0xab2393c5810afa) (w 0x243c41740b38166 0x1bbc48885ef0ec2 0x15dc16d85ef0ed6 0x276c21842ad8e4e))) (q (q (w 0x6c2bb899703ee 0x375c3ce81748e4f 0xbec28a80f5024a 0x22d403b87271416) (w 0xcfc15687c510aa 0x16042be857f05b6 0xab600d8577132e 0xa842de82791ce5)) (q (w 0x1bec35285d303fe 0x1bcc37c86f70b3e 0xb423c80490aca 0x2a3c6da8b8903ee) (w 0x1bbc35c870b0eae 0x17bc3b587690ece 0x22ac4ce82cd078e 0x212c3dd88bf1186))))) (q (q (q (q (w 0xb9c2ad8567055a 0xf642c0857d0afe 0xa8600d8577132e 0xb6c2078ae11559) (w 0x1354225800e855b 0x276c0cd433f806e 0xf442d3856509ea 0xd2c18e82e509b6)) (q (w 0xcfc1e0815b16f6 0xfec1fb84a10bca 0xb6c2ad85770542 0xb9655282a18036) (w 0xbec304844b1a61 0x19ca19fc20f006e 0x15ec18e846f0c52 0x11be0b18237099a))) (q (q (w 0x26219fc125067d 0x1794237833f05ca 0xa8416d855b0942 0x82c1b982fa8133) (w 0x2b4411a82b685cb 0xa8400d82db04de 0xade7418b9e846b 0x1f9c54789391391)) (q (w 0x1f1442a88b511d6 0x155c06f8e83056e 0x18c410986430aa6 0xe841dc85bf0a72) (w 0x27c2b2819b0eee 0xa3c1b88283051a 0xbec19085ff069e 0x8d41058a2905ca)))) (q (q (q (w 0xb6c5bd834b09b6 0x2c2c0857d0afe 0x156c53481130022 0x1bbc34985aa8337) (w 0x2cd45218e9e856f 0x17bc4618855100e 0x1eea15bc2b70ed6 0xadc3ad433f8ac2)) (q (w 0xd0c1d3826e856f 0xb6c4c08a290697 0x29a408982a10036 0x39ac00c43a78ab6) (w 0x2a7c2e18c330bee 0xc4c2bd801b04de 0x29a41a1819b0542 0xee61d382ef0ab6))) (q (q (w 0x36406a855503c5 0xee41b88283051a 0x15ec063800b013e 0xa842ad83a70626) (w 0x51c0ab82b70022 0x160404c819b0252 0xbea04fc57f0afa 0xb6c04f80c78ee2)) (q (w 0x31a04fc113094a 0x129416d809f069e 0x17f454f409f8226 0x17fc21685c88337) (w 0xa342fd8e66851b 0xdc1df82370af6 0xbec1b8828f0692 0x156c12e82610416)))))))) (q (q (q (q (q (q (w 0x27c150801b05b6 0xb6c61985e4851b 0xd0c06342b78ab6 0xa8400d819b056e) (w 0x66e2ad82db0bca 0x2b441a1896105f5 0xa340cd8575046e 0xb6c2f2809f0542)) (q (w 0x13cc5db419b8ab6 0xbc568826f0b86 0x66c2fb85f905ca 0x179404c82a10036) (w 0x1e4a0cdc55b05b6 0x2b441378e6b0b86 0x17dc2fc82e5078a 0xa8400d82db0ab6))) (q (q (w 0x10ba15bc57d0642 0x2c542148807068a 0x15d42e088ed0bfe 0xa8400d8ad104de) (w 0x215416680991186 0x10ba189c57d0b02 0x83c21888a1046e 0xc4c1a182fb03ee)) (q (w 0xc840cd82b7051a 0x179404f80990afa 0xbda0cdc55b05b6 0x17940cd8a290696) (w 0xa8400d82db0ab6 0xde427a8d308337 0xf547358256851b 0x6c1778565051a)))) (q (q (q (w 0x1f1a12bc4a30eee 0xa362f388c5179e 0x1fc43d4859d0ff5 0x17bc3b586b9051a) (w 0x57400a843109e6 0x7dc107803d0786 0x170c190825705f6 0x8d413785c115ca)) (q (w 0x15fc16d855b15a2 0x264150801b0b02 0x95e0cd84a3013e 0x1ff401785e71011) (w 0xc4e2258564856f 0x22da1a1c3d103ee 0x19c017837f06c2 0xed412482431156))) (q (q (w 0x20141668b351b6a 0xd241fe884a8693 0x1d9c37786b90eae 0xd0c19f85ef0ed6) (w 0x16042bf855b0ace 0xcfe04c82b70132 0x7dc17d834f0a79 0x215421888070266)) (q (w 0xb6c19f88c30f8a 0xcfe04c85810afa 0x83c1e8855b0625 0x27c16d875f0786) (w 0x33b21a1c01b0336 0x54419f43498416 0x17241cc831d0ebe 0x6c16d82370af6))))) (q (q (q (q (w 0x95c13384250542 0xd2e2ad83d10692 0x355419f8dc70685 0x6c0cd834b0786) (w 0x156c1e88349013e 0x1d7c17881988337 0x17242fe8399062a 0x8dc00d82db04ce)) (q (w 0x1ea414687c88333 0x2f3c476428d972e 0xa3446187c5100e 0x57457282f31cd6) (w 0x2a7c11a826f0252 0x109c11b857b0332 0x3d4092811f0246 0x6c2be82db0336))) (q (q (w 0x109404f80990542 0x156c1e883490852 0x5429d86728333 0x272454288d28337) (w 0x328c16688ef090e 0x231c42c88b9005e 0x1d9c3ab876b0dde 0x24b430d82358bde)) (q (w 0x1f9a146c5ef0ec2 0x266c30d42f189da 0xa3442a88ed059a 0xb6c1bd819b0b7e) (w 0x15ec2d781990b02 0x264150855b046e 0x2baa0cdc57f0afa 0x201c166838d0a2e)))) (q (q (q (w 0xcfe461885511da 0x8d4146838d056d 0x15ec2c085af067e 0x15f404c82a10ab6) (w 0x8dc0cd875f0afe 0x14ec00a409985b6 0x8dc2bd80990b7e 0x156c16d81990542)) (q (w 0x16a41b782568133 0x83c01b834505f6 0x2640b281251aaa 0x15f416d855b0332) (w 0x217c6f94099813e 0x273a04fc2db1452 0x82c44c419993ca 0x8d62f588ea8337))) (q (q (w 0x10aa11bc6390d0d 0x365a12bc10d023a 0x261a146c4dd09d2 0x182c51e42a18226) (w 0x43408e88a0856f 0x281463b864a867f 0x9a60a582688687 0x83c17b82df02c9)) (q (w 0x7d45ce434585fa 0x5c0178bf883eb 0x20ea006c013001a 0x361bd800d03ea) (w 0x192c08381710615 0x1e4a009c681164e 0x3a8200bc4dd09d2 0x554330410789d6)))))) (q (q (w 0x7d629789c082e3 0xa8216cc12305b1 0x75c73442a1823e 0xa1e25382868693) (w 0x1db21a5c4a91151 0x18d456a436f8a66 0xee62c985a4874f 0x36fa1dfc1211ae9)) (w 0xf6c32943c58036 0x7ab 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121520014354227252),(1,421967749017621098016838501415330152333316),(2,548888),(3,19949194611137382822494212),(6,140200551669881),(7,119860593524869),(9,540419911934525061317946868104186550173700),(10,119860593524871),(11,136354543026296),(12,119860593524883),(13,163),(16,153933305790469),(18,56831149705197096495709606144756613136),(20,1333091880732368901),(23,16979533911),(26,7674732831760427630725),(27,129757540163717),(28,9408979012556504359093),(29,1033125766064871882756),(30,17047003262),(31,16913375373),(32,14429757573),(34,968372884991442996),(35,98964167262260),(36,178126320082948),(37,1261048030455603207),(38,139654956302432),(39,76473081297118850762317849),(60,139102047010951),(61,9334863232799689334808),(75,55616491349508640773226512),(76,15503646901),(77,13909308950172276285465),(79,6789226077373598974100),(80,47189743978921096183509524786616369169),(81,572013781216206870),(83,136901278269492),(89,4219246329085584953432720050028676),(91,207263780757535),(94,1121500773102297223),(96,6862963503626974257287),(97,67103020661321796974485639),(99,945859287988977812),(102,136901277679656),(103,1035951624051941576),(104,17115778054888094121256022223444312089),(105,227057674805310),(109,123707138711604),(114,9298167931629485654164),(117,1040451924875559059),(118,436893145997950996),(119,100067639189659),(120,116010960257179),(121,99517144965267),(124,77681785773834941884473492),(129,824258248953725061),(130,65894242622850079749456006),(131,16980230240),(135,968373436358566035),(139,28790497297),(160,162730472685604),(161,212945636025492529259076435972),(178,9798992004),(179,7896021713497137275014),(184,824242854582845526),(198,118209580834868),(199,118209580621876),(202,67103463518288104782012566),(204,4685689184548448026632),(205,1139534963693494445),(206,1416267479569129304185923650904134661238538281),(211,123707877187730),(213,29059702832),(216,7416419879479216906373),(219,711652309847171095),(220,13758783636),(223,77379738971042148947386528),(244,1819630178432155703),(245,140202162643094),(246,9408969982265559056532),(247,21475328017),(248,1148541614467727558),(249,1013428126947205273),(250,120410952949913),(254,1315075283132653581),(255,1315079681447600132),(264,810742502202318980),(273,3800358072195213344775),(274,7785431311701242953865),(275,10847144907794660253702),(276,76772988115460163507920936),(278,572017632728244265),(279,968389374981496855),(282,138555109081141),(283,1148554809278128309),(284,210021687222375),(285,1035927981531660455),(286,1035923583082487942),(288,8301967165713808564359),(290,732917934022602877949127720968),(293,23623114769),(294,1035941177416278183),(297,207264854622246),(299,932334193576419462),(300,170978219360297),(301,311992928758686608703401328670),(303,22065110055972998865985561),(305,1720444883556900943),(306,14456814951072598404406563834676953092),(308,55616491376532992417734791),(309,1013428127752904839),(310,5050889511737605886553824491986996),(311,102266259734690),(313,1441321209106374676),(317,1315111018065862660),(319,7181353014),(320,124257968726189),(322,6198822165229935296552),(323,123709756727431),(324,120410952949910),(325,495449290224156713),(326,123708883927080),(331,1396149973036703791),(333,115458989695109),(334,196834057052207),(336,99515802632216),(337,9961593115210722435078),(339,1720444883556851799),(341,105016045478050),(342,532374367741465423381932556436),(347,824258248484053145),(348,563009331076136989),(349,1035946125218201747),(355,175926021685289),(361,631416521764942184585071116430),(364,86321663098932),(370,1139510223473844372),(372,9445746397713320378420),(376,136354542321692),(378,13208364209364797939719),(385,279253416688271382),(390,3579060207451390656543),(391,1126024165750923445),(393,124258572861604),(406,572013784034836511),(415,1116976830227726456),(417,983009019209995691254937231378),(418,846777897163325574),(420,8301967182756440096913),(421,118210788794515),(422,572013783833567273),(424,1819630179841818677),(427,14905446626656480772125),(428,15237582615368918556697),(434,59848063818106017361830023),(436,208915598254109),(437,307041168527758110209454997532),(438,851279847053607069),(439,1153061706769506511),(442,66524480462879),(447,32040297639329678275895302),(455,1720444882952609847),(458,10330568524685056909337),(460,1148522920622260386),(462,138549740380200),(467,77078356174431381488050338),(468,184667377609375752),(470,3209981195945246973981),(473,631424986385772028161695146137),(476,4575283464424686731308),(478,99135717629532080812924953),(479,738676660283441285),(480,896305396087570564),(481,950348591616016516),(482,77380661294707545067479190),(484,123709756727446),(490,436896997912944662),(497,262474421489161483201370275844),(498,463918594066161671),(499,12027664488512367419398),(500,262474119257666047147497807878),(501,14462706768234515324934),(503,3578997139463481761797),(505,108210888628097959395442760),(510,92367097618472),(511,77077507502626044510847176),(512,1035945575865442438),(515,8191322752610168930356),(516,1491011),(519,968375087236694163),(520,968384434159394978),(521,29319661187924842210730009),(523,14429618309),(529,15053020595190753755202),(533,932334193106534532),(537,193520556679241),(538,69827109027895),(540,122609976516767),(543,123324010841229073163264048),(544,175930249289745),(551,37480722203628425615786028),(553,196819494248527),(554,69826370789398),(555,1612482187558133839),(556,12987985061900918005828),(557,572004986734059568),(558,1333088032106160145),(559,210563859578960),(566,69825900970015),(583,77078355904214853955690658),(590,123159329702032),(591,9150490359409638965264),(601,2576128490155799620174094440710188),(602,7748727289405614060789395989651518),(606,41874089626512513956416921353924829215),(608,945851176566060885467527635054),(617,66526963638289),(619,999917325649092740),(620,69825498431519),(624,77078208492409442982764596),(631,77078282342441632982032584),(632,8120967248),(648,1540281106178498585),(649,1035949974515990728),(652,9408970012505082093768),(653,175926021693485),(658,557140423225775308735030657072),(672,1585336894333050953),(678,100617462030484),(680,1121520014622662780),(686,137453047791764),(689,64987400661665223802011784),(695,3800466176181677580310),(697,131405062922374),(700,77380661294731186580938902),(712,815244451555475517),(715,11437445244293988294681),(716,623976489818163862212545265694),(717,89471283784231328468238340),(721,69827108986902),(726,138554371571884),(729,119696643221691613122756674),(732,210015244632123),(739,131407076245678),(741,15089828501747556081668),(743,193521362149425),(770,436896997979906079),(771,9372062981668111056959),(777,3800421132487614472212),(779,123615875086324775648419849),(782,9445881510103007060174),(783,1121498024256110744),(784,279256163923705876),(785,7896021699202881994838),(795,1144014372185038888),(802,1751936540138848260),(803,4685909874125201203225),(804,1769950938648330244),(805,1787965337157812228),(806,55616233072508736563707913),(807,1751958533056086060),(808,1823994134176776196),(810,1842008532686258180),(811,7748447747163028619411),(812,4685936918815998140441),(813,3800421130838347137049),(814,38387195238940657974698025),(815,176478864670768),(817,7895895594564756512854),(818,202317320953929),(819,23623114829),(820,1860056472005304393),(821,1441221703438245905),(822,170982581788734),(823,69825901027366),(824,3350797),(826,3318031),(828,3481873),(829,9298280511169976664088),(830,3547409),(831,569517103203606215920463184006),(833,74960817064825511073480744),(834,118210788761747),(835,140754199961781),(838,3449113),(840,3514649),(841,3547417),(842,3416349),(843,18135842811236782081998860),(844,3547421),(845,911223011752837758625599791121),(846,472950223541155074972583215240),(848,3252517),(852,21475287087),(853,1002816059322052934992117514246),(854,3350823),(856,115462211051653),(857,1657368647431487533),(858,3481897),(860,3547433),(861,633894821650745764477694181536),(862,792313664997628419433094897693),(863,1783483730447679532),(864,14499618272979467206722),(865,1819512527466643500),(866,1842030525603495980),(867,14942340130748496445506),(869,131406069620886),(871,9445881507353287975065),(872,3547445),(873,163286000001062),(874,7895967656007152246870),(877,3547447),(878,127008492937417),(879,69825498636310),(880,14906410421715883900957),(881,4685936895723636596744),(887,3547457),(888,3187015),(890,54500498002788620685794447235452813378),(891,3318085),(894,933473892937211090795355119624),(895,1819524075560099884),(896,3318087),(897,6789217068524472606781),(899,1445681871416754184),(900,3481929),(901,3514697),(903,14942159953224739758086),(904,138549739823144),(905,828750302635253896),(906,756685010740740136),(907,900800198816596040),(908,1134987379439861884),(909,108207052178234428816678950),(910,23019135070),(911,3449175),(912,66525352976425),(913,9408979025202230313134),(914,1035946125889290377),(916,1040455223410835663),(921,3514721),(922,963850593599782998),(924,436889297707237384),(925,3449191),(926,3481959),(927,8228180212511533465736),(930,25703489630),(931,572010482547023901),(932,7637744768020833730696),(934,1035908187637710950),(937,572013781551865897),(939,3481969),(940,68726724984873),(945,562984041973194774),(946,9187302795410767290516),(951,68726724829213),(952,14094213268),(953,1121499673590669445),(954,633902377326298265033976938658),(955,14631420101),(957,6641539483108808794135),(961,725163654659670032),(963,13490364563),(964,138548934582325),(968,945859288190328980),(969,1117012568181407864),(975,76169742915970285777748092),(981,140202833797270),(982,9297974248803129614367),(986,1148557009174143198),(987,936859236700397701),(993,794833673008644598127311183896),(998,1396172513025007638),(999,9150409303414520447096),(1003,77075699505508196780597405),(1004,170430141227039),(1009,1612358492499927113),(1010,1639378441399312428),(1014,163281168023574),(1020,435607954788769882470789233889333920063494),(1030,1265559328744988697),(1032,12618036865012607426579),(1033,54710092132689657394290719),(1034,1396149423549374502),(1035,3800421132488084480022),(1036,623986461906221298609759182877),(1037,77076953830054865602134148),(1038,69824827285535),(1039,11990775497364351410180),(1041,7140200494150643926110192521371677),(1043,13154820243),(1045,1540282755445891091),(1046,9187302795410364612756),(1048,138555176222822),(1049,963883583445459077),(1050,1139547610023387289),(1052,1540287703248609302),(1054,42373645600374282755757428710665502862),(1055,1148554806526181472),(1059,101167217844371),(1065,1333088032240345093),(1071,77075810226508334890238102),(1077,9297992278594801811480),(1081,64987400661665223802036359),(1082,756688860038086696),(1088,1387137825308483604),(1093,8486403092793753395252),(1095,631425893781113015585283154082),(1097,1035926878865449012),(1099,13208765033581937877033),(1101,828761849185247365),(1102,1396163716931960851),(1104,1116972980930379896),(1106,98966516506685),(1113,123709488029855),(1120,59847953106111429574983815),(1126,886420685468218481171663208511),(1131,175930249560109),(1138,202317522141229),(1140,631424986090556572836222460054),(1144,175925887426591),(1145,1540287703718486089),(1146,1540287703919812687),(1147,139104864895004),(1148,1139547053220143157),(1149,5679290113561439895493306386423816),(1150,2892057),(1151,18858385502),(1152,855785096552554646),(1153,13503584176538181550119),(1154,900819991636017215),(1155,3468379737509561810952),(1156,31133418915280303409061913),(1157,12618009843414641926169),(1158,1148536116574019782),(1159,3383639),(1161,8043748802220925706402),(1162,3383607),(1163,2287643984011888607240),(1164,279253415144636436),(1165,1400689309610598431),(1166,3416445),(1167,210015244574782),(1168,1153061708313116883),(1169,725163659088871452),(1170,3468379728163981434902),(1171,136901277843508),(1172,1396163717401862175),(1173,1148536116573626521),(1174,3383679),(1175,689133764974657566),(1176,1013428127551529110),(1177,115462211281029),(1178,981885336094474395),(1179,572013781686124592),(1181,1148548761762881695),(1182,621503028255454755554388623508),(1183,1771072098453726347272),(1184,210562987049040),(1185,833250051756556328),(1186,846776247694688403),(1187,9408668240539762811030),(1188,9408668240540568117398),(1189,110511120121880),(1190,83570937364504),(1191,463924093772177430),(1192,2892097),(1193,176478126587984),(1194,2693494877130267500564),(1195,129672347174268019105546306),(1196,1013428127752511638),(1197,176480139853879),(1198,9408668240540769443990),(1199,999917328266420359),(1201,9297870650066969813079),(1202,2629943),(1203,30239791300639),(1204,828762948898160788),(1205,84122639171612),(1206,756688860037414952),(1207,139099495989288),(1208,4464440867097980248089),(1209,202867278143526),(1211,1139532765945471138),(1212,270238519308501000),(1213,226505905651785),(1214,262470492037476332793191841836),(1215,846777897163399315),(1216,103366442524819),(1217,896315842521899142),(1218,7933005284632488460420),(1220,21476401200),(1221,6198831172421740118044),(1222,846777897297813652),(1223,53332622688273),(1224,436900846270660656),(1225,12618036868861837647879),(1226,3416373),(1227,7342628399585154056345),(1228,53174799168548895017744276937077080070),(1231,725165861937872926),(1233,29319919473868719998050326),(1234,3383655),(1235,572013781551865904),(1236,176480139927614),(1237,227055460081686),(1238,139104865599608),(1239,8376897640729629046573412863066116),(1240,4685909891718998056985),(1241,7933045760948068229145),(1242,86321931657268),(1243,227052842434582),(1244,14094508180),(1245,14899929238),(1246,1121498015665127448),(1247,138548666081304),(1249,170432825581606),(1250,27649646686),(1251,53332622893126),(1252,175930249445405),(1253,69824827088918),(1254,572013783833829449),(1255,175930383663135),(1256,3449161),(1257,2892105),(1258,436893149219569672),(1259,3579091732649990471688),(1260,1153061709319880926),(1262,572008833883758630),(1263,2150190453584585897409895756611588),(1264,1139514621721690274),(1265,3449129),(1267,122060220710935),(1268,1540300898059345990),(1269,175930383720496),(1271,84631596599101415626055688),(1273,3800421130838347161622),(1274,9150296695275450998807),(1275,23689936956),(1276,53332622688316),(1277,23623114825),(1278,1148555905367113890),(1279,436900846270644265),(1280,24181209932205710035435528),(1281,3578997151558109806600),(1282,1261030437598470149),(1283,153941761531912),(1284,193520556818449),(1285,846777897297813668),(1286,572010484828921881),(1287,1477234008990990344),(1288,8191322758108935544991),(1289,828762948898234525),(1290,1121496924677243028),(1291,8523395679379461947524),(1292,1477234008990990404),(1293,871606505633623524486425272349),(1295,101167217918085),(1296,495449291633590320),(1297,59380138115120),(1298,1589814653826416708),(1299,175930383761439),(1300,828761849185280148),(1301,2951807853050911178760),(1302,3578997151558109700116),(1303,109960827248721),(1304,1121499673590669476),(1306,756683907134595081),(1307,436893145997934600),(1308,1121500773102297238),(1309,4685720713594532995080),(1311,1261038134985170951),(1312,139654889193525),(1314,270242367599198228),(1315,153941627314198),(1316,1396163716931960863),(1317,1153061709319880894),(1318,14647043593583743614985),(1319,9187379367594716356660),(1320,270242367599198216),(1321,2693494877130267500566),(1322,1261048030589820950),(1324,9408965508355497320607),(1325,118211594076255),(1326,138550679355445),(1327,1747425245675167748),(1328,3579091736498750930966),(1329,7379409246058533036055),(1330,69825498415135),(1331,9371909852130196578344),(1333,6567757048903082606739),(1334,7342659925882862485639),(1335,21542740048),(1336,62870046267194771252543621),(1337,16979329052),(1338,1134986279256465449),(1339,138553499181212),(1341,11363433064927097757716),(1342,6789217058628868120709),(1343,175926021685265),(1344,175925887311889),(1345,76169374120719644240347284),(1347,14430011540),(1348,210015244443679),(1349,9187334333253817720985),(1350,2693440830086247030804),(1351,10920801280799883444249),(1352,1477220814649696264),(1353,210015244574814),(1354,572008833883758614),(1355,4685968442363652587568),(1357,29058629673),(1358,1144031963700273247),(1359,631419243840446821342454792354),(1361,110628150043578852197384247),(1363,14430027926),(1365,9445881521098324426911),(1366,60150848751903525773131908),(1367,1013428127752904905),(1368,196825936879654),(1371,1819630178432172085),(1372,828754151395762311),(1373,6789217068524942598277),(1374,828761849185206425),(1377,9445746393866908729503),(1378,9372081014208897974367),(1379,828750302635278469),(1381,846777897163571353),(1382,71939277553794800009076881),(1383,846777897163235461),(1385,115461875736729),(1387,1022418282630906004),(1388,118210654806169),(1389,1463706163987136516),(1390,69827108986921),(1391,1135011021691650204),(1392,828761849185075333),(1393,1153061709118161007),(1395,1071983719068778662),(1396,828762948898250902),(1397,572017632124321840),(1399,1860056472005386327),(1401,963870386419851397),(1402,4685936917165053018153),(1403,1657394489109307440),(1406,828762948696850495),(1408,138553498476640),(1409,684626311486185496),(1410,1121496924677243037),(1411,138552827387990),(1412,123625283020393905364606980),(1413,1135007172124975158),(1414,1135033560404377661),(1415,1135017067729715261),(1416,1148557009912447198),(1418,69824827228191),(1419,846777897163571333),(1420,138004548583588),(1421,752161617823268905),(1423,436900846270644272),(1424,436893149219553288),(1425,1589810803387867158),(1426,163285865668637),(1427,14647012062339038109700),(1428,1720444883154198590),(1429,15053020599039849799746),(1431,175924880678941),(1433,15938558890169411821616),(1434,21475328041),(1435,1896041834153820196),(1436,572013784035213392),(1437,3023129),(1438,1396149973036507155),(1439,544961945942654984),(1440,193522570109019),(1441,122060220457095),(1442,77078171589914098054824056),(1443,122060220211335),(1444,1612345296145539113),(1445,14093884489946423025695),(1446,7674777890300112208007),(1447,1148536116574019785),(1448,9150589481488032718968),(1449,11437553330685045162015),(1450,252559716987521837668862312452),(1454,1396185707164459033),(1455,176480139853886),(1456,968389382095757447),(1457,968387732626989206),(1459,9150553421901131186296),(1460,210015244132399),(1461,74960337607122626161082516),(1462,9445881522747390484639),(1463,69823015346198),(1465,1139542110049312935),(1466,9298127387684947132540),(1467,53331213467656),(1468,1012731970867714610003559235590),(1471,9298163434072474353694),(1472,1720444884026613847),(1474,544975689837912086),(1475,9408974489713611079710),(1476,12101424440460527869977),(1478,19949194611138482535448580),(1479,108312969494662),(1480,3800466176182147686431),(1481,77078319285482020820205758),(1482,9297974246605583335548),(1483,66522131382292),(1485,1013429776953188487),(1486,8120680508),(1487,8120664112),(1488,7932955736241568268447),(1489,1013429776952729733),(1491,1720444883154100286),(1493,9298167939327006572692),(1494,572013781686124585),(1498,14906410421715883859997),(1501,238052791263291),(1502,1261090913690918937),(1503,1445681871416770568),(1504,279249567927812104),(1505,1144037465621381278),(1506,968389382095954055),(1507,25703202876),(1508,122060220711062),(1509,37782953658532082238308398),(1510,207266465505374),(1513,76167972019532010070442038),(1514,1589840494832894014),(1515,227053312335894),(1519,31133049917337438513209366),(1521,13023761630398553096200),(1522,463909248687333414),(1523,122408425186410819356295234),(1524,119688342092277903713206338),(1525,129756533653668),(1526,8228216240753963761694),(1527,53332622671920),(1528,1400633229484130312),(1529,1148557009912430780),(1531,1771072099553237975048),(1533,29319919473858824393400328),(1534,1008921229187940551),(1535,9408843898519966613556),(1536,1396163717401862163),(1538,1130504673687797908),(1540,3579091728799551922196),(1541,1040449725516660871),(1543,176475777458198),(1544,118210990350469),(1545,968389382498754719),(1547,227057674412054),(1548,27649359920),(1549,66526963810377),(1551,3800308532600855928854),(1552,3800277003554703794198),(1554,3800308532600855928840),(1555,100617462030469),(1556,9445881521098660233422),(1557,9445881522747927675086),(1558,1148557009912176828),(1559,247724370334834710),(1560,69825901084720),(1562,77380661434355418943291554),(1563,69825901371486),(1565,1144052860529148088),(1566,572017632124207135),(1568,227054990057503),(1569,1261048029516054535),(1570,999917328266600610),(1571,170427993546777),(1573,170431214968879),(1575,77078245444448234050519202),(1576,140202431144134),(1578,3088737),(1579,828750302635163781),(1580,139104932864184),(1581,140204444491960),(1582,4685936917166730846270),(1583,846777897163423897),(1584,6789217058628868055173),(1585,77380661420835825109229702),(1587,7932928714642126086279),(1589,31133418946813199999639560),(1590,6789226075723727536263),(1591,139099495530524),(1592,999917328870596761),(1594,9298059812248247607377),(1595,1261055727171215367),(1597,7248551953),(1598,8486470657789723353222),(1599,8486470663288422318214),(1600,1319590975911280644),(1601,6789122482486937452679),(1602,828749752879423623),(1604,60479649742896),(1605,828750302635262087),(1607,207264452108319),(1608,1585320400987488287),(1609,6752265023136403062824),(1610,815243901531111464),(1611,1657385142522028080),(1612,69520245219352135872135336),(1613,49185168260547003370952711881441484836),(1614,9408843898517549547550),(1616,227054990180374),(1617,202317522141225),(1618,1477220814649761809),(1619,495449290224156720),(1620,118210789040263),(1621,53332421566486),(1622,1008926177124515936),(1623,12618144956902162227225),(1624,137454457340082),(1625,7268863942938726662278),(1627,77380661294709194334920854),(1628,140204713124024),(1630,9408956501156377116862),(1631,846776247694557317),(1633,846776247090618516),(1635,25300836446),(1637,140202162249881),(1638,5903647236803349586053),(1641,3800466180030908145686),(1642,77379554422519023688474774),(1643,1135026966690889852),(1644,7416419872881677353108),(1645,210015244632119),(1646,1657385142521823249),(1648,3448953),(1650,118211594543254),(1651,314468810091802611547632033836),(1652,1148557009912316094),(1653,14094540948),(1655,175926021627933),(1656,1148544913002610895),(1657,923348437818704008),(1658,34088887443478),(1659,175926021529617),(1660,16040902799),(1661,122060489285767),(1662,210015244574775),(1663,1540300898059345942),(1665,14899929286),(1666,122060220809351),(1668,170434436251703),(1669,4685968444013859700798),(1670,999917328669024391),(1671,999917328669073543),(1672,14899929223),(1674,1720444883154165815),(1675,1720444883556900951),(1677,14430052500),(1678,8191322758109539254407),(1680,176477455179807),(1681,945868635180155013),(1682,13490094227),(1684,140754199945369),(1685,69822679687190),(1686,9445881507353287975057),(1687,2695489),(1688,138554371571901),(1690,1261030437329993745),(1691,23624147041),(1692,66522131365896),(1695,9445881521098123239623),(1696,193520556761119),(1697,69521425950599287018160262),(1698,1333157302144147464),(1699,122060489285782),(1700,122060220588185),(1701,828762947891413139),(1702,13490135187),(1704,1148522919883980959),(1705,119687567288493311217205314),(1706,100617461899397),(1707,950360688592978068),(1708,9297875169613139968124),(1709,32989040074774),(1711,1071983720074371111),(1714,10920936388789107236900),(1715,1396172513494884393),(1716,28790497353),(1717,2029358043432703148040),(1718,12101528030949210136644),(1720,572013784035156041),(1721,1819512527802261548),(1724,1540282755446136851),(1725,10920801280799883444241),(1727,69825901371479),(1728,549711270910478348705445650567),(1729,756690507694317608),(1730,193520556793943),(1731,100617461989529),(1732,9298172442926567202940),(1734,176480139534374),(1735,1035886744006369328),(1736,1035947774888738918),(1737,188029843726358),(1738,828750302635261975),(1739,981897982156013608),(1740,1860043277261791305),(1741,1445712111543705673),(1742,2693503884329522348057),(1745,309517049676330112222436499502),(1746,170437120548902),(1747,1540287703248461831),(1748,140754199961753),(1751,9445881521098324369567),(1752,101167217795220),(1754,10920801280799883427865),(1755,716156463525953590),(1756,828762947890700311),(1757,572023680042197033),(1758,42540468493656437207782447438632296568),(1760,6789163015433339699345),(1761,39715351877986009869311789911239737490),(1762,103366375415977),(1763,860288145685758111),(1767,1657381293090275375),(1768,8264965591174996852832),(1770,8301863596116719902868),(1771,9150409306713055330424),(1772,76171071275208273185276037),(1774,77078171409751417705103480),(1775,9150301217023463555192),(1776,9150598490336890331256),(1777,1261055728110739476),(1778,9150598493085333971064),(1779,9408956492908697215096),(1781,9297920205609078169724),(1782,55617266207344130883035289),(1783,2150175607069896720337864199553028),(1785,9371774752393350267028),(1786,463924093772226582),(1790,53332152672281),(1792,1148555357825917087),(1793,9408956494009484279928),(1795,53331683147824),(1796,9297983259302731743356),(1799,21475344401),(1800,1720444883556876319),(1801,9187302795410767290504),(1802,60479649857553),(1804,1261055726500126740),(1805,136901412061238),(1806,12101501001654193168401),(1807,1153061709319626942),(1808,1914090321282146352),(1810,77077249176143169047486504),(1811,7464233776523039325297986289106985),(1813,13577375647635077586992),(1814,6789108968389184987272),(1817,1720444883556818975),(1818,1130507972356915350),(1819,1657385140105904173),(1822,6510067729),(1823,127254679916888010556358663),(1824,11843201538727361036295),(1825,224857241894961),(1827,423386195406520339),(1830,139103254085660),(1831,18858385481),(1832,436889298781020180),(1833,67103020796430335752716433),(1834,139104864895072),(1835,139102046715944),(1838,3579060207449779937300),(1840,544975689837912084),(1845,139103389196452),(1849,1819630179841818684),(1852,1819512527667970077),(1854,9408965499556786856047),(1855,8120967241),(1856,436900845800882217),(1857,11275468849),(1858,62870046294216368882516103),(1860,9408979024652004483192),(1861,3468379729265103708185),(1862,1589827299619561545),(1863,950363987329343654),(1864,9150485859658302169097),(1866,105015575683230),(1868,3800421132487614603286),(1869,170437120548886),(1873,3800421130838347161625),(1874,3800421132487614603289),(1875,6641530511650326749316),(1877,65894242622850078675615876),(1878,103370537031341646814044200),(1879,175930383654953),(1880,633901772863275852881807720476),(1882,53332152868895),(1888,8120664105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544077 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5a04fcdb1013d 0xd8c15c42978722 0x88e09a82228573 0x1a6a1c8c3bb11f5) (w 0x341cc43bb847e 0x109e0078164801b 0x10a643b809910c1 0x236a217c25d15bd)) (q (w 0xcec18344318bd6 0x208408f80f888df 0x21846948861065e 0x11e62918d0481f3) (w 0x129e1c38bc719b5 0x1afa26ac4431585 0x2c8c4fd44db949a 0x98413382d68a2b))) (q (q (w 0xb5e017885684c3 0xa7e14f82a50ae1 0x12620680490815 0x4a40a687cd1109) (w 0x6560e68194854b 0x335a1e9c3d30085 0x1b3c55585fb0886 0xdec1c38cd511de)) (q (w 0x15ec46d453b83aa 0x19ec23284611ace 0x17642fd8c5b19ae 0x137466b453d82d2) (w 0x110c29e862b08ca 0xc14109852b0d9e 0x34a4053453b8a76 0x69c005809c8a7b)))) (q (q (q (w 0x90412b81c30302 0x335c233849519aa 0x13746c4854b0886 0x1544198883b03aa) (w 0x29d46818818834f 0x335c3f4849508c2 0x152c22184dd09da 0x19ec6d488851012)) (q (w 0x1544197886f02d2 0x154e2748cd68a97 0xb9c17f861f18b5 0x152c2ac455582d2) (w 0x26ec66585f302f6 0x15863e385230c72 0xbec0dd8e9506f1 0xdbc2ee85fd0ab2))) (q (q (w 0x335c31586310ee2 0x13a426e85731306 0x26ec6888c4509da 0x18e441d84a11a06) (w 0x155417f80a70a46 0x13121b7c8850ac2 0x176c2fd85191226 0x316c188862f0c62)) (q (w 0x26ec1b785230c72 0x15621b7c83b0a46 0x13a41b745198886 0x15564ac880886df) (w 0x215a2b0c387102d 0x77c6e045758b12 0x77c53a83ac8aef 0x14742a9457b8fd2))))) (q (q (q (q (w 0x12f441845938a4e 0xe1c2ba823f1012 0x154a25ec59311de 0x12f428fc51f0a52) (w 0x1cf42d88570897b 0x86c1ee8d670dae 0xe1c2ba857d11b6 0x2024152853a8aa7)) (q (w 0xa9631c85750fb2 0x69e36784ed034d 0xf5c25785af1241 0x22dc0bb83dd0ae2) (w 0x51438c858718b6 0x86c29581a70296 0xa9436b873d0aea 0xa962c9855882ef))) (q (q (w 0x14ee2f9854b02f6 0x14ec44281771061 0x5de1b788c51b52 0x5dc0d3854b0549) (w 0xa940ed857a854b 0x36a40d388851012 0xdbc462853d0aea 0x118466b417782ee)) (q (w 0x7cc0fa84d51586 0x154c44241a783aa 0x22dc2a881db8652 0x23140bb88ef1b12) (w 0x15620d3c4dd034e 0x69e0ea81a70a3e 0x1dfc2c18e1111b5 0x76c49488b70db6)))) (q (q (q (w 0x23bc1c988c5158a 0x22140d3880902ee 0x33920bbc5510652 0x335c39486bb02f6) (w 0x12842c384dd09d2 0x19ba0bbc1770aa2 0x17c42a841a78436 0x34ac2ba417782ee)) (q (w 0x76e0bb87c70272 0x1f1c09481310aa9 0xed43728c1702ee 0xb340ed88c50942) (w 0x22da0edc3870aea 0x16fc66b41f38b0e 0xdec31786310bf6 0x236c3448915060e))) (q (q (w 0x12f475284e902e6 0x18e41b788c50272 0x15d403b81db11de 0x76e0f981770f8e) (w 0x84c68184d70559 0xe345758bc109fa 0x1dc41d88b31012 0xb3445b81770f8e)) (q (w 0xb6c1918a1f0aea 0x23bc04c88db0b62 0x7d60ed8885046e 0x84c33486af151d) (w 0x27345628e090632 0x287c46d81f5118a 0xc8c16d809911de 0x22dc0bb87c7046e)))))) (q (q (q (q (q (w 0x15d40ed8885059a 0x1fa43c4825e83b7 0x21bc2ba82cd09da 0x5dc3e388b703b6) (w 0x76e56d804882ef 0x5da0fac323013d 0x211c6f541778b0e 0xa960ea818884bf)) (q (w 0x622156c20f10dd 0xd3c54087a303a6 0x1bbc42b82ad05fa 0xab608d82e70ed6) (w 0x2b3c3d1834f1501 0x1bbc42b82ad0112 0xb8c54542ad8ed6 0x12f6313831686df))) (q (q (w 0x61a048c0910f3d 0x1e8c0e98a7d1ab2 0xcbc501806300ea 0x17ec298862e89ab) (w 0x236c6b888b68a3f 0x14ee0a38bd28a63 0x16bc644454b8206 0x1e8c31982d10aa3)) (q (w 0x13f440481d30376 0x7b40948cd30ade 0x37ac47781850312 0x22dc42384871ae2) (w 0x23442c288db0b1a 0x2f4a2a9c32b02ee 0xed22aac8850206 0xb442aa83850f86)))) (q (q (q (w 0x37ac0c282a51012 0xb9c2bb88470f46 0x23422aac32b02d2 0x23ac45b85551cfe) (w 0x152e2a588848aab 0x15d644d85e31265 0xb9c3e1859111e1 0x15d46ac880902d2)) (q (w 0xcac2aa8cd90a96 0x10bc137454b8aa6 0x195c4c08a290682 0x35621a0c4a505be) (w 0x14ec442455398c2 0x14ec75a88088a77 0x60c0c48c611ab2 0x20222aac17711a2))) (q (q (w 0x356429d834f06ea 0x1554475818318be 0x15d663a84f08aab 0x20ec1a0871900fa) (w 0x20243d68b9c8aef 0x25fc32b834f0322 0x15d403e8719094a 0x1f438c45758aee)) (q (w 0x354c2a145778112 0x52438c457b8c96 0x2dc2f7459182a6 0x22dc6a68090816f) (w 0x72405a80cb0916 0xdec1c388ef0a56 0x338433b86e919ee 0x7540c08063059a))))) (q (q (q (q (w 0x215c19788eb023e 0x2d60b4886b0656 0x35441a7820b05f5 0x15641bd863d075e) (w 0x1ddc24a85290692 0xb7c4138657032e 0x2d43d18577094a 0x20ec1668ce10dd2)) (q (w 0x7540c0832b10ae 0x2d608f832f11d6 0x1da435c870b0775 0x33842f787550ed6) (w 0x376401b434991d6 0xf3c49985df041e 0x2d40be8d59023e 0x12bc07882d2875f))) (q (q (w 0xd431e82610156 0x2fc2ac80dd14e2 0x137466b8ba30a52 0xd243d184e909da) (w 0x35640be83af116e 0x215c41d81d5016a 0xd6197811f0656 0x5dc475832b1025)) (q (w 0x2d646880351012 0x1642130c21b17c9 0x9841ec84cb082e 0x1ca429082d391b6) (w 0xe1405a88c50942 0xcac01a88571012 0x335c08f816910d6 0xd646884dd09d2)))) (q (q (q (w 0xed43d58129181d 0xe1440982cd118a 0x2d60bb88eb10ae 0x22146a488131189) (w 0x149c0bb88eb016a 0x234426e84e919ae 0xa942a98182816b 0xd4468811f03aa)) (q (w 0xa9405a8808854b 0x16442aa88c4816b 0x47c0c1818918c2 0x22121d7c0350693) (w 0x3524250872905a6 0xe3467b87c3118a 0xebc0ef854f0f46 0x5a442b80b511de))) (q (q (w 0x13a466b811f05ce 0xa9440488d109ba 0x1b944968cfc816b 0xb4e46d8a2703bf) (w 0xb4c4778d3f1219 0x20ec2ab842f127a 0x148463888850e52 0xb4e1a7854b118a)) (q (w 0xb4c12fc25f0311 0x12842908d0d1966 0x2d42a588c515b2 0x13b401a82a51012) (w 0x234426e84e919ae 0xcac12f4035823e 0x4a423740b5823e 0x13f4281897d098e))))))) (q (q (q (q (q (q (w 0x15242a1845908fe 0xafc56c84a1078e 0x2dc1da88c5058a 0x228c471838506ea) (w 0x1b6c377816910d6 0x1da4399870b0ed6 0xd405a88570bde 0x97e1a4832f11d6)) (q (w 0x32fa152c3d71ab1 0x47c15284af0bc6 0x22dc12f88091ab2 0x6cc05684fa854b) (w 0xf5c25780430946 0xd3c1778a810f46 0x47c0be8d59054a 0x17bc3b586ef0a7e))) (q (q (w 0x23ac01a80b510ae 0x97c4048349065e 0x6445d540ad916e 0x2d62528657032e) (w 0x2d42bb8c750a91 0x97c40480ad0302 0x22dc2f787690e66 0x23ac01a853f023e)) (q (w 0x242056c349065e 0x14fc08f8181016a 0x248205ac0ad006a 0x110c3218cd708ca) (w 0x23bc1ec84fd083a 0x243c67f84b9096e 0x23142f784a30ec2 0x35640a783cf1266)))) (q (q (q (w 0x14fc05a812902fa 0xd2419788eb006a 0x346c46240b5815a 0x2b405a8809016e) (w 0xd24435832f11d6 0x242056c11f02d2 0x24608f81850f0e 0x12843998a5b0a85)) (q (w 0x2dc2f788c50ed2 0x202401a832f11d6 0xd3c4c08576816b 0x2de67b83b10f46) (w 0x65e4c081af0681 0x231425081af0f21 0x65c2bb81e51882 0x20ec1c280b70dca))) (q (q (w 0x202405680350a7e 0x47c05a818510ae 0x211c6f58184816b 0x27a05bc11f0656) (w 0x2dc05a888510d6 0x14ea05ac11f02d2 0x2de05a88851aaa 0x65e56c83d70b21)) (q (w 0x2d40cb8eb51189 0x2d605b8809006a 0x2ed406586750545 0x1cdc377867d19ee) (w 0xb2c530854707be 0x18ca05bc07507aa 0x141c47781ed0aa2 0x238c45b8c75016e))))) (q (q (q (q (w 0x2de3d182cb0fd2 0x160c53b867f01c9 0xd429f80b7079e 0x52c09481d3036a) (w 0x35640bc81bd02f6 0x215c0a688850376 0x47c0a788c50a96 0x2de05680b5039a)) (q (w 0x2dc47582ad0bdd 0x35640a788c50a96 0x2d40e6811f02f6 0xab42ba40b7815a) (w 0x2d40e6854b0bde 0x24408f8185015a 0x355a072c035016e 0x65e08f829b0066))) (q (q (w 0x236c10d83dd09a9 0x22dc07288eb0afa 0x215c05b80350122 0x2d40e6811f0a96) (w 0x36144be4091815a 0xe0c278848508fa 0x1da4377873319ee 0x17bc1af83530ed6)) (q (w 0x24419788eb173e 0x1fa401a88a311c6 0x47c2a588570596 0x2d40e987a3039a) (w 0xadc4424091815a 0x24605a883b0122 0x1284072c2891755 0x73405b8091118a)))) (q (q (q (w 0x14fc08f80ad016a 0x74c1344035806a 0x2b616d83188123 0x2d6387812b172d) (w 0x1ccc5948ba71045 0x1d843b486ef125a 0x2de1c385ef0ed6 0xbfc20482cd16a9)) (q (w 0x2b9c26641af826a 0x6bc00e871907f6 0x16e410984fd0b5e 0xdac0878815071e) (w 0x9d41c38b3d0fd2 0x202409488db11c6 0x17a405b886f0262 0x102447188c50b46))) (q (q (w 0x1b6c14b843505fe 0x32bc3b586ef13d6 0x17bc3b0890f125a 0xbfc20480b6835f) (w 0x1ab459584f0816f 0x2ca41b58815044e 0x17a413a8761125a 0xbfc20485a3026a)) (q (w 0x1b6c37789eb052e 0x10d42f7876b070e 0x6ce2f38567016e 0xb441fc83650f35) (w 0x1d3436084371b22 0x2d54113801d0d4e 0x139c40a8ba70426 0x43c2f381af06d6)))))) (q (q (q (q (q (w 0x200443387e1109e 0x2ca44878caf117a 0x4a413a8761125a 0x168c09a85e90262) (w 0x27ac14b82ff0812 0xe1c36d8b3d0dde 0x2dc21a85ef0ed6 0xb345f741af8366)) (q (w 0x302402282d9114a 0x13f45ff8ceb01ea 0x12840c788711376 0x185c0ba40458252) (w 0x2cac2a441b382de 0x21c20dec54309fe 0x85c2b6418f831e 0xd5467a42278b6a))) (q (q (w 0x1ccc5bc81bc84bf 0xc0c376821f04d3 0x87e09c82c3076a 0x9a609c82690dd9) (w 0x1a4c60080210025 0xd8c0de87370db6 0x235c1d886bf0d8a 0x216c10f813904be)) (q (w 0x4e434885d014e 0x1b943748e3f04d1 0x4e442e88690026 0x4e4720401390b6) (w 0x12041c88b8c843f 0x2e240b98175005a 0xef403b8db518ee 0x21844e889e30d1a)))) (q (q (q (w 0x161c37488671116 0x210416683b50afa 0x43d8885d0b12 0x116c0ce89cc84d3) (w 0x2104166885d07ba 0xe041c580a70b12 0x219c449892704d2 0xa262458a2a833b)) (q (w 0x7743f9878d0266 0x1dec48341d183a2 0xef214dc4fd0a56 0x3d44e884af078e) (w 0x22944e489550dd2 0xba42ed81d10fa6 0x222c03b829b0c5e 0x21c431c858710c2))) (q (q (w 0x9a41bd8867033a 0x43d880a7059a 0x62be85891082 0x1384438852504d9) (w 0x161c2be886110ce 0x218c2c48841059a 0x17c463140018002 0x7461c684d8833b)) (q (w 0x1cdc37782cd0769 0x21942c488410a86 0x14dc3f983850002 0x33aa134c18f09fa) (w 0x1ec402284a1148e 0x1cdc34985891082 0x44328bff0a86 0x116053818f09fa))))) (q (q (q (q (w 0x13242f184bd1b51 0x63c02281550652 0x249a022c26910b6 0x1ec467580f51812) (w 0x44328bff031a 0x12fc27e85891082 0x1bbc3354045808a 0x1140c7418d8efe)) (q (w 0x1142f68406808b 0x100c52740458b0e 0x9a61a18d52831f 0x114431818f16ed) (w 0x249c03b800110ca 0x63c2c68840831f 0x180c1d58a2284db 0x121c4fd872d123a))) (q (q (w 0x4c1be83831796 0x216c09c83d51956 0x443280a710ba 0x9b4430804510c6) (w 0x222c24380d08027 0x4c2c282ff10ce 0x63c420826d10c2 0x2194022886310ba)) (q (w 0x25ac71640138002 0x2a6c39b40d18fa6 0x29c06883630a92 0x4432848700c6) (w 0x161c43080750f1a 0x34600987b1019a 0x219a0c7c3631c0d 0x604094857d1d32)))) (q (q (q (w 0x63c3e9896b03b2 0xb343c680d1137a 0x218424380cd00ea 0x219405380630b0e) (w 0x1ec402288630002 0x63468a40138026 0x219400989d4814f 0x121c2be888b0002)) (q (w 0x218c00088650806 0xec2000c927008a 0xf6c4eb4013870e 0x13fc4e3404588ee) (w 0x34623b8546819b 0x39fc000804710d9 0x36c432800110da 0xf8a000c00110da))) (q (q (w 0x193a023c4bb0042 0x10b430e40db8706 0x126c23180c2831b 0x1f406e80d5088e) (w 0x5c4480426d8176 0x17ac000429b9aaa 0xa960898b948547 0x9ae143826b0029)) (q (w 0x268a143c1391709 0x27dc4fd42ad8a12 0xb4e01788aa857f 0x302a16cc5331689) (w 0x5e463042e982a6 0xbbe694800082f3 0x5921a0c0851905 0xd061a08349828a)))))))) (q (q (q (q (q (q (q (w 0x22da1b2c52d0319 0x17ac0bb43818bd6 0xe4648d8b5c871f 0x351a1d7c0711a71) (w 0x3dc6f743bb8a5a 0xf566598a86879f 0x28421edcc270001 0x14c20e44078a6a)) (q (w 0x56c0b2405f80be 0x14418d443582c6 0x179c45b444780a6 0x11f601a87c688b3) (w 0x22ea242c02f1179 0x14243fa44bd805e 0x135627687d4897f 0x17ac26cc17711a1))) (q (q (w 0x139e38e84ba89c3 0x2552292c3610d89 0x6cc0de4529859a 0x14ee2cf8bf2837b) (w 0x2312156c1330559 0x2240b2454b8bd6 0x20b40c48c8b028e 0x63a044c11903b2)) (q (w 0x20220a3c2cd090e 0xb7c4a2454f8bd6 0x155627f84b68aa7 0x15b61b1807712f1) (w 0x1bb43018277076d 0xd843458691123a 0x97e1be825e84ef 0x60a15fc363057d)))) (q (q (q (w 0xb4458f43618692 0x4fc1ef84ba8aeb 0xfae32483ea87bf 0x1ea225dc15302c9) (w 0x34a41514577870a 0x12ee25d8a168b07 0x160a2c2c32f0545 0xf5400045838c72)) (q (w 0x12ec0a48a1687ab 0x16460a78b628977 0xd822c9c12919c9 0xd860e98c8514fa) (w 0x181208fc11f0001 0xd8c163459d890e 0x12445cd81048b47 0x3c7554105892e))) (q (q (w 0x16966c18856801f 0x169e59a885103d1 0x1f722d5c2cd1391 0x5421345b586c6) (w 0x24842ee80c6884f 0x6421340c78c56 0x109e2db8d0a8033 0x16f609c836319e9)) (q (w 0x1b9c3458c431331 0x22e1c2ff0812 0x5400745c98246 0xbfc2048822801f) (w 0x1cdc34886ed10a2 0x4d435540158d26 0xdec67445d99cf2 0x2f542a145e589fa))))) (q (q (q (q (w 0x30b426880188be3 0x17e627980188bef 0x1b6c5ae45fb89c6 0x125c00c45fd8efe) (w 0x34d447e824a892f 0x18161c287628bff 0x18c2304cd3f1851 0x148c31c862f09de)) (q (w 0xe344d48a2689df 0x12a40ac84c68c17 0x185e1c387628953 0x36a0a0c21b0281) (w 0x17ac4b640db86fa 0x13f429582288c3b 0xe3428685f08453 0x1154421452b8b62))) (q (q (w 0x4a429587f102c2 0x213c2d8863b109a 0x215c31a88590afa 0x14ae3a38c6e88ab) (w 0x2c442fa846b1851 0x11846cb45f18afa 0x130c26f85590a32 0x180422a85f302f6)) (q (w 0x137c295884c89bf 0x1ebc0a7853d0fe2 0x180422a85f110b2 0x6fc68144558986) (w 0x14740c641bf8afa 0x317c000418d8afa 0x137e2fe8b4a8987 0x3a2a28ccd7110b1)))) (q (q (q (w 0x11ac4ec451d89fa 0x1eba295c533121a 0x14f607a896d1bc6 0x22f8c5391c49) (w 0x14e447445fd962e 0x18a629c8e528c3f 0xa32324c5db095d 0xfb443945278a4e)) (q (w 0x193e2868cc68c97 0x179c329c58710a9 0x1c5232bc4871092 0x12846758d230d0a) (w 0x19840288cf28cc3 0x2d3c6cb8aa70796 0x2e6c42646698942 0x210c3d7841d0722))) (q (q (w 0x2f140a980510fe2 0x1cfc6cb439196c2 0xe4438a86610062 0x12842628a870d0a) (w 0x12b468d4391954e 0x128426284d10722 0x3144334439190b2 0xe721c8c3910cc3)) (q (w 0xf5c38a439d89d6 0x19ce30e87ae8cd3 0x18042d2835d0b91 0x3d409886208cef) (w 0x18863398677070a 0xeee1dd8ce51b2d 0x15f40c284a10e49 0x21544a181291096)))))) (q (q (q (q (q (w 0x18842f383070fb2 0x19ce48a83850f5e 0x327233ec6391a51 0x2f4421863711e2) (w 0x198233fc3b106f6 0x27ec42c884907ea 0x1bb449687331526 0x135c27e867f0dca)) (q (w 0x17ac0008125192a 0x203c2508ceb0cee 0x19862be884f10ae 0x4a4533832312b9) (w 0x5bc2a187f11086 0x1a343998e191bc6 0x19fe42586e90dda 0x25f439b85050a85))) (q (q (w 0x14f4655869304ee 0x2f4421813906fa 0xec41db837b0532 0x25b464a87af0cfe) (w 0x214442280f50cee 0x210a13bc0011096 0x7d6094813903ea 0x1a4c487882b008d)) (q (w 0x21442a187370e56 0x10dc13b81f51956 0x212c2be884f0002 0x10bc4c68842808f) (w 0xdec31985c703d2 0x21442d281ed0762 0x1b1c21284f50afa 0x32ac42888450a0a)))) (q (q (q (w 0x11c27e8a6703ea 0x442b843704ee 0x169a0f6c6611096 0xc8c42184f50b4a) (w 0x11c28286c703da 0x214442281f51956 0x198413b80011096 0x3a0a023c857086e)) (q (w 0x210c47887f106c2 0x2a0c2178c99076e 0x6e4565870309ea 0x17b402387af1286) (w 0x198413b80010afa 0x2822023c857086e 0x171c3c5893b09fa 0x19cc42c87f106c2))) (q (q (w 0xde464c88431a2a 0x28a427a8a83085e 0x1ebc4a181b91596 0x212c212857d0bda) (w 0x10dc33082770002 0x1ccc372892d10ae 0x12e20dcc0470dda 0x21443e880f707c6)) (q (w 0x15f44278cab086e 0x8427a86611096 0x1a340dc81f502de 0x11c37286e9121e) (w 0x10dc42b800104ee 0x215c2f586611096 0x6e630e8856808f 0x1fc4513838d16bd))))) (q (q (q (q (w 0x339427e8d970a5e 0x20f6c4a11376 0x58464a88430c2e 0x4a453287f102be) (w 0xa8a0f6c67703da 0x14dc68882a3992a 0x210c0b182a28973 0x216425c87f10c42)) (q (w 0xeec42b804703da 0x215c25081ed10b2 0x28e400041ed808e 0x210c00a853c8547) (w 0x561d8837b1472 0x413b867f083e 0x1f4426786771096 0xeee2f580f509ca))) (q (q (w 0x10843e8867f0029 0x17ac00082770246 0x212c1dd8d9708a2 0x9da00ac0f50cee) (w 0x17ac0d48549087a 0x1a2c34a80f50cee 0x48c3e886930e6e 0x52091c5eb0002)) (q (w 0x3d4091816f0252 0x215c0dc87af03da 0x74c6664015808e 0x10b429683fe8247) (w 0x27ec2438a248373 0x365c48683d91092 0x11c2be8d1b0372 0x5454383c70942)))) (q (q (q (w 0x134429a8d9683db 0x34440ac866884ef 0x7443f882771376 0x216400a8a87008e) (w 0xb7c000404783da 0x9de1ee89c683db 0xb7e2be884f1092 0xb7a1ddc32918d9)) (q (w 0xb7e3f885090b0e 0x6240c181970509 0x262c2f580011286 0x6d60cf85ed036a) (w 0x213c2c3894f1091 0x1c4400081f50afa 0x215c16f81b50f5e 0x6d6023884b002a))) (q (q (w 0x3a0c142c48d031d 0x17b44a183610f16 0x173c30143ff8002 0x1a2c349891d0e6e) (w 0x152220fca4502de 0x16844d744218cae 0x1cb4395891d0c06 0x107c07d80f70842)) (q (w 0xffc3d781f51956 0x1f442d287110002 0x11c42582df036a 0x213c42b8851002a) (w 0x1dcc00040158afa 0x1bbc71583b4836b 0x7d63b387570ed6 0x9ca16fc02f11c5))))))) (q (q (q (q (q (q (w 0xdc4000427381fa 0x806100800086e3 0x2197c32f0001 0x240400042f985f2) (w 0xbde17b800087ff 0x2191c3230001 0xbf400042fb85f6 0x49e173812685fb)) (q (w 0x2085c10b0001 0x46c00041138226 0x49609280008237 0x2179c2f30001) (w 0x814000432b8656 0xc7e18f8000840b 0x2190c3210001 0xb9c1bb42db85b6))) (q (q (w 0xbb6176800086ef 0x216ec2dd0001 0x82c0004207840e 0x83e10780008417) (w 0xcca19cc2e70671 0xb9c19a433385ce 0x8461738210866b 0x21b9c3730001)) (q (w 0x28c4000441f9416 0xdb61b680008843 0x3ba21eca150001 0x2b4c00040ef85ce) (w 0x133e56c80008973 0x2297ca290001 0x2784000453d9506 0x171e57480008b4f)))) (q (q (q (w 0x22e7cabb0001 0x2b5c000460395c2 0x43e08780008c2f 0x2081c1030001) (w 0x2dac000416782ce 0x195e5b980008c3b 0x205ec0bd0001 0x104400041b18362)) (q (w 0x198650980008823 0x2334ccc30001 0x30440004673957a 0x15362a680008cef) (w 0x233fc9690001 0x2c1400040f381e6 0x1a1653e80008d03 0x234dc9830001))) (q (q (w 0x166400046a59aaa 0x1a9e6f980008b33 0x2356c7d70001 0x37b400046bb9b8a) (w 0x1b9e44780008d8b 0x2379cddd0001 0xb9c02746f99b7a 0x123e2478000809f)) (q (w 0x203dc2e700f5 0x27bc0004037806e 0x181e30380008df7 0x2381c7030001) (w 0x1a1c00043a7874e 0xb9e1738ea68d0f 0x2388cacb0001 0x1e44000430f861e))))) (q (q (q (q (w 0x1c6641380008e2b 0x238ec9810001 0x26400040398072 0x8de11b80008133) (w 0x204fc09f0001 0xb9400042b7856e 0xa86150800085cb 0x2392c9970001)) (q (w 0x287c0004345868a 0x66e0cd80008e4f 0x2056c0ad0001 0x30140004035806a) (w 0x1cfe6ab80008e5b 0x20cbc1970001 0x361c000429b8536 0x11f623e80008e9b))) (q (q (w 0x2311c6230001 0x5e400045538aa6 0xa96152800082f3 0x21b0c3610001) (w 0x19f400040c7818e 0x19f609e86048003 0x1d561238d5f0819 0x1d6e0ae81570e69)) (q (w 0x623afce1f0bf5 0x22ea3b1c4e509ea 0x2ae439a476d89d6 0x1dee27581768ee7) (w 0x1e1e3bd84eb11d5 0x1e3604087b71141 0x2f046d7821b1105 0x1e343d082cf03c2)))) (q (q (q (w 0x11ac1bd841d00c6 0x642ac862b0c5e 0x6c69281050bb6 0x23642768e0309ba) (w 0x26e42c588550afe 0x7862748587079a 0xdc03180b30f41 0x17ac124845d0416)) (q (w 0x1ba42b289e303ee 0xd8c1668b350b3e 0x21540f085570ede 0x177c08287e70b16) (w 0x26e4692858709da 0x252c00d84dd079a 0x125a059c4e90f0e 0x109400b41e18922))) (q (q (w 0x125e2ef89b88923 0x155e2f582db0639 0x18be09c821b1ad5 0x3d4403813302d9) (w 0x1ba405983a10d1a 0xdec61883b511da 0x230c31788830aae 0xb3c3e2857f11b2)) (q (w 0x1e4a059c58b10aa 0x1e8405984911262 0x18c3c6808500a2 0x17c2f58719083a) (w 0x124626e81e1079a 0x10c257803f17d5 0x1c64450820f024a 0x18be4d28b488aaf)))))) (q (q (q (q (q (w 0xbb61e882ed0625 0x22d2189c3550a49 0x2a9a1aac8c31a36 0xfd41e8c41d00a2) (w 0x17ac08986771142 0x22d4279844311d6 0x2d72292c4ad1186 0x1074098806317e2)) (q (w 0x244c476880708c6 0x149416c8b510f26 0x22d441b80f5095a 0xd54256c4d11186) (w 0x1344221879286ab 0x1a435489988a4b 0x1cdc377869302e6 0x12845a746a993f6))) (q (q (w 0x1e462df8cbc8f0f 0xdec3c8883911b1 0x26b429c890f17ae 0x23b424385490e56) (w 0xffa36fc8cf0dbe 0xed41ad837b0642 0x391a3c8c2cd166a 0x23fc1a1479d81ee)) (q (w 0xa923cec79d113e 0x2abc00c479f8bce 0x1eb627484dd0942 0x60a3d8c2cb0dc5) (w 0x6c60d88341023e 0x202446288b31109 0x13dc462434191a2 0x1f0e1ad8cf48f6f)))) (q (q (q (w 0x22aa3e9c4ed0fb9 0x179c3db47d78b0e 0x11fc28186c68f6f 0x231a3ecc5490a86) (w 0x375462d87fd08da 0x11b62be88bd0652 0x24544e18583118d 0x21e410d82470d5e)) (q (w 0xb2c27588c508da 0x212c031857d117a 0xc404786630f2e 0x59a005c00b1176) (w 0x180c0c4818503aa 0x23142f58009065e 0x14fc005811d09d6 0x316c33788c68017))) (q (q (w 0x22f46d488790436 0x13ac2a541678afa 0x59e4258167065e 0xd742da89b50d4d) (w 0xb8c0ea877288db 0xe3418b831b0ffa 0xca4236893706f6 0x16c4116887902e2)) (q (w 0x18e446288c7059a 0x22f442581670c76 0x1624461800b0afa 0x1624461400b9186) (w 0x11b61688ca682cf 0x14341c682cd15d5 0x22f42d881671096 0x2c45d88c30afa))))) (q (q (q (q (w 0xb3410d89668c07 0x3a041a78bf28ee7 0x2c4461a84fd0b52 0x21e42a885a98c6a) (w 0x231c41284870ee6 0x22ec461857d117a 0x59c42582cd0016 0x230c46286030fae)) (q (w 0x5c2402c5eb0fe7 0x1dcc43c809f0d4a 0x212c461857d117a 0x1614402811f02ce) (w 0x1bb22c2c7f31186 0xb2c1424117822e 0x1e5c0e687dd050b 0x1ff40b3884b03a6))) (q (q (w 0x1fce00588bb0b0a 0x278c2c38d7b1155 0xd6c1658a810dd2 0x21e42be88bd0436) (w 0x1f744618329065e 0x212c0e98797039a 0x20162c287fd02ce 0x2c6a409ccb9118d)) (q (w 0xb6c18c848d0b62 0x212c00588bb029a 0x1ff40e9879702ce 0x201465c88c70b0a) (w 0x15f445e87f3118a 0x363433548159186 0x22f440a88790436 0x212c0e987970afa)))) (q (q (q (w 0x231c2c287fd02ce 0x1fcc46288051972 0x16c4651466b9186 0x1bac3ab848d102b) (w 0x231c335835b076e 0x1fcc46288051972 0x74c3ee87970596 0x22f42c287fd039a)) (q (w 0x2c45d88c30afa 0x230a2c2c1671096 0x351418d466b8fae 0x5343ae837b0d72) (w 0x16c43fe8ca308da 0xca42be88bd0c06 0x59c42580751186 0x19ac00588bb0912))) (q (q (w 0x6546c0873488db 0x1f7427e817f022a 0x1e4454982e10cc6 0x24b418b836f0636) (w 0x1d743a8837b0dde 0x1ff46518ca7029a 0x1e5c30184870b62 0x15f445e866b08da)) (q (w 0x1614425800b1176 0xb34461832902ce 0xca440981671096 0x25cc64b41159186) (w 0x86c00588bb0cd6 0x45443c857d117a 0x59c42582cd1186 0xd3c29d85d6832b))))))))) (q (q (q (q (q (q (q (q (w 0x1b9433582c7090e 0x359c36b89150eae 0x6542d78a4b06f6 0x22ec2be88bd059a) (w 0x21e40b3884b0016 0x230c4638635022a 0x45443c821b0cde 0x212c461857d117a)) (q (w 0x12ca08ac54b02ce 0x6561d88eaf165e 0x2f02163c1290605 0xcbc2c2818700c6) (w 0x212c10d82cd022a 0x59c461857d117a 0x212c10d82cd058e 0x21e4461857d117a))) (q (q (w 0x259454042c782ce 0x1e5c0948309069e 0x46c3428ac7068a 0x45419785850012) (w 0x15f445e884b0436 0x1e5a08dc1671186 0x26d403e87dd050a 0x24bc0c381830c46)) (q (w 0x22ec16383850236 0x45419785850016 0x59c43c88c31096 0xcbc2c285ce8017) (w 0x45400582db1186 0x5c408f809e80fb 0x454197800b00fa 0x183c261400b9186)))) (q (q (q (w 0xcbc00588c505de 0x2e2c288c3022a 0x7b4535407d8bce 0x46e3db800a822b) (w 0x2e7443c837b0535 0x2cfa0b3c00b06ea 0x22ac3cb82cb00ea 0x178c39a89b90122)) (q (w 0xbdc38e81f7041e 0x5c6005811f05fa 0x1e5c54082cb0e0d 0x60c0c281d300c6) (w 0x24bc0b8834f023e 0xa163fe81f7041e 0x60c0ea84d31175 0x24bc39a80910f2e))) (q (q (w 0x24600588ab0ffa 0x24401b8611160d 0x1cfc17c89b903da 0x2c0b882850c2e) (w 0x16b2048c7fd023e 0xdc14781718c22 0x81c30b82f905da 0xa144978184850b)) (q (w 0x212c33480f30daa 0x59c048c11f0122 0x1f620b3c34f01e7 0x1ddc22885ef18aa) (w 0x231427584e31176 0x22fc3ee85b51cf2 0x22ac00584b9111a 0x3cc08d811f1372))))) (q (q (q (q (w 0x178c16e826f052a 0x59c17e82f70416 0x246412811f0122 0x612079c1191371) (w 0xcd40c4411b866a 0x46e08d8af30376 0x8342b282910085 0x18cc627811a8087)) (q (w 0x1904275863c8237 0x2cd457786e482cf 0x13dc46787e706b6 0x2154476823509d6) (w 0x46c2f488c311b2 0x95c1e085df0086 0x15fc23583f108d2 0x162c1e6841d0b0e))) (q (q (w 0x176c2508d4d044a 0x5c417d420d8036 0x10c106820f006e 0x10941f882570782) (w 0x89420e85df0bc6 0x5c61e68d4d0036 0x21543f38b250281 0x7dc2f388d91106)) (q (w 0x13cc22580350aca 0x162c2ef872509ea 0x17c251800f0b0e 0x15fc25081710802) (w 0x6c11283cd083a 0x27a4468420d9a9a 0x1b9448785eb118a 0xe841bd803d0762)))) (q (q (q (w 0x1e2419a81e5063a 0x1594108828101b2 0x13a42258181030a 0x178c25584f509e6) (w 0x17c41983d90b0e 0x1284200805900ba 0x8941e6841d0afe 0x3c106844d0036)) (q (w 0x177c6a684a302e2 0x110c27d40598b16 0x5c62c3823481b3 0x5c2106c2c11b9d) (w 0x54403042118bd2 0x359c12188830426 0x1ba41bd891513c6 0x23e454086330dca))) (q (q (w 0x176c1e182cf02ce 0x16c42838a2082cf 0x95c08d88ec84af 0x1e8416781670086) (w 0x2c42a88cf11b2 0x15940fb84a10bd2 0x10e2ed84ab0bbe 0x23643d082cf04ad)) (q (w 0x46e0058855119e 0x10c4ec803d0bd2 0x10e25085df0aca 0x23b4319837b19ed) (w 0x1d743a886ef15de 0x23643d082cf0bae 0x17a40058855119e 0x124c23180430b3e)))))) (q (q (q (q (q (w 0x10542fd846508ce 0xf3410885870afe 0x11d411284a10bb6 0x128c00d8059020a) (w 0xc0a021c58b1a9a 0x220c403821b027a 0x18cc627837b1aa2 0x2c0cd811b11da)) (q (w 0x21543d082cf11b2 0x18ac12b88ec82cf 0x2c23a81670c86 0x1e8416788d9119e) (w 0x179c01a416790aa 0x8b443c4211805e 0x22f446383210b62 0x84610880911096))) (q (q (w 0x1ba40fb821b166d 0x33dc2b28879059a 0x1834627884b0f2e 0x190c0cd802f090a) (w 0x844315863306f6 0x124c231857f02ce 0x110c2c3800f08ca 0x164082858b0086)) (q (w 0x176c2ef84a30942 0x3e6a683cd0036 0x13a45cd8b4d0031 0x59404283cd09ba) (w 0x10e00786b11a9a 0x36202cc4931699 0x132c20e85fb09a2 0x2140a983f50c96)))) (q (q (q (w 0x3c2f484b8820b 0x17ec0b84167879a 0x59c1e684b908c2 0x17ec11a4171801e) (w 0x8ec133883c8337 0xd6c050421194b2 0x1cc434c8757041a 0x237c28485450e6e)) (q (w 0x377c10880608143 0x23b42fa80a1100e 0x119423387a10236 0x1144249846314ee) (w 0x1f9c42a819b085a 0x5c42c388cf11b2 0x12e40b4800508ea 0x2142bf89b901ea))) (q (q (w 0x10c08281670016 0x3cc3588d4d02ca 0x10e2c583cd001e 0x10742c383f10335) (w 0x59404281670086 0x1ac41e684b91a9a 0x13ac25e400f801e 0x18625e8b008087)) (q (w 0x228202ec05d14d9 0x2162a683db0226 0x233a050c3990c59 0x44469240f389da) (w 0x4460408058820b 0x23b208dc4f70469 0x95c644837b15c6 0xb343d0848d1c7a))))) (q (q (q (q (w 0x106442a88d90f1a 0x190c2c5857f0836 0x192427684f7119e 0x172468d88c3020a) (w 0xd5a082c3cd0236 0x7bc24f41678582 0x1a44376835b166a 0x1f9c03180fd02ea)) (q (w 0x5c600787c5020a 0x220c1a7813914a1 0x21416886830aa6 0x127c0438093040e) (w 0x18c00787c510aa 0x6845f1824a810b 0x45c0f785ff091a 0x199c2bd4093859a))) (q (q (w 0x1adc09b87330343 0xea4124893f01f6 0x237c44f855303ee 0x84607082cd0f8a) (w 0x1ccc5028c770341 0x2cd437486ed0d1a 0x22840708211069e 0x24c3d0808d0102)) (q (w 0x18c46f889f010a 0x3c3e281050fce 0x345c476408582e2 0x3a4672819a811b) (w 0x346c25083cd0e32 0x220a049c0851186 0x5945e28b4706aa 0x346c25080310126)))) (q (q (q (w 0x1f1420180851186 0x2cc4754085801e 0x1eb4007806309d6 0x14c3d08085119e) (w 0xc40b2808100a2 0x34c42f582fa80a3 0x12440b240538aca 0x177c20c80530066)) (q (w 0x13ac4dc88eb0bc6 0x233c1e6805109d2 0x13ac11a4051810a 0xf34028871900a7) (w 0x15ea028c085119e 0x378c502866701ee 0x2064db86890e56 0x592042c3550989))) (q (q (w 0x346c33b80938226 0x5c1f885568167 0x13740f0841d09d6 0x208a074c051079a) (w 0x3a3a082c6ed0e6e 0x90c6a888830426 0x141c4f188ed0282 0x2cd45f788070dd2)) (q (w 0x215446c82cd1bfa 0x7dc103834f0afe 0x1cfc17b852f1186 0x6c2f184a10956) (w 0x3a4467800f0f8a 0x23b46eb894882e3 0x2fbc2848507100e 0xb6c39382f7069e))))))) (q (q (q (q (q (q (w 0x152424183e28337 0x13fc48a8733113a 0x2cd45f786e50dda 0x5020d0c21b059a) (w 0xd3c17e81f70fda 0x86c5fb806b0342 0x68609c82cd1d46 0x220c0d0857f11b1)) (q (w 0x233c16688df0336 0x66e00787c501d2 0x1684096868d04d1 0x1dbc5f78a450dd2) (w 0x17ec47583631392 0x1f9c45087a100b2 0x172409281130bfe 0x227c1e6819b01ea))) (q (q (w 0x3a4467805111be 0x66e166800f0f8a 0x257c0948c2f100d 0x220c256821b0996) (w 0xfd42bf8bc511b2 0x66c4618d1b0166 0x3c3e28403059a 0x162c42a417182e2)) (q (w 0x1dbc3f3417182e2 0x23ac69882fb0b92 0x220c62786408337 0xf64234846b1d46) (w 0x190c614808c8343 0x11743d084930a4a 0x1cdc39586b9125a 0x233c46c84750a92)))) (q (q (q (w 0x84602c88a0811b 0x165c4414225894a 0x11743d08225061e 0x150c39b86db0d72) (w 0x18c40d084728497 0x354435685c5018a 0x92c27e8509100e 0x35fc4768649119e)) (q (w 0x192404640c5919e 0x346c461857f079a 0x29da046c00f0f8a 0x4e404040c5818a) (w 0x227c441821b07ca 0x2063e2885511be 0x1a341a180f70365 0x1ba427f8d530846))) (q (q (w 0x27242d08bef08f6 0xb343b78363031e 0x23406287630fce 0x227c1e6801b11d6) (w 0x162c42a805111be 0x82c10781f711b2 0x233c00787c50abe 0xbcc68d88c301d2)) (q (w 0x79a046c57f02e2 0x17d401c861f044a 0x201c4768d511bae 0x26b446785090a0e) (w 0x359435f403989ee 0x1cdc1a9835f0d72 0xe42a1879d17de 0x13dc3f38081059a))))) (q (q (q (q (w 0xbcc68d88c3011a 0x7dc107820b0abe 0x3c3e283cd0036 0x233c0b8805111be) (w 0x23642c5885501d2 0x49410840398afe 0x18444d682fb0aa6 0x112c63d87a10336)) (q (w 0x13f45f740818b3e 0x1f9c53b83631852 0x282046c8eb119e 0x18741b683710b8a) (w 0x23b404685c90ec6 0x233c46c86431afe 0x1592046c855059a 0x215416d8081092e))) (q (q (w 0xe41e68051119e 0x1e82050c0e90b16 0x44c2ff88a100b2 0x26b405080f5024a) (w 0xb6c0408b19011a 0x215402883cd0036 0x1f1401c857f0b16 0xcdc07488cf001e)) (q (w 0xe62c58171001e 0xfd45e280851105 0xe446184a10166 0xe600787c50806) (w 0xe402cc053119d 0x21611a80388103 0x23fc502408d89ee 0x1f9c2c587c510aa)))) (q (q (q (w 0x2860078081011a 0x378c34886930209 0x68c01382ea818b 0x1a5a013c695132a) (w 0x1a2c0ba8023003e 0x33e40e5818b004e 0x220c6eb8a590742 0x237c44f835b018a)) (q (w 0xe402780ff003a 0x141427e800f0f8a 0x17d4284880709fe 0x204050850711da) (w 0x7e04288f7010a 0x13dc1f682e70ac5 0x7c4618d1b135a 0x14400783cd003a))) (q (q (w 0x5b200ec0850072 0xb3c09485d51676 0x1e8426585b100e2 0x124c23188d910aa) (w 0x10742bf858b08ea 0x26b43c383ed11da 0x1f141e68d1b01ea 0x7e0428051001e)) (q (w 0x17d452c80c51105 0x1424283880711da 0x227c1ec846b09ce 0x174a013c0fd11be) (w 0x2942d781a902ce 0x113c4038671159a 0x199c6a084230d8e 0x26543ab873714f6)))))) (q (q (q (q (q (w 0x1a2c34786930d2a 0x21542ff816f0f42 0x180446f889f0b16 0x32ac01380fd003a) (w 0x37d44d684f70fce 0x7c461804f11b2 0x1f1401c8081010a 0x1460948027801e)) (q (w 0x2cd40f7813704c9 0x3f41ad816f02ea 0x227c201808d0fce 0x3c3e2801d0072) (w 0x1a24372801f1186 0x162c19c831680e3 0x72c27184f7126a 0x17d452c83a119f2))) (q (q (w 0x1440428039009e 0x4cc40381391106 0x1f1400f88c3004e 0x255c3764051801e) (w 0x2362d883511702 0x194402888ed0a0e 0x9c09b812d0b96 0x237c44f8071125a)) (q (w 0x13c46c8081003a 0x21401c801f1186 0x108a013c00f0f8a 0x201c6f3843711ea) (w 0x7441586550266 0xe402788d91326 0x1f1446f889f010a 0x20400f88c3001e)))) (q (q (q (w 0x13f425b802709fa 0x14600f88c3004e 0x1442888e89100d 0x24b446f808d11da) (w 0x7441586510caa 0x23644878993113e 0x13f40428039009e 0x20400f88c3004e)) (q (w 0x13f44e2800f0f8a 0x1b9a00ec081004e 0xdec1cd83b106b6 0xbc42a880f19d2) (w 0x250c0e981b0803f 0x1e2c1ad87af1092 0x383c1d886591ae2 0x210c00f863710b2))) (q (q (w 0xbc42a857d109e 0x9e19183a6803f 0x13e674837b19de 0x13c42c87451c65) (w 0x21542be884f101e 0x2122027c509005e 0x13c421859d0b0e 0x13e01788550fe2)) (q (w 0x215467484f30be1 0x212c1d0860105ae 0xffc3938c9280a3 0x206290828c80e3) (w 0x2122042c20b05f5 0x2361ce884d1cfe 0x212c72b83ed0721 0x2342f3885707fa))))) (q (q (q (q (w 0x304c2718018811b 0x395a050c4a109e6 0x31668180a58a6a 0x210c42686a90fa1) (w 0x11540b084eb09ee 0x31405284c70252 0x211442880a11092 0x28604688550942)) (q (w 0x121c052c9411c21 0x21542be884f0a1a 0x212405087f1011a 0x31629585fa8143) (w 0x213405088590c6a 0x23442a84a109d6 0x3a604686528143 0x188406340a18142))) (q (q (w 0x1fc474a833306f2 0x6ec0bd83471086 0x15cc0ce831109da 0x18e43d584ef037e) (w 0x11e429181f118b6 0x1eb442b84a110b2 0x21540508047109a 0x182c3f840ff811a)) (q (w 0x213c5b788431166 0x131c09480ff0afa 0x213427685a50942 0x2840468855008e) (w 0x284023884d0102 0x2122023c08d10aa 0x1de439d85870fc6 0x11c425884319b6)))) (q (q (q (w 0x21542be884f0b62 0xdec0384081811a 0xc8c3bf86ef0762 0x1c616d808d10aa) (w 0x3264649842f0369 0x1c430d837b07fe 0x180419182db09da 0x21542be884f0b62)) (q (w 0x1c604085eb011a 0x180403884ed0b49 0x21241ee8ca480e3 0x110437489d10b0e) (w 0x23442a857d109e 0x2063c580471096 0x1f440ea81d70f5e 0x160c3d740a189da))) (q (q (w 0x2842ac84950102 0x18e427687d1051a 0x23442a807110b2 0x1c604688550ef6) (w 0x2863c58a350511 0x8dc42183850b79 0x16945ef860b10b2 0xf7405081dd0fa2)) (q (w 0x21542be884f1092 0x11c4258133011a 0x4f43e140a190ae 0xe345e340ff870a) (w 0x19f442141059512 0x11c42580010652 0x6046885518b6 0xa342ac84950101)))))))) (q (q (q (q (q (q (w 0x216400087af0c72 0x11c42585a5020a 0x23442a84ed0fa2 0x1c43f884eb10ae) (w 0x1ebc2c380a08103 0x212c08288590002 0x215c0468855008e 0x13ac27685a50102)) (q (w 0x1742000c0710fe2 0x2de43ab859f1656 0x87c3758bf31956 0xccc00f83730272) (w 0x21440288d511086 0x16bc674837b108a 0x5465c8b11101e 0x212c0b4808d10aa))) (q (q (w 0x7e000884d008e 0x1fc402789511a81 0x54023884b003e 0x23442a8001109a) (w 0x3bc43a855c803f 0x17d40e180c301e2 0xca45888e5708e2 0x33a41cd8cb91286)) (q (w 0x2154000884d002a 0x3a0c66e404f811a 0x1d5c02781d30f16 0xec409487f10dd6) (w 0x210c1ad87c301fe 0x7c3d783291286 0x67c023884b1972 0x2c442d78ce906f6)))) (q (q (q (w 0x2154000884d002a 0x30dc427401f811a 0x299c04688550afa 0x2164000884d008e) (w 0x213400a8c6f003e 0x604688550002 0x1f442f880ff0fe1 0x11c42584f709e6)) (q (w 0x334c4b7401f8002 0x427e87f10266 0x23442a857d109e 0x11c42580e91092) (w 0x273442c8051009f 0x23442a857d109e 0x3a4424800109fa 0x1462028c0471096))) (q (q (w 0x20d46d4884d0c6a 0x15f442780510f5e 0x11c425808d10aa 0x3172028c0e91092) (w 0x427e88590c6e 0x11c42580e91092 0x23442a857d109e 0x7c177407180a2)) (q (w 0x23442a80710c6a 0x213200fc0511086 0x4e4027822919a6 0x144421801f0f5e) (w 0x15f442780e91092 0x11c425808d10aa 0x3ab200fc00109fa 0x2a4c3bc871f0b0e))))) (q (q (q (q (w 0x11c425857d109e 0x23442a800109fa 0x2134000852710b2 0x23442a801f002a) (w 0x9bc10584208003 0x5619185c70b4e 0x33a00fc51b1739 0x1bfc1d840478afa)) (q (w 0x14607a82fa809f 0x9b2038c1390ac1 0x13ac36f408183a6 0x230c0a688830252) (w 0x10d442f408d829e 0x123c20f85fd0402 0x1a7418a40a185b6 0x13e73c804e8187))) (q (q (w 0x2067c5e70f89 0x4d432240e98d76 0x17041d240ef8256 0x15f40d388bc8257) (w 0x1b459385b2826b 0x1ccc0ba816f0866 0x121c2a841678d22 0x20942c388ab0b52)) (q (w 0x1f5a0b6c001059a 0x41668c89090e 0x5c62be88bd0b62 0x5b60b8816d118d) (w 0x5d42b48e210d1d 0xb3403b8a2d151a 0x5b60b6876c82e3 0x1dc6ce85e517f5)))) (q (q (q (w 0x1eec2c388ab090e 0x231c16685ed0016 0x15f445e821b026a 0x22ec0b688790002) (w 0x13e41bb413589d6 0x97413385f70032 0x1c8c70f8ce90a3e 0x186a0b6c6350afa)) (q (w 0x162409a417b88be 0x62e0e98e52826b 0xbda0cdc2070001 0x7b417c419d8bc6) (w 0x54c450410b8216 0x67426441a18292 0x1560a9818500aa 0x5920cec5890001))) (q (q (w 0xce64581890066 0x2802041c0830001 0x52415d41a38436 0x35c443e41498afa) (w 0x6ce00788768363 0x13f42838d490015 0x1e62798078836b 0x2bdc2ea843b0771)) (q (w 0x16c4069838b0756 0x169c11580c2837f 0xb6c08185fd0062 0x32b2018c205063e) (w 0x179c23e40c389ea 0x7dc6e382448207 0x72e16d867f0a5e 0x1f720ebc3210d4d)))))) (q (q (q (w 0x13ac40441dd805e 0xffc1bd80d283cf 0x284018880b086a 0x10d41ff40318fde) (w 0xd3c1da85fd06f6 0xc40008ec1059a 0x1d8437780991002 0xc616d85ef0ed6)) (q (w 0x3d43498bbd0d4d 0x121c0b8828b1666 0x16c416685870ff6 0x6742be88011016) (w 0x1fbc0188807074e 0x1bc423d83e68063 0x96c34f820d053e 0x9e403381bf03fe))) (w 0x2a3c12182470046 0x1d5c3b089a50d72 0x1bbc1da833b0ece 0x19e16685ef0ed6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1376296),(1,421967749017621098016838501415330152333316),(2,548888),(3,19949194611137382822494212),(5,117658012811350),(6,1148522920622260345),(7,1646745),(9,175930383761463),(10,76473745406944149534588980),(11,136354543026296),(12,14631420108),(13,163),(14,16644644984),(15,175929981124653),(16,153933305790469),(18,56831149705197096495709606144756613136),(19,9408979025199075967028),(20,1333091880732368901),(23,16979533911),(24,5131981999558105253002851859546137),(25,6789145001034830217362),(26,138548733771828),(27,129757539770420),(28,136352931708980),(29,1033125766064871882756),(30,17047003262),(31,16913375373),(32,14429757573),(33,139102583201888),(34,3579091736498683846664),(35,1121520016971981000),(36,12102523318769606000644),(37,1261048030455603207),(38,139654956302432),(39,122113314269300150638051357),(40,846774597486805013),(41,136354542321717),(42,64986699608804486940778548),(44,136347495694389),(46,896320791733747847),(47,936859236566360199),(48,123159664599136),(51,11327987028695848071308935343921506918120152088601),(56,4685936913317500477465),(60,16980230279),(61,9334737104521325355032),(62,117658012852310),(64,554657590384801166672232849543),(65,84121834545192),(66,846774598091571252),(68,9187307311654644162705),(70,76473708391842318763622473),(72,963871485595402292),(73,81922609938484),(75,55616491349508640773226512),(76,15503646772),(77,13909308950172276285465),(79,828762946817654836),(81,572013781216206870),(82,4685936918816468107295),(83,4685909891718528180241),(86,828762947891413044),(89,118210989965364),(90,1002768004262419296854588153862),(91,4686017988557764223005),(94,1121500773101920308),(96,6862963503626974257287),(97,1008926177124130912),(98,1153061709319692498),(99,77380661366792628775059508),(102,53332421566534),(103,136349643415576),(104,1585320401457242185),(105,227057674805310),(108,1135030266031120540),(109,1751958533391704108),(114,623989487578775872821441773716),(116,103366374359080),(117,1040451924875559059),(118,436893145997950996),(119,14351864157159685283844),(120,116010960257179),(121,136349978919008),(124,9187491968584946090036),(127,391843407708020765),(129,138546585698328),(130,69824827326495),(131,16980230240),(133,828752501658509364),(135,968361341596360756),(136,932355636938809479),(137,10000425012),(138,5866771763054439981108),(139,21542739985),(141,136349978918965),(143,10268876852),(145,5866753748655930482821),(146,10000310324),(147,5756068780064155664437),(149,77077839584536372819968158),(154,139104932773974),(160,1333122118241820708),(161,212945636025492529259076435972),(163,563003284634542109),(164,1121514518138265747),(178,9798992004),(179,8701468188776658315400228334936084),(182,9408979025199545704501),(184,3800466168482948653076),(187,138555177050236),(188,6789090952890425581620),(189,572017633063993406),(197,67103020796429785594249361),(198,1153061709051338971),(199,563003285104361501),(202,53171695959886790715772456505453125661),(203,828746453270700084),(204,4685689184548448026632),(205,11073388584),(206,2039848),(208,9150553418602596302968),(209,255039829302720546188015509512),(211,69825901027369),(213,29059702832),(215,314473343895699096475334410265),(216,69519949814694492651462710),(217,100065826373686),(218,6752197451547725799519),(219,711652309847171095),(220,1148544363515273416),(222,7140101458947501082170802961588244),(229,49185168260543980945682677370357882888),(232,8523620383),(235,9371770232298968088628),(237,812110731250258845107149127684),(238,1139528363938881564),(239,176480139927607),(240,123709689569481),(243,123705662341150),(244,1819630178432155703),(245,140202162643094),(246,12013690932),(247,21475328017),(249,138555176222792),(250,1697926884883038256),(254,1315075283132653581),(256,95119098552372),(258,92919806599220),(263,11074052148),(273,463910897484767239),(275,196819493969961),(278,572017632728244265),(279,968389374981496855),(282,138555109081141),(283,1148554809278128180),(284,210021687222375),(285,1035927981531660455),(286,1035923583082487942),(288,8301967165713808564359),(294,1035941177416278183),(297,207264854622246),(300,170978219360297),(301,311992928758686608703401328670),(303,68723436609558),(304,463909248687333417),(305,1720444883556900943),(309,1013428127752880263),(311,102266259734690),(313,11807303344999421419545),(315,463924094242054217),(317,1315111018065862660),(319,7181353014),(323,4464503919141158461465),(325,495449290224156713),(331,1396185707164606511),(334,196834057052207),(336,81922609283096),(337,1121500773102043188),(338,1134989028707237940),(339,1720444883556851799),(341,105016045478050),(342,29319661219451688064376857),(347,824247802922213428),(348,68726724886557),(349,1035946125218201747),(351,563003284634714141),(361,1139528366891671624),(364,9408956492909435781240),(365,12282388532),(366,12550823988),(367,68177841971287),(370,1139508573870653492),(372,1040449725516685447),(375,140754199715892),(376,136354542321692),(378,13208364209364797939719),(380,828760198978109492),(381,846774597487591476),(382,846777896022474804),(390,3579060207451390656543),(393,1842040974185308206),(399,101717107875892),(400,101717107744820),(401,136901614297140),(405,101716168220724),(406,572013784034836511),(407,136901614051380),(409,833265997897203765),(415,1116976830227726456),(416,9297717512285737893918),(418,846777894948618292),(420,716156463525970052),(421,118210788794515),(422,572013783833567273),(428,15237582615368918556697),(432,6789117975588439728180),(434,1153061707776221399),(436,208915598254109),(437,307041168527758110209454997532),(438,851275997957562420),(440,103915459944500),(441,139100905906228),(447,32040297639329678275895302),(448,138551887462453),(455,138555177050165),(458,10330568524685056909337),(460,1148522920622260386),(467,77078356174431381487894580),(470,3209981195945246973981),(471,544958096578084881),(473,631424986385772028161695146137),(476,4575283464424686731308),(477,9187302805305969246343),(478,99135717629532080812924953),(479,738676660283441285),(482,77380661294707545067479190),(484,123709756727446),(487,144295842390971137499199812168315419279364),(488,7933036810931808010375),(489,7563903741933061734533),(490,7932946729590055813172),(495,12617996332615961337863),(498,463918594066161671),(500,262474119257666047147497807878),(501,252565762797351157964002607108),(503,3578997139463481761797),(505,108210888628097959395442760),(515,7933045821429597528223),(516,1491011),(519,968375087236694163),(520,968384434159239220),(521,29319661187924842210730009),(523,14429618309),(527,846777897297674292),(529,15053020595190753755202),(531,4685909895568496910398),(532,1040441469917642804),(533,932334193106534532),(535,138551150108828),(536,138553900974133),(537,193520556679241),(538,118209782145156),(540,122609976516767),(542,1121496923536261172),(543,123324010841229073163264048),(544,175930249289745),(547,855785096552194183),(551,37480722203628425615786028),(553,196819494248527),(555,1612482187558133839),(556,138551887863880),(557,572004986734059568),(567,1396149423549374486),(572,1148541614467727495),(578,1139537163924217958),(590,123159329702032),(595,69826370830391),(596,122060220391571),(602,7748727289405614060789395989651518),(604,115461875507252),(605,8523395679379461972100),(607,6715326464904091328566),(608,945851176566060885467527635054),(615,118210654576692),(618,123707272380444),(619,999917325649092740),(620,138555176222816),(621,2150116177182228783602249391816713),(623,4685968444011242053657),(624,138555175993397),(632,8120967248),(649,1035949974515990728),(650,436889298781020182),(654,8227639700282168025113),(660,328795760898547732),(661,9445881522746920943823),(663,828760199582089268),(664,76170813038785297184989271),(670,76169374120717993496444980),(672,1585336894333050953),(677,138552827101237),(679,138549068734494),(682,1540284404982276118),(694,4612014803742120681494),(695,3800466176181677580310),(698,436900846270644241),(699,711652308236558360),(700,77380661294731186580938902),(701,7139670653093377691281150787502084),(712,968387732626989209),(713,118211594543127),(716,623971955755936409499168309278),(717,89471283784231328468238340),(718,436896997510144031),(721,1441220604396380189),(723,1139514621251829812),(725,175930249388061),(732,210015244632123),(737,1029998151913128534421014781974),(740,10537312308),(741,15089828501747556081668),(748,381133864703174556804201245064295560175634),(764,16980328654),(765,2072782),(766,846777896961876020),(767,436871705521192977),(770,562980193548099606),(771,9372062966272733208628),(772,9445881521098660233415),(777,3800421132487614472212),(779,1022418281489924148),(788,77076658808251026444042385),(791,1860043275650916393),(803,4685909874125201203225),(806,55616233072508736563707913),(807,207266465456159),(808,1823994134176776196),(810,1842008532686258180),(811,1139542110049198132),(812,4685936918815998140441),(813,3800421130838347137049),(814,38387195238940657974698025),(815,176478864670768),(816,828762948361232436),(818,202317320953929),(819,23623114829),(822,170982581788734),(825,828760198978150452),(826,3318031),(827,118210989957172),(828,3481873),(829,9298280511169976664088),(831,828762947757178932),(832,1121496923536334900),(835,140754199961652),(838,3449113),(840,3514649),(841,3547417),(844,3547421),(845,896305396288897076),(848,3252517),(850,100615582687284),(853,1002816059322052934992117514246),(857,1657368647431487533),(858,3481897),(860,3547433),(862,792313664997628419433094897693),(863,1783483730447679532),(864,14499618272979467206722),(865,1819512527466643500),(866,55617007907890002828402740),(867,14942340130748496445506),(869,131406069620886),(871,9445881507353287975065),(872,3547445),(873,163286000001062),(877,3547447),(878,127008492937417),(880,14906410421715883900957),(881,4685936895723636596744),(883,631425893781113015585282998324),(887,3547457),(889,77078171409736024206540852),(890,54500498002788620685794447235452813378),(891,3318085),(892,42540468493656437207741907895025860660),(893,84631596599089313817501704),(894,933473892937211090795355119624),(895,1819524075560099884),(896,3318087),(897,6789203543979815575604),(900,3481929),(901,3514697),(903,14942159953224739758086),(904,846777896962039860),(905,828750302635253896),(906,945859288190058548),(907,900800198816596040),(908,13154541620),(909,108207052178234428816678950),(911,3449175),(912,66525352976425),(915,101167016222772),(916,1040455223410835663),(918,1130504672546816052),(921,3514721),(924,436889297707237384),(926,3481959),(927,950360687451996212),(931,572010482547023901),(932,7637744768020833730696),(934,100616321048628),(937,572013781551865897),(938,54504352009753514187713982967000145928),(939,3481969),(940,68726724984873),(941,7896030709700805820502),(943,140754603188414),(945,1687709),(946,9187302795410767290516),(952,14094213268),(953,56628540153887),(954,633902377326298265033976938658),(955,14631420101),(957,16711950460),(961,725163654659670032),(963,140202162643145),(969,1117012568181407864),(975,1134989028707213364),(981,140202833797270),(982,15101255881),(984,4685936895723166638088),(986,1148557009174143198),(993,279253417023741974),(998,1396172513025007638),(999,9150409303414520447096),(1001,123709420126236),(1010,1639378441399312428),(1020,435607954788769882470789233889333920063494),(1030,1265559328744988697),(1032,12618036865012607426579),(1034,1657394488773574697),(1037,77076953830054865602134148),(1038,69824827285535),(1039,11990775497364351410180),(1046,9187302795410364612756),(1055,1148554806526181472),(1065,1333088032240345093),(1071,77075810226508334890238102),(1088,1387137825308483604),(1099,13208765033581937877033),(1102,1396163716931960851),(1104,1116972980930379896),(1120,59847953106111429574983815),(1126,886420685468218481171663208511),(1138,202317522141229),(1145,1540287703718486089),(1147,139104864895004),(1150,2892057),(1153,13503584176538181550119),(1154,900819991636017215),(1156,31133418915280303409061913),(1157,12618009843414641926169),(1158,1148536116574019782),(1159,3383639),(1162,3383607),(1163,2287643984011888607240),(1164,279253415144636436),(1166,3416445),(1167,210015244574782),(1169,725163659088871452),(1170,3468379728163981434902),(1173,1148536116573626521),(1174,3383679),(1181,1148548761762881695),(1183,1771072098453726347272),(1187,9408668240539762811030),(1188,9408668240540568117398),(1190,83570937364504),(1191,463924093772177430),(1193,176478126587984),(1197,176480139853879),(1201,9297870650066969813079),(1208,4464440867097980248089),(1211,1139532765945471138),(1213,226505905651785),(1214,262470492037476332793191841836),(1218,7933005284632488460420),(1220,21476401200),(1223,53332622688273),(1224,436900846270660656),(1226,3416373),(1228,53174799168548895017744276937077080070),(1231,725165861937872926),(1233,29319919473868719998050326),(1234,3383655),(1235,572013781551865904),(1237,227055460081686),(1238,139104865599608),(1240,4685909891718998056985),(1241,7933045760948068229145),(1243,227052842434582),(1245,14899929238),(1246,1121498015665127448),(1247,138548666081304),(1253,69824827088918),(1254,572013783833829449),(1255,175930383663135),(1256,3449161),(1257,2892105),(1258,436893149219569672),(1259,3579091732649990471688),(1260,1153061709319880926),(1262,572008833883758630),(1263,2150190453584585897409895756611588),(1265,3449129),(1267,122060220710935),(1269,175930383720496),(1273,3800421130838347161622),(1274,9150296695275450998807),(1276,53332622688316),(1277,23623114825),(1278,1148555905367113890),(1279,436900846270644265),(1281,3578997151558109806600),(1282,1261030437598470149),(1283,153941761531912),(1286,572010484828921881),(1287,1477234008990990344),(1292,1477234008990990404),(1293,871606505633623524486425272349),(1297,59380138115120),(1299,175930383761439),(1301,2951807853050911178760),(1303,109960827248721),(1307,436893145997934600),(1309,4685720713594532995080),(1311,1261038134985170951),(1312,139654889193525),(1316,1396163716931960863),(1317,1153061709319880894),(1318,14647043593583743614985),(1321,2693494877130267500566),(1322,1261048030589820950),(1324,9408965508355497320607),(1326,138550679355445),(1327,1747425245675167748),(1328,3579091736498750930966),(1329,7379409246058533036055),(1330,69825498415135),(1335,21542740048),(1336,62870046267194771252543621),(1337,16979329052),(1343,175926021685265),(1344,175925887311889),(1347,14430011540),(1350,2693440830086247030804),(1351,10920801280799883444249),(1352,1477220814649696264),(1353,210015244574814),(1354,572008833883758614),(1355,4685968442363652587568),(1357,29058629673),(1358,1144031963700273247),(1359,631419243840446821342454792354),(1361,110628150043578852197384247),(1366,60150848751903525773131908),(1368,196825936879654),(1371,1819630178432172085),(1379,828750302635278469),(1390,69827108986921),(1402,4685936917165053018153),(1403,1657394489109307440),(1406,828762948696850495),(1408,138553498476640),(1409,684626311486185496),(1412,123625283020393905364606980),(1413,1135007172124975158),(1414,1135033560404377661),(1415,1135017067729715261),(1416,1148557009912447198),(1418,69824827228191),(1424,436893149219553288),(1427,14647012062339038109700),(1428,1720444883154198590),(1429,15053020599039849799746),(1431,175924880678941),(1434,21475328041),(1436,572013784035213392),(1438,1396149973036507155),(1440,193522570109019),(1441,122060220457095),(1448,9150589481488032718968),(1449,11437553330685045162015),(1459,9150553421901131186296),(1460,210015244132399),(1462,9445881522747390484639),(1463,69823015346198),(1466,9298127387684947132540),(1467,53331213467656),(1471,9298163434072474353694),(1475,9408974489713611079710),(1478,19949194611138482535448580),(1479,108312969494662),(1480,3800466176182147686431),(1481,77078319285482020820205758),(1483,66522131382292),(1486,8120680508),(1488,7932955736241568268447),(1491,1720444883154100286),(1493,9298167939327006572692),(1494,572013781686124585),(1498,14906410421715883859997),(1501,238052791263291),(1503,1445681871416770568),(1505,1144037465621381278),(1506,968389382095954055),(1508,122060220711062),(1509,37782953658532082238308398),(1510,207266465505374),(1519,31133049917337438513209366),(1523,122408425186410819356295234),(1524,119688342092277903713206338),(1526,8228216240753963761694),(1531,1771072099553237975048),(1533,29319919473858824393400328),(1534,1008921229187940551),(1548,27649359920),(1549,66526963810377),(1551,3800308532600855928854),(1552,3800277003554703794198),(1554,3800308532600855928840),(1556,9445881521098660233422),(1557,9445881522747927675086),(1560,69825901084720),(1565,1144052860529148088),(1566,572017632124207135),(1571,170427993546777),(1573,170431214968879),(1576,140202431144134),(1579,828750302635163781),(1580,139104932864184),(1581,140204444491960),(1587,7932928714642126086279),(1589,31133418946813199999639560),(1592,999917328870596761),(1595,1261055727171215367),(1598,8486470657789723353222),(1599,8486470663288422318214),(1600,1319590975911280644),(1602,828749752879423623),(1604,60479649742896),(1605,828750302635262087),(1607,207264452108319),(1608,1585320400987488287),(1611,1657385142522028080),(1613,49185168260547003370952711881441484836),(1616,227054990180374),(1617,202317522141225),(1620,118210789040263),(1621,53332421566486),(1622,1008926177124515936),(1624,137454457340082),(1627,77380661294709194334920854),(1628,140204713124024),(1630,9408956501156377116862),(1637,140202162249881),(1641,3800466180030908145686),(1645,210015244632119),(1650,118211594543254),(1651,314468810091802611547632033836),(1652,1148557009912316094),(1653,14094540948),(1656,1148544913002610895),(1658,34088887443478),(1659,175926021529617),(1661,122060489285767),(1665,14899929286),(1666,122060220809351),(1668,170434436251703),(1671,999917328669073543),(1672,14899929223),(1674,1720444883154165815),(1677,14430052500),(1678,8191322758109539254407),(1680,176477455179807),(1686,9445881507353287975057),(1687,2695489),(1690,1261030437329993745),(1691,23624147041),(1692,66522131365896),(1697,69521425950599287018160262),(1700,122060220588185),(1701,828762947891413139),(1704,1148522919883980959),(1709,32989040074774),(1715,1396172513494884393),(1716,28790497353),(1718,12101528030949210136644),(1720,572013784035156041),(1721,1819512527802261548),(1724,1540282755446136851),(1727,69825901371479),(1735,1035886744006369328),(1737,188029843726358),(1738,828750302635261975),(1740,1860043277261791305),(1741,1445712111543705673),(1745,309517049676330112222436499502),(1746,170437120548902),(1747,1540287703248461831),(1748,140754199961753),(1754,10920801280799883427865),(1755,716156463525953590),(1756,828762947890700311),(1757,572023680042197033),(1761,39715351877986009869311789911239737490),(1763,860288145685758111),(1768,8264965591174996852832),(1770,8301863596116719902868),(1775,9150301217023463555192),(1776,9150598490336890331256),(1778,9150598493085333971064),(1779,9408956492908697215096),(1786,463924093772226582),(1792,1148555357825917087),(1796,9297983259302731743356),(1801,9187302795410767290504),(1802,60479649857553),(1805,136901412061238),(1806,12101501001654193168401),(1811,7464233776523039325297986289106985),(1818,1130507972356915350),(1819,1657385140105904173),(1825,224857241894961),(1830,139103254085660),(1831,18858385481),(1832,436889298781020180),(1834,139104864895072),(1838,3579060207449779937300),(1840,544975689837912084),(1845,139103389196452),(1849,1819630179841818684),(1852,1819512527667970077),(1854,9408965499556786856047),(1855,8120967241),(1856,436900845800882217),(1858,62870046294216368882516103),(1862,1589827299619561545),(1864,9150485859658302169097),(1866,105015575683230),(1868,3800421132487614603286),(1869,170437120548886),(1874,3800421132487614603289),(1879,175930383654953),(1880,633901772863275852881807720476),(1882,53332152868895),(1888,8120664105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2544077 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d40b7820f00a1 0x19c109831d0252 0x1bbc34983b506f6 0x3b042f7834f0ed6) (w 0x201c16680991002 0xc418f83230002 0xbfc25881e70ffe 0xc6404880305b6)) (q (w 0x1ffc6b885870ff5 0xe9c62c88011016 0xbc403857d0646 0x1fbc40480310ffa) (w 0x14639088888063 0x18cc4be85af1c6d 0x1d5c2a184fd0a06 0x1d9c23d84830e66))) (q (q (w 0x19e2f784f10ed2 0x62050c02f10f1 0x49a0dfc52d0a66 0x632093c4af09ee) (w 0x14d4687418d8c72 0x7c60b0875a83cf 0x144a0ffc57d0575 0x5f40bc42078afa)) (q (w 0x5f62be8c2882f3 0x12ea044c3290111 0x15f45c9420b8036 0x8462be8606841b) (w 0x11210fc35d0e05 0x15f465e40458a0a 0x8a601386e6844b 0xa122c48d0ae9)))) (q (q (q (w 0xcc4000400383f6 0x92e16a800083f7 0x2101c2030001 0x163400042018402) (w 0x9762c0800084af 0x2132c58b0001 0x2540004267864e 0x23e0478000812b)) (q (w 0x2045c08b0001 0x21c000407f80fe 0x8161028000810f 0x2134c3250001) (w 0x93c000426d863e 0x8ae1158000849f 0x2119c2330001 0x94400042098412))) (q (q (w 0x8c6118800084a3 0x2140c32b0001 0x8fc11d400184aa 0x8f611f823c8477) (w 0x163a12ac23f066d 0x8fc04e4285847e 0x8fe11f8332813b 0x1c42144c5371791)) (q (w 0x592146c2db0642 0x170411242918462 0x15f446a42958746 0x352c0b2429b91be) (w 0x9a40478083049e 0x1e847488a90849f 0xb40ed429f916a 0x20445478249043a))))) (q (q (q (q (w 0x1dc1ee871f13c6 0x7ba016c9d1077a 0x76e3d0829f1a5e 0x5920f7c2310629) (w 0x546389818702a2 0x12d210eca630f71 0xc6c18c837b0bc2 0x243c11989ab0252)) (q (w 0x4240b24249925a 0xaee26e8018853f 0x61c0c18c67053d 0xd2214fcac702aa) (w 0x189c2f9414b8296 0xca4264824d0636 0x33942be815518e2 0x189c5a1823c849b))) (q (q (w 0xc6418b819d073e 0x15f40aa83291b52 0x5f4365862a8583 0x30a163c537029e) (w 0xb3e2be81b903d6 0x135a061c5330185 0x181443d41218242 0x4a43ff83d7086a)) (q (w 0xf5c40d42d5950e 0x48454382d502b2 0x6e441480c31a0a 0x30e16784a10afa) (w 0x48603b82cd1849 0x5643ff8385033a 0x1ef446483d702ca 0x172454382cf115a)))) (q (q (q (w 0x13d4656890d07f2 0x233c2be81b90186 0x2e3c34042d58942 0xb5443d42d782b6) (w 0x32b448683f905ae 0x30c2e484f5150e 0xb3c250857d0372 0x13dc26c40c3919e)) (q (w 0xe1be8002859f 0x322c0c481970139 0x4643ff899f06c2 0xe1412c8a48832f) (w 0x178c38a42d58436 0xb5410fc34f043e 0x1284678810685af 0x12941dd816485cf))) (q (q (w 0xc0a042ed8bc6 0x1ad4182889d1896 0x86c36486cd122a 0xdec12c8d668007) (w 0x22ec1d687ff02da 0x15f4464835b059a 0x31625080c484b3 0x2eac0dc841118a1)) (q (w 0x1d445642f38942 0x1ba44f18247001e 0x1ffc1b087990882 0xd8c08f821b05aa) (w 0x8f418a42f7859a 0xa341dd853d085e 0x22ec17b887b05b6 0x232431a883f05e6)))))) (q (q (q (q (q (w 0x20a42be82ef065e 0x2c02179c11f0fbe 0x308443d42e785ce 0x33946a48129059a) (w 0x232458081070a66 0x128466587ff05ce 0x22b2083c2f3119e 0x84c38d42e78b0e)) (q (w 0x24b454984c109fa 0x1e6217bc5b1134a 0x133a181c38d19ee 0x315c0a8430587ae) (w 0x1d34176877082a3 0x592176c6a5023e 0x10f2184caad1952 0x3062020c1250082))) (q (q (w 0x58415182f706f6 0xb3460f430f8646 0xc665e280b28623 0x128463f431f8942) (w 0x7b40cd82f8864b 0xac411e43278502 0xb8c0ad840f062e 0x9be115826e82b7)) (q (w 0x217c1cc82e10636 0x251c17182908563 0x3040b242919292 0x7140e481910326) (w 0x20fc16b81968183 0x2324197811f05e6 0x6460ce800f0afa 0x1f7a0c9c5eb107d)))) (q (q (q (w 0x17ac46882cf04b2 0x6460ce84b10322 0x21ec194819305d9 0x4a44e541918322) (w 0x47c15b81d70ffe 0x64e0c888d31052 0x74c03187b10f31 0x3a620cbc183030a)) (q (w 0x20743ff81970252 0xcbc0c9887b023e 0x232400788ad033a 0x64e0c888d30afa) (w 0x23241ee838704c1 0xb1464d41978afa 0x64a0e2c27103f2 0x120422742598bd6))) (q (q (w 0xade2d88af70baa 0x16c44d288cd01a5 0x1d440e282b681a7 0x1ffc0a680d30d5e) (w 0x273422d85170a1e 0x21ec1948259059a 0x6444698193032e 0x67400788ad07ba)) (q (w 0x20a4448857d1192 0x64e0cd867e81a7 0x34c46784b100c1 0x944085816480c3) (w 0x186a0cbc083011e 0x350a0e2c38b0b76 0x2212128c52308f2 0x94212cc8db1d4a))))) (q (q (q (q (w 0x1284681863108d6 0x33ac15d42b78a46 0x13a400c42bb8d36 0x20c0478164858b) (w 0x9a4127818685af 0xcae100841e85e7 0x2198c20505f1 0x22c203fc23100fe)) (q (w 0x58c05643338cca 0xcaa0b1c26d0462 0x22ea195c26d06e6 0x5842bc433580c2) (w 0x108a19bc5370742 0x9d435943399c86 0x24614080908687 0xc542fe822b0b4d))) (q (q (w 0xcac42f800d086a 0xc1a006c2db04da 0x4e46d389990706 0xa4c222849a862b) (w 0x37e05780df0e92 0x37a149c3350f79 0x51416b40df8496 0x2c9c4cc432b8312)) (q (w 0xf6431743478d7e 0xad411e43498996 0x17602e8633063a 0x174a11ec2b30479) (w 0x16bc3a18ca30fca 0x2cbc1bd80db0c66 0xdaa159c2cd076a 0x16bc2e9827d053a)))) (q (q (q (w 0xed41bd833b0c66 0x19a14ec2cd166a 0xed41bd833b0712 0x19e2f7876b0dde) (w 0xb74106812b0c55 0xdc4042412b8bba 0x83631585dd010b 0x3bc0b5869f0b35)) (q (w 0xfa458440ef90a6 0xad623d84831656 0xecc71a80570479 0x297a02bc14d0392) (w 0x2e1c44240db81b6 0x183c02a83d4847b 0x4a474d4055823e 0x17a41408054863b))) (q (q (w 0x40a1a8c5ed0c86 0x133c22480190a56 0x6e40b484a10bd2 0x6fc4bb435186a2) (w 0xd421aac01b09e6 0x57c68e4351801e 0x21ec73f887682bf 0x10145038bc886af)) (q (w 0x11ec1f9436f87b2 0x1f6c370870109e2 0xe0c31985af09ee 0x1d844d284b106f6) (w 0x1d9c3ab83330bea 0xcce2f7876b0dde 0x13c41b8c5cd0ad5 0xc1c09484cd07b2))))))) (q (q (q (q (q (q (w 0x39fc4578333076a 0x17b432183570942 0x26943b586db0dde 0x1ee21bac5ef0ec2) (w 0x151c2438bed188e 0xd5c30a837509fa 0x1da4399876b0db6 0x1f7a1bac3510bde)) (q (w 0x16bc27b88e5068e 0xdec1be83830c66 0xdde29b88cb0bea 0x194416186e11c99) (w 0x1b41bb8b3d076a 0x1bbc25086fd00d2 0x1d5c3b586930db6 0xdde29b88cb0ece))) (q (q (w 0x15c43ef83011331 0x18cc2d784f705ea 0x232c2fa837b0706 0xdc41da42f58a6e) (w 0x1a4c1bb836f05ea 0x1ffc29b8761134a 0x1dac37786db188e 0x22b43de82f58bde)) (q (w 0xd4420483751192 0xc062f6864306ae 0xccc2358d091791 0x2fb44578c2b13b2) (w 0x1dac36d8877188e 0x1ee422c86150bde 0xc061a883011cfe 0x232420482f51601)))) (q (q (q (w 0xd443de887b115a 0x80406f42f58602 0x6c1d18d5106da 0x594043841c81bf) (w 0x1c643b180d9130a 0x641e5801b0cee 0xd5432183650bd2 0x21e2f682f50f0e)) (q (w 0x3600d85e90019 0x1e7c2974201810e 0xb6c13681630eea 0x17b410086430bd2) (w 0x1ccc69b80870036 0x2c02100c5ef0ed2 0x361008087001a 0x10d416d826d0661))) (q (q (w 0x1ed42f48102810f 0x341288d0308d6 0x8844cc42018942 0x236c47187e904a6) (w 0x1a4c3778409110a 0x102c03485e70ed6 0x2a1c1e384ed0252 0x21c2f787690e16)) (q (w 0x1ed42f4869b08b2 0x11e468183d908d6 0x128400687ab04a2 0xefa006c01b0402) (w 0x17a405942018412 0x36250800d1a0a 0x8262508cf10bf5 0x40a128c2050ce5))))) (q (q (q (q (w 0x942129c5e90bf6 0x332c140820b0256 0x1332095c2090c86 0xfdc36d8225063a) (w 0x17bc129876b0b7e 0x12842f6812b0f66 0x1ffa095c5e9001a 0x94636d887b188e)) (q (w 0x39fc43b8c470ff5 0x17bc3b582510db6 0x4ae00686dd0256 0x3436e8e7f08b1) (w 0x94e3fc899884a3 0x9462fd82511601 0x22c055824b01a9 0x5642398165093a))) (q (q (w 0x57c0dd81c11aa2 0x6c1fb84cd0b7e 0x9442df82250256 0x22e250800d0dba) (w 0x2b40b28125010d 0x8cc1368163081e 0x340c39482ba810f 0x22c00d84a108f2)) (q (w 0x3600685e9010e 0x2dd2043c0b50d55 0xa9404f82f9040a 0x22e0b1826d05b6) (w 0x1f6c37787570565 0x17bc27b876b0ece 0x22c443b88b70bea 0x96a055c00d1cfe)))) (q (q (q (w 0xa7419d8b2f00ce 0x26943ab83b5044e 0x1dac3b087670dde 0x22bc2f78ec1059a) (w 0x222445b85f50132 0x2ac17f827f1cfe 0x17a400686150962 0x2ac68280b28157)) (q (w 0x2ae2f385e90942 0x2ed2056c4f7020d 0x13dc10c87df010e 0x224446582cd151e) (w 0x1dac35c86930dde 0x2b43de887b0bde 0x17a40068355115a 0x4c40b940878156))) (q (q (w 0x2ac0438b00815b 0x12c1bf8142810f 0x38c19d827913be 0x2a3c6da83b50052) (w 0xb347308b3502e6 0x1bbc17f88911196 0x17bc3b586b90d26 0x21c6a487bd00ee)) (q (w 0xa605584b1001a 0x21c014831f1159 0x1fa2014c5e90156 0x25c4081404b8bd6) (w 0x13ac1ec8a87078e 0x340c23c85e90d36 0x6c00680290942 0xa427587ad08b2)))))) (q (q (q (q (q (w 0xa608e8164801b 0x34299852d0bf1 0x21c60d88d0810f 0x179c006852309fa) (w 0x128408f8cea8157 0x35627987c6816b 0x21e055808708b1 0x3644c283d102c9)) (q (w 0xf2c67587190b92 0x17a4043867709e6 0x14b400c85230942 0x3600d800d0a66) (w 0x21e2ca8cdb04fd 0x2052055c1610f51 0xb8413740d9890e 0x40e18b831b04e2))) (q (q (w 0x2aa083c50b084d 0x354406040ab82aa 0x2a600d80a9015e 0x2be39b874108ad) (w 0x151c395892d04c5 0x1bb2060c4770a16 0x4a095c01302ce 0x566441814383be)) (q (w 0xd6c0afc95b0025 0xdec08186fe82cf 0x14dc14a41038036 0x554194829e8377) (w 0xb042f1824c8383 0x8162c381df82aa 0x32a2125c2a90475 0x17cc11f85fb08d2)))) (q (q (q (w 0x16c461e87fe847f 0x13f431d8439059a 0x7643728302849b 0xca40e082f71246) (w 0x67c0d3887b02aa 0x15f4008815a8383 0x125424c80188023 0x269c1c687f482b7)) (q (w 0x5ea128c2cd175a 0x1c243aa417b8b62 0x68467242638d6a 0x46e08d87e684df) (w 0xa6419e80e709b5 0x6941db80ed02ea 0xd6c07e83b104e6 0x1b4434c811b01cf))) (q (q (w 0x27ec39b86ef0d26 0x227c46788b5090e 0x6963e2801d11be 0xec42a1843319cd) (w 0x2654376873704e6 0xd6c34586910d26 0x2fa4399843284e3 0xec44fc8b270dda)) (q (w 0x23aa139c38719ea 0x6c4fe427989ee 0xa6600d836c852b 0x169a14ec01b0731) (w 0x6c215429f8036 0xace00d8a9e8553 0x1b1215dc01b1b8d 0x6c11442c18036))))) (q (q (q (q (w 0x9e00d80268453 0x135a075c01b01d5 0x6c6a842f58036 0xaae00d82aa8603) (w 0x72a00ac01b0029 0x6c18441cb8036 0x6e00d82b08607 0x69611a84eb0349)) (q (w 0xac62508ce50bf5 0xbdc3a84309829e 0x6941348158863b 0xd6c0a1415986b6) (w 0x1cac0da85448287 0x5640a1888305ee 0x6943a38807029e 0x356a0a1c8d9090e))) (q (q (w 0x332c40385fb0b26 0x5661ad81a50942 0x128463e8ce500f1 0x56444181a502aa) (w 0x233c45a814311da 0x220a03cc7e7046a 0x332c6a488070ee6 0x3642a288ed09fa)) (q (w 0x1bac37687570e66 0x236403c82cd076e 0x121c3f3835b034a 0x23aa03cc8cf116a) (w 0x1d1c2f588070612 0x82411a4143834a 0x233c3f3814311da 0x14c0d2800f00f2)))) (q (q (q (w 0x1e66ad880680a7 0x50e2d8831d0ba9 0x14e11a84f700a5 0xb5a052c50d0149) (w 0x4260c381830212 0x39a0acc5af04c5 0x91a073c6d10d32 0x292a0c3c21716d2)) (q (w 0x1cdc2d786ef1312 0x10c20dac5491912 0x67402942098afa 0x98e0f382a8842f) (w 0x31216bc4a11365 0x2ac15840c58c6a 0x1efc0d380a50f66 0x3143e440ab8afa))) (q (q (w 0x26fc16b84870156 0x2ae029821705ae 0x14d439e88971a05 0x4a43e685fb0dae) (w 0x85c26f87fb0562 0x15f445785b10f72 0xac2184c0ab00a6 0xb3419687fb02c2)) (q (w 0x15f4457830910ee 0xc2602980ab042e 0x14c18480c51171 0x2ae05583810156) (w 0x1ffa184c4e100a5 0x58609481610332 0x2411f824d024d 0x5844dd81ff064a)))))))) (q (q (q (q (q (q (q (w 0x234c0d382cd10f6 0x13ac250857d1192 0x49e29082c48013 0x14c055800909c1) (w 0x1382004c21700ee 0x2ac00487bd09d6 0x13ac1c0400980a6 0x260558009115a)) (q (w 0x2ac00480c50611 0x54c672400980a6 0x164c3e140ab8552 0x15f427b87e10bf6) (w 0x23741c384310942 0x17ac5bf41538afa 0x202c0a789bb0562 0x54e0a981a70ee6))) (q (q (w 0x53c49682391375 0x29406c87f50ea2 0x121c2be888710fa 0x33942fd863e814b) (w 0x54c05281551b52 0x1b9459a40a58942 0xd6c0aa832905ee 0x7040d387df10f6)) (q (w 0x15f405288c911a6 0x366275838e814b 0x14c0048217014a 0x54e1ad8012814b) (w 0x82466587730a9d 0x77c52e4161818a 0x240528161018a 0x1c5a052c21700a6)))) (q (q (q (w 0x1fec0e98c85158e 0x22b20b0c32d145e 0xca40a1816101b2 0x22e40d3887702aa) (w 0xb342be88af0292 0x18d41ae88b681b3 0x176c37282c7166a 0x2fb40a7892b0692)) (q (w 0x15f445787730ff6 0x36410288770c2a 0x14c0048217014a 0x1f82004c0530b0e) (w 0x151a029c8010e8e 0x197c1db40a59d1a 0x50e094893e81b3 0x254040833f02fd))) (q (q (w 0x2564a981528103 0x1f9a0a7c50702cd 0x24461814f04f2 0x9220a9c5eb11da) (w 0x151c3958e8104d2 0x46c243850706b6 0x23b40d28d7111b2 0x230c45a81531106)) (q (w 0x366c1d8411b8012 0x43401441538a0e 0x1d42448c6a8053 0x46e00e811a821b) (w 0xd6c1688117076d 0x62e0c589ac82c3 0x62c1bd8a6f0761 0x23427e835b090e))))) (q (q (q (q (w 0x22d40b087a1034a 0x7f40d4408d846a 0x1afc08086a105d6 0xe0c1be82c90ca2) (w 0xec41db8d7907be 0x1b4434c890f03d2 0x151c39b872b0dde 0x234080c35b090e)) (q (w 0x22d444188df113e 0x2a8a046c0091186 0x113c3a581f90282 0x1ccc64b84330d82) (w 0x36448a89e30eae 0x1ba437586ed031e 0x121c59a82cd0dca 0x13fc282816186b6))) (q (q (w 0x185446f889f0317 0x230c45a88830236 0x234740808d0012 0x2962046c35b116a) (w 0xb8c17085dd1b86 0x8ac11983a1062e 0x6660a68269128e 0x379c058811d07a5)) (q (w 0x6c04782030332 0x6e0a682690522 0x23ac64b85f51cf9 0xb34375818f0eae) (w 0x23400d8487166a 0x22d40d2811b06b6 0x23c27e8e80811f 0x46c0d2808d0036)))) (q (q (q (w 0x23ca00dc35b116a 0x243c45a88c30a12 0x23e12e88d8811b 0x121c648872b011a) (w 0x230c00d8807116a 0x201c2848e810012 0x230c45a835b0036 0x7411a88f70012)) (q (w 0xf740d1401b80b2 0x1fac6b887da803b 0x35c43ca40598fc2 0x1e5c3cd87a50f32) (w 0x2c66b887b8811b 0x141c0b381b110ed 0x221c09c8bde8237 0x46c3e488dd1172))) (q (q (w 0x1c443d411b80b2 0xa4c45688d31192 0x15f400481350236 0x2c43df40718036) (w 0x27e435581028163 0x2354740826704e2 0x35c41ad857d112a 0x249409b812d0252)) (q (w 0x35fc45741038a0e 0x15f4058857d0206 0x1bbc34980e68163 0x121c073c5490e6e) (w 0x1f2445388e71172 0x14a40ce40b18162 0x2c4038410386b6 0x2409a857d00b2)))))) (q (q (q (q (q (w 0x3f408140718036 0xa4c45687df0163 0x6c00480710207 0x15f42f5853080e3) (w 0x2904004854b0036 0x1c600d807109c2 0x14c0e982450119 0x1641ad85071ae2)) (q (w 0x2400580610afa 0x23208dc01b00e2 0x1fec2d881d31c2a 0x141c3a3811b115e) (w 0x6c2be806100b2 0x46e00480710016 0x13fc28281610339 0x74c0468245023b))) (q (q (w 0x5a400280ff1016 0x24005806111ce 0x6c1ad857d1172 0xdec08b8a7e82c3) (w 0x61401482310636 0x2cd208bc14d049e 0x45c03a8a0f1a5e 0x23741ee81e5011a)) (q (w 0x221c194835b1172 0x2c030805902c2 0x1c4004811b0afa 0x2e44405408d8036) (w 0x22e4243808d03a6 0x15f4030811b11ba 0x24038800b0036 0x45e4068394811b)))) (q (q (q (w 0x2445680b10525 0xbca058c7df0036 0x25443e814d1d02 0x15f46b8848700a6) (w 0x2400585070036 0x1408e405386b6 0x40204ac8e702d2 0x5a400280951d02)) (q (w 0xbca04ac35b11ce 0x1c340a686ef166a 0x18c4eb840d153a 0x254443832902a2) (w 0x23741ee848706b6 0x6c2be805900a6 0x2a029c0090016 0x2bd204ac009029e))) (q (q (w 0xa4179844706f6 0xca43b2814d1c26 0x1d1c3fd809510ee 0x14c45788b90a0e) (w 0x24005805906b6 0x2c030801b0afa 0xa6004808d00e2 0x3fc1bd816d1001)) (q (w 0x1ec07e81391232 0x274401240538afa 0x1cbc16682d1121e 0x45c2a48c890e56) (w 0xf742438b110b5e 0x9427e80a4804b 0x1eca012c48700a6 0x121c012887f01ce))))) (q (q (q (q (w 0x2400d81350812 0x14e1d0875e804b 0x1ec07e8e5d1002 0x18d400481350afa) (w 0x3743c240598036 0x2ddc15e82d100c6 0x11c40f184651912 0x2c445b6817d0b5e)) (q (w 0x17d431a84fd0a12 0x1641ee80a5090e 0x2400d8135090e 0x17ea012c029004a) (w 0x4cc3e58eb10a72 0x18d430a894f0272 0x4d42be87e10f4e 0xa4012801b0012))) (q (q (w 0xdec28e8ce8804b 0x16607e81391232 0x13f42848b6d0ff5 0x2494029821c80e3) (w 0x1f6c02c887700e2 0xa431a80250f72 0x9600d8009026a 0x121c0fd82cd0369)) (q (w 0xa400d86350be6 0x24546d24053804a 0x1fec10d86e502da 0xd6c07f81fb166a) (w 0x21dc45787db1972 0x15f40128da900a6 0x2409a80290c6a 0x6c00481030036)))) (q (q (q (w 0x14e004854a804b 0x62a02cc19d0035 0x1641668e811b1e 0x185400d857d06b6) (w 0x9402984090052 0x39a038c02514ba 0x17ac24388a311c6 0x67203dc025137e)) (q (w 0xd9c2a487371536 0x236243857d11b6 0x15c70e81d30f45 0x1ba411e880913a2) (w 0x3a0459a84fd0a12 0xd6c1ee857d00b2 0x940298029011a 0x6c03882ff00f6))) (q (q (w 0xa6012804b0bd6 0x2c401480250701 0xa60d987b2804b 0x6a025c00f0f8d) (w 0x15ea012c0250b0e 0x14e3338137025a 0x9202bc00f0f7d 0x962f5801b0ef6)) (q (w 0x1eea02cc15b1a59 0x389c57b40718016 0x1ee16685b1054e 0x236a046c1351189) (w 0x6204ac57d09ee 0x92052c4e30222 0x6b43a440b189ee 0x73c1bd82bd038e))))))) (q (q (q (q (q (q (w 0x2adc21f8539017e 0x286432886551012 0x1d5c3d188111216 0x1cc377890f13a2) (w 0x1cc4031806900da 0x114439b872b0e5e 0x1d8c4fd8b77019a 0x22dc1ee8d7111de)) (q (w 0x2c445188e309b2 0x6c0468025012a 0x1b600d82570012 0x1ce0e6832b0211) (w 0x142412b8277116d 0x19ec08c80731012 0x1b414980b10f8e 0x6c0468025012a))) (q (q (w 0xf74209406d8012 0x2342be88db03e6 0x1b4058801b0012 0x1ce00d8025059e) (w 0x98204ac1cd0ec9 0xec32888811ae6 0x7409d800300de 0xf7400282cd027e)) (q (w 0x2544044003890e 0x4644f988850ade 0xee2be88db07ba 0x1e8c0e689630219) (w 0xc4428089105a 0x236c0cf803b0252 0x1f1c08c88e30afa 0xc02588b68007)))) (q (q (q (w 0x1b403982930162 0x2400d808d004a 0x592001c01b0ef6 0x2752004c29102ba) (w 0x17ac001401b88fe 0x960ab81648007 0x38da01dc4eb10f5 0x142c30c404b84ea)) (q (w 0x121446d406d8b6e 0x2260ee87e880e7 0x231204ac4eb11c5 0x207c02440b189d6) (w 0x3444340dd82d6 0x3446240e790f2 0x3446940fd91de 0xf8402440ff9176))) (q (q (w 0x1afc37b8651149a 0x17bc3b4870b0d86 0x28605088848093 0x2d045f380d10d8d) (w 0x9ac0b240d18866 0x2c605888ba8203 0x40e4578d1b00e5 0x9fa084c2bb1741)) (q (w 0xb7c45f411185be 0x46627588ac822f 0x2c204ac0951195 0x3445c411b805e) (w 0x17a4001411d9156 0x4b600787fa8007 0x1f8209ac00f1171 0x277209bc7d51b76))))) (q (q (q (q (w 0xf642c8812d0a1a 0x40c1c3821b04c2 0xd42fd811f0366 0x39e40ca41038006) (w 0x21c5a0813b81a2 0x1bbc49687331d5e 0x1dac3b0876908fe 0x4dc08185ef09e2)) (q (w 0x13dc2588169000a 0xc01a85fb08a2 0x47c19380aa8207 0x2ae00183050942) (w 0xba41fb834b02c9 0x40c73f8134826f 0x69c4644103801a 0x13ac081887b11a6))) (q (q (w 0xd42fd81370156 0xc00684a1060a 0x4d60aa81d68207 0xc08f800d0206) (w 0xbbc19780548207 0x17ec081826f0006 0xc01a84a1060a 0x10c73f82d280ab)) (q (w 0xc02a800f006a 0x40e0ce88b48087 0x209fcd71011d 0x18cc32b82af032e) (w 0xa040cd83011bce 0x536001829f06e6 0x84c1ec82b311b1 0x14241868a6119a6)))) (q (q (q (w 0x23b40a68807027a 0xdcc16e8487027e 0x6744418e550006 0x185c3968e6b0206) (w 0xa0433f82f905fa 0xc007811f0336 0x1abc03181ca8207 0x201c0e98d9902fe)) (q (w 0x1f3c1908153071a 0x236408687a10d4a 0x43600185070132 0x35c446c82111321) (w 0x3c45a82cd090e 0xc28386150206 0x4fe1a688ae827b 0x20044c783610f35))) (q (q (w 0xe1c09f865d103a 0xbb209fc0030a0e 0x6c40d9414d8006 0x15f4197813f029a) (w 0x40c007811f027a 0x36c0a0413d8006 0x1bbc35c83b5165e 0x13dc3f385490e6e)) (q (w 0xb3446f801d00de 0x3c45a8103090e 0x4f447686f31106 0x892037c003023e) (w 0x379c2df87370356 0x236427985fb0a92 0x220c2ce880700de 0x23b416684870de6)))))) (q (q (q (q (q (w 0x40c007811f116a 0xc005813d0a7e 0xf430782fc80df 0x1bc19782ef1972) (w 0xc005811f027a 0x2c27583348017 0xc01a80550086 0x1fa405b88848017)) (q (w 0x346c05985c9178a 0x231425080fd11c6 0x247c0d740358006 0x22c442403d870e) (w 0x7d449682cd007a 0x17bc2438c1b0ec2 0x231407e8035116e 0xc00587c711c6))) (q (q (w 0x1cc5e685ee806b 0x141c50680a10132 0xd4258800b0f8e 0x1c9c70440438006) (w 0x15600182db1292 0x17bc04d8265116d 0x1be00587c7006a 0x1cc2bf8e7f116d)) (q (w 0x1be01a84b100de 0xdac0a082b50685 0x155450d81f70706 0xed42378021147e) (w 0x243c399875705fa 0x1bbc36d86930d72 0x1d843b4876701ea 0x17bc1438b970ed6)))) (q (q (q (w 0x3b041668255069e 0x17b417f813900de 0x2c3e388e31146 0x1662037c003006a) (w 0x83c1218e090426 0x26e001880903ee 0x2e5c69c806b00a5 0xd3c04d82fb01ea)) (q (w 0x1541368ec1059a 0x323c35c87331012 0xb6c2f7876b0ed2 0x10c477806f0142) (w 0x228c3e380350962 0xd6001800b11c6 0xa5c1838b3d0bb1 0x1bbc36d869313d6))) (q (q (w 0xe1c2f78b9d0ed6 0x398407b80488087 0x22c5b48353140a 0x273c513801f11b6) (w 0x1a4c4968099071a 0x1d8444283410dde 0x22dc2f780430ed6 0x3f427687ad0fd2)) (q (w 0x238c45187c7118a 0xc01a88d10016 0xc542768088803f 0x1bbc36d8693121e) (w 0x228c2f7876b0ec2 0x14e25888d111c6 0x1f1c029825d00e5 0x7c25880350016))))) (q (q (q (q (w 0x15fc52a88b680d7 0x1dac349805300e6 0xd409c806b0bde 0x2c3e3801f0962) (w 0x2e5c1188db880a7 0xd3c07a82a50762 0x1bbc13680e90326 0x14c05085ef0ed6)) (q (w 0x2c3e3801f0962 0xac06e406b8006 0xef473083dd02e6 0x1c2c3b5869300ee) (w 0x1ea037c5ef0ed2 0x16c413e85d508a6 0xbea03dc2cd15ee 0x166404d805f054a))) (q (q (w 0x2c3e381290266 0x17e00183cd05b6 0x5cc0318d930839 0x2cd41a7807b00be) (w 0xf3426e81e1059a 0x1d5c035806f116e 0x1ae448789a5125a 0x1d843b386ef0d26)) (q (w 0x26403985ef0ed6 0x7c25880530142 0x2c3e3803511a2 0x1af200fc0031146) (w 0x2ca427b87a70866 0x1f0400287bd174e 0x1eec00687c9070e 0x1dac37784eb005e)))) (q (q (q (w 0x1da43998761125a 0x9943dc80358bde 0x64a029c00b003e 0x1ecc13681630542) (w 0xbc00587bb00a6 0x1f6a029c003003e 0x22b402fc4f7016e 0x994458802f023a)) (q (w 0xf2035c01f09d6 0x17bc3b0892d010e 0x21c0218a73005e 0xbc2f78761125a) (w 0x13201ec2ff0812 0x7c006803d1cfe 0x24a01ec05300d6 0x9b40b181930e4e))) (q (q (w 0x39ca026c00305b6 0x1f5416180d11cf2 0x121c2a384f703ea 0x1ccc3b586ef0812) (w 0xbc073803b0ed2 0x13443b803b8bde 0x7c132803d0222 0xf413282d2807b)) (q (w 0x27ec08d4053803e 0x14c2f787690e66 0x2a5a01ec03d003e 0x12342d883930a1a) (w 0x2c0c3c087bf0f52 0x17ec052857f03ce 0x1eb41e680b30f7a 0x2c3e487b901aa))))))))) (q (q (q (q (q (q (q (q (w 0x14e001800d003e 0x1e1202fc8b100bd 0x17ec05281e71a6a 0x13cc1e680b301ea) (w 0x472035c0031a36 0x1a4c623806b00be 0xbc2f7876b0db6 0x2941d7879880bf)) (q (w 0x13cc1e680b301ea 0x1ae00187ad1a36 0x7c029805f0232 0xc640144053807a) (w 0x17e00184a10f72 0x29403585ff0f1d 0xf3405980f5178a 0xc2508d1b09e6))) (q (q (w 0x17ec558840680d7 0x128417281090426 0x17bc3b089a505b6 0x79c2fd406f8006) (w 0xc089812502ca 0x474327803100de 0x21dc45788ad005e 0x1ac21484eb0bde)) (q (w 0xf4029800b00be 0xee2018c003003e 0x3b0457b84830096 0xb342dc8ca31d5e) (w 0x1d84496876b0dde 0x16c42f787670eae 0x344597804e8097 0x1ea403785c90f4e)))) (q (q (q (w 0x1f04002864f1d5e 0x1dac377800d0f92 0x1efc2f787690e66 0xc01a87b30132) (w 0x2c01e8031003e 0x3627587bc800b 0x1600f800b000a 0x393201ace7f0061)) (q (w 0x13ac20180510086 0xc4002801f012a 0x2cd2021c035007a 0x2324071804906a6) (w 0x39840b98eaf140a 0xec597809909d6 0x1bbc201805100ee 0xc2f7876b0d26))) (q (q (w 0xd404a804314e6 0x7c01e8031000a 0x1427580fe800b 0x1600f802f006a) (w 0x1ca018cadd0079 0x1401e80990096 0xc405040358006 0xd1a018c005006a)) (q (w 0xcec1af8383140a 0x3b0451f83b50fba 0x1bbc44682cd09ee 0x1eec2f7876b0d26) (w 0x2c01e8117005e 0x96a01ac005003e 0x1f745978067044e 0x3b041da833b09ee))))) (q (q (q (q (w 0x1dac377888d059a 0x17d42f78761134a 0x264039802f118e 0xf401880350142) (w 0xc0028117003e 0x7c01780050162 0x2c16b87c6800b 0x6742c388b709b2)) (q (w 0xc0a00fc00511d6 0xc8c02080118022 0x6743e2402f85b6 0x105a018c0050016) (w 0xac45b38035824a 0x35a436c403b8006 0xec403403d988e 0x22d40268883007a))) (q (q (w 0x7c018819d04ca 0x140ce8e55000a 0x16c41454031803e 0xc3c3d9403b870e) (w 0x1efc196803b0f52 0x3400182cd0afa 0x161c3dc80c50f92 0x7c002800b0f8a)) (q (w 0x10cc09d400d8062 0x1cdc05781871682 0x1a4c49686b50dda 0xee344868f0d22) (w 0xb34020c5b11911 0x5643754043890e 0x1261c389eb0516 0x23642ad80991106)))) (q (q (q (w 0x121c16680770086 0x10e0018039116a 0x2fec501822f17ed 0x121c16680770436) (w 0x36d46b486b68097 0x1332027c2cd03ee 0x294c27e812900ba 0x13c17d834f1d02)) (q (w 0x220c16d82e5053a 0x23640b880f50096 0xb3401c88b50942 0x24fa027c0030bea) (w 0xd140fb83fb13ce 0x27d2028c00305fa 0xa7c029ca530376 0x394407a8051069e))) (q (q (w 0x220c12a8bfb09fa 0x10c476804f0132 0x2c29f82cd090e 0xe445a8077003e) (w 0xc0068031000a 0x10e00f80051caa 0xac443b81290145 0xb3419687fb061e)) (q (w 0x161c2be88b9115e 0x12844d98003018a 0x1b8c017887a809f 0x234c4648077059a) (w 0x31402784eb115a 0x34021857d0b0e 0x360018031003e 0xc01c8d711169)))))) (q (q (q (q (q (w 0x220c1ac897a803f 0x141c00f88d90132 0x39540018039116a 0x34461800b0f8a) (w 0x35b200fc00511d6 0x12bc1e389fb13a6 0x380414f402f890e 0x128c17d8e6b0f26)) (q (w 0x22d401785e30bbe 0xbe00185f50072 0x22018c13901d9 0x494018888304da) (w 0x201c01780f50226 0x121c0cd82770a12 0x23c0018039116a 0x34461800b0f8a))) (q (q (w 0x1400f88ed11d6 0x2600288eb1caa 0x7e03b83dd16ed 0x220c017c1390a29) (w 0x22d400f88d90132 0x230c00587c50072 0xc0048005001a 0x2600288eb1caa)) (q (w 0xc8c61d4031833a 0x23430a8659110a 0x136400587c7001a 0x242be88db02ee) (w 0x7cc00440438006 0xc8c02a8808809f 0x23402782591212 0x136400587c7001a)))) (q (q (q (w 0xc4004857d11b6 0x10c477404f8006 0x35c44a64043809e 0x234002857d0f7e) (w 0x2427582930016 0x6d2027c00d0086 0x18d4166894d090e 0x674149804f0f92)) (q (w 0x13ac00680050016 0x22ba002c0430012 0x15f46bf800b8b0e 0x2fea027c4eb05ce) (w 0x1bea02ac48700ee 0x21f4191854711fa 0x121c156880100aa 0x1dc2be85071ae2))) (q (q (w 0xe5c00a40558006 0xc8c3938dd10546 0x145c43d87ff05b6 0x15446489cd1d4a) (w 0x142be8031009e 0x24275800d011a 0x1d7a00ac0030086 0x22e431a831106f6)) (q (w 0xc60ce81390b0e 0x161c45c802710ed 0xc4005404f8006 0x672005c57d009e) (w 0x7c0ce40319d4a 0x10c00280150016 0x13e004800d011a 0x234c013803110f5))))) (q (q (q (q (w 0x5400584eb009e 0x340468043000a 0x8a2018c0030012 0x200427e8ce90736) (w 0x4e40ce82ad1346 0x2324013848710fa 0x54005803111ba 0x23402184eb000a)) (q (w 0xc00680090afa 0x5942688cfa800b 0x2ac182810b0032 0x2443dd40098502) (w 0x66c004400b8006 0x2600180b50006 0x2e002800b019e 0xbf41a7850702bd))) (q (q (w 0xc0cd811f0502 0x360058005019e 0x20c000805b0309 0xde41eb828302ca) (w 0x13b408584b905ba 0xa0417e873f05f2 0x66c0028601023e 0xa4c06780018006)) (q (w 0x2c2588005001a 0x361b187528017 0x2f0a00ac5e70009 0x2364105813716a2) (w 0x2d41828015034e 0xc29f86150942 0x9e002800b00fa 0x59407581370eed)))) (q (q (q (w 0xc1426784a105d2 0x343f340318006 0x179c46788d909da 0x1403e80050062) (w 0x452013c0270016 0x83c1df40318006 0x1ccc2a040438006 0x34542f3877d116a)) (q (w 0x272027c005001e 0x4a42cf8181006e 0x3241658b6f0572 0x141b1800f023e) (w 0x15646f087a10006 0x201c0ea8de50482 0x13b43f38363020a 0x18f40d388d90ab6))) (q (q (w 0x1430a8601002a 0x18427484dd0032 0x33c0058027009e 0x38043b1400b800a) (w 0xc08f872d0582 0x377c0e98080804f 0xa3c16880370f42 0x1f9c1bc818f0506)) (q (w 0x16742438807004e 0xb7400a88b511da 0x185c17e8091066a 0x2400082810ce6) (w 0x2c00286010336 0x6001800f023e 0x189407881ed1961 0x48c31481c302ca))))))) (q (q (q (q (q (q (w 0x16fc49d80bf023e 0x68426340098006 0x128405a830505b2 0xcd2027c00300e2) (w 0x1f9a02ac4b11d6a 0xe1469084ed0b46 0x7202ac00500aa 0x16e24480750596)) (q (w 0x13d402ecbfd1181 0x32dc054823b1d0a 0x17c29c876280bf 0x10c6ef803102ca) (w 0x16c00e87a100c6 0x190c08f82ff0ace 0x63c3f381cd0c02 0xcd400788b5090e))) (q (q (w 0xc16680050962 0x16fc10686f8803b 0x23643b184250a72 0x121c0c787e7003a) (w 0x180419a8643059a 0x3c45a811f000a 0x15440384b111da 0x1d45df401d8006)) (q (w 0xa1202fc2cd0882 0x1d3a030c00f0ace 0x328c05c89030cea 0x85433c87570196) (w 0x1d402f86eb0432 0x19e16684410916 0x377c01b803f14e1 0x378405f86cf0012)))) (q (q (q (w 0x23642ad80670f42 0x13b43f3824100c2 0x7546f2879308a2 0x201c00e84dd09d2) (w 0x22d4476804f00aa 0x18040078001002a 0x33c001800b000a 0x44c17c4001800a)) (q (w 0xc01a400983da 0xec42198da28017 0x1bb439b81c51652 0x1a243488693125a) (w 0x3ec139400f8182 0x2eec19c401d8256 0x247c2d085010efe 0x23640bd8c311672))) (q (q (w 0x974243810711be 0x1417f8409070e 0x544678039116a 0x73c0ed40358006) (w 0xbec042834f078a 0xa241ec86090bba 0x4a409888070a6e 0x180432180010336)) (q (w 0x172401a88ed000a 0xde00180150072 0x2d9c05d80df0391 0xf44038537039e) (w 0x1c10080e11142 0x8403180691d22 0xbfc204817302de 0xe445a803511da))))) (q (q (q (q (w 0x233c00087e7006e 0x22d47278003002a 0xc00a88cf0072 0x1a4c1118252800f) (w 0x15241c187370dde 0x97446c8007057e 0x446f82ff0812 0xe445a8487000a)) (q (w 0x1e0018015119e 0x5e46c8729002d 0xd8c25084a70b62 0x8627687e7000a) (w 0x1eac0948b6700f1 0x141b1802111da 0x1c27687e70016 0x1bd2003c0151186))) (q (q (w 0x3284382872b0866 0x102446c83dd19a6 0x97424388df05fe 0xe40038139116a) (w 0xc00a88cf0002 0x2600180088043 0x8600a82f10041 0x184c38783690d85)) (q (w 0x88401085c3123a 0x23641f283dd0cb6 0x22d446f82ff0812 0x1400a825f0072) (w 0xc00080070272 0xf24093400784ba 0x1b4c07740219376 0x86c007891702ea)))) (q (q (q (w 0xe1c03b82ff0812 0x1dc024400f8006 0xa6201ac2cd090e 0x23b4028834f00a6) (w 0x12c46c855b006a 0xb345fd825509fa 0x128403b816905fe 0x121c00380010b92)) (q (w 0x13b44678039116a 0xd600180150fce 0x1c3c35c86a30b35 0x2c8439b83e10056) (w 0x121c4fd8b77146e 0x1dc17f84090436 0x5401c8007116a 0xae00180350002))) (q (q (w 0x24b451f806d07d5 0x1cac07b80fb0d26 0x27ec5bb87390e6e 0x22d403b82ff0812) (w 0xd40008039000e 0xc00a88c30056 0x4a414488068057 0xf643498173015a)) (q (w 0x23b44fd8b770e6e 0xe445a80770056 0x544618001000e 0xe14090402b8006) (w 0x1eac5b38807006f 0x4002800d11da 0xd401c88b5000e 0x230c01588cf0016)))))) (q (q (q (q (q (w 0x233c00b8003002a 0x5446184a10056 0x1c000802f002f 0xc00a8039116a) (w 0x1f9a015c01501e6 0x5c09c802b0ada 0x1c00a8039116a 0x60018001000a)) (q (w 0x1e001811f0269 0x281463b83cf0379 0x10d200bc5430cce 0x22d2015c0210016) (w 0xc840c98039021a 0x230c146834f11da 0x220c08f86f3000e 0xbe00180150002))) (q (q (w 0x201c0178dd50525 0xa341a78321020a 0x1bcc00388c311da 0x1f140008883023e) (w 0x1fa003c003002a 0xf740ed81ef0556 0x1c9c461834f1142 0x9b402680e90012)) (q (w 0xb6c01c88b50336 0x4441809911b2 0x260018007002a 0x2e32017c4870081) (w 0x201c28a8003025e 0x63c01788ed066e 0x5c4243864307de 0x227c0028601059a)))) (q (q (q (w 0x26446c88b50012 0x220c461802b119e 0x5401c80070002 0x172c515402b8006) (w 0xb340b8848707de 0x334022801b0846 0x2403b889f11be 0x22d401583dd000e)) (q (w 0x220c04c88d90072 0x3cc0018001002a 0x1ba42d587e7002a 0x227c00282cd005a) (w 0x26446c88b50012 0xe401580011106 0x60018007002a 0x1ee417780f90c7d))) (q (q (w 0xc00080050c02 0x6fc6888164800f 0x1c004c149016a 0x42c3800b0f72) (w 0x18fc17740078006 0x2200ac0030f92 0x43c2bb40098006 0x344409481650622)) (q (w 0x13d43b181bf03d6 0x2c2c38009033a 0x27fa00dc0030002 0x1e9c17a836309fa) (w 0xae25086011756 0xbe3d981a70f7d 0x52405a81010c7d 0x180430a802f05de))))) (q (q (q (q (w 0x1284005857d000a 0xc000819d0b0e 0x121c00d802a805f 0x243d987bf0f7a) (w 0x1430080150372 0x6742c3800b0afa 0x1e000802f000e 0x1efc3d483850621)) (q (w 0x5940a484a90f66 0x8409381291a22 0x161c0ce8007008e 0x17b42be80710016) (w 0x98c3b140078002 0x1d4a004c003021e 0x191c3fd8009161e 0x180445788ad0436))) (q (q (w 0x3c2ca822c802b 0x240e88800801f 0x1f84586801c8037 0x1804007829b0036) (w 0x1f7c00487fe801f 0x232410d800d1476 0x3e00a8077001e 0x5600481d10fe9)) (q (w 0x5d409480f501c9 0x299401d87f514aa 0x1dc00a8b0b0faa 0x21fc43e887710f6) (w 0x17b42be8601001e 0x6742c384a10812 0x3e00280010016 0x2dbc58781211619)))) (q (q (q (w 0x94200ac601070e 0x12a400a887d1616 0x49c0948d1102ca 0x3c02384ed0042) (w 0x161c2be80050c02 0x3e000800b033a 0x24143fd81310621 0x2417a8baa802b)) (q (w 0x22e40dc80150a6e 0x26250857d0c02 0x2a3200ac4a10095 0xb340dc8bab01ea) (w 0x2400a88d30186 0x17b42be86010436 0x2322004c4a102d2 0x21ea00ac8af1366))) (q (q (w 0x5400488771366 0xada004c57d0942 0xdc1bd880b0c72 0xa5200ac57d0622) (w 0x182474a80c7085e 0x15f42768639056e 0xc1038d0308d6 0x221c00a88dc8037)) (q (w 0x594254801b1172 0x49c0948d1105ea 0x3c00480470042 0x18042c3819d0016) (w 0x26000857d000a 0x2005c19d0001 0xf845c6400f8b0e 0x280c0c78bf707de)))))))) (q (q (q (q (q (w 0x22ac03b848702e2 0x22f41668005001e 0x5600180010afa 0x1ad437585ab0fa5) (w 0x22ec2c388ab151e 0x2c10d82cd002a 0x22f443c8409000a 0x42be80070012)) (q (w 0xcbc3c18096800f 0x86c32e8b530f72 0x365454a40098006 0x1efc3cd832f03b2) (w 0x15f40cf85c90012 0x1b6c28380a7070e 0x260018d150efe 0x3632e800d0fb5))) (q (q (w 0x240068b0d0025 0x180468a877f0dde 0x69c00540098afa 0x6240bc814a801b) (w 0x41440081d50306 0x34c19784ed161a 0x15c3df8009023e 0x15f40028601001a)) (q (w 0xc00580070002 0x86c336830a8013 0x13b43f0400d8272 0x232400788af0ada) (w 0x42be800d0027 0xe1c00289b10272 0x2600580070012 0x8c13d80651901)))) (q (q (q (w 0x278c44e8141048e 0x36437286e9122a 0xd843ca8a2f1502 0xb3410f82d5025a) (w 0x86c3dc811f065e 0x1934501400d8006 0xf7410d832f0b3a 0x17200ac00300b6)) (q (w 0x2a43a480d70496 0x2fc0e785390afa 0xc4031804302ca 0x1f243c081b71406) (w 0x13d427280150032 0x14fc10d819f0b92 0x3a64094805b07ba 0x3c0028409001a))) (q (q (w 0x1c000800b0012 0x18c50140158006 0x86c08f832f030a 0x1e9a00cc00307ba) (w 0x5400c801b828e 0x3c0068e990252 0x40038409000a 0x3e44a6400d8016)) (q (w 0x202a00ac0030bda 0x17c16a87a506c2 0x316c27687eb06c6 0x4002811f065e) (w 0x1ea200cc0030436 0x17c16a878100b2 0x63427687a706c6 0x5400c87c90c72))))) (q (q (q (q (w 0x86c0068293001e 0x1c2588001000a 0xca006c0090016 0x7340138183028a) (w 0x121c400818f0fc2 0xb3462d81910b3a 0x2374457811f065e 0x1400680570f7e)) (q (w 0x2c00380010afa 0x2caa004c0030012 0x2f2c3ac8a230626 0xb346fa83110706) (w 0x32ac12f800f1162 0x3a9409c8409000a 0x36003800b0012 0x1f6c2d589b70dc9))) (q (q (w 0x3400788ad09da 0x247528139000a 0x36005821b000e 0x4e40078515115d) (w 0x3400580070012 0x4e400980010afa 0x3400580070012 0x2600280010afa)) (q (w 0x18c0e684bf18d5 0x9a006c1850306 0x15bc3fa8db7041e 0x63c3ea800d0252) (w 0x180429f84870c7e 0x26f42be887d000a 0x1ecc177811f0052 0x2400382cd0002)))) (w 0x6c0030016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,248),(1,53),(2,124),(3,1491030),(4,1490999),(5,40),(6,12214607896),(7,201),(8,75263565199725309929226281),(11,7140101458947501082170802961621017),(13,47153715338172230151774232),(15,3800466176181677662233),(18,824246153117745284),(22,1042376646128207536051676586009),(79,828762946817654836),(94,1121500773101920308),(143,10268876852),(161,5571132905584802865160),(163,563003284634542109),(166,16711606425),(178,9798992004),(188,689133765310586932),(199,563003285104361501),(248,824246153117728854),(283,1148554809278128180),(296,6715326481397302394921),(329,123159664394264),(334,140200551833772),(337,1121500773102043188),(342,29319661219451688064376857),(365,12282388532),(401,136901614297140),(516,1491011),(618,123707272380444),(694,4612014803742120681494),(725,175930249388061),(740,10537312308),(816,828762948361232436),(832,1121496923536334900),(835,140754199961652),(838,3449113),(840,3514649),(858,3481897),(893,84631596599089313817501704),(915,101167016222772),(921,3514721),(952,14094213268),(1188,9408668240540568117398),(1246,1121498015665127448),(1351,10920801280799883444249),(1406,828762948696850495),(1413,1135007172124975158),(1415,1135017067729715261),(1418,69824827228191),(1434,21475328041),(1560,69825901084720),(1581,140204444491960),(1755,716156463525953590),(1805,136901412061238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2544077 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x60c0c481791b6d 0x221c585825103aa 0x341498c5b09da 0x18043d989bd023e) (w 0x2c00384b1000a 0x42be800910fa 0x386c000400d8006 0x2c003801f0012)) (q (w 0x34000857d10fa 0x16ac26a40138012 0x3c43b802d0dd2 0x34166801310f6) (w 0x14005800910fa 0x1c20480010afa 0x260f887fc800f 0xc8c16d80111155))) (q (q (w 0x2f40b2400d8006 0x1dc414e84a50027 0x1c9c34085c90cc2 0xc000832305b6) (w 0xc8c16d8010802b 0x51c3ee40118006 0x1a1c31f80150022 0x3429f80050c02)) (q (w 0xb6c393800b001e 0xc00380010646 0x27c0fb8142801b 0x1a3439980168033) (w 0x1f6c59a86e90dda 0x1ee444488b1161e 0x55c00940178c02 0xc8c16d83a11292)))) (q (q (q (w 0x63c3e540138006 0x4c1668487055a 0x18fc00a80170036 0xb6c39386010d0e) (w 0x3c006853f0016 0x1c000814d0646 0x62006c003000a 0xc19186810b92)) (q (w 0xe3400482a2802b 0x22f44638c3106f6 0x8dc16680030afa 0x2c008800d1176) (w 0x1c19182db0e4e 0xa8a004c0030002 0x1fec00bc0bd004a 0x22e46188b1506f6))) (q (q (w 0x66001857d115e 0x2c541bd80170f51 0x15f43df87c91862 0x15b43f540178006) (w 0x6e1668133162a 0x1f2c01686e90b55 0x7616688010fee 0x2a3c1da821315f9)) (q (w 0x1a3c34886b50dda 0x5400d801d0df6 0x15f400c801700ee 0xb6c3938009059a) (w 0x40a68323001e 0xc003800b000a 0x542b687de802f 0x22b43ff80770266))))) (q (w 0x5c11b80130526 0x3c0068005059a 0xb6c393800b0022 0x2400080070646) (w 0x6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h56 h58 h59 h64 h96 h106 h108 h110 h114 h116 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2544077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3974,(R u1 Z3 1),(R u1 Z3 1)⟩,Z920,Z1817,Z3158⟩,⟨⟨Z174,Z4060,Z174,Z174⟩,(R u85 Z1103 85),(R u56 Z2023 56),Z3415⟩,⟨Z476,Z1358,Z2385,Z3649⟩,⟨(R Z613 u108 108),(R u32 Z1557 32),(R u116 (R u114 Z2677 114) 116),Z3895⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3994,(R u1 Z37 1),(R u1 Z37 1)⟩,Z954,(R u37 Z1875 37),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z261,Z4098,Z261,Z261⟩,(R u21 Z1142 21),(R u121 (R u106 Z2093 106) 121),Z3491⟩,⟨(R u106 Z503 106),Z1423,Z2413,Z3721⟩,⟨Z688,Z1598,(R u56 Z2767 56),Z3915⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1010 u28 28),(R u37 Z1915 37),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z343,Z4128,Z343,Z343⟩,(R u56 Z1189 56),Z2211,Z3522⟩,⟨Z534,(R u85 Z1481 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3792⟩,⟨Z767,(R u101 (R u65 Z1698 65) 101),Z2850,Z3934⟩⟩,⟨⟨⟨Z139,Z4038,Z139,Z139⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z3341⟩,⟨⟨Z406,Z4157,Z406,Z406⟩,(R u121 Z1274 121),(R u110 Z2359 110),Z3612⟩,⟨Z557,(R u32 Z1515 32),(R u116 (R u114 Z2580 114) 116),Z3858⟩,⟨(R Z824 u96 96),Z1775,(R u121 Z2943 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3979,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z925 114),(R Z1841 u52 52),(R u110 Z3192 110)⟩,⟨⟨Z178,Z4079,Z178,Z178⟩,(R u85 Z1107 85),Z2029,Z3432⟩,⟨Z486,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2389,Z3656⟩,⟨(R Z617 u108 108),(R u32 Z1561 32),(R u116 (R u114 Z2688 114) 116),Z3899⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4000,(R u1 Z43 1),(R u1 Z43 1)⟩,Z962,(R u101 Z1891 101),Z3251⟩,⟨⟨Z284,Z4102,Z284,Z284⟩,(R u85 Z1156 85),(R u121 Z2106 121),Z3501⟩,⟨Z512,Z1430,Z2417,Z3756⟩,⟨(R (R Z697 u16 16) u46 46),(R Z1603 u96 96),(R u114 Z2797 114),Z3919⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4022,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1015 u28 28) u52 52),(R u110 (R u101 Z1936 101) 110),Z3319⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,(R u56 (R u32 Z1197 32) 56),(R (R Z2220 u108 108) u123 123),Z3563⟩,⟨Z542,(R u85 Z1490 85),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3818⟩,⟨Z775,(R (R Z1737 u42 42) u50 50),(R Z2856 u120 120),Z3939⟩⟩,⟨⟨⟨Z150,Z4044,Z150,Z150⟩,(R u85 Z1068 85),(R u101 Z1995 101),Z3359⟩,⟨⟨(R u65 Z434 65),Z4161,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1305,(R u110 (R u106 Z2366 106) 110),Z3616⟩,⟨Z565,Z1520,Z2613,Z3863⟩,⟨Z830,Z1788,(R u58 (R u57 Z2950 57) 58),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,Z930,(R u116 Z1847 116),(R u110 Z3204 110)⟩,⟨⟨Z182,Z4085,Z182,Z182⟩,(R u85 Z1112 85),Z2042,Z3437⟩,⟨(R u106 Z492 106),Z1373,Z2395,Z3663⟩,⟨Z645,Z1571,Z2700,Z3904⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4007,(R u65 Z63 65),(R u65 Z63 65)⟩,Z970,(R u101 Z1898 101),(R Z3262 u123 123)⟩,⟨⟨Z292,Z4108,Z292,Z292⟩,(R u85 Z1166 85),Z2170,Z3509⟩,⟨Z518,Z1440,Z2424,Z3761⟩,⟨(R u110 Z715 110),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u56 Z2811 56),Z3923⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u116 Z1031 116),Z1958,Z3325⟩,⟨⟨Z388,Z4139,Z388,Z388⟩,(R u56 (R u32 Z1202 32) 56),(R u110 (R u101 Z2304 101) 110),Z3570⟩,⟨Z546,(R u32 Z1501 32),Z2471,Z3826⟩,⟨Z807,(R u114 (R u106 Z1755 106) 114),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3943⟩⟩,⟨⟨⟨Z158,Z4049,Z158,Z158⟩,Z1076,(R u101 Z2000 101),Z3380⟩,⟨(R u65 Z450 65),Z1326,(R u110 Z2371 110),Z3620⟩,⟨(R (R Z589 u28 28) u44 44),Z1543,(R (R Z2619 u52 52) u59 59),Z3874⟩,⟨(R u85 (R u65 Z868 65) 85),Z1798,(R u116 Z3096 116),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,Z944,(R u116 Z1854 116),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z186,Z4092,Z186,Z186⟩,(R u21 Z1131 21),Z2052,Z3458⟩,⟨(R u106 Z498 106),(R Z1391 u123 123),Z2404,Z3680⟩,⟨(R Z666 u69 69),Z1592,(R u101 (R u85 Z2742 85) 101),Z3909⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4013,(R u65 Z67 65),(R u65 Z67 65)⟩,Z983,(R u37 Z1906 37),Z3296⟩,⟨⟨(R Z326 u5 5),Z4113,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1171 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3515⟩,⟨Z522,(R Z1446 u96 96),Z2428,Z3784⟩,⟨(R Z749 u16 16),Z1659,Z2823,Z3928⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4033,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1045 21),(R u37 Z1969 37),Z3333⟩,⟨⟨Z402,Z4151,Z402,Z402⟩,(R (R Z1232 u96 96) u120 120),(R u101 Z2316 101),Z3578⟩,⟨Z551,(R u32 Z1511 32),(R Z2486 u108 108),Z3830⟩,⟨Z814,Z1765,(R u121 Z2939 121),Z3948⟩⟩,⟨⟨⟨Z162,Z4055,Z162,Z162⟩,(R u21 Z1081 21),(R u56 Z2017 56),Z3395⟩,⟨Z465,(R Z1338 u122 122),(R u110 Z2375 110),Z3641⟩,⟨Z596,(R Z1550 u96 96),Z2639,Z3883⟩,⟨Z894,Z1809,(R u121 Z3138 121),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3975,(R u1 Z6 1),(R u1 Z6 1)⟩,Z921,Z1818,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z175,Z4062,Z175,Z175⟩,(R u85 Z1104 85),(R u56 Z2025 56),Z3417⟩,⟨Z480,(R (R Z1362 u25 25) u28 28),Z2386,Z3651⟩,⟨(R Z614 u108 108),(R u32 Z1558 32),(R u116 Z2681 116),Z3896⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3997,(R u1 Z38 1),(R u1 Z38 1)⟩,Z956,(R u37 (R Z1888 u5 5) 37),Z3240⟩,⟨⟨Z262,Z4099,Z262,Z262⟩,(R u21 Z1143 21),(R u121 (R u106 Z2096 106) 121),Z3495⟩,⟨(R u106 Z504 106),Z1424,Z2414,Z3722⟩,⟨(R Z692 u16 16),Z1599,(R u56 Z2768 56),Z3916⟩⟩,⟨⟨⟨Z87,Z4018,Z87,Z87⟩,(R (R Z1011 u28 28) u52 52),(R u110 (R u101 Z1933 101) 110),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z344,Z4130,Z344,Z344⟩,(R u56 (R u32 Z1191 32) 56),Z2214,Z3524⟩,⟨Z538,(R u85 Z1482 85),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3810⟩,⟨Z772,(R u101 (R u65 Z1703 65) 101),Z2851,Z3935⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,(R u85 Z1064 85),(R u101 Z1986 101),Z3351⟩,⟨⟨(R u1 Z408 1),Z4158,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1277 121),(R u110 (R u106 Z2361 106) 110),Z3613⟩,⟨Z558,(R u32 Z1516 32),(R u116 (R u114 Z2583 114) 116),Z3860⟩,⟨(R Z826 u96 96),Z1782,(R u121 Z2944 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3980,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z927 114),(R (R Z1842 u44 44) u52 52),Z3193⟩,⟨⟨Z179,Z4080,Z179,Z179⟩,(R u85 Z1109 85),(R u56 Z2030 56),Z3433⟩,⟨Z488,(R (R Z1366 u28 28) u59 59),Z2390,Z3658⟩,⟨Z618,(R u32 Z1562 32),(R u116 (R u114 Z2689 114) 116),Z3900⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4003,(R u1 Z44 1),(R u1 Z44 1)⟩,Z967,(R u101 Z1894 101),(R Z3258 u123 123)⟩,⟨⟨Z285,Z4104,Z285,Z285⟩,(R u85 Z1157 85),(R u110 (R u106 Z2150 106) 110),Z3505⟩,⟨Z515,Z1434,Z2418,Z3758⟩,⟨(R u110 Z701 110),(R u32 Z1608 32),(R u114 Z2798 114),Z3920⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u116 Z1019 116),(R u110 (R u101 Z1939 101) 110),Z3321⟩,⟨⟨(R Z378 u16 16),Z4135,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1199 32),(R (R Z2221 u108 108) u123 123),Z3564⟩,⟨Z543,(R u85 Z1493 85),(R u110 Z2463 110),Z3820⟩,⟨Z776,(R u106 Z1749 106),(R u56 Z2862 56),Z3940⟩⟩,⟨⟨⟨Z155,Z4045,Z155,Z155⟩,(R u85 Z1069 85),(R u101 Z1996 101),Z3372⟩,⟨⟨(R u65 Z440 65),Z4165,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1309 u25 25) u28 28),(R u110 (R u106 Z2367 106) 110),Z3617⟩,⟨Z567,Z1525,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3864⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,(R u58 (R u57 Z2953 57) 58),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,Z1848,(R Z3206 u122 122)⟩,⟨⟨Z183,Z4086,Z183,Z183⟩,Z1128,Z2044,Z3439⟩,⟨(R u106 Z495 106),Z1375,Z2399,Z3665⟩,⟨Z647,Z1572,(R u37 (R u21 Z2710 21) 37),Z3905⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,Z971,(R u101 Z1901 101),(R Z3263 u123 123)⟩,⟨⟨(R Z298 u69 69),Z4109,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),Z2188,Z3510⟩,⟨Z519,(R Z1441 u96 96),Z2425,Z3762⟩,⟨(R u110 Z717 110),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u56 Z2812 56),Z3924⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4029,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u116 Z1033 116),(R u37 Z1959 37),Z3326⟩,⟨⟨Z397,Z4140,Z397,Z397⟩,Z1214,(R u110 (R u101 Z2307 101) 110),Z3572⟩,⟨Z547,(R u32 Z1503 32),(R u110 Z2475 110),Z3827⟩,⟨Z808,(R u106 Z1756 106),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3944⟩⟩,⟨⟨⟨Z159,Z4051,Z159,Z159⟩,(R u21 Z1077 21),Z2009,Z3384⟩,⟨Z455,Z1328,(R u110 (R u106 Z2372 106) 110),Z3632⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1544,(R u116 Z2626 116),Z3875⟩,⟨(R u85 (R u65 Z873 65) 85),Z1799,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3991,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,(R u116 Z1863 116),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z187,Z4093,Z187,Z187⟩,(R u21 Z1132 21),(R Z2058 u120 120),Z3465⟩,⟨Z499,(R Z1392 u123 123),Z2409,Z3689⟩,⟨(R Z668 u69 69),Z1595,(R u101 (R u85 Z2745 85) 101),Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4014,(R u65 Z68 65),(R u65 Z68 65)⟩,Z984,(R u37 Z1908 37),Z3302⟩,⟨⟨Z331,Z4124,Z331,Z331⟩,Z1180,(R (R Z2195 u44 44) u59 59),Z3517⟩,⟨Z528,(R u21 Z1449 21),Z2430,Z3787⟩,⟨Z756,(R u37 (R u1 Z1666 1) 37),Z2824,Z3930⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),Z3335⟩,⟨⟨Z403,Z4152,Z403,Z403⟩,(R u121 Z1265 121),(R u101 Z2322 101),Z3579⟩,⟨Z554,(R u32 Z1512 32),(R u121 (R u114 Z2516 114) 121),Z3831⟩,⟨Z816,Z1770,(R u121 Z2940 121),Z3949⟩⟩,⟨⟨⟨Z164,Z4056,Z164,Z164⟩,(R u21 Z1083 21),(R u56 Z2019 56),Z3397⟩,⟨Z470,(R Z1339 u122 122),(R u110 Z2379 110),Z3642⟩,⟨Z597,Z1553,(R Z2646 u123 123),Z3884⟩,⟨Z897,Z1811,(R u121 Z3143 121),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3976,(R u1 Z15 1),(R u1 Z15 1)⟩,Z923,Z1825,(R u110 Z3187 110)⟩,⟨⟨Z176,Z4063,Z176,Z176⟩,(R u85 Z1105 85),Z2026,Z3427⟩,⟨(R Z481 u42 42),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2387,Z3652⟩,⟨(R Z615 u108 108),(R u32 Z1559 32),(R u116 Z2682 116),Z3897⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3998,(R u1 Z39 1),(R u1 Z39 1)⟩,Z957,(R u101 Z1889 101),Z3241⟩,⟨⟨(R Z270 u5 5),Z4100,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1144 21),(R u121 (R u106 Z2100 106) 121),Z3496⟩,⟨(R u106 Z505 106),Z1428,Z2415,Z3724⟩,⟨(R (R Z694 u16 16) u46 46),(R Z1600 u96 96),(R Z2778 u50 50),Z3917⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1934 101),Z3317⟩,⟨⟨Z346,Z4131,Z346,Z346⟩,(R u32 Z1193 32),(R (R Z2217 u108 108) u123 123),Z3525⟩,⟨Z539,(R u85 Z1487 85),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3816⟩,⟨Z773,(R u101 (R u65 Z1704 65) 101),Z2852,Z3937⟩⟩,⟨⟨⟨Z147,Z4041,Z147,Z147⟩,(R u85 Z1065 85),(R u101 Z1987 101),Z3352⟩,⟨⟨(R u1 Z411 1),Z4159,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1282,(R u110 (R u106 Z2362 106) 110),Z3614⟩,⟨Z559,Z1517,(R (R u114 Z2592 114) u122 122),Z3861⟩,⟨(R Z827 u96 96),Z1785,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3981,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z928 114),(R (R Z1843 u44 44) u52 52),(R u110 Z3198 110)⟩,⟨⟨Z180,Z4083,Z180,Z180⟩,(R u85 Z1110 85),(R u56 Z2031 56),Z3434⟩,⟨(R u106 Z489 106),(R (R Z1367 u25 25) u59 59),Z2392,Z3660⟩,⟨Z621,(R u32 Z1563 32),(R u116 Z2693 116),Z3901⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,Z968,(R u101 Z1895 101),(R Z3259 u123 123)⟩,⟨⟨Z286,Z4105,Z286,Z286⟩,(R u85 Z1158 85),(R u110 (R u106 Z2161 106) 110),Z3506⟩,⟨Z516,Z1435,Z2420,Z3759⟩,⟨(R u110 Z706 110),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R Z2803 u120 120),Z3921⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4025,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u116 Z1022 116),(R u110 (R u101 Z1940 101) 110),Z3322⟩,⟨⟨(R Z379 u16 16),Z4136,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u56 (R u32 Z1200 32) 56),(R Z2222 u123 123),Z3568⟩,⟨Z544,Z1496,(R u110 Z2464 110),Z3823⟩,⟨Z804,(R u114 (R u106 Z1752 106) 114),(R u56 Z2869 56),Z3941⟩⟩,⟨⟨⟨Z156,Z4047,Z156,Z156⟩,(R u85 Z1073 85),(R u101 Z1997 101),Z3375⟩,⟨⟨(R u65 Z446 65),Z4166,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1319,(R u110 (R u106 Z2368 106) 110),Z3618⟩,⟨(R (R Z586 u16 16) u28 28),Z1532,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),Z1796,Z3052,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3985,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,(R u116 Z1850 116),Z3211⟩,⟨⟨Z184,Z4089,Z184,Z184⟩,Z1129,Z2046,Z3452⟩,⟨Z496,(R Z1389 u123 123),Z2400,Z3668⟩,⟨Z648,Z1579,(R u37 (R u21 Z2716 21) 37),Z3906⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4011,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,(R u101 (R Z1904 u69 69) 101),Z3291⟩,⟨⟨Z300,Z4111,Z300,Z300⟩,(R u85 Z1168 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3512⟩,⟨Z520,(R Z1442 u96 96),Z2426,Z3763⟩,⟨Z724,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u56 Z2813 56),Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4031,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1036,(R u37 Z1960 37),Z3327⟩,⟨⟨Z400,Z4148,Z400,Z400⟩,Z1220,(R u110 (R u101 Z2310 101) 110),Z3575⟩,⟨Z548,(R u32 Z1504 32),(R u110 Z2476 110),Z3828⟩,⟨Z810,(R u114 Z1757 114),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3945⟩⟩,⟨⟨⟨Z160,Z4052,Z160,Z160⟩,(R u21 Z1078 21),Z2011,Z3388⟩,⟨Z459,(R Z1336 u122 122),(R u110 (R u106 Z2373 106) 110),Z3635⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1545,(R u116 Z2627 116),Z3880⟩,⟨(R u85 (R u65 Z875 65) 85),Z1800,(R u121 Z3132 121),Z3965⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,Z946,(R Z1866 u108 108),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z190,Z4094,Z190,Z190⟩,(R u21 Z1133 21),(R Z2062 u120 120),Z3467⟩,⟨(R u106 Z500 106),(R Z1393 u123 123),Z2411,Z3716⟩,⟨(R Z669 u69 69),Z1596,(R u101 (R u85 Z2746 85) 101),Z3912⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4015,(R u65 Z69 65),(R u65 Z69 65)⟩,Z985,(R u37 Z1909 37),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z334,Z4126,Z334,Z334⟩,Z1182,(R (R Z2196 u41 41) u59 59),Z3519⟩,⟨Z531,(R u21 Z1461 21),Z2432,Z3789⟩,⟨Z757,(R u37 (R u1 Z1672 1) 37),Z2832,Z3931⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),(R u37 Z1972 37),Z3337⟩,⟨⟨Z404,Z4153,Z404,Z404⟩,(R u121 Z1268 121),(R u110 (R u106 Z2356 106) 110),Z3602⟩,⟨Z555,(R u32 Z1513 32),(R u116 (R u114 Z2570 114) 116),Z3832⟩,⟨Z818,Z1773,(R u121 Z2941 121),Z3951⟩⟩,⟨⟨⟨Z172,Z4058,Z172,Z172⟩,(R u21 Z1085 21),Z2020,Z3399⟩,⟨Z471,(R Z1340 u122 122),Z2382,Z3644⟩,⟨Z599,(R u32 Z1554 32),(R u116 (R u114 Z2675 114) 116),Z3885⟩,⟨(R Z906 u50 50),Z1813,(R u121 Z3144 121),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u114 Z924 114),(R (R Z1839 u44 44) u52 52),Z3188⟩,⟨⟨Z177,Z4064,Z177,Z177⟩,(R u85 Z1106 85),(R u56 Z2028 56),Z3428⟩,⟨(R Z484 u42 42),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2388,Z3654⟩,⟨(R Z616 u108 108),(R u32 Z1560 32),(R u116 (R u114 Z2687 114) 116),Z3898⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3999,(R u1 Z41 1),(R u1 Z41 1)⟩,Z959,(R u101 Z1890 101),Z3247⟩,⟨⟨(R Z272 u5 5),Z4101,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1154,(R u121 Z2102 121),Z3500⟩,⟨Z506,Z1429,Z2416,Z3752⟩,⟨(R (R Z695 u16 16) u46 46),(R Z1601 u96 96),(R u114 Z2796 114),Z3918⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4021,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1935 101),Z3318⟩,⟨⟨(R Z352 u69 69),Z4132,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u56 Z1195 56),(R (R Z2219 u108 108) u123 123),Z3543⟩,⟨Z541,(R u85 Z1488 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3817⟩,⟨Z774,Z1712,(R Z2855 u120 120),Z3938⟩⟩,⟨⟨⟨Z149,Z4043,Z149,Z149⟩,(R u85 Z1066 85),(R u101 Z1988 101),Z3353⟩,⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,(R u110 Z2365 110),Z3615⟩,⟨Z564,Z1519,Z2594,Z3862⟩,⟨(R Z829 u96 96),Z1787,(R u58 (R u57 Z2947 57) 58),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3982,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u114 Z929 114),(R (R Z1844 u44 44) u52 52),(R u110 Z3200 110)⟩,⟨⟨Z181,Z4084,Z181,Z181⟩,(R u85 Z1111 85),Z2033,Z3436⟩,⟨Z491,Z1370,Z2394,Z3661⟩,⟨Z622,Z1566,(R (R u116 Z2698 116) u120 120),Z3902⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,(R u101 Z1896 101),(R Z3260 u123 123)⟩,⟨⟨Z287,Z4107,Z287,Z287⟩,(R u85 Z1159 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3508⟩,⟨Z517,Z1436,Z2421,Z3760⟩,⟨(R u110 Z713 110),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2806,Z3922⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u116 Z1025 116),(R u101 Z1941 101),Z3323⟩,⟨⟨Z386,Z4138,Z386,Z386⟩,(R u56 Z1201 56),Z2276,Z3569⟩,⟨Z545,Z1500,(R u110 Z2465 110),Z3824⟩,⟨Z805,(R u106 Z1753 106),(R u56 Z2875 56),Z3942⟩⟩,⟨⟨⟨Z157,Z4048,Z157,Z157⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),Z3376⟩,⟨⟨(R u65 Z449 65),Z4167,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1325,(R u110 Z2370 110),Z3619⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1533,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),Z1797,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,Z943,Z1851,Z3231⟩,⟨⟨Z185,Z4090,Z185,Z185⟩,(R u21 Z1130 21),Z2048,Z3456⟩,⟨Z497,(R Z1390 u123 123),Z2401,Z3670⟩,⟨Z657,Z1591,(R u101 (R u85 Z2736 85) 101),Z3908⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4012,(R u65 Z66 65),(R u65 Z66 65)⟩,Z982,Z1905,Z3293⟩,⟨⟨(R Z322 u5 5),Z4112,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1170 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3514⟩,⟨Z521,(R Z1445 u96 96),Z2427,Z3764⟩,⟨(R Z747 u16 16),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u56 Z2814 56),Z3927⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1044 21),(R u37 Z1961 37),Z3328⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,(R (R Z1230 u96 96) u120 120),(R u110 (R u101 Z2311 101) 110),Z3577⟩,⟨Z550,Z1506,(R u110 Z2477 110),Z3829⟩,⟨Z812,(R u114 (R u106 Z1758 106) 114),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3947⟩⟩,⟨⟨⟨Z161,Z4053,Z161,Z161⟩,(R u21 Z1080 21),Z2016,Z3394⟩,⟨Z460,(R Z1337 u122 122),(R u110 (R u106 Z2374 106) 110),Z3639⟩,⟨Z594,(R Z1547 u96 96),(R u116 Z2630 116),Z3881⟩,⟨Z883,Z1808,(R u121 Z3137 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3993,(R u1 Z36 1),(R u1 Z36 1)⟩,Z953,(R u37 Z1873 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z191,Z4097,Z191,Z191⟩,(R u21 Z1140 21),(R Z2063 u120 120),Z3488⟩,⟨(R u106 Z501 106),Z1422,Z2412,Z3719⟩,⟨Z671,Z1597,Z2753,Z3913⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,Z989,(R u37 Z1911 37),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z335,Z4127,Z335,Z335⟩,(R u32 Z1187 32),Z2207,Z3521⟩,⟨Z532,(R u85 Z1475 85),Z2435,Z3791⟩,⟨Z760,(R u101 (R u65 Z1692 65) 101),Z2849,Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4037,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1061 85),Z1983,Z3339⟩,⟨⟨Z405,Z4156,Z405,Z405⟩,(R u121 Z1271 121),(R u110 Z2358 110),Z3610⟩,⟨Z556,(R u32 Z1514 32),(R u116 (R u114 Z2571 114) 116),Z3854⟩,⟨Z821,Z1774,(R u121 Z2942 121),Z3952⟩⟩,⟨⟨⟨Z173,Z4059,Z173,Z173⟩,(R u21 Z1086 21),Z2022,Z3412⟩,⟨Z473,Z1341,Z2383,Z3645⟩,⟨Z612,(R u32 Z1556 32),(R u116 (R u114 Z2676 114) 116),Z3886⟩,⟨(R Z908 u50 50),Z1814,Z3155,Z3972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
