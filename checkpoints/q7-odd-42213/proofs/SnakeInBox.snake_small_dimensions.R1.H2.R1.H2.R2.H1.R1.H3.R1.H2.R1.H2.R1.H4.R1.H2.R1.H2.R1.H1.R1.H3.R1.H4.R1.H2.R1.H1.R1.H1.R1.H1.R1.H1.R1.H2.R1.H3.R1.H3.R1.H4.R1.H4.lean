import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s2687961 : Store4 := (node (node (node (node (node (lf 141841429446660) (lf 5704884293) (lf 141304224751841) (lf 15302574180)) (node (lf 119857371898002) (lf 6510223439) (lf 3522881) (lf 119857371898002)) (node (lf 7315267629) (lf 123710025195735) (lf 3252619) (lf 7315267629)) (node (lf 136351858458792) (lf 1067481769849749676) (lf 15436374118) (lf 136351858458792))) (node (node (lf 9463472261) (lf 118211393151111) (lf 3514795) (lf 138553766936676)) (node (lf 1351717) (lf 1531274456545771540) (lf 3342667) (lf 1351717)) (node (lf 4228243495) (lf 8302034753247350751392) (lf 3539325) (lf 4228243495)) (node (lf 4362575917) (lf 202317522370608) (lf 136350717116456) (lf 4362575917))) (node (node (lf 335881) (lf 1794243) (lf 3375401) (lf 335881)) (node (lf 3154452519) (lf 6376104027) (lf 3408225) (lf 3154452519)) (node (lf 3288702993) (lf 129757943210148) (lf 123154966773776) (lf 3288702993)) (node (lf 4362592303) (lf 3080313) (lf 123158187999296) (lf 4362592303))) (node (node (lf 172037) (lf 15906480269) (lf 3391797) (lf 172037)) (node (lf 128105521225897) (lf 8389402717) (lf 3457383) (lf 128105521225897)) (node (lf 1387141674136125460) (lf 876643) (lf 1925278) (lf 1387141674136125460)) (node (lf 106115557171377) (lf 1711436586065559612) (lf 15436636262) (lf 106115557171377)))) (node (node (node (lf 1204359) (lf 6778560517) (lf 141304157634784) (lf 16644751480)) (node (lf 999887088878043278) (lf 794705) (lf 3211591) (lf 999887088878043278)) (node (lf 7315365933) (lf 123710025097375) (lf 3449251) (lf 7315365933)) (node (lf 4228341811) (lf 7449927759) (lf 16644333688) (lf 4228341811))) (node (node (lf 13221666949) (lf 180325276237892) (lf 3375385) (lf 138553901154406)) (node (lf 55528894308389) (lf 119311307415701) (lf 3391829) (lf 55528894308389)) (node (lf 7449600047) (lf 9445746396616225063072) (lf 3441023) (lf 7449600047)) (node (lf 8389107765) (lf 1007715) (lf 13087703092) (lf 8389107765))) (node (node (lf 1171471) (lf 5436448837) (lf 3522857) (lf 1171471)) (node (lf 10847144907794660253730) (lf 1810525) (lf 3514795) (lf 10847144907794660253730)) (node (lf 91880723694654925561987088) (lf 1892455) (lf 136349106503696) (lf 91880723694654925561987088)) (node (lf 516143) (lf 3080313) (lf 15772155968) (lf 516143))) (node (node (lf 5704425477) (lf 7449747535) (lf 3522869) (lf 5704425477)) (node (lf 8560081976655523119240) (lf 8389369933) (lf 3309933) (lf 8560081976655523119240)) (node (lf 103366442524820) (lf 1941613) (lf 12080930868) (lf 103366442524820)) (node (lf 9445602264933595545760) (lf 140754468831452) (lf 16644595832) (lf 9445602264933595545760)))) (node (node (node (lf 1597587) (lf 97926681115943859833552900) (lf 3195139) (lf 15033262176)) (node (lf 123705863954577) (lf 123709085556881) (lf 3424585) (lf 123705863954577)) (node (lf 15906218149) (lf 193520556818524) (lf 3187075) (lf 15906218149)) (node (lf 35738222026805) (lf 7449927759) (lf 13087604776) (lf 35738222026805))) (node (node (lf 13356032135) (lf 12175328519692063703106) (lf 3490073) (lf 16913358972)) (node (lf 88253503491431971867082756) (lf 118761551593620) (lf 3539285) (lf 88253503491431971867082756)) (node (lf 8781505959783715618958) (lf 55531981545509) (lf 10604380176) (lf 8781505959783715618958)) (node (lf 139100906021045) (lf 811059) (lf 126455917625396) (lf 139100906021045))) (node (node (lf 113811198828687) (lf 7315628109) (lf 3260715) (lf 113811198828687)) (node (lf 26940786663461) (lf 68725718605909) (lf 3391845) (lf 26940786663461)) (node (lf 106114751766673) (lf 1612349146650951718) (lf 12886196288) (lf 106114751766673)) (node (lf 1581121) (lf 8389615707) (lf 14228676692) (lf 1581121))) (node (node (lf 117110136283283) (lf 14027448519) (lf 3473719) (lf 117110136283283)) (node (lf 10994736881380318609442) (lf 123709890928845) (lf 3408241) (lf 10994736881380318609442)) (node (lf 516147) (lf 8389501005) (lf 14227767331) (lf 516147)) (node (lf 1597507) (lf 1153060608667254972) (lf 123159530176596) (lf 1597507)))) (node (node (node (lf 4630585349) (lf 1026932878448541828) (lf 3326211) (lf 126459138850916)) (node (lf 319523) (lf 1744981) (lf 3195211) (lf 319523)) (node (lf 1433647) (lf 123709890961617) (lf 3416479) (lf 1433647)) (node (lf 8389107771) (lf 7449976881) (lf 125355600674856) (lf 8389107771))) (node (node (lf 73733) (lf 1925325) (lf 3227941) (lf 73733)) (node (lf 99517145063557) (lf 136903762043093) (lf 3293535) (lf 99517145063557)) (node (lf 4362477615) (lf 1603336999258325028) (lf 105562780467216) (lf 4362477615)) (node (lf 139100905971885) (lf 2040023) (lf 138550545711156) (lf 139100905971885))) (node (node (lf 7674638256168252850312) (lf 15906480325) (lf 3506479) (lf 7674638256168252850312)) (node (lf 1333088032240467976) (lf 68725987057749) (lf 3539301) (lf 1333088032240467976)) (node (lf 483379) (lf 136355080093864) (lf 15033679968) (lf 483379)) (node (lf 175926223028272) (lf 2072701) (lf 15033983072) (lf 175926223028272))) (node (node (lf 172041) (lf 8781650092566125265038) (lf 3408193) (lf 172041)) (node (lf 1053944579064430754) (lf 1826911) (lf 3506545) (lf 1053944579064430754)) (node (lf 106115288703145) (lf 68726792429613) (lf 15033720928) (lf 106115288703145)) (node (lf 811075) (lf 210014909087838) (lf 15772319828) (lf 811075))))) (node (node (node (node (lf 1106053) (lf 6778626117) (lf 141304224751809) (lf 15436791910)) (node (lf 119859250946194) (lf 6510223437) (lf 3547567) (lf 119859250946194)) (node (lf 4094009381) (lf 123710025195679) (lf 3375481) (lf 4094009381)) (node (lf 4228358203) (lf 1135037413930401964) (lf 1335403) (lf 4228358203))) (node (node (lf 10000343173) (lf 127008023044231) (lf 3547567) (lf 15435915366)) (node (lf 29140078370853) (lf 1531270608053633044) (lf 3227987) (lf 29140078370853)) (node (lf 3154436111) (lf 9445746397716005191840) (lf 3359103) (lf 3154436111)) (node (lf 68723839311917) (lf 1657385143260282928) (lf 138549740404776) (lf 68723839311917))) (node (node (lf 92918464454791) (lf 1925339) (lf 3408169) (lf 92918464454791)) (node (lf 56628003282983) (lf 6376087635) (lf 3440993) (lf 56628003282983)) (node (lf 4362477609) (lf 127558718357668) (lf 125353990062096) (lf 4362477609)) (node (lf 532543) (lf 3080313) (lf 125357211287616) (lf 532543))) (node (node (lf 434197) (lf 1695823) (lf 3424565) (lf 434197)) (node (lf 128105521160329) (lf 68725718556749) (lf 3506535) (lf 128105521160329)) (node (lf 1387137825643986964) (lf 1007723) (lf 16644292728) (lf 1387137825643986964)) (node (lf 106115557171361) (lf 14020088513050138345532) (lf 1925187) (lf 106115557171361)))) (node (node (node (lf 1335431) (lf 55531042086981) (lf 141303889002688) (lf 16913186940)) (node (lf 999903581619609754) (lf 663569) (lf 3227975) (lf 999903581619609754)) (node (lf 11879686285) (lf 122610245099679) (lf 3473785) (lf 11879686285)) (node (lf 12685107355) (lf 7449927727) (lf 16912769148) (lf 12685107355))) (node (node (lf 11208302727) (lf 180324605132808) (lf 3408153) (lf 16643981419)) (node (lf 55528088969221) (lf 121510330671253) (lf 3424597) (lf 55528088969221)) (node (lf 91277957943850287122137102) (lf 6913040483) (lf 3473791) (lf 91277957943850287122137102)) (node (lf 8389107757) (lf 1007699) (lf 116560312827956) (lf 8389107757))) (node (node (lf 87420906365063) (lf 6241787981) (lf 3162411) (lf 87420906365063)) (node (lf 96218610196615) (lf 53332555817045) (lf 3539297) (lf 96218610196615)) (node (lf 106114751783081) (lf 61029808365607) (lf 1335454) (lf 106114751783081)) (node (lf 106115691405471) (lf 16711884985) (lf 136352327729216) (lf 106115691405471))) (node (node (lf 5704687637) (lf 6375989319) (lf 3359031) (lf 5704687637)) (node (lf 8560118009301034123400) (lf 123709890978005) (lf 3342701) (lf 8560118009301034123400)) (node (lf 101167217803412) (lf 8389501029) (lf 12886237248) (lf 101167217803412)) (node (lf 9445602264933595480224) (lf 140754468831420) (lf 16912449603) (lf 9445602264933595480224)))) (node (node (node (lf 873787397950718084) (lf 125908377247941) (lf 3227907) (lf 15772418144)) (node (lf 123708011454623) (lf 114912791199888) (lf 3457353) (lf 123708011454623)) (node (lf 12684992653) (lf 193520556818512) (lf 3219847) (lf 12684992653)) (node (lf 4362575931) (lf 7449927727) (lf 116559507521576) (lf 4362575931))) (node (node (lf 891803995215036551) (lf 1695949) (lf 3522841) (lf 138555109113976)) (node (lf 88255274378863047984037892) (lf 120960574849172) (lf 3211615) (lf 88255274378863047984037892)) (node (lf 1450033) (lf 59930162274341) (lf 10939924496) (lf 1450033)) (node (lf 106115557138605) (lf 679987) (lf 12080472116) (lf 106115557138605))) (node (node (lf 10035389090457605750792) (lf 14832771277) (lf 3309867) (lf 10035389090457605750792)) (node (lf 26940786663433) (lf 6241869909) (lf 3424613) (lf 26940786663433)) (node (lf 106114751733905) (lf 128108608659625) (lf 1597598) (lf 106114751733905)) (node (lf 35738356260913) (lf 8389615675) (lf 1753155) (lf 35738356260913))) (node (node (lf 117110136283269) (lf 14966989007) (lf 3506487) (lf 117110136283269)) (node (lf 1433763) (lf 139103322218709) (lf 3441009) (lf 1433763)) (node (lf 417831) (lf 8389500973) (lf 14228414548) (lf 417831)) (node (lf 565315) (lf 8255299679) (lf 125358553464916) (lf 565315)))) (node (node (node (lf 2483200005) (lf 1630279) (lf 3350935) (lf 15301697636)) (node (lf 417827) (lf 51132995625029) (lf 3244363) (lf 417827)) (node (lf 3288719399) (lf 123709890961569) (lf 3441021) (lf 3288719399)) (node (lf 35738221977645) (lf 7449747505) (lf 126455112319016) (lf 35738221977645))) (node (node (lf 2751602697) (lf 1695939) (lf 3309861) (lf 2751602697)) (node (lf 125906229469349) (lf 136904298930391) (lf 3318163) (lf 125906229469349)) (node (lf 35737416605737) (lf 1603340847750348836) (lf 13087408144) (lf 35737416605737)) (node (lf 1564735) (lf 1892567) (lf 13087801408) (lf 1564735))) (node (node (lf 7674638256168252833928) (lf 13758931085) (lf 3178801) (lf 7674638256168252833928)) (node (lf 1333091880732508168) (lf 6510321749) (lf 3359079) (lf 1333091880732508168)) (node (lf 1482805) (lf 1925227) (lf 15302115428) (lf 1482805)) (node (lf 175926223011888) (lf 68726792364093) (lf 15301640259) (lf 175926223011888))) (node (node (lf 18790645768) (lf 1712209) (lf 3440961) (lf 18790645768)) (node (lf 1417261) (lf 6510338139) (lf 3539313) (lf 1417261)) (node (lf 136902151184565) (lf 110016824868412175078228012) (lf 15301640227) (lf 136902151184565)) (node (lf 1614019) (lf 210014909087806) (lf 136353669906516) (lf 1614019))))) (node (node (node (node (lf 1335429) (lf 6778691653) (lf 141304224555201) (lf 1753195)) (node (lf 1279055281267048460) (lf 663629) (lf 3178821) (lf 1279055281267048460)) (node (lf 3020201997) (lf 123710025162959) (lf 3408249) (lf 3020201997)) (node (lf 4094124083) (lf 1957999) (lf 1925283) (lf 4094124083))) (node (node (lf 10000375941) (lf 1035941177349128326) (lf 3383707) (lf 15772467302)) (node (lf 55528357437477) (lf 1531274456545656852) (lf 3277139) (lf 55528357437477)) (node (lf 7449468967) (lf 9445746397716005126304) (lf 3383707) (lf 7449468967)) (node (lf 8389140541) (lf 202317522141232) (lf 105565196386356) (lf 8389140541))) (node (node (lf 1155085) (lf 1053962173398220994) (lf 3424553) (lf 1155085)) (node (lf 6912548903) (lf 8255168603) (lf 3473761) (lf 6912548903)) (node (lf 3288670225) (lf 129757741613220) (lf 9664552976) (lf 3288670225)) (node (lf 4362592303) (lf 3080313) (lf 126456722931776) (lf 4362592303))) (node (node (lf 696341) (lf 5436465223) (lf 3473717) (lf 696341)) (node (lf 6789194545579406164104) (lf 6241820749) (lf 3539303) (lf 6789194545579406164104)) (node (lf 1387141674136010772) (lf 1941739) (lf 16912728188) (lf 1387141674136010772)) (node (lf 141300197728433) (lf 1711436585126035516) (lf 1597547) (lf 141300197728433)))) (node (node (node (lf 1597575) (lf 46734412128261) (lf 3162371) (lf 125359358771296)) (node (lf 999903581619609742) (lf 6510223377) (lf 3342663) (lf 999903581619609742)) (node (lf 15906250925) (lf 122609976598687) (lf 3506553) (lf 15906250925)) (node (lf 104466222637210) (lf 909391) (lf 105564391079976) (lf 104466222637210))) (node (node (lf 13355786375) (lf 180325276237832) (lf 3424537) (lf 16644923512)) (node (lf 55528894341157) (lf 120960776315076) (lf 3473749) (lf 55528894341157)) (node (lf 11879702695) (lf 106993846205060452603936802) (lf 3506559) (lf 11879702695)) (node (lf 106115557187765) (lf 1007667) (lf 14362771508) (lf 106115557187765))) (node (node (lf 96217938927759) (lf 6241755205) (lf 3195179) (lf 96217938927759)) (node (lf 127004935774343) (lf 68725987057755) (lf 3309923) (lf 127004935774343)) (node (lf 106114751783057) (lf 1612349146651181126) (lf 11275583528) (lf 106114751783057)) (node (lf 106115691307167) (lf 1153058409375531192) (lf 138551351017536) (lf 106115691307167))) (node (node (lf 5704687637) (lf 7449731143) (lf 3408183) (lf 5704687637)) (node (lf 8560118009301034107016) (lf 139103322218715) (lf 3285391) (lf 8560118009301034107016)) (node (lf 103366241058964) (lf 7315693645) (lf 1335363) (lf 103366241058964)) (node (lf 9445602264933327044768) (lf 140754468700348) (lf 16913031292) (lf 9445602264933327044768)))) (node (node (node (lf 1409359877) (lf 125908377182341) (lf 3252619) (lf 136354475212896)) (node (lf 123708011454609) (lf 6107603027) (lf 3490121) (lf 123708011454609)) (node (lf 15906349229) (lf 193520556802128) (lf 3375485) (lf 15906349229)) (node (lf 68723839311931) (lf 131407344877742) (lf 14362673192) (lf 68723839311931))) (node (node (lf 1122313) (lf 1679555) (lf 3522845) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 122060287959238) (lf 3244383) (lf 88255274414894044026257412)) (node (lf 35737416622121) (lf 1603340847750594628) (lf 92368640737296) (lf 35737416622121)) (node (lf 139101174472885) (lf 1666398938913718322) (lf 15772057652) (lf 139101174472885))) (node (node (lf 7674566190327676371080) (lf 15906513101) (lf 3326251) (lf 7674566190327676371080)) (node (lf 26940786647049) (lf 8389369947) (lf 3457381) (lf 26940786647049)) (node (lf 434227) (lf 136904835899561) (lf 14228373588) (lf 434227)) (node (lf 1441187619047702576) (lf 1007707) (lf 1753283) (lf 1441187619047702576))) (node (node (lf 98966046916740) (lf 14027448463) (lf 3522871) (lf 98966046916740)) (node (lf 1925295) (lf 139103322218701) (lf 3457393) (lf 1925295)) (node (lf 516135) (lf 7315497005) (lf 1753123) (lf 516135)) (node (lf 581699) (lf 8255168575) (lf 126458065109076) (lf 581699)))) (node (node (node (lf 4630683653) (lf 6912860231) (lf 3416479) (lf 15772450916)) (node (lf 811043) (lf 46734814781461) (lf 3260747) (lf 811043)) (node (lf 4228259887) (lf 141302345474257) (lf 3473789) (lf 4228259887)) (node (lf 4362575925) (lf 7315529777) (lf 11275165736) (lf 4362575925))) (node (node (lf 139273) (lf 1794255) (lf 3211559) (lf 139273)) (node (lf 125906229436549) (lf 136904298930389) (lf 3342687) (lf 125906229436549)) (node (lf 3288703017) (lf 130307766132933) (lf 116557896908816) (lf 3288703017)) (node (lf 4362592315) (lf 2039929) (lf 116561118134336) (lf 4362592315))) (node (node (lf 10403094675) (lf 15906611405) (lf 3211569) (lf 10403094675)) (node (lf 1333091880732491784) (lf 68725987057741) (lf 3408231) (lf 1333091880732491784)) (node (lf 33538661720085) (lf 893035) (lf 15436333158) (lf 33538661720085)) (node (lf 106115691421881) (lf 1711436586065690716) (lf 15302418532) (lf 106115691421881))) (node (node (lf 1269787) (lf 6510223439) (lf 3473729) (lf 1269787)) (node (lf 3288703013) (lf 6510338127) (lf 3359091) (lf 3288703013)) (node (lf 136901614280873) (lf 139104127590605) (lf 15302156388) (lf 136901614280873)) (node (lf 1630403) (lf 210014908956734) (lf 138552693194836) (lf 1630403))))) (node (node (node (node (lf 1597573) (lf 5704818693) (lf 141303956119745) (lf 1925334)) (node (lf 1279072873453092876) (lf 6510223437) (lf 3227973) (lf 1279072873453092876)) (node (lf 7315234853) (lf 123710025162911) (lf 3424633) (lf 7315234853)) (node (lf 8254890043) (lf 909415) (lf 16643981347) (lf 8254890043))) (node (node (lf 13221601413) (lf 5436399685) (lf 3457297) (lf 136354877866086)) (node (lf 29139809902597) (lf 121510599237781) (lf 3375445) (lf 29139809902597)) (node (lf 4228243471) (lf 9445746397715736690848) (lf 3408255) (lf 4228243471)) (node (lf 4094074925) (lf 202317387923504) (lf 12080144436) (lf 4094074925))) (node (node (lf 112161729912964) (lf 1679437) (lf 3457321) (lf 112161729912964)) (node (lf 6912598055) (lf 122060556427418) (lf 3490145) (lf 6912598055)) (node (lf 4362477585) (lf 1062977070777794724) (lf 15771762704) (lf 4362477585)) (node (lf 516155) (lf 3080313) (lf 12885778496) (lf 516155))) (node (node (lf 3556941829) (lf 6376005711) (lf 3506485) (lf 3556941829)) (node (lf 8560118009301034123428) (lf 8389369941) (lf 3244397) (lf 8560118009301034123428)) (node (lf 103366442524836) (lf 1958123) (lf 11275624488) (lf 103366442524836)) (node (lf 7121298999747529801888) (lf 141304224653501) (lf 16643981379) (lf 7121298999747529801888)))) (node (node (node (lf 1335443) (lf 55531042021381) (lf 3187075) (lf 126458870415456)) (node (lf 106113677910161) (lf 123709085573265) (lf 3408201) (lf 106113677910161)) (node (lf 11611185293) (lf 1843297) (lf 3539321) (lf 11611185293)) (node (lf 1548349) (lf 909359) (lf 11274838056) (lf 1548349))) (node (node (lf 13355835527) (lf 180325276221448) (lf 3473689) (lf 16912449643)) (node (lf 55528894275589) (lf 120960776315028) (lf 3490133) (lf 55528894275589)) (node (lf 16040583343) (lf 1876069) (lf 3539327) (lf 16040583343)) (node (lf 139101174472891) (lf 811091) (lf 123157382692916) (lf 139101174472891))) (node (node (lf 113810124972175) (lf 7315497029) (lf 3244331) (lf 113810124972175)) (node (lf 1384489) (lf 6510321755) (lf 3375461) (lf 1384489)) (node (lf 106114751766697) (lf 1612349146651181094) (lf 12080889908) (lf 106114751766697)) (node (lf 105565935583406) (lf 1024123) (lf 14227767363) (lf 105565935583406))) (node (node (lf 46732801122309) (lf 7449862223) (lf 3424567) (lf 46732801122309)) (node (lf 483373) (lf 139103053766869) (lf 3375473) (lf 483373)) (node (lf 846777897163456660) (lf 7315693613) (lf 1597603) (lf 846777897163456660)) (node (lf 9445602263833815416992) (lf 139104060407996) (lf 14363033684) (lf 9445602263833815416992)))) (node (node (node (lf 2483101701) (lf 954875284410613892) (lf 3293443) (lf 138553498501216)) (node (lf 303139) (lf 1522266157712302146) (lf 3162443) (lf 303139)) (node (lf 15906218125) (lf 123710025212121) (lf 3391869) (lf 15906218125)) (node (lf 4094124085) (lf 7449976913) (lf 123156577386536) (lf 4094124085))) (node (node (lf 2751537157) (lf 1794253) (lf 3178789) (lf 2751537157)) (node (lf 99517413531813) (lf 123709622509781) (lf 3277151) (lf 99517413531813)) (node (lf 3288719401) (lf 1603340847750594596) (lf 98965710602256) (lf 3288719401)) (node (lf 139101174472877) (lf 2040039) (lf 136351522422836) (lf 139101174472877))) (node (node (lf 7674638256168252850316) (lf 14832738501) (lf 3457327) (lf 7674638256168252850316)) (node (lf 1333091880732508196) (lf 53332555767885) (lf 3506533) (lf 1333091880732508196)) (node (lf 3959857203) (lf 136355080093924) (lf 1753246) (lf 3959857203)) (node (lf 175926223028284) (lf 1007675) (lf 15033172035) (lf 175926223028284))) (node (node (lf 116558232961156) (lf 13893165199) (lf 3375425) (lf 116558232961156)) (node (lf 1925307) (lf 139103053717709) (lf 3482023) (lf 1925307)) (node (lf 170428463464486) (lf 68726792429645) (lf 1753251) (lf 170428463464486)) (node (lf 680003) (lf 7449862207) (lf 14227955796) (lf 680003)))) (node (node (node (lf 4630814725) (lf 1468229558850871362) (lf 3449251) (lf 136354743648356)) (node (lf 1351843) (lf 1531274456545771588) (lf 3293515) (lf 1351843)) (node (lf 7449485359) (lf 9445746397716005191888) (lf 3506557) (lf 7449485359)) (node (lf 68723839311925) (lf 202317522370640) (lf 15771959336) (lf 68723839311925))) (node (node (lf 2751602697) (lf 1925327) (lf 3309863) (lf 2751602697)) (node (lf 1368103) (lf 123159866687700) (lf 3375457) (lf 1368103)) (node (lf 4362477613) (lf 129757943210180) (lf 14362476560) (lf 4362477613)) (node (lf 4362592315) (lf 3080313) (lf 14362869824) (lf 4362592315))) (node (node (lf 1220629) (lf 14832738445) (lf 3375413) (lf 1220629)) (node (lf 101716168319113) (lf 6510321741) (lf 3424615) (lf 101716168319113)) (node (lf 1387141674136125476) (lf 909419) (lf 1294443) (lf 1387141674136125476)) (node (lf 106115691389105) (lf 1711436586065690684) (lf 15435874371) (lf 106115691389105))) (node (node (lf 102265185853586) (lf 663631) (lf 3506497) (lf 102265185853586)) (node (lf 4094042157) (lf 1576312652513886286) (lf 3391859) (lf 4094042157)) (node (lf 136902151184553) (lf 139104127590573) (lf 15435874339) (lf 136902151184553)) (node (lf 1613893) (lf 210014103650366) (lf 15034138720) (lf 1613893))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d621685090985 0xa7a31bc3cf07f9 0xff231cc3dd0756 0x1464268463b8756) (w 0x58231fc4f10c7b 0x11aa320c15500d6 0x146428b46438a4a 0x5da323c4c10c8b)) (q (w 0x2cc07881c90182 0x103c20a8437089e 0x1926000840d0826 0x148a325c38707f5) (w 0x1914278464d8a4a 0x19461cf83dd0c9f 0x674329c06302c1 0x100c20085c08cab))) (q (q (w 0x185c20385cc8caf 0x24c2b246578cae 0x3e232cc6170b9a 0xd3232dc1cb039a) (w 0x1494281465d8656 0xf1232fc3c30a46 0x130c330c41f0a0e 0x158c04985ca8cc7)) (q (w 0x146423c46658c2a 0x148c29284be8ccf 0x13f41da46698626 0x148c1fe44fd884a) (w 0x118a335c477084a 0xebc19c466d8a12 0x19c628c84a88cdf 0x11fc263c4c9098d)))) (q (q (q (w 0x19d633384608ce7 0x12aa33bc3cf07f1 0x130418a46798a12 0xf1233dc4a9083a) (w 0x12a433ec41d0a0a 0x2ec30e80f88cff 0xff2340c09f016e 0x1a161e786838386)) (q (w 0x11ea343c52508ed 0x1a260ec86618cc2 0x3e2345c64308ed 0x19f4230468d829e) (w 0x1a3e0aa81630cfb 0x5da348c017002a 0x762091c1270246 0x1a4e33081278386))) (q (q (w 0x13ba34ac15502c5 0x198c18946978a4a 0x114c25d849e8cc7 0x5a234cc0f10462) (w 0x6d41f6469b80e2 0x3c420d84548d3b 0x118428c850488ab 0x1a861c383fe8d3f)) (q (w 0x4a351c51908c1 0x119a2f4c5890bd2 0x12b2352c4af0992 0xa8c353c4d509ee) (w 0x1a1c29146a98672 0x19ee33d82a48d0f 0xfc2355c4c9095d 0x142428346ad86d2))))) (q (q (q (q (w 0x1ac633885048d5f 0xff226dc52509b5 0xeb41fe452587aa 0x1ad61d982a28d67) (w 0x148a229c45301e1 0x1ade1fd86978d2e 0x152e2a585530025 0x146a2a9c68b03ad)) (q (w 0xf840b0866d8cda 0xf3c03182e10352 0x146a35cc1550d17 0x19b41f046bb8a12) (w 0x1af60e181d68cdb 0xf7a35fc3cf07c1 0x70c0bb46c1879e 0x1b16212846b0d87))) (q (q (w 0x154e0e1855302ed 0x11ea333c6670a2d 0x11da363c4450a12 0x1242362c1270d8a) (w 0x142423746c98a12 0x1404209446f8a52 0x1b36000844f0d97 0x1112367c1b901f1)) (q (w 0x1b4627984458a12 0x1b3a159c2c90565 0x1b2c24d41b18362 0x362365c2310002) (w 0x191c1f046cf803e 0x5540af46d3862a 0x12a428c848e8dab 0x1b6616d83148daf)))) (q (q (q (w 0x5da36dc3b102ed 0x106c20c46dd82aa 0x106e1d783348833 0x107425484d1053e) (w 0x1b7e1e783dc89a3 0xa82370c3af0545 0xc52371c2db00da 0x75a323c3dd0c8e)) (q (w 0x19d40eb46738ce6 0xa2418a467582c2 0x1b9e0a181d88dcb 0xf7a374c66707bd) (w 0x132424a46eb86e6 0x1bbe1cc83de8ddb 0x1ec219c4230865 0x1bce020822c8de3))) (q (q (w 0xa9237ac28d0625 0x146a37bc065040a 0xdac1ee46f98cf2 0xf841d582a08df7) (w 0x107c210851b095e 0x2210c46308ce 0x1902209c4150826 0x12ac1504415831e)) (q (w 0x58428d83b3083e 0x1b9a231c42107c2 0x10411544ab8386 0x1b9e12783dc895f) (w 0x11d2224c4230891 0x1bf60bb84758846 0x124420f84c30629 0x1bfe144822d0923)))))) (q (q (q (q (q (w 0x1c0602082890459 0x11a2381c06b0d29 0x12c438184238846 0x1b3636680f088d3) (w 0x582382c06500f5 0x113c07844218842 0xa841d583dc889f 0x1c261d483348e0f)) (q (w 0x3e224dc49b0461 0x199c1f2470b835a 0x13d627b84f48ccf 0xc541d3870d898a) (w 0x118428c842a8e1f 0x1c4631e848e88c3 0x124a389c06b02c5 0xa2436c449389ee))) (q (q (w 0x1ec216841f0986 0xeb4341441f80ca 0x109423585230d86 0x10401e8534884b) (w 0x1ec31a831488d7 0x1b0e16d83108a47 0x236cc6710855 0xa92206c40f081a)) (q (w 0x12a4150440f85b6 0xb6c15044a9883a 0x111e27b84468e2b 0x145c35f4717885e) (w 0x1af420ec479083a 0x11ec284842c8a2f 0x1afe031807a885b 0xaba38cc03900f5)))) (q (q (q (w 0xd0a38dc05f0592 0xb84323471d842a 0x1c7e17083dc8c8f 0x182a390c06700f5) (w 0x10403d46b98d72 0x132a392c0630e47 0xf3c1f147278de2 0x6a4036842087c7)) (q (w 0x1ca602e80888843 0xe82385c1b30e15 0xc82395c3f90d2e 0x1b4406d472d84e2) (w 0x1cc61b483408e5f 0x118a210c2e70841 0xf82231c1a905ce 0x1c5c03d46f98df2))) (q (q (w 0x1cd602080db0e67 0xe8239bc04101b5 0xebc1a646b78d6e 0x7a40a6870a8e73) (w 0x4341f5473b83da 0x1cfe145822c8e7b 0xf3c17386f90541 0x1d061c383f88df3)) (q (w 0x14a23a1c2e70541 0x1b5c11747458a12 0x1d1e15b82b08daf 0x1d26102866f0545) (w 0x1c2a37cc0650df1 0x138a3a5c1b50c62 0x7fc1a2474d8992 0x1d363a684948e9f))))) (q (q (q (q (w 0x1a623a8c0a102dd 0x13ca3a9c3910726 0xd3c26f83a10a12 0x13ce195838706d6) (w 0xd323aac63f0741 0xe1c1d04757870e 0x1d6e1d4834c8eb3 0x137a269c50909a5)) (q (w 0x13dc27047458e8a 0x1d76183832689c3 0x13523afc36b07bd 0x4b40f644d589ee) (w 0x4b60d9870b0cb6 0x7a40f781510cb5 0x53402681308ec3 0x6cc385812d0cb6))) (q (q (w 0x1aec283412d8ec2 0xf3c098c3bf07c2 0x18da283c2e70367 0x17c3a846bb8cbe) (w 0xefc35882a08ea3 0x1d8e1c385f48d63 0xefa3b2c387069d 0x125624a84c90a1a)) (q (w 0xca23b3c28b045d 0x984023476984aa 0x106620c800084c3 0x7a23b5c03f045d) (w 0xf823b6c18f0376 0xcac1a7476f85ce 0x120624184808ee3 0x14f23b9c36907dd)))) (q (q (q (w 0x196c0f64775828a 0x1d141ff47778126 0x137e28484de8ef3 0x3e2284c2f3055d) (w 0x18a23bdc1b7035e 0xd9c1ca477d834a 0x8960fe822486cf 0x86210bc1fb042d)) (q (w 0xd941c0421983f6 0xe0e1b283828703 0x3221bdc35d06f5 0x7dc14b40c98132) (w 0x8460f98210852f 0x2c210fc1f5043d 0xd8419640b1812e 0x2ce04b80b2865b))) (q (q (w 0x1cf205ac0970169 0x1b423141b98372 0x118e0478760872b 0x4b239ec35f0ea5) (w 0x25c324412d811e 0x105e20b80008c93 0x3c2000c4110001 0x113407844118896)) (q (w 0x3c622880f08897 0x4aa226c4570255 0x125c118412b88b2 0x115e24c823088a3) (w 0x8c222cc49d0461 0x12841184497893e 0x126625182968463 0xcb214bc4a5052d))))))) (q (q (q (q (q (q (w 0x13fc1da432d899a 0x13dc21343b58a32 0x113627b844c884f 0x10d2218c4c90861) (w 0x144420844358906 0x114628884508823 0x112a000c5130001 0x144c22b444b8a26)) (q (w 0x10e6280843888af 0x122a241c501090d 0x140424c44878a02 0x3c627680f08917) (w 0x12e222cc4ed08b1 0x12ec20b44998976 0x125e25d8496882f 0x4a11dc23b0025))) (q (q (w 0x179400941fb83f6 0x7c60f88012893b 0x4a0fec1fd0025 0x9040094235846a) (w 0x127e2c880128483 0x4a250c5dd0025 0x16ec00944a38ba2 0x12e62f68012894b)) (q (w 0x4a25dc5d50025 0x176400944c98bc2 0x13b62d48012899b 0x912009c53b0025) (w 0x15bc12240118022 0x1e003824489ef 0x13da006c00d0489 0x160c24e42458b0a)))) (q (q (q (w 0x7c62b681f0893b 0x127a196c09d0659 0x15f4250449f8ace 0x128e2b984a28943) (w 0x12e2252c56b0949 0x15dc25d44b98b16 0x13262c084c88977 0x13b2266c5790999)) (q (w 0x14cc00944ed8ad2 0x13de33081da8027 0x17a227fc1570d99 0x18b4003800d0022) (w 0xe0408a83ec8a03 0xf0434f81608a23 0x16c228cc1550a27 0x51c3444533870e))) (q (q (w 0x144628883e8828f 0x8ba29dc2950d95 0x19433d45678512 0x1b64152456f85b6) (w 0xb6c032857d80f6 0x1246248822e8b03 0x59c12e81110701 0x582088c3eb07da)) (q (w 0x97635186710d6a 0xf2428784810955 0x5440a680f88957 0xe1c062834e82a3) (w 0x2840b645858656 0x112402f804101ba 0x16462fd83c90a1e 0x71c06b80a508a5))))) (q (q (q (q (w 0x1492052c1c902ea 0xa1c118452585f6 0xdb411842818502 0xa0418983a705fa) (w 0x106420b80a50a4a 0x17cc2c8807b006e 0x10cc2fb85cf0ae2 0x140c326850f0892)) (q (w 0x142c27a850d098e 0xfe2052c5fb0792 0xdb41cf459187aa 0xa0417d85908b53) (w 0x16a411845918736 0xc4c17e82fb07ee 0x16ee0e384550b22 0xa041fd83d708a9))) (q (q (w 0x1ea2e8c5250736 0x34c20985d580c2 0x126c229815902ee 0xc4c17e82df092e) (w 0x16ec29285d1062a 0x17cc0528137027a 0x11d42fb85cf0ae2 0x140c326850f0866)) (q (w 0x142c27a850d098e 0x36a052c5fb0792 0x56436645d982ea 0x177606c81770156) (w 0x178606283bb0be9 0xec42ee80d5066d 0x17cc1cc85e102ee 0x4dc2fb85cf0ae2)))) (q (q (q (w 0x50c0ed45dd827a 0x2940c781b50b7a 0x17ec1e4850f0902 0xd741af83a0814b) (w 0x26404b80d68793 0x178621984fa81af 0xa8a2ecc4490bb1 0x17960fb81f300ca)) (q (w 0x13a624b84e906f5 0x17b603d80690831 0x17b4330c0370831 0xb5c17e82308bdb) (w 0x19ee14083150626 0x2ac20c469f8bda 0x142a36cc66101ba 0x1042ec4753888e))) (q (q (w 0x1d8617d83108bb3 0xb2435642cb8596 0x19ee165867a8eff 0x3723b0c2cf0ec1) (w 0x1b6427481070cc2 0xb3c16f826f0462 0xe9c1d283150626 0x13d422483d90512)) (q (w 0x143c28684c70a16 0x13d41e480d7078e 0xf1c28784490a16 0x19840fa87008cc3) (w 0x19861e3850d0dda 0x1b623c0c04101b9 0xeec31346d98892 0xe943c2c3870f07)))))) (q (q (q (q (q (w 0xbf436c82308f0f 0x1d8418a831305be 0x1e1c27d84f9098e 0x179c31585870512) (w 0x198633086090c3e 0x129236cc32b0ead 0x1e1e003800d0022 0x3743c4c333074d)) (q (w 0x1e2e0208289045e 0x1dcc1cf478d8dda 0xeb40bb478f871a 0x104102822e8f23) (w 0xfd414d83b48f27 0x2742bd81770672 0x11d404c809b012e 0x26e282863d0a1e))) (q (q (w 0xa6e1ae835f073d 0xc54189809b0d3e 0x142c27a850f0866 0xf1c28684c70596) (w 0x27419b857a8137 0xa741da4097812e 0xcd406a807b02e2 0xd8430d83fb066e)) (q (w 0xe7404b869f06c6 0x10cc165809b0736 0x1934282863d0a1e 0xf1c28684c70a06) (w 0x141433885e5012f 0x26e0528661078e 0xc540ff805f0565 0x104144822f00f6)))) (q (q (q (w 0x17440e38454814b 0x131c05240d58b22 0x143c219850d0dda 0x26e04d80a5878e) (w 0x5c626d85850f05 0xa7603d80610831 0x124c2c2821f0e01 0xa74214842f09b6)) (q (w 0x126c11884870082 0xc5418982df05fa 0x1d842f3862b0b0e 0x5dc069829c8567) (w 0x11d42198159038e 0x354140852f08aa 0x1d84159813d026e 0x34e2f3862b0b0e))) (q (q (w 0x18240698171097d 0x26e04d86610c3e 0x17ac06ac36b0669 0x5c60f981f90bb6) (w 0x16ec2e885dd073d 0x17cc2b885f706d6 0x112423a80970bfa 0x131c281864d0a1e)) (q (w 0x5c428584f50a1a 0x4dc1e385050c7a 0xf3c3af4097827a 0x61c22a8280853b) (w 0xf941ee831507a2 0x25e04d8096830f 0x131c21985ed0cf5 0x141431e81710a1a))))) (q (q (q (q (w 0xf24287844901ae 0x26c1e3850b09ea 0x1e2c2f940d7812e 0x1bb4287844901ae) (w 0x142c27a80970a1a 0xd8c1ee4097878e 0xc520c3c18701af 0x61e1708187073a)) (q (w 0x143204bc0a5012d 0x13d428784490f1a 0xf82052c3c70a16 0xb2e0cc82b387a6) (w 0x61a1cdc3730dbd 0x2942ba8137027a 0x5c404b86010c16 0x143431e8645098e))) (q (q (w 0x25e04d83c70a0a 0x1304052c6450dbd 0x18cc30f836b01a6 0x1b7a069c0970136) (w 0xb84069417186d6 0x34e04b809b0c66 0x187c1b582890e1d 0x34c04d80970c66)) (q (w 0x26c04b863305c2 0x47408f83fa812f 0x7dc0f9829e8137 0x47408f83fe81a7) (w 0x46c3c8809a830f 0xd8419b43c9823a 0x35e1ae80d687a7 0xdde1bb820b09a1)))) (q (q (q (w 0x1ea159c1950565 0x14ea1f2c03700d2 0x34c15082a50416 0x82e219850e81a7) (w 0x126a268c32b0669 0x94419d457184fa 0x5d406c457b849a 0x16ee1eb83fc8b23)) (q (w 0x94419a45d1837e 0xc4c13483f88bb7 0xd741e945dd85fa 0xde407f83de87a7) (w 0x179638483de86f3 0x3622f6c05f02d9 0x3425046618036 0x37233dc0070022))) (q (q (w 0x37234fc3c70ea6 0x284384c07b0e2e 0x6d42c5874a8e1f 0x1d2e17c82b48e2f) (w 0x1d2a3a9c5c90f0d 0xd8419a474b8436 0xf5c1fd478786ba 0x1e46270850a8f1b)) (q (w 0x4ec2294795878a 0x3425d413b826a 0x1e5e3038011000e 0x1b1e0ec86c701b5) (w 0x17ea3ccc48103ad 0x19ac0eb479b85b6 0x1e7614a829e8cd7 0x132c382c4330e09)))))))) (q (q (q (q (q (q (q (w 0x10b403d479f862a 0x1e8e104822a8f43 0xad23d2c0c501b1 0xb8431947a78436) (w 0x5dc23a84e48f53 0x1ba637481d68f57 0x1eb617e82fb092d 0x1ebe17e82fb0935)) (q (w 0x111436484f50f15 0x1e2e093847b08fa 0x4b439d812f0e15 0x59a096c08f08c6) (w 0x122410f412f813e 0x1ec31a83128e77 0xdac17086508f63 0x1ece1448387079e))) (q (q (w 0x14f23dac3b9012d 0x15cc2fc8555025a 0x1ee603881fc8f6f 0x68c1b9866703b5) (w 0x70c06286c68ccf 0x1dc406883a08f77 0x1e2a3dec4f5066e 0x1ed42df86010286)) (q (w 0x76426f847a8f17 0x11ee0a181c30b0a 0xf3c1b582890c8d 0x442323c7b50c02) (w 0x191c3058403036a 0x25c3da878b02f6 0x191e0328742812f 0x8a23c5c2590431)))) (q (q (q (w 0x9941a647b5843e 0x8402b47bf84d2 0x41c05847c180b2 0x83c03482a48f87) (w 0x1f1e1d581308f8b 0x11a3e4c4c70a19 0x8602b80590042 0x1f2e1c383cf0ca1)) (q (w 0x1cae1c383cf0e55 0x42c012825f008d 0x1ada012c05500b2 0x198a023c36b079e) (w 0x8741a640558512 0x1c3418a410b8712 0xe341fc425f874a 0x35619580d48cc7))) (q (q (w 0x1d9a34bc697073d 0x1d141fd46b7807a 0x1f3620d82a28e8b 0xfea3e7c32b066d) (w 0xa823e8c3cf0cbe 0x140a3e9c2c10586 0x5823eac3c30c86 0xa415747d782aa)) (q (w 0xb9c28b47d9855a 0x7d411547db834a 0x19420747dd83e6 0x75437783fa881f) (w 0x11e429385150ddf 0x5540cf83b509fa 0x70c1e781f903ee 0x1b8c3528160876b))))) (q (q (q (q (w 0x63c329406d80da 0x1af2371c3ed0d4b 0x1af23efc481033a 0x1f861e1850f0902) (w 0x1f961f687e3831e 0x1cb2028c0510119 0x9d4046472d860a 0x12543ee4275864e)) (q (w 0xc2402844958082 0x1f76031851280a3 0xd323f3c1a50fc1 0xeec2ef83870f2a) (w 0x177e0fc81f50ba6 0x1f7e1e187df0a1d 0x1362193c28f064d 0x95c15847e98846))) (q (q (w 0xee42e94257855e 0x1fae24081d88563 0xe7a110c2210569 0x1d5a31fc3350c7e) (w 0x1d20fac1f903ea 0xfc2001c0030012 0xe1c3e847578ed2 0x1fb618082c68ed3)) (q (w 0x1baa3f7c4050d39 0xac42f346eb8346 0x10740ed42b18bbe 0xa2c1d2441d834a) (w 0xe0e08a83828bbf 0xd323f8c3cf0729 0x19a41ff47f38e9a 0x1fde0aa87dc8feb)))) (q (q (q (w 0xd0a3fcc2f30559 0x4425142a98552 0x1fee2fc800d000e 0x1a323fec0bb02cd) (w 0xb04118468d8296 0x72434c47ff84a2 0xbb43f64801838e 0x13fe27f81608fdb)) (q (w 0x1e461e08791069d 0x82e1e1820b00f5 0xfaa401c03b00f5 0x15d2402c2f50702) (w 0x116414b48078772 0x11663bc834e852f 0xfea368c6d10749 0x96410b446f88de))) (q (q (w 0x27404c87648ef3 0x27617083148133 0x1ff22bac3bb0ae9 0x2623b2c179035a) (w 0x161c1e0850309b6 0x2662ba857f100e 0xca22bac06302c5 0x1f5436e427384e6)) (q (w 0x161e17a87568aff 0xcb23abc2b70a11 0xd743ff41f983f2 0xdde1718376865b) (w 0x199a274c35d09d1 0x18420b4667827e 0x2bc0b147d58132 0x58c3f483388fff)))))) (q (q (q (q (q (w 0x1b6e36d834e8fd3 0x19ea08fc11f023a 0xebc358467b8c3a 0x80c1b683348d63) (w 0x1cc3dc4807875e 0x202607e80b48f73 0x3400380110025 0x9cc191480b8a8e)) (q (w 0xa94103853a84e7 0x2641ed83710542 0x46c09283a4901b 0x198e1d586628237) (w 0x13a2407c2b70ff1 0x13a61cf83a50202 0xad2334c6690e81 0xb415a40318062))) (q (q (w 0x93c1b78698805b 0x204604c8339066e 0xfa2106c20d0545 0xc42409c51106fe) (w 0x1cf240ac3130496 0x264206473d8132 0x604c8000881b 0x106229dc0990a75)) (q (w 0x26420944198132 0x105e04c84168827 0x1152229c09908a5 0x26422744558132) (w 0x104604c8410889f 0x3c2225c0990895 0x26406940f18132 0x1a6604c869881a7)))) (q (q (q (w 0x1b2a09dc0990275 0x26436646cb8132 0x200604c88008d9b 0x32204cc09909fd) (w 0x14ba27fc417087e 0x105c21d47998f32 0xe9240cc0b3102f 0x34266481b8512)) (q (w 0x13363098011000e 0x75c0ed81bd0275 0x72423786dc8277 0x58a0dec0c70726) (w 0x89415a446f8152 0x6c40c481d8776 0x7aa0afc15f02c2 0xe7a086c115021a))) (q (q (w 0xe341fc811584ce 0x142c27a85030c9a 0x207e10086ca9033 0x181a222c4450a51) (w 0xd941f548218772 0x20961dd86069047 0xfea413c0c50db9 0xf3c32548298e7a)) (q (w 0x11a416c64d1057 0x20843164047870e 0x8bc050874e905f 0x143422486ed01ba) (w 0x20c61b283c50a1e 0x1124419c0c501b5 0x167a41ac3c50a1e 0xdcc34c48378082))))) (q (q (q (q (w 0x4cc41b88349073 0x208a41ac82f0b3e 0x20de07a86310e2e 0xf0428584f50bbd) (w 0x8fc0a9880b0266 0x20d41c382390486 0x20943124239905e 0xdc440042398472)) (q (w 0x90e0208830847f 0x17e22efc36507d1 0x4cc349480b8542 0x1740fe48258b92) (w 0x99c365482f8052 0x20d6349862c9063 0x11d432686b302ed 0x209241dc50f0a06))) (q (q (w 0xbcc3ec42398472 0x20f60ae82a4904b 0x1b1a41fc01b0161 0x10e422748418082) (w 0xf4416883dc8873 0x206c3f584fa9087 0x208411c862c8fd7 0x5760ae81da8473)) (q (w 0x1a62420c1431081 0x18c33a4845827e 0x210606288408ceb 0x1d7c0aa882702bd) (w 0x11d41e7819f0dd6 0x149c322852f0846 0x1b920afc1c31056 0x3441a7419f8592)))) (q (q (q (w 0x1bae31e84df0f9e 0x147426d84d30f79 0x1ef619585150a36 0x16d2423c82d099d) (w 0x74c3254395872a 0x13bc295875f0742 0x137426d84e10c8a 0x74e1e7838706d6)) (q (w 0x15ba424c1c307fd 0x1a622b7c2050512 0x1b62425c36f06da 0x1c9c37241d383a6) (w 0x20ac22287368db3 0x11160a181c3018a 0x1f72017c02f0449 0x1c9e410862d031e))) (q (q (w 0x208a426c2050545 0xe4209484f8e4e 0xce43e1833490a3 0xbf41c883f88f87) (w 0xc1c15b832090a7 0x215e168879c90ab 0x2166055820f0671 0x1041e387050a1d)) (q (w 0x8bc12683148e0b 0x176c18a485b8506 0x1e3242ec2830406 0x208441a485f837e) (w 0x202a41ac59f0286 0x18c1f482c905e6 0x16d441187270766 0xd941ec8405106e))))))) (q (q (q (q (q (q (w 0x2084121862c9017 0x218603287d28487 0xe92431c26b0de5 0x1872432c267071a) (w 0x90e1b583970486 0x178c1ad82d50d31 0xe9c0c1824b0356 0xe3412183dd07be)) (q (w 0x191435d83f9071e 0x142c27a85030c9a 0x17244058631079e 0x18b41e385050ce2) (w 0x1f42433c59f1042 0x202c31882430bb2 0x143c28286710b92 0x167c1e38613106a))) (q (q (w 0x1a622ecc8210c5a 0xe3c12581990356 0xf7c1d083a70582 0x219c43285d907ba) (w 0x13d432285e306b6 0x202c31883cf0a16 0x141433888350b92 0x20843168613078e)) (q (w 0x115c25982fe8bb3 0xd6c0d982c108af 0xe641fc83710bc6 0x202c31883cf0bb2) (w 0x141433888350b92 0xf1c281864d0c26 0x105a433c8210c5a 0x114c3ea807b006e)))) (q (q (q (w 0x178c1ad88670306 0x1f4409e81370866 0x202c31885d90732 0x141433888350b92) (w 0x167c30983c70a1e 0xfe443188210c5a 0x140c3268399073a 0x18c41e7850d0dda)) (q (w 0x141433885c91016 0x20843168613078e 0x218e2cf88350bb2 0xf3c32282d507b9) (w 0x19c42e4880b0c62 0x208431683c70a0a 0x21a6020822e90cf 0x114c43382e9092d))) (q (q (w 0x178c1ad86bb0306 0xf7440c813d026e 0x18c41e7864507be 0x141433885c91016) (w 0x167c410862d078e 0xd6c0cc869890cf 0x92c434486b8bc6 0x219c160886b049a)) (q (w 0x218c40c83dd07be 0xf3c2ec8137027a 0x20d42e4880b0c62 0x143433886450dda) (w 0x18b42cf83c70a0a 0x36a2ecc6131042 0x1c9c2da41218242 0xfe42058717075a))))) (q (q (q (q (w 0xb241cb85df07de 0xd9407a83110626 0xc463188821061e 0xe1c312c3bb0c49) (w 0x142c27a83a51017 0xa24410862d078e 0x62439348358c0e 0x1a6438b878d0b6a)) (q (w 0xc54164825107de 0x4f41cc839d0b92 0xbf441a8143026e 0xd6c07a831105f6) (w 0x140c32685e306ca 0x17641e3850d098e 0x18c4410862d0b3e 0x13d4405839e8313))) (q (q (w 0x208431683c70a16 0x202e0e3878c8623 0x62414483110c0d 0xe6412141898bb2) (w 0xf1c281864d07f2 0xc461e788210c5a 0x142c27a82431035 0x90e410862d078e)) (q (w 0xe6434c81c70fa1 0xbec17e8243026e 0xd6c1b983710622 0x1c7c410862d0bc6) (w 0x14143228189079e 0x18b42cf85d9078e 0xb041ee41899042 0xbcc2ef424387a2)))) (q (q (q (w 0x63c04981ea8623 0x108c2cfc6410ac2 0x16d42fc83c30a1e 0x172420288370622) (w 0x18b411c81bb0386 0x18b22ecc6311042 0xfc22efc8210d12 0xa840b082c9031e)) (q (w 0x19c4326863b0d66 0x143c28285030846 0x16d42fc806b0786 0x172420288370622) (w 0x18b41b285d90bbe 0x176631886131042 0x112c21e80c91075 0x19341ff85d1070e))) (q (q (w 0x33c1ad83c30a06 0x4fc410862d0312 0x167a21ec1c30272 0xc442fc82390376) (w 0x3fc34c459f880a 0x5841c6824d0ba3 0xa8c15083d507ae 0x18ec1fe86b307fe)) (q (w 0x19c432681870b3e 0x143c28285030846 0x16d42fc806b0786 0x172420288370622) (w 0x178c1ad85d9087a 0x18c430988210c5a 0x10f61e78740830f 0x181c1e787410c49)))))) (q (q (q (q (q (w 0x61c1e185030c9a 0x18b402a88210c5a 0x4041cf41879042 0x114a2ecc3a50b3f) (w 0x55442745df8272 0x16a344c8370b6a 0xb2418e8087008a 0x8e41b2882307de)) (q (w 0x151c048808b00fa 0x73c0eb8147031e 0x3dc07a81d10386 0x10d4240818705f2) (w 0x1942b0807b006a 0x18b41df850f0866 0x101434440459042 0x184c31880450b92))) (q (q (w 0x63c3f085c8808b 0xbcc18883ef080a 0x18b41b280450bf2 0x11630986311042) (w 0xc3c1b2840b07d5 0x70c0eb818f03a2 0x21e20987ae80b7 0x5c0c385e306b6)) (q (w 0x16e410805a8117 0x172438b819f07dd 0x12041b280f500b6 0xf1c28684c70a1e) (w 0x11431888210c5a 0x1a3c143808a80b7 0xb24031831500f6 0x16d40aa872707de)))) (q (q (q (w 0x143421984c700b6 0xd9402283c70a1e 0x11631888210c5a 0xdc41ee824b073d) (w 0x142c27a85050c8a 0x22e135822880b7 0x70c0a3c82b0c49 0x99c045419f808a)) (q (w 0x1a640e7c1ff0117 0x1a041b982c1068a 0x1d7c1ef83e10c3a 0x158404981e7031e) (w 0x7240e383f700b6 0xd6c07b80f50376 0x61c11c85e306ca 0x14143228045079e))) (q (q (w 0x6240bc850d0dda 0x19340cf85c9028e 0x18b402283c10a06 0x3d630386131042) (w 0x1141f0871b02c1 0xf3c07a839481ef 0x6a407b4147808a 0x51c2fc82b702aa)) (q (w 0x143c28284230c8a 0x18b402283cf0782 0x16d430386131042 0xb8437240f581ea) (w 0xf1c28684c701ef 0x18b402280f5028f 0x6fc22940459042 0x1d6c32540f5838a))))) (q (q (q (q (w 0x6261d4834e830f 0x19ba0cfc3870e82 0x9b433b4239840a 0xf44098424b84d6) (w 0xee01d80dc8623 0x36a18ec1c307f5 0x1c8a06cc0d91012 0xd6e1e2850f0866)) (q (w 0x7ba1b2c06b1099 0x19821cac1b5080a 0x6c06e43dd802a 0x9b41cf4547802a) (w 0xe3c1ff426d84ca 0x16d60e385ba8ac3 0x2a40aa80a30c91 0xce02580328b77))) (q (q (w 0x113a0fcc1f909f9 0x1a522e4c13d026e 0x69c0b245e3814e 0x3141a845f98146) (w 0xfcc1c381f88c0f 0x3e602280f883f3 0x1c2a1f9c0450cb5 0x1142314613808a)) (q (w 0x1876022877688c7 0x6c2312c0450ef5 0x11400341b1808a 0x5460228150800f) (w 0x42006c0450019 0x1140964011808a 0x116022868c825b 0x79a05ac1070169)))) (q (q (q (w 0x1c276462d8266 0x35e17380d68c63 0x18c2078c0f1096d 0x127a25bc011001a) (w 0x2012318c0070022 0x6e402283ed0eca 0x114a32dc1b5072a 0xcea0c8c1910336)) (q (w 0x934151433b86d6 0x18c600686308cc3 0x196a337c38b0749 0x53c1f9465b880a) (w 0x6bc022861c829f 0x4bc32d4045836e 0x196e103881e8c3b 0xfea340c0690831))) (q (q (w 0xe3c1d04689871e 0x1c2e08180b28d1b 0x1d7a38dc28d04bd 0x954192464f8c9e) (w 0x1c9e41685148e3f 0x1a3227dc48109f5 0x3f41d0475b8136 0xd0401487788ecb)) (q (w 0x1de60b587778686 0xd3a3bdc8011051 0x20e21c5c38b018e 0x46c27f480586e2) (w 0x38c07080589013 0x38e09c81d881c3 0x5f41aa80bb0ef1 0x1d163a28770903f))))))))) (q (q (q (q (q (q (q (q (w 0x1dc617182d10d31 0xc52198c3310545 0x11843204821851a 0x12a616484a89047) (w 0x2ca414c3550799 0xbd428040b38872 0x53c0f4450185da 0x116049804503de)) (q (w 0x1d9a0a7c0a70b75 0x6e41f945bb807e 0x196a0dcc39503d2 0x108c0b241e983e6) (w 0xe56297819e83e7 0x67e26d864d033d 0x196e381870b0c81 0x9d2230c46102c9))) (q (q (w 0x1a1c35942758612 0x1ace0e1855303ae 0xff41fc81bf0e79 0x1c2e3aa87ce837f) (w 0x14423aac0410f61 0x1d523b3c3e904aa 0x4e40c847558512 0x209615b88248323)) (q (w 0x187229dc1f70a75 0xd74402461d82f2 0x20b61ae884a900b 0x204208fc0c7023d) (w 0x1f6410c43d387a6 0xab412c83cd067a 0x100417983e9057a 0x18760da861c8433)))) (q (q (q (w 0x2032022c4050089 0xec437e480d86ba 0xe1c35084590a5e 0x1bf60f482a288b3) (w 0x1a62408c1090741 0xa3c192483587aa 0x20e60c4864a906f 0x6460eb819103b1)) (q (w 0x20ee184804f0119 0x76207ac13f01e9 0x177e0c981a10bbe 0x212e0c981a108a5) (w 0x3d60eb80f503b5 0x69e0cb81a708a5 0x76a427c28f0ff5 0x66e0cd816501fa))) (q (q (w 0x914006801103f5 0x8420edc2150426 0x57406e4215890a 0x9160a2873682bb) (w 0x576240844902b9 0x12161df87c90dc9 0x205418987610ae1 0x72406086dc8ae3)) (q (w 0x1f2620b81a68183 0x7e240ac40507d9 0xda43a74863882e 0x219e01e85488e9f) (w 0xfa43ec878b0559 0x1186230807a90d7 0x1c921e5c3cb10d5 0x1c961e2850f0866))))) (q (q (q (q (w 0x2ae05582090671 0x59a104c0630fad 0xce604f81b502f2 0x1ff60da81790ff9) (w 0xfb43b381e30651 0xbcc3b341e385e6 0x1fe60ed87f88ecf 0xd6a435c2f307d9)) (q (w 0x212c09d486d80be 0xa0c16f83148277 0x70409a81d890df 0x44c01041358276) (w 0x4cc02c402180ae 0x43608683808227 0x67a09dc369067d 0xdc2ea4381818a))) (q (q (w 0xda405083448bab 0x1dac1d380dd03fe 0x38a06ec145007e 0x3d442580e38382) (w 0x3d23b5c4970383 0x21bc3b540f59096 0x21c600f83348ed7 0x1d62303c7950c0d)) (q (w 0xe43d1479581fa 0xee0a2803a8f47 0x1c663ea8719082d 0xce42b548738382) (w 0x21d6208845a8673 0xf2e20083cb0431 0x1a6243bc84b03ad 0xa2414d42038406)))) (q (q (q (w 0x1fa41d986a890f3 0x1e421d9c0a9040a 0x1e1a354c36106be 0x19c2094791840a) (w 0x724063874490f7 0x8dc11e82928e8b 0xbb41918091063e 0x21fe01e820a90fb)) (q (w 0x1fc15a80090449 0x1fb41dd83ed0316 0x21f4176823d0aae 0xfb40c7851880ff) (w 0x62e17685ad00c6 0x1fbc2df82ed0fc9 0x2120c5c2ed0316 0x10d404c8165020a))) (q (q (w 0x82c28780390846 0x189408c8063078a 0x1a742d583ed031e 0x15cc2fb87e50b7a) (w 0x1fb415b807d0b9e 0x1f603f82ed0316 0x1cd2042c46b0415 0xf429e4105828a)) (q (w 0x62e03a850882cb 0x1342112c2b7104a 0x81426844358c7a 0xa8c1b4841a88d7) (w 0x106e338863d07e2 0xc9a2e7c83b0a6d 0xc0403f4327860a 0xbf41c683fe80ff)))))) (q (q (q (q (q (w 0x1ec00c82a48fcb 0x19c4265843300d2 0x6a410447ed8982 0x1b3401c85668413) (w 0xe7c2748375049e 0x162127c2fb0512 0x1bac2944059812a 0x10f41c3872b0a4e)) (q (w 0x1c721bac36b0656 0xba434c46eb817a 0xb3616682308e57 0x37232fc65f0791) (w 0xc0c03e40dd8516 0x1154275837a80fb 0xa1e14385a88607 0x13ae0bc861302d1))) (q (q (w 0xece1d983af1099 0x1b022d4c3b90aed 0x21f61df85050c8a 0x1efe3df821d0451) (w 0xa82440c805073d 0xeec25d47c78f8e 0x22162d485889107 0x522443c3bf0bd1)) (q (w 0x154442487590ea 0x22261dc8588910b 0x71c0e484f51101 0x17a41df87d10a16) (w 0x3c26483870772 0x162c2b6800b000a 0xbec17e84bb0776 0xa240058005001e)))) (q (q (q (w 0x144414881910a 0x1b92441c00b001e 0x13d4274839f04a2 0xf1c286850b098e) (w 0x22041ec82890ada 0x221417e82fb065e 0x3c44184c9070e 0x12ec444800b000a)) (q (w 0x22060058005001e 0xe2c1cf880b1059 0x142c26d864d09ea 0xee42f483c10a06) (w 0x15b4264832b070e 0x12ec17e82fb0512 0x3c44288810942 0x20b2440c00b000a))) (q (q (w 0xfec1cf81c70392 0x32606486dc9107 0x3c25d83bb1101 0xeca440c00b000a) (w 0xdc431c43b380d6 0x29428246398402 0x191438340a5878e 0x1c1e1e185050ce2)) (q (w 0xeca2bac1550ae9 0x20a21d9c0a908d2 0x24c3ae446982fe 0x94e12983229053) (w 0xe1c1e7864f0741 0x21ac03b432386d6 0x27c002800f02da 0x17a444085790fc6))))) (q (q (q (q (w 0x14007800b0b52 0x127c436816c8c9f 0x193c2b583390e2e 0x17a41ec80f3013e) (w 0x2c00780050b52 0x105c2ef81d681e7 0x10cc03d80390386 0x15b41e1850f0902)) (q (w 0x142d485e90b06 0x5b402f800b001e 0x101419cc4a5013e 0x2c440857901e6) (w 0x12943f18005001e 0x22042bc80f3080a 0x3c00585a90bd2 0x19fc3e340f3800a))) (q (q (w 0x63c2d485e900ca 0x3c005857305ce 0x15ae079858b000a 0xb5440281cf0559) (w 0xf7c0e481c70592 0xf3c415843d0262 0x191415b818f0ada 0x1bb4281864d0a0a)) (q (w 0xeec26483c10a1a 0x15ac2c588810af2 0x142d485e901e6 0x17a2079c00b001e) (w 0x3c00285a906b6 0x27c2f641cf8016 0x5e40e7849e813f 0x12ec079809f025e)))) (q (q (q (w 0xce4005800f000a 0x3c00584bb01e6 0x70c377409f800a 0x108c10440f3879e) (w 0x13b4097c3c10a1e 0x142d485e9013e 0x62a0e7c00b001e 0x1ab419a418b856e)) (q (w 0x63c15283af0592 0x19040358205109a 0x14276818b0ae6 0x19220c5c00f0016) (w 0xb24152801f032e 0x19c423a85830ada 0x40c03581550a0a 0x143c21186410e06))) (q (q (w 0x19040c783ed0782 0x19c431e818b0ae6 0xf0428784230a0a 0x16a42f484ed0976) (w 0x27c005800f000a 0x101411288810af2 0x22042bc81cf0b16 0x3c00284bb013e)) (q (w 0x1f7c252418b8016 0x16a42f4809f09da 0x62c005800f000a 0x2e17c8054800b) (w 0x221a007c2270669 0x2174127409f8772 0x126413582ff0d32 0xea41628453069a))))))) (q (q (q (q (q (q (w 0x1a84415864b0f1a 0x4e41dd84c9070e 0x131c27a81d9027e 0x18f426d864d0dda) (w 0x140c286850b0902 0x70c04f850f0a0a 0x18e204fc1f1093a 0x20840a4418b85c6)) (q (w 0xd6422e832d019e 0x40419f844b08aa 0x220c1cf867b06d2 0x7c424e82891036) (w 0x8d411d81fb0482 0x140c3268387000a 0x142c27a850d098e 0xbec2f484c9078e))) (q (q (w 0x7240e3809f05fa 0x73e1dc83bb07ea 0x1bcc116803d0291 0x2004225826b08ba) (w 0xe7c1d282510202 0x1bb41c381c9038e 0xf1c28584f50a1a 0x9fc22b42258582)) (q (w 0x8961608225050a 0x13b430384eb093d 0x1e7402f806b044e 0x4c02684570fa6) (w 0x1274142828b04fe 0x8ec04f875303e2 0x152c00282350482 0x4e1e385050ce2)))) (q (q (q (w 0xbfa127c069082d 0x93c3e986b10216 0xe9408084530932 0x2341128013073e) (w 0x133415b80930946 0x19c426d84f5039e 0xf1c28285030a16 0x27c3a981f1093a)) (q (w 0x1411a82410476 0x17a40e481c70376 0xeec26483870772 0x7f415a82f90a96) (w 0x67a009c2f9000a 0x4c1df850302ea 0xee41dd85e90992 0x208417e832c8027))) (q (q (w 0x1b3c209419f8dea 0x524062804110d2 0x112c22a845d033e 0x206c1cf8101089e) (w 0x1bb428784490512 0x142c27a850d098e 0x5220e7c387077e 0x112c22a845d033e)) (q (w 0x67e40d839f0202 0x11c423a84e10729 0xee40d985e8844b 0xcb615b82ac85c7) (w 0xb8417384cd0946 0x6d425c82e30592 0x27c3a981fb031e 0x1411a82410476))))) (q (q (q (q (w 0xce61dd84c885c7 0xefc281864d1056 0x4c25c83b90bd2 0x80440c8456867f) (w 0xa941d582950c76 0xb241b480650542 0x19c432687ef07d6 0x128c1e285050a06)) (q (w 0x12741878405101e 0x27c3a981fb03e2 0x1411a82410476 0xb8c1dc85e90026) (w 0xe1c19c4395867e 0x1f3a19cc01307f6 0x59c25080a1105a 0x31424f81790ffa))) (q (q (w 0xeec0bb84c9018e 0xb8c04f875303e2 0x4c29287e5067e 0x143c23a83d7075a) (w 0xce41e185050c7a 0x8ec11a8395099a 0xee42f480050482 0xadc0e784cc85c7)) (q (w 0x1e3404f81f1093a 0xad426d83a90716 0x1a8417c81fd07f6 0xe1c1e385030c9a) (w 0x14120823b046a 0x17a400983bb0992 0x1ac37e409f8772 0xd34135809f0946)))) (q (q (q (w 0x13b41d483ab07aa 0x193417186a107f6 0x1414281867109b6 0xeec2648387078e) (w 0xee42f48013093a 0x90411a823b0f2e 0x1d6c34c4013800a 0xba416a81990356)) (q (w 0xf3c36f88190ebe 0x1934282864506d6 0x27e28584f50a06 0x19c431e8239053d) (w 0x7c616a872a839f 0x7c207ac71901e9 0x1e920f8c1990356 0xbac15741fd8082))) (q (q (w 0x78e20281e2846b 0xb1a11cc071055d 0x8d611a830100ba 0x19d211dc1b50705) (w 0xc1c40e424182aa 0x1f6411a8074853f 0x8d617582b7055e 0x11a171c7ad08a5)) (q (w 0xf7a023c3230eda 0x7b40c781bb0e4e 0xdac023813303de 0x13ec1d04047879e) (w 0xce61dc85ac8647 0x107a19fc44703f9 0x137c36d43958082 0x9dc01743f588ea)))))) (q (q (q (q (q (w 0x1d6407e87ce805f 0x3c32e40fd86de 0x145428d84db09a6 0xe4117400f8656) (w 0x1c043a68350883f 0x14bc1fa852888bb 0x2ac29d43f587f6 0x1276144839e8157)) (q (w 0x7a224fc2710569 0x19340c344a1843a 0x12da0c3c38709b6 0x82185c30b061a) (w 0x860a6808f009a 0x13c20a6c2c3052d 0xb242424297886a 0x16bc21ac3b90b6e))) (q (q (w 0x1adc2e744a3855e 0x20ac0dd874703fe 0x19341dd85b10126 0xefc28686ed0a06) (w 0xee42db85090b72 0x6cc0d285a50a9e 0xee42db85090b72 0x128c16482eb096e)) (q (w 0x16c212bc257055e 0x17743b083bb0ef6 0x6640d5864d098e 0xefc0d985030a1a) (w 0xbdc2d785b9079e 0x16cc2d382c905e2 0x6ce12383b90b6e 0x1d4004800b1039)))) (q (q (q (w 0xee42db85af0fb2 0x2e0d9823304ae 0x1d4004829f0a9d 0x95c15682330052) (w 0x1b2a004c00b0366 0x98c437800b8072 0xa62d985a7096e 0x10d4156882f058d)) (q (w 0x242b482b50052 0x1ec28684c70ec2 0x17c1e3850f0866 0x95c00183b90b6e) (w 0xa4185854e8053 0xc1425b40298012 0x9439640758602 0xd401e85370122))) (q (q (w 0xad403d827704e2 0x153c1e3850f0866 0xee425b805f0b6e 0xa42d7807504ae) (w 0x27c1e040098012 0x16bc11a800880eb 0x21443d740098052 0x169c437807b0626)) (q (w 0x131c28784330b66 0xae42db83c70a1a 0xa600482b70b5e 0x169c3b0800b00f5) (w 0x131c28784330b66 0xae42db83c70a1a 0x16bc014827d0506 0x15c2005c009056e))))) (q (q (q (q (w 0x169c04340298f5e 0x131c03c885b0b66 0x2c1e3850d0dda 0xae42db82b70b5e) (w 0x104c2b840878012 0xadc2d785b30b4e 0x131c03080870012 0x16dc00583c70a1a)) (q (w 0xa2004c0090572 0x21e030800b8826 0x6ce31e86450bc9 0x8d61c382970741) (w 0x9e013825b042d 0x19c4102836b0f99 0x19c00042178c7a 0x91e348872080cf))) (q (q (w 0x7ee1a1871d03f5 0x2f60fd80bd0025 0x17bc2d684210c15 0xbac178863083f7) (w 0x96e04a832684af 0x24c0da84050371 0x9de01c88168373 0x57a141c0911075)) (q (w 0xd74181415f876a 0x73e10281ce852f 0xa7e24b868908a5 0xf82003c0070025) (w 0x194a15cc3d10582 0x1e6418e42c78352 0x94c3ae42eb8386 0xa5c1cf4253860e)))) (q (q (q (w 0xa3c182832085e3 0x9a413386768607 0x70c0ce824084d3 0xc2e3df853a8483) (w 0xfd2193c3b90c15 0xf4606283b5870e 0x1086338863d0e91 0x7a213ec27d0625)) (q (w 0x10d615282a1052a 0x175424084170269 0x4d61e3850f0866 0x131c29287e50ed5) (w 0x140c28684810c9a 0xac40e183c70a1e 0x2134128853a8947 0x2aa128c205054a))) (q (q (w 0x1e4c25783af04ca 0x19c431e8493109a 0x15f4215842f05ca 0x194020820500f6) (w 0xb9c20e40ab8c0a 0x104c071844e84cb 0x132c24086670fda 0x1b9426086450566)) (q (w 0x9dc1d787c281c7 0x9de03d884d0072 0xace00c801f0d3d 0x16bc19c84850b6d) (w 0x16bc00485ab05b6 0x45c130441d8b5a 0x14143388434822f 0xe82130c065078a)))))))) (q (q (q (q (q (q (q (w 0xdea1efc3df01fe 0xe341cf83a50202 0x104c0f484e704fe 0xa84126820705a6) (w 0xd3a1bdc84d0546 0x14cc1fd848582ea 0xeac1d783bb0b62 0x169c2d9806506f6)) (q (w 0x193426d85050ce2 0xf1428584f50a06 0x16dc2d680090b56 0x40443a437b8672) (w 0x16b2257c39f074a 0x242d644b78776 0x5d41a840098b56 0x2443084570496))) (q (q (w 0x19c426d864d0cee 0x1f4402d85050a06 0x12dc2d885330782 0x107418785a70b66) (w 0xdec1e783390b6e 0xce633888608013 0x1e5a1bdc6130011 0x2220ec2ed05ea)) (q (w 0x93437341b5836a 0x2ae05585ee896f 0x12e631483bb0c15 0x1bb4263885b0051) (w 0x18420983c70a1a 0x18ca014c04106b6 0xaa40b744bb864e 0x132633e86408553)))) (q (q (q (w 0x18dc1fd826f053d 0x133609c8698853f 0x1292269c6730dc9 0x11ba11cc2390fb2) (w 0x47c226446f80c6 0x7240918393018e 0x11361e4844c823f 0xa5400c82491061)) (q (w 0x103c361831500f6 0x10cc16d80650e2a 0x131c28286710a1e 0x1f0a00cc3c30a1a) (w 0x6a443e42498876 0x100415d807e862b 0x10ac164841a881f 0x115220dc07b0afa))) (q (q (w 0x148414e44a58346 0x25e04b800889bf 0x137a270c07102d9 0x439d44df8846) (w 0x13bc326831c89cf 0x13ae31f839f0752 0x6ce1b582050365 0xca617987670651)) (q (w 0x1a276c2050b25 0x2ac3004007801a 0x1e0088006801b 0x8a2008c323024d) (w 0x13c4247827f04da 0x38e16c80e28157 0x126c136c38d0fe9 0xf5422b43238f5e))))) (q (q (q (q (w 0xcec0c78750891f 0x81431e81b3042e 0x38e15880e28367 0x85e15887191095) (w 0xcee15883e50825 0x155a1f2c2410b7d 0xbdc00344fb8126 0xac436642ef85de)) (q (w 0x94e049825285ef 0x2210ac4510429 0xc1c300417d82fa 0x5ec00444518ab6) (w 0x76e0ed82ac82f7 0x1442290c3b90b29 0x2bc3f44237846e 0x42c21a4511841e))) (q (q (w 0x16843b4859a8a67 0xcc438945378a42 0x143c21183b1075e 0xcc603585050ce2) (w 0xcde1b78765066d 0x82a1d8c0610d95 0x21bc3d783b110a2 0x1434263859d0b1e)) (q (w 0xbf429085a1077e 0xec6144831305f6 0xe922a5c3c30b41 0x66a2a7c38f0136) (w 0xa44427419b80c6 0x12dc142822e8ad3 0x2de05b8008896f 0x220b3c1670011)))) (q (q (q (w 0x5a4004416b82d6 0x6b60d6800882d3 0x220b6c16d0011 0x1c4004416f82de) (w 0x1ce039800880e3 0x220bcc1790011 0x2ec00440b98172 0x6060ad81808177)) (q (w 0x220d8c1b10011 0x1edc00441118222 0x4b609680088ad7 0x222b6c69d0011) (w 0x1ee400445718fde 0x160e30e80088af3 0x222c5c7790011 0x1bac00445a5903e))) (q (q (w 0x8ee11d80088b4f 0x222d4c69b0011 0x2f400441b98372 0x7ee0ad81fa817b) (w 0x22001c15b0005 0xaa4004415b8472 0xaa627080088473 0x21da004c1b30011)) (q (w 0x6ce0e181270cbe 0x138610786b50ffd 0x16ae2fd83b70be9 0xb242f7860504c1) (w 0x5b220ec41d04c6 0x77c1f98057021e 0x2052087c283009e 0x10742b88415083a)))))) (q (q (q (q (q (w 0x17bc1e1850f0846 0x10543f8860a882b 0x2ec1a2441d8bde 0xa94300836903fe) (w 0x1814173809f0dbe 0x141432286710ba6 0x9bc22b43458786 0xf3c1fd86370b5b)) (q (w 0x107403283448b5f 0xd162f784150c16 0x17bc20a82e70c15 0x16c614a8646883b) (w 0x105c01b801f0b21 0x11242e98065054a 0xd142ca86710a1e 0x42430281c708a6))) (q (q (w 0xf3c20e83e10dbe 0x141432284150c16 0xde0e485ef0786 0x1646134824b0459) (w 0x174c30285b1053d 0x16c63268109079e 0xe342a3853b10c5 0xe342d88185101a)) (q (w 0xdc1fd86370732 0xf8436f817106e2 0x174c30283cf083a 0x143c22484150c16) (w 0x193428286450ce2 0x16542f783c30a06 0x1f4c22b4037868a 0xd1601e86be830b)))) (q (q (q (w 0x1722060c0c10d99 0x29c39b83718826 0x165406285d30c0a 0x65c1db860302fe) (w 0x58c238844702f6 0x5ea20ac17b02aa 0x10760bf85950bc6 0x18140cb84150181)) (q (w 0x16540bd85f90ba6 0x18c0b0841d02fe 0x10760bd8155082b 0x105219fc33f08c9) (w 0x5ec0aa846d0d46 0x53c19f841c882b 0x181420a86dd038e 0x1654062817b0ba6))) (q (q (w 0x53e1db860302fe 0x28c36e81c70181 0x41429f40c1814e 0x3142ab808f00c6) (w 0x194219fc3b70c06 0x1a64140880505ba 0x71c17d82fd08aa 0x3041fa81bd044a)) (q (w 0x182c2ff83cf070e 0x174c3028403080e 0xedc30180a3018a 0x4cc35281ee8147) (w 0x30423884470e6e 0x3140aa85d30c0a 0x28c19f83b70c06 0x1b92051c575029e))))) (q (q (q (q (w 0xda4164839f0e1a 0xa2435283eb07da 0x5540a782190bfe 0xedc30183870806) (w 0x11ac35386f6837b 0xfac1f683690592 0x896128833483df 0x137426a86ab0216)) (q (w 0x1a9412e846508ce 0xcac28881ef031e 0x9460aa8605040a 0xafc12ec0450aad) (w 0x17bc128860108d2 0x53c1db86030aee 0x40417142518806 0xe94405886f0626))) (q (q (w 0x13d408f84c7073e 0xa2432184db0c9a 0x17fc22f846508ce 0x174c3028219037a) (w 0x180c1c38155029e 0x3040fe41bd876e 0x117c2328643088e 0x174c30280c50146)) (q (w 0xa061db86030147 0x165423482bd03f5 0x24c02386010502 0xedc30183d90aae) (w 0x9420fdc155029e 0xafe0a780630432 0x182c15f80a30b29 0x28e1db860303f6)))) (q (q (q (w 0x165403181bd04a1 0x554345860b0502 0x17fc20380a2837b 0x9742ca40a3837a) (w 0x6f62bb814f0502 0x7ee06381390d89 0x90c0c1809b0ba1 0x191443e88190742)) (q (w 0x1f4428584f50a0a 0x16c281864d0cee 0x1a02dc3cf0782 0x26e202858704e6) (w 0x12920c1c2b703b5 0x10e405a41db832a 0x16a05ac36b06e6 0x211c06a425186d6))) (q (q (w 0x122c25a82fe84bb 0x193427e83fd0586 0x40c12386cc857f 0xd7c15885190d1e) (w 0xf0c28784330726 0x69a171c06307ae 0x132414a82ff0932 0xb8c27e82bf07fa)) (q (w 0x11d432686dd0696 0x5541e1850f0a06 0xafe1c9839106be 0x6fa171c1a90edd) (w 0x1e3441a41bf88ae 0x9fc142864d0c96 0x18fc2678139027e 0xcac102846b046a))))))) (q (q (q (q (q (q (w 0x70c1fa4235870e 0x51438d433f818a 0x494094857e8697 0x4a629d8364824b) (w 0xd962e986050051 0x69a1c8c1370cdd 0x24419043fd826e 0x1adc114853504f6)) (q (w 0xad410d82ad03fe 0x153412b82b7060e 0x95e1e3850d0dda 0x14dc0dd82830a99) (w 0x7fc35b8535055b 0x1bb428485a30e8e 0x95c1dd83c70a1a 0x8c0124321856e))) (q (q (w 0xab40424023809e 0xc8412b83bb00be 0xc0c048854c804b 0xbcc0ff86b70a6a) (w 0x95c01285a3101e 0xadc1e3850d0dda 0x131c1d840258b2a 0x942cb83c30a1a)) (q (w 0x941dc85a0804b 0x21614487f4804b 0x165212bc3070a99 0x14842a54025804a) (w 0xc0e29482ad8d5e 0x63c2644321887a 0x1684202857107da 0xec601285930a42)))) (q (q (q (w 0x6d220ac3870939 0xda41f7818f00da 0xeac1d88597082a 0x193427a8741075a) (w 0x16841e085030a16 0x1b601285930a42 0x75220ac3871091 0x42609f83a10212)) (q (w 0x10cc2ce821703ad 0x12040e18459018e 0x1b42c684150a5e 0xc42036c3210b46) (w 0x15820eac6990ee2 0xf6c13041c5838a 0x85c17380a4842f 0xec42d18677071a))) (q (q (w 0x140c326859d0b1a 0x85e0128593077e 0x13fc0f480690545 0xffc31d83d5071a) (w 0x7140e18683084a 0x1414338858f0b3a 0x164c1df85030c9a 0x166c1db85a1004a)) (q (w 0x7161d885a280d3 0xf3c0e241e98c6e 0x1b041b981d4838b 0xec42d1818b03ab) (w 0x7240e283f9071a 0x1a42c6821703d2 0x19c42c7859d0b6a 0x140c32685050c8a))))) (q (q (q (q (w 0x16840128593077e 0x1a6036859b076e 0x168403480550b2d 0x1a6036859b076e) (w 0x6ca036c27f073d 0x163c2ce81b38e32 0x143c21984750902 0xa920e2c5a1078e)) (q (w 0x114c16b8201049e 0x206c402810109d2 0x142c33884f5093a 0x163c2ce854b0a0a) (w 0x164c144859b070e 0xbec17e8521004a 0xe7c080844a83d3 0xbfc14284b3074a))) (q (q (w 0xe1c2c7859d08ae 0x85e1df850b09ea 0xefc03483390a09 0xb5e01285930b42) (w 0xcbc03481e9042e 0x7a61dd859b0b42 0x9fc0ff813b073d 0x1bb427a81e90116)) (q (w 0xd641df850d0a16 0x166c1c380690b42 0x1e3209dc5210776 0x71c2cd83870606) (w 0x153c08d818883d3 0x136c32684f5042f 0x16841e185030a16 0x166c1c382890a42)))) (q (q (q (w 0x136c1c382168607 0x142c27a85030c9a 0xa1416b8456842f 0x16841df821704ce) (w 0xc0c2cd858f0b3a 0x1a41dd81e90276 0x167c43240698a42 0x1a42ca413b84ce)) (q (w 0x113c428822c80d3 0x20040e4824b04d2 0xa9414a8201053e 0x19c432686ed0e86) (w 0x140c28681ab0332 0xf3c1e181310a0a 0x1a4164858f0b3a 0x942c985210b42))) (q (q (w 0x4c6012859300ca 0x942c9859d04c1 0xbb4318826303d3 0x168409885a305ea) (w 0x4c603482c90a42 0xb2437282ad0985 0x1a6098859700d2 0x73a037c06f09c1)) (q (w 0x712098c671107a 0x95c19241c58a42 0x14d420282c9012a 0x9fc145859703d2) (w 0x168c2ca827b0512 0x1a42cc83c1013e 0x7142c6859d0b1e 0x198a0e2c5210b42)))))) (q (q (q (q (q (w 0x2134172853b0116 0x167403286f70072 0x141433880250b26 0x71411785030c9a) (w 0x16641e0850d0dda 0x13b429085a100d2 0x9601280690b32 0xbb421a8263000d)) (q (w 0x92034c2c905ea 0xa6401b408b86b6 0x24c1828556838b 0x73e20282f304e6) (w 0xc7c13882b509f5 0x10141798273039e 0x73c15b84fa839f 0xaf415b860883d3))) (q (q (w 0xc2441b4257839e 0x10cc1a285570a7e 0x101412b83c30a1e 0x7a40e782b705e6) (w 0x7a63d38350839f 0x9d2051c0a30c11 0x209c2aa81bb0126 0x1dd439b84410c86)) (q (w 0x127c4144257818a 0x9c615d8267860a 0x1ac13881050a61 0x31415d825b04ae) (w 0x73c202817f004a 0x95e0c783ec82ff 0x1a8c338864100d2 0x219c35f806b0856)))) (q (q (q (w 0x73c2fd862b080a 0x37c08b834684e7 0x16407087c1004e 0xa3c027815300ae) (w 0x158c3328273004f 0x6040e781d1061e 0x10ac338806880af 0x166035862b068a)) (q (w 0x40c12682d31001 0x1c0c21a81770d6e 0x19c432184930c82 0x10ac214842f0d46) (w 0x1ac0aa82b1068a 0x15e0bf805681bf 0xa3c23180210c49 0x9406280df0a92))) (q (q (w 0x16243158563008a 0x28c02b83b90bf6 0x73c1318233080a 0x187c138855a8043) (w 0x8620280210c02 0xedc30182710ab9 0x1e0c3044057880a 0x14ea010c02100ae)) (q (w 0x18f403782a3100e 0x98c23686a30ce2 0x15e102806b0c56 0x1892037c3bb0c11) (w 0x14620281eb00a2 0x4342a4805907e1 0x1014028815303c2 0xc3c332832f0466))))) (q (q (w 0x16242b1804503a2 0x73c2fd83b3004a 0x13c2a440a38042 0x16618c805904f2) (w 0xda4117871109a1 0x16419283f104f6 0xd5c1b380e9006a 0x1fa4050832f080a)) (q (w 0x189c102806b0656 0x1140ef81dd00de 0x7341d980250b12 0xad40aa8177017e) (w 0x15c2b180a30376 0x17ec0e8830f0cca 0x73c30483050042 0xb3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26374324228),(1,10000326709),(2,163),(3,14631420108),(4,15385413288531457646644),(5,12986985262783440371716),(6,125358688600105),(7,14056914439506230026321),(8,60480387817520),(9,9798992004),(12,544993835538358338),(16,76472860057809698390048821),(17,547232369144430752099806093445),(18,1376296),(19,38053715446453184177159630151505666193),(20,544993835538202665),(22,999917878961578119),(23,15436669071),(24,999917878961823879),(25,7305658338148032249991),(27,1013427578131193977),(29,162730472669201),(34,76472859994754359093379231),(35,77378373727299019823964261),(40,5132006765310583502432567955816607),(42,8120967262),(43,94003132992409078613057589),(44,626472621581185713264556703797),(45,4612231014462687887426),(51,216058464477205),(52,102768029733176196190609428),(54,202317522370639),(55,16644890744),(56,117107988783156),(57,117107988668468),(58,563016480989159490),(62,77380587521267887567216724),(63,9445872500154771898583),(66,60479649857598),(67,12986985262783440371733),(69,11275280404),(75,125350835552297),(76,6247244621162532862840330510303236),(77,626465670073305037901212909728),(78,193522435891280),(79,1697925786109780034),(81,626472621581185710515576307765),(82,68727597793372),(85,228705666981956),(88,10773132750418941878276),(89,262473513614020486333089488900),(90,309517956960900548364993863684),(91,95119098552372),(92,92919806599220),(93,125905424130100),(94,70126147105790041978355764),(96,93695662027144102681034789),(100,93702598165050352665477160),(105,841831266974935055394060533764),(106,1603350193733673028),(107,208915598762069),(108,732948758531360015135107252228),(110,13578280981671096688657),(113,563008234047840321),(120,1580821747216007212),(121,14095024016102747807804),(122,11807177273348322762798),(123,23623344225),(124,102266259734690),(126,1657520382855127085),(130,22542538670097),(132,13578244850608490659885),(133,196819494387791),(134,77379997238960083688734880),(135,2509116984161662685733946385050056609609424948),(136,9445872501801958703156),(137,7674566190327676338225),(138,1657385143260405839),(141,202315508604967),(143,15681344921750932439087),(144,10920756244804012417032),(145,170427658133519),(146,66527902998575),(147,21475369008),(148,841831266974903526348244295684),(149,129359121261711106125381646),(150,77378373727300121617637428),(151,8389599285),(152,126034243351505880318713909),(154,544993833457819689),(157,1657385142387859501),(163,8389599329),(166,32040039479509681611309122),(167,136903560536249),(168,869296994543485073),(173,66498890031616729874432052),(174,130868618288730361684992008),(175,68726389481525),(178,116557896908809),(179,103366442385460),(180,103366442254388),(181,101166076821556),(182,103365100077108),(183,846777896022474804),(184,208915598712924),(188,106115288604724),(189,136902151184436),(190,136901614182452),(192,136351858360373),(193,69219305198682468769243342),(194,6896281737547621379734303440125972),(195,227056063922238),(196,1612356293946564646),(197,1711554783766814797),(200,14906410421716555120693),(205,1441321209911746605),(207,500954132370763483525910338882006084337704),(211,1819512527668027438),(214,106115557187636),(216,1139514621251829812),(217,96725503811570457129795649),(218,139101174472756),(220,76472859994754358623592500),(222,9335174021313669374005),(223,519971729532320154791808472495373676978220),(224,222122824515649),(226,1013427576855535701),(231,9335065928325072953397),(233,563006585048711233),(234,517249969361694634797575848393728825180206),(237,15089999660526313381934),(241,76472970819351584565633209),(244,108207052182773762571952166),(247,9445872479806021214293),(248,37782842991578438863134766),(249,1950091627557322772),(250,24025817155),(252,124836496344376560201646130),(253,56629211316271),(254,162734633459748),(257,2150185509078721655943255445323820),(260,20670554165),(261,8120336392),(262,12544168821175965876229),(264,11953940565911115702276),(266,2150183033198864486649485104529412),(267,207264854704175),(268,1139547610023633080),(271,179227241070663),(272,999917878962151559),(274,59157542094167815233554131214103904260),(280,15053020595190753755202),(282,267427088820346116531546497086),(283,1153060608130384091),(284,574473397238435683150463270964),(285,1067465274826399796),(287,309517956961044677848063270956),(288,532533),(289,1711436585126060123),(290,162730472685585),(291,153939748495365),(292,1000363149867216657154738290692),(293,210015110160455),(295,222656809418773),(296,4612231014462553628738),(297,77379554463065167250333855),(299,140754468700221),(301,77379554463065167384551569),(302,563006585048694846),(303,495449291499372592),(304,544993835202814030),(306,68725181521968),(307,77379554463065167384551583),(308,210015110176847),(310,436900846270799934),(315,59157542524970948425174553170742149140),(318,193520556818511),(320,1121513967911870505),(321,1013423728363823249),(323,1657385142790660173),(331,37480722248663321169739820),(333,24696938576),(334,208915598712892),(340,959370085729984564),(344,67),(345,544973491284549637),(348,1711436584253612092),(351,4464612022027641405493),(355,169333179719730),(357,208915598639163),(358,1010196854899879905402200621122),(369,1711436586065502261),(373,67077591801916),(375,139103053717710),(376,7464233776522707238867563194990636),(379,477413449425846276),(389,59489605704199404844644805676062244868),(394,68727597793333),(398,210014909087809),(401,980480551227314683644918382654),(403,16913473660),(404,77380587534781988810170528),(406,1013430876867567812),(408,1697912591500353589),(411,13578406980197492211757),(413,218271849291817),(415,549499634591473705),(418,18790916113),(421,495449291499053073),(429,8120508436),(434,117655865139241),(440,3911007013090957271044),(442,563006585048907817),(443,1878069770868924493),(444,14020088513049668231213),(445,869298643609600052),(448,227056064118825),(449,138554371571901),(453,196819494387759),(456,1657381293090267177),(458,6510256169),(461,208915598639149),(473,55531041890345),(474,67077122015270),(484,210027525054511),(485,9335174022963675234517),(488,67077122015273),(489,7220787912409933663549492291813412),(494,1333088032240345093),(495,114861530230045052840542253),(497,1711436585126035516),(498,14362869813),(505,869299742987010207),(506,549499634591449126),(510,14905446626656480796713),(518,26105888772),(519,1139547610023682263),(520,1751958533056086060),(521,26642759684),(523,27179630596),(524,27448066052),(525,633901771608636008054615343112),(527,180325276221445),(528,1878056575655247892),(529,3547445),(531,3481873),(534,2629913),(536,3514649),(537,3547417),(538,12544263402266236141588),(542,210015110357086),(546,68726389481513),(547,3481897),(548,3547433),(550,1052364497245823186497387675662),(551,1783483730447679532),(552,125359426887780),(553,1819512527466643500),(554,1842030525603495980),(555,32040076422541273222185026),(558,4058747620308732420134),(560,270245117116448776),(561,77378373745326614956466321),(565,1603340847884836949),(567,1387164214124494889),(570,3547447),(573,56631627358249),(576,3547457),(577,3252549),(578,1612349146651181119),(579,3252551),(583,37178380095291269812158530),(584,436899746759081992),(585,3481929),(586,8120721449),(587,14942340130748496445506),(589,14610298737421724516418),(592,3911173663871772188741),(593,66527567814721),(596,1878122546353291284),(597,8120705065),(599,7464199112991943486774798014808080),(603,14021002745424701399048),(604,16912449638),(605,16912449656),(611,3514721),(614,2150158270771006118245676664365100),(617,436899745752399932),(618,3481957),(621,3383655),(623,169882935926844),(627,459410047710543876),(628,7464233776522707283905759834374210),(629,4058770140506563838017),(633,563006585048530982),(634,3481969),(635,66524816048176),(637,123709421002913),(639,3763433053903607095300),(640,9335169517714511872120),(643,68727597604924),(649,544968543817842708),(651,68725651284028),(657,436899746758688776),(658,210013231210558),(665,886467830734173188577911545876),(681,35738154844198),(691,180326417072136),(692,8302016734450324480084),(693,77379074744119408820912144),(694,1153060607593291828),(695,6778789973),(696,1139534415548391476),(700,7859209280796557885492),(701,1603336998922854436),(702,414377899525832712),(703,66524614664230),(704,53332018757640),(705,9335065917327406268468),(706,196819494412329),(709,8560320691076481712180),(712,1720555385951739912),(722,1121522215525097524),(723,1044961021926613044),(724,959370087072161844),(725,116556286443604),(726,33551602636447383093346370),(727,945823972857035625858417049662),(730,25636356155),(733,180324470693905),(748,202317522141229),(749,13134536697925876686916),(752,3023129),(756,1116972980930379896),(771,544996034964144169),(786,1139516821281816738),(790,7121298999747529670705),(794,2892057),(795,210015110283326),(798,3416421),(800,169330495422517),(801,3383607),(802,3416445),(803,186925366026322),(805,210014909030462),(806,3383679),(810,169329153187890),(811,1157562001754161216),(812,1134995625105686592),(813,93098061459272188368846852),(816,12544204851622588293140),(817,210013029818447),(818,1116981226327769152),(820,549495785898360912),(821,549490835948290108),(822,1391681012522254396),(824,3416405),(827,210015110414430),(828,3449173),(832,224855832674325),(834,210015110283329),(835,3137857),(836,210014908694575),(838,202317387661359),(839,66524010545172),(840,66524010323973),(841,8120705072),(842,169328347742228),(843,210563859578960),(844,262470492037476332793191841836),(848,210013633888318),(849,3416373),(850,169337474687026),(852,66527634972710),(853,3514709),(856,544989986912116756),(857,51681409073190),(859,22012264465),(860,138552827191349),(861,68727597678654),(862,21475369020),(863,18790916104),(864,208915598770236),(867,2398355979150169522184),(868,3449161),(869,3911115110478942584836),(870,3911007013090755969028),(872,163284859355184),(873,4612235510914415722556),(874,169328817643556),(875,187472101801992),(876,53332488126472),(877,13209264933140576059430),(879,208915598770268),(880,1531278304836354068),(881,11364347410012675940402),(882,23623114844),(884,4612235516959917588540),(886,3514697),(888,29058301960),(889,180325276237865),(891,186923755470933),(892,68725181661244),(893,1711436586065633372),(895,53332488536072),(897,169330495365156),(898,8120868905),(899,4612231013362102345748),(900,216195324518236168),(901,4058770141607484588068),(903,743120329546825736),(908,27181383746),(911,77379997225459182223335584),(913,18790817812),(914,8120606761),(916,8191075032088595030158),(918,68010194893611054185111712),(919,1661854653530554376),(920,127558718095469),(921,19931496456),(922,26391030841364),(924,1612349146651058246),(926,33551491928950896100589612),(927,180324604715016),(928,210014909030494),(929,1531292598487629844),(930,549499634591768623),(933,118761684983879),(935,125905088127045),(938,53332622516244),(939,1139534415213011092),(941,1720577375983206447),(944,23623114843),(945,126458065182804),(948,68727597752382),(952,2535563671855448907461402672087084),(953,139102986403949),(954,954842291477291049),(955,1044961021859758229),(958,1135033556780195901),(959,1153060605445120093),(960,162730942472228),(961,136353871233126),(962,136353871233135),(963,195720251220036),(964,13577258545797690425381),(965,130307430326404),(966,210014103388219),(967,13577943169914850902095),(968,195720251220053),(970,1657384043412824101),(973,1117009263874285661),(975,436899747094724616),(976,21542109192),(977,180326685523973),(980,1135043453593067613),(981,197366498344998),(982,14942340134597927993410),(983,14610298741271156064322),(984,436900846270316552),(985,68726389776481),(986,12102532341912451006532),(989,463906498968625160),(990,14056914439506230026281),(993,881501563282706316697627066372),(994,1531279404817883141),(996,3911007014740493189124),(997,563009333962178640),(999,1603340847884836900),(1000,68727597809726),(1001,1531276106215890964),(1002,27179630613),(1003,169328817643540),(1005,8389304385),(1006,66524480446514),(1008,8120705084),(1010,210013231112254),(1011,8389599297),(1012,30528992813381748808515604),(1013,495449289687285808),(1017,1481744757457436742),(1019,8120664117),(1020,76473007712840831697854670),(1021,981901280825409620),(1023,11363649242107861958661),(1024,32039854985043497655459884),(1025,153934379515921),(1026,37782953658532082238308398),(1028,111224938900661177579528196),(1029,25636487227),(1030,841837009667694601015505952788),(1031,1139534415213011140),(1032,1657385140105904173),(1033,1153060607593382061),(1034,1139534415548391612),(1035,19663437828),(1036,207266130001999),(1037,202317522280496),(1038,999917878962143366),(1040,193520556802065),(1041,154487088447541),(1042,1139534415213011077),(1043,1396172513494868009),(1045,210015110357054),(1046,32946955232168386186657838),(1049,1333122117772058632),(1052,14094924821460748320806),(1055,10773132750418941878293),(1056,56629211414569),(1057,1711436585126027349),(1058,2150158270771006118245676664365102),(1062,1531279404348096532),(1065,1720442134777831503),(1066,68010194889106355112902815),(1067,1531292598890307652),(1068,13134536697925339521029),(1071,210014103412795),(1074,202316515500080),(1076,180325276221481),(1079,23623114829),(1080,13134568224772870938629),(1081,1441305819500527681),(1084,24696938593),(1085,218257487732757),(1086,68727597793340),(1087,8120336401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687961,get4 s2687961 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687961 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c01a87f30455 0xd5c02c838701d2 0x6ec0ef8177017e 0xcac3f480a10146) (w 0x11402b806f0c4e 0x162419781550ac6 0xecc012820500d6 0x8601081cf0bf6)) (q (w 0x8601083b90379 0x18c3ee87ff0f91 0x47c21182b10bee 0x142c2878475039e) (w 0x841e2850309b6 0x1cfc29e404582aa 0xbfa02bc15302ca 0x4941fd83ff058a))) (q (q (w 0x15fc20984ff096a 0x1e8c02b80510376 0x15cc131830f0562 0x143437685030c9a) (w 0x33c0498021078a 0x1460e78555008a 0x122403387ff0001 0x1440aa82b1043e)) (q (w 0x143c2118263008a 0x92022c021078a 0x108c0aa804508de 0x11601083c50a1e) (w 0x101423180270301 0x59435f40278126 0xef4289818f004e 0x143c21980630ae6)))) (q (q (q (w 0x1142f98555078a 0x11601081cf02aa 0x1ac03483450a89 0x10cc3388027102a) (w 0x144c2878505031e 0xef40e78155078a 0x9e022806b0042 0x14603582570a25)) (q (w 0x157c02882c904c1 0x141318155004e 0x9e0108045080a 0x892028c87f0a61) (w 0xcc405786710c7a 0x8141e2868f0a0a 0x15e035855f0ab6 0x4c43c385db0251))) (q (q (w 0x19c41028331015e 0x13fa02cc5050c7a 0xe3c15f80d1040e 0xe7c1d3857f0d6e) (w 0xa3c1b481bb0a86 0xc941f8810d04f6 0x16430d84350592 0x63c33886ed09ea)) (q (w 0x1a3c282850d0a16 0xc3c15883c50a26 0x1ac1198155080a 0x9c02b8093060a) (w 0x8402281c504c6 0x63c41183448043 0x1fec03e8554804f 0x8141988334808b))))) (q (q (q (q (w 0x15e282863d0ab6 0x1b8a02cc7910c35 0x10141e0850f0846 0x862033c2f302aa) (w 0x1a60338609029e 0x78c04982190ac5 0xadc03f87f90652 0x84202806700d2)) (q (w 0xc3c1dc866480cf 0xee42b1406983a2 0x103c129800680df 0x232051c4050576) (w 0x204c31283f3009a 0x1404192829307da 0xc1c20280690146 0x136002806f0042))) (q (q (w 0x9542a4802707e1 0x17ec192804d0522 0x1bc18380a30a02 0x19c010840500d2) (w 0xa9416483ec804f 0x63c2828671080a 0x143c03584230c82 0xfb2026c027078a)) (q (w 0x84202800705da 0x143c2118641031e 0xc92034c027078a 0x954228855b0126) (w 0x1a417a83f106fa 0x108c320818f080a 0x1a601383c50a1e 0x1be17a871f07e1)))) (q (q (q (w 0x1bc00382ed046d 0x28e2028093060e 0x15e1e2832f00ad 0x28c02b83330099) (w 0x19040c78069065e 0x143c21180210e06 0x1fda026c027078a 0x24c183806f031e)) (q (w 0x9c02680450aaa 0x860338021080a 0x840e281bd0c11 0x8603380210bde) (w 0xa2c01d87890be5 0x14f43ba80dd0b76 0x2240e58082804f 0x13c141810f0e52))) (q (q (w 0x1bb427a80270ad2 0x143c286850b0892 0x1bc01287fb078e 0x6e4183807d0b06) (w 0xee42fd85550126 0x6d420285730bde 0xbcc2b640278042 0x9e0108405004e)) (q (w 0xee30f82050835 0x1162b1806500a1 0x9c04d80950126 0x1fc1dc8021036a) (w 0x99c003404d880a 0x101402682f500fe 0xbd4003825b008a 0xee4202807f009a)))))) (q (q (q (q (q (w 0xc6c2b64007804e 0x1c01084050b06 0xee032803a808b 0x9e2026c0210ae1) (w 0x14c1d18049070a 0xfac1b4828b028a 0x1cfa024c5490082 0xc6428080490436)) (q (w 0x124c27a804d062e 0x101403d842f084e 0x940208007036a 0x8402283b90a92) (w 0xfaa024c02700ca 0xfcc2b1404d836a 0x8c040404f8b12 0x8e11e805d00ee))) (q (q (w 0x634011870f02d9 0x13c0f5813302a2 0xc94032804d06fe 0x6d42028305051e) (w 0x1042c480270532 0x1140248095004a 0x15b2011c0210772 0xee420280230a02)) (q (w 0x1014020803b0042 0x9c01083b9036a 0x22a011c045004a 0x9c011804500ca) (w 0x5ec0dc85568047 0x8c0e285770c12 0x180a010c021004e 0x8642f783b703de)))) (q (q (q (w 0x6ca011c60102fa 0x143c24084750866 0x16fc3048027877e 0xee01082b10c0a) (w 0x100401d40238046 0x5f410c40238046 0x193408581be8077 0xb4c21483ab09b6)) (q (w 0xac437b8277109a 0x194102832b0c0a 0x180c235836d06de 0x1c641244045876e) (w 0x12c4219807b0072 0x180c19582b1008a 0x1160328205076e 0x213401c82e50615))) (q (q (w 0x1bb4355807b0dee 0x133c26b843309b6 0x194102832b09b2 0x180c2f780450093) (w 0x33c18783b70076 0xee01085bf0c0a 0x180401d87e10c11 0x8c0c780210b7e)) (q (w 0x8e01085bf0482 0x3417983cb0c11 0x4d2006c023004a 0x16fc302803b8562) (w 0x8c0068021004a 0x136c3268838801b 0x5420c4023870e 0x55432a4015845e))))) (q (q (q (q (w 0x108c40b865a808b 0x49a026c3c30a1e 0x180c0a1802308ee 0x7f2011c1c3076e) (w 0x2a027c0410e66 0x131c03d886f0072 0x100c1f6400b8862 0x54404781ec80a3)) (q (w 0x200c2f083a480a7 0x14c29f8145051a 0x15dc1c3855707e6 0x53c20183b70c06) (w 0x6dc0da81af00c6 0x14601285ff00a2 0x155c096834b0a7d 0x942bb8281070e))) (q (q (w 0x53c20183b70c06 0x8402882c90bfe 0x16fc062802280a3 0xedc301802500a2) (w 0x169411a86008047 0xedc30185d30c0a 0x59a028c0230bde 0x17608880578176)) (q (w 0xda423c84a907d1 0x14403283ab03ae 0x6d42df82eb0386 0xe1c2f7805d031e) (w 0x8c0be83b70c06 0xbf416f884480a3 0xf541eb84d30fd6 0x46417581c3010a)))) (q (q (q (w 0x63c0da81b10b7e 0x15dc1c385d30c0a 0x8642ff83b70c06 0x146011817d00a2) (w 0x172033c69707f5 0x146011817d00a2 0x4fc27882870d31 0x20b41e9870b0c7a)) (q (w 0xe1c292878d0fca 0x2c296405d8656 0x1a602f85d30c0a 0x80a02bc17d00ad) (w 0xa243f584eb027e 0xeb40fd806f905a 0xfec292878d0fca 0xe1c2e9860500d2))) (q (q (w 0x5a41db86030386 0x8c0be80570c02 0x10042ff84030b7e 0x1a1c02e405780a2) (w 0x2ec30081c303ae 0x180c2e986050142 0x63c2ff85bf076e 0xd541a0405d8232)) (q (w 0x1a4037860080d3 0xf5c23b864d0fca 0x70c17581d707aa 0x180c1c385d30c0a) (w 0x6c408c805d076e 0x15c0c783e70aee 0x100c2df84010bfe 0xf92011c02300a2))))))) (q (q (q (q (q (q (w 0x1a92028c02303a2 0x40417e869902ae 0xe7c189876110de 0x1a8c27a84cb1036) (w 0x1814215842f0866 0x46401183870ba6 0x1442df85770c4a 0x15e14483b70c06)) (q (w 0x14fc2ab83f300a5 0x53c2018057068a 0x8c2bb81af036e 0xf92028c0510b7e) (w 0x8c02885ff0042 0xe7c3bf86e480a3 0x10bc21984f50996 0x118c29f83450512))) (q (q (w 0x180c1c385770aae 0x100c0288023076e 0x14601085ff029e 0x8e02883e50045) (w 0x5a2028c0ed0049 0x2ec0124057836a 0x1a61e782e280bb 0x262037c1c90d11)) (q (w 0x108c0eb819b023a 0xf0c27b850f0902 0x1b4a03bc063033a 0xedc301407d85c2) (w 0x19c4358853280ff 0xefc28184db0a0a 0x20e18682208103 0x2f2044c3930e89)))) (q (q (q (w 0x7dc0a6408b800a 0x2661ae80b4812b 0x9204dc1010999 0x52c01240a3816e) (w 0x2d60a98024815f 0x9205bc3550049 0x5e401240bb86a6 0x10e0218024817b)) (q (w 0x9205cc0b90049 0x33401240bf8196 0x3360be80248197 0x92068c0e70049) (w 0x3ac01240df81ca 0x96074802481c3 0x82a067c0cf06b1 0x7ca072c04100d6))) (q (q (w 0x1dc105850f002e 0x1de031819d0786 0x39e31583b70c45 0x1b2074c28b0a91) (w 0xeec2e2406d8712 0xad4017808c81d7 0x1a843a58186805f 0x1a52076c4770c9a)) (q (w 0x14200fc01f003a 0x2fc01580f90146 0x11d406286da8057 0x14628184db0a1e) (w 0x342051c0210b79 0x105c0c840bf8056 0x1a442b340d18562 0x40c1f1401f803e))))) (q (q (q (q (w 0x7c144880881f3 0x1bb428784230562 0xf0c28584f50a1a 0x96411d816e8203) (w 0x1741a083430eee 0xca086c0bd0176 0xce11180cb0086 0x210a021c73d05e1)) (q (w 0x191433888570e9e 0xbdc04c80f88197 0x10dc06c40998f02 0x1e61ee840d00f2) (w 0xd6a07cc1010afd 0xc72080c04102ba 0xe92087c36306be 0x4941ff41118c5a))) (q (q (w 0xfdc08841178392 0xe1c07c41118376 0x140c326880b038e 0xbf41364119877e) (w 0x4962ec8042823b 0x4a635e800b08fd 0x1c8a05dc0bb0681 0x19a098c1d9085a)) (q (w 0xf42574067870e 0x1eb41fe4135845a 0x1043aa870908c2 0x8443da413f80c6) (w 0x120c24380c50926 0x1ebc05380c1085e 0x4fc03d847305fa 0x104144800b0eaa)))) (q (q (q (w 0xa642f3862b065e 0x18ac09f40a780c6 0x29c30f80a90bce 0x29e1dc861505be) (w 0x10fc1c383f70191 0x2a617e87ad09d2 0xbf4054838f09d1 0x7241c684ae8153)) (q (w 0xf420983230936 0x2a43d885b50072 0x11cc27c852d0512 0xf642f3862b0016) (w 0xb7c30a832f00c6 0xf61208615059e 0xf24091811b0255 0x11cc34c8801071e))) (q (q (w 0x65c3c7852d09f2 0x58c0b080ad031e 0xa2400584f908ce 0x187c03185e70c56) (w 0xb3c16f82c902aa 0xee430a80a7007a 0x1ea41dc86150f36 0x1cb201ec3b90c2a)) (q (w 0xc15a881d0cca 0xadc18782c9055e 0x8431982e70bf6 0xe01e82410b96) (w 0x29e18083050305 0xf400183070ac5 0xf6103841e8007 0xa054c21d05fd)))))) (q (q (q (q (q (w 0x46c22640038772 0x69c1c781c90246 0x1ec01c841702c2 0x13e429684670866) (w 0x2c26584c508e6 0x18ac00182890dca 0x18540aa80630bce 0x30614a84a0815b)) (q (w 0xe610380390b01 0x342064c66d0fad 0xf3c06440d18386 0x18cc0d480630006) (w 0x14ca001c0ad0042 0x172a056c4db0cf2 0x141f940038006 0x46e002837a8193))) (q (q (w 0x15e2091c00508c5 0x14096412b800a 0x14e0028052825b 0xaa05fc005017d) (w 0x9040014005800a 0x314397881a8007 0xfc0a2802b870e 0x4fe4058452807f)) (q (w 0x2b2001c3b90005 0x1be428a851b075e 0x1a603581a900d2 0xe4409b80c30e5d) (w 0x30e36b82a4815b 0x19c426d87390541 0x1ec113842b0852 0x30437941458afa)))) (q (q (q (w 0x10bc33884930542 0x30602080c30856 0xdac0b8800f0f95 0x30403d400f870e) (w 0xb1a03dc041028a 0x1822060c1a909be 0x842e540c38006 0xc35c41458c66)) (q (w 0x53626388208297 0x52c06180030045 0x18020a5c0030bfe 0xaf41e680b70182) (w 0x30c00180230c16 0xb9c03440c182aa 0x180c30280c10bde 0x53c011860b076e))) (q (q (w 0x1a606184070006 0x155c099809303d9 0x31441380db0376 0x190c22380690082) (w 0x18c3eb845f08ca 0x182c0d483b70c06 0x101c001814f0046 0x52c00185bf0186)) (q (w 0x180c0af832680d3 0x30c1db80030046 0x8c305400380d2 0x1a60e480b28047) (w 0x1a2059c7f70005 0x108c07c801f0232 0xf0c28686ed0a1e 0x142c27a88790006))))) (q (q (q (q (w 0x58c08180030786 0xf0c287842302aa 0x17fa00fc0630006 0x7e00f860f0776) (w 0x1434005c2b10015 0x21e403180030786 0xc1e1850b09ea 0x1a341b6845680d3)) (q (w 0x45c1e482c510ca 0xac40cb82f700de 0x142c27a85030c9a 0xc1e1850f08ea) (w 0x5540b187ff0206 0xc1e1850f0846 0x1a430880630183 0x1e5200fc0b3003e))) (q (q (w 0x58400d86cd020e 0x6e15881550daa 0xe8414b87ff0825 0xd142578149050a) (w 0x13d421184330562 0x47c208845b089e 0x143c23a84db02aa 0x19341c3880b0a16)) (q (w 0x82400183c30a06 0xc1e1850f0846 0x47c158844f10f6 0x142c287847502aa) (w 0x19341c3880b09b6 0x18e00183c30a06 0x18a059c0ff1021 0x202c00d80b3008a)))) (q (q (q (w 0x1a43088387023e 0x143c211847502aa 0x13d4281864d09b6 0xc00f83c30a16) (w 0xe3417e83f8803f 0x6dc0648052808b 0xa2029c123035e 0x142c27a8879092a)) (q (w 0x1c940014069878a 0x1a2200fc01f0187 0x123206dc1370242 0x18a200ac7b5002a) (w 0xadc00380f98776 0xc12380d081ff 0x143c219848101d6 0x7c07f8003077e))) (q (q (w 0x134060864081a3 0xc3c051804d80d6 0xc1df850f0846 0x1ac02685fc80d7) (w 0x108c219830f048e 0x7c00183bf0a1e 0xac4001807701a2 0x174c03b8002809b)) (q (w 0x13430580210b7e 0x842e3404d803e 0xd8c1af862f063a 0xadc00380ea80d7) (w 0x1c07280a2800f 0x16fa003c003003e 0x13400380c18042 0xefc281864d00d6)))))))) (q (q (q (q (q (q (q (w 0x402003c003003e 0x13428780070286 0xefc281864d00d6 0x1e25c8003003e) (w 0x1e003812f0005 0x136001807700c5 0x13407780b30035 0x142c27a850f0846)) (q (w 0x6e1c38003077e 0x9fc142848f0d41 0x193410b81c900de 0xc3c00d804d8a06) (w 0x7d400f8003077e 0xc1df850309b6 0x28c2fe4007800e 0x61c1ea80a88037))) (q (q (w 0xe1c32681c3063a 0x1de060860a80c7 0x1aa003c0c3000d 0x7c003835d062a) (w 0xc1df85030c9a 0xe8413d81128007 0x9f424b4007873e 0x7e43787610f5a)) (q (w 0x17c2051c0770bfd 0x1ac308401b8036 0x2a616e82cc80d7 0x67a01bc0370b7d) (w 0x19342c840b39016 0x30628686ed0a06 0x30e31785eb004d 0x1d8443782170249)))) (q (q (q (w 0x13d428684c70512 0xba068c3870a16 0xc1c15b80fb0192 0x39638c84528193) (w 0x185c32c804d0192 0xe1c405856501a2 0x18bc2f5832f0692 0x140c326850f0866)) (q (w 0x30c2e6860b077e 0x30e30583bb0c52 0x19341c382170165 0x13d428684c70a06) (w 0x5b2059c2890a16 0x32600183ef0556 0x140c326810f004d 0x52068c2b1078e))) (q (q (w 0x15403082fd042a 0x21bc00580b30ec2 0x1bb415882990512 0x561e3850d098e) (w 0x2f40b7805f0015 0x21e400a4055836a 0xf1c28584f5065e 0x6d405e8166802b)) (q (w 0xc02e85c10167 0x12bc13d885481df 0x14e402685510122 0x7fc1c386b71016) (w 0xbcc010880f01d6 0xac400a806b01de 0x143437685030c9a 0x30c1e3850b09ea))))) (q (q (q (q (w 0x174c013401581a2 0x16fc02a80a2809b 0x30c1df850d009a 0xc00a860500ba) (w 0xbbc1538082802b 0xc03880730026 0x1560348014809b 0x140c326806b0075)) (q (w 0xe74003403b878e 0x1544048804b10d2 0xb40ff83871066 0x3ac29c80a702b6) (w 0x37417982b7101e 0x143c22480410b82 0x142c27a850d0dda 0x22a003c003078e))) (q (q (w 0x6ec154808d0096 0x33c02880a105f2 0xd241c381fd0702 0x140c2878449077a) (w 0x183a025c003078e 0x23c02580518776 0x6d406e85410ab2 0x30c01d80070042)) (q (w 0x1434376850f0892 0x541e3850b09ea 0x52003c00300aa 0x1c02a80a30956) (w 0x1c1dc8632800f 0x5b402683ec802b 0xb7c365403b8006 0x63c09484d300c2)))) (q (q (q (w 0xe1c04282fb0076 0x47431583bb0c4e 0x102c14481c30ac6 0x172c18782b100ba) (w 0xc00383b9002a 0xc02e80150166 0x9409980108077 0xc02e8369067a)) (q (w 0x63c07681d68023 0x189c1c380110192 0xc42e581c30776 0x1c42f480a7005a) (w 0xbcc15b880f0042 0xec30a8757104a 0x54003805d0772 0x210431340118006))) (q (q (w 0x172c012c1c30776 0x1eea01dc011000e 0x183c025c0410286 0xee1dc803a80ab) (w 0x11043ea864d027d 0x13a2027c1fd009e 0x2c17d82df09f2 0x5b402f87550db2)) (q (w 0x117410e804f0142 0xcbc01580c5027a 0xe1c2f3862b036a 0x189c0208289015a) (w 0x4401d80210c2a 0xeec0018007002a 0x1c30440118772 0x4401140078022)))))) (q (q (q (q (q (w 0x6d40b34007800e 0xe1c19f40118006 0x37c057811a802b 0xc016803102ce) (w 0xc6038816a805b 0x21fa01dc147000d 0x4b422985410faa 0x15642e08373017a)) (q (w 0x70c0e381c900b6 0x18441588769070e 0x1c01d80510006 0xec07b85fe8077) (w 0x143426383d90812 0x5aa01dc0070786 0xc15b82b50256 0xda405d877c809f))) (q (q (w 0xe3425e82ff0486 0xc743b4868903b6 0x43c0e180f30d0a 0x1c02e83d9079e) (w 0x141418780030c8a 0x140c326850f0902 0xdcc0724069877e 0x143c21982b100b6)) (q (w 0x1c61df81c9038e 0xe1c03883610909 0x140c26d80070ed2 0x3ac2df4083877e) (w 0xc1c016804e810b 0x180c15b855d005b 0x13e00180bd00ba 0x1b043ad881903e1)))) (q (q (q (w 0x2ec30283690dbe 0x20c042804f0776 0x191400382b1079e 0x13d4281864d0a0a) (w 0x17403483bf0a16 0x8fa01dc03b0006 0x214c415839f05f6 0xac41e783870cd2)) (q (w 0x193427a839b009f 0x130425f84c50c8a 0xeec31382e1013a 0x18ac00386150512) (w 0x1e1417540698076 0x182400381a5079e 0xb42b140838076 0xb600180bd056e))) (q (q (w 0x158c3328307005d 0x172a017c30f0376 0x18240348083005a 0xb6001803b00ba) (w 0x7e2018c0030061 0x18dc04a803b8e32 0x5d40b986230fa2 0xa641ad8079018a)) (q (w 0x143c22484330562 0x12dc06085030c9a 0x1bb42828645079e 0xc02083c50a1a) (w 0x284398805a80d3 0x3140fe83870d52 0xf1428784490562 0x1c19780688107))))) (q (q (q (q (w 0xb0c01d4069805a 0x5cc3e886370b5e 0xac41ad807902ea 0x193428784490866) (w 0x19141e784b70a06 0xf1428686ed0a0a 0x21a201dc0030082 0xe5c1cc80990566)) (q (w 0xae412182c10332 0xac43e886370b5e 0x1934287844901b6 0x19141e784b70a06) (w 0xf1428686ed0a0a 0xea045c0030082 0x1a41dd860506ca 0x1a60168007065e))) (q (q (w 0x1f54224843b01b1 0x148c24884cb003a 0xcbc06282890dca 0xb8401680410562) (w 0x139a00ec003000e 0x12fc030864d008a 0xf3c37286ff0db2 0xb8401680410562)) (q (w 0x1ba200ec01d000e 0x9bc17482c10136 0x145c35986c702b2 0x6940e18553067e) (w 0x1161e780c50562 0xf3c022802f0769 0xd2415b80410c56 0x18540168007018a)))) (q (q (q (w 0x1e0c0348609003a 0x13a00ec0690c12 0x15240a0864d09ea 0x4b412f84bf098a) (w 0xb842b1828901ee 0x18ac1ec86150812 0x72016c003070e 0x84c1c1404f8772)) (q (w 0x2dc0b383430682 0x1c1ec805d019a 0x112030c003003a 0x180c30280070082) (w 0x13c030801d076e 0x7940d680be808b 0xc06683cd02ce 0x46c05780be80c3))) (q (q (w 0x4c0308239035a 0x2dc01885bf0b4e 0x7402e83b9019a 0x1f5429140318006) (w 0x4f422984550152 0xa2422e802b043a 0x7240e380410c0a 0xf3c062838707ea)) (q (w 0xa2c368824480c3 0x4b40f6853f0266 0x1842ff84070126 0xe1c1fa81bb0aae) (w 0x5ec0628007079e 0xc00e83b70c06 0x114018804f0b7e 0x43c00c40078562))))))) (q (q (q (q (q (q (w 0x761e185030c9a 0x7400385f70945 0x17dc014401d8562 0x1434170814c8053) (w 0x17f420483c30ad6 0xc600180bd061e 0xc05e805d02cd 0xc0038031036a)) (q (w 0x1c00e85bd0052 0x21e400c401d8562 0x741e1850b09ea 0x1a0421a401d8562) (w 0x105c24081c08053 0xb6c01c86e50996 0x1c2fd82b10b96 0x18cc059801d0c56))) (q (q (w 0xe54001805d003a 0xc600e80070bf6 0x2f4086802d0c4d 0x18ac07185cb061e) (w 0xb600180070bf6 0xa2401680410f3d 0xc400385fb05b2 0x1ddc0b7401d803a)) (q (w 0x33405b8003000e 0x162a016c00300ba 0x7402e80cd016e 0x12c018c003000e) (w 0x38c1dc80228073 0x1c2fa83bd01ce 0xe600e8039076e 0xb4144818f00f9)))) (q (q (q (w 0x17400885fd079e 0x46001817b000e 0x5ec201803f0ad5 0x1c00883bd0b56) (w 0x1f5436c402d8006 0x71c22984550152 0x11741fa813d043a 0x17dc3b183cf0056)) (q (w 0x10414480ad018a 0x16f4008802d0bfa 0xef41db80070b56 0x741588031072a) (w 0xc0b340118072 0xae001817a803b 0x5ba016c00302d9 0xc03940318006))) (q (q (w 0xfe00180b08073 0x25a022c0030369 0xc0b4404f8006 0x1a6001858a80c3) (w 0x16a2039c0030475 0xc3e1407d8006 0x246001812c811b 0x332004c0030011)) (q (w 0xc02e40958006 0x25e00180bc80bb 0x2e202bc00300ad 0xc41f40998006) (w 0x1600180048137 0x1e204ec0030219 0x198415040038006 0x28e158802680f3))))) (q (q (q (q (w 0x16ba053c7db0bf5 0x28a054c7d106be 0x1852056c0110c22 0x4405680af8772) (w 0x11404b801c8163 0x4402e80b10b82 0x152059c4ab0163 0x440598615076e)) (q (w 0x15600886170162 0x9ac1d7807908ad 0xe04303834f0fa6 0x31400184db070e) (w 0x1c38285f08007 0x1e600886170162 0x14c03281050a81 0xac30780c50ab2))) (q (q (w 0x1e430a83b70cae 0x185c05880550b82 0x14e00880070be2 0xe1c02ac0710ed1) (w 0x2b42e0809d0c1e 0x440298611000e 0x1c1a03cc011015e 0x75403282e7101a)) (q (w 0xc028409d838e 0x141428184490ce2 0xac419783c30a1e 0x1c00885f10c22) (w 0x81c36640ad80f2 0x19c432282a50736 0xb9c03d40af85ce 0xedc307838700ca)))) (q (q (q (w 0x14c03c80ad0c2a 0x4430880070be2 0x10a029c0110bfe 0x1a0410640438276) (w 0xbfc25984bd0002 0xf541a6826b08ae 0xfec35083a90756 0x193426d85050ce2)) (q (w 0x61c383c70a06 0x1e61c381750311 0xb940c2827f0085 0x1d0403287d30102) (w 0x136c282867100f2 0xe1c405850b09ea 0x193403580010392 0xcbc00d83c70a06))) (q (q (w 0x34400380110562 0xe1c2fb80708003 0xf1c281864d1056 0x93c0574043800e) (w 0xdcc22983c70a0a 0x7241c3880b00b6 0xf1c281864d1056 0xac4000804301ae)) (q (w 0x61e385050c8a 0x10e00086230145 0x75202dc6230b5d 0x71c1c688010356) (w 0x9a409a40718392 0x1c433b84570496 0x32c02d81c70392 0x171401086290316)))))) (q (q (q (q (q (w 0x42fa86230086 0x191432686ed09ea 0x140c286850b0ce2 0xac400383c70a0a) (w 0x602e80530022 0x61c23b842901e9 0x7ec1728457043a 0x1a8431580650542)) (q (w 0x192c1ea83ab075a 0x18cc01085cb0386 0x400385fb0c4e 0xac400880530772) (w 0x47c08480f08087 0x11d426d806309ea 0x12c425384ad0902 0x192c35083ad0086))) (q (q (w 0xe1c31580111016 0x842e581c30c4e 0x402983b90c66 0x120421988728087) (w 0x842e580430a5e 0x431582b10c66 0x8a2021c0530772 0x9fc10e806d0e9e)) (q (w 0x14ac27a85290d92 0x18e00380a680b7 0x79c08880b501d1 0x13d428f83e1031e) (w 0x25c1e784ad0d56 0x13bc09a406d8376 0x42c27184db0dda 0x8040c2827f043a)))) (q (q (q (w 0x1b43a182a5075e 0x724332806505ce 0xac440583fb087a 0xf3c1c3862b0022) (w 0x17ec02180630b96 0x41dc8627000e 0x1dc440283de80c7 0x8c4173802880db)) (q (w 0x19c432280cb0316 0x10c031852700b6 0x42fd862b0c4e 0xee402e82b1000e) (w 0xa625580018776 0xc31480210b89 0x1124338864d00d6 0xf0c28785050a06))) (q (q (w 0x1c19780290036 0x14c00080110562 0x1043d081268087 0x50c02585f500ca) (w 0x622025c001000e 0x16e1fa83ad0f56 0x1940f486f109c9 0x10406282bb060e)) (q (w 0x172c2e283870aa2 0x12c00d84bb0042 0x400880070086 0x194098404380a6) (w 0x70c0a180290bf6 0x10c1db8001000e 0x6c38280008097 0x514008804b000e))))) (q (q (q (q (w 0x14c02183b70096 0xa413285aa8037 0x40038143002a 0xa00ac01b079e) (w 0x17d2001c0c50d52 0xef406780070106 0x30404e808a8053 0xc020862301b6)) (q (w 0xac419780290316 0x143c22483cf0022 0x193428286450ce2 0x400d83c50a06) (w 0xee42fd40038776 0xa61dc86268023 0x7f42218065015d 0x10631582b10142))) (q (q (w 0x1ddc12c80730059 0x1c02083430682 0x1c00885cb019e 0xa41e881c9038e) (w 0x6c1e780150006 0x61dd83b90002 0xda001c07f0c11 0x14c1588605004e)) (q (w 0x430480070002 0x2dc04a8068802b 0x6e003805d002a 0x7b409980650e69) (w 0x6ec203802b0126 0x111402d85bf0aae 0xc01180c5070e 0x6c00a83bd0bde)))) (q (q (q (w 0x60008053000e 0x140c326810f0945 0x21bc04340078786 0x11fc005c4c70016) (w 0x14342e3800a802b 0x18d400f401b8786 0x49c09c81c101ea 0xac4003862b002a)) (q (w 0x18543088026800f 0x1702003c2b1000e 0xac400385cb0036 0x1600280e0800f) (w 0x4c01c80990061 0x13d443c800a8027 0xac41e3850d0a16 0x6e04b8056802b))) (q (q (w 0x79c1ab81cb0009 0xd404780b50066 0x25c43f820b0a82 0x11400d805f0002) (w 0x11403e80130ab2 0x27c30b4005812e 0x175c30883c3000a 0x1c00a860d0be2)) (q (w 0x402780058002 0x136c2c280508027 0x430683c10a06 0x62002c0050026) (w 0xf0c282863d00b2 0x4e00080050562 0xa5405481c90d99 0x191c16581ab0f8a))))))))) (q (q (q (q (q (q (w 0x185c1bb850705ce 0x19c430885d70c1a 0x140c32685050c8a 0x400280130786) (w 0x66050801c802b 0x5402280650842 0x25c00283c30a0a 0x400380130c1a)) (q (w 0x56000804e8027 0x202c1ff837110c9 0xcec24d401b871a 0x216200ec2e505a6) (w 0x18f400d83fb0752 0x13d4281864d0a0a 0x6e1c683c10a16 0x7e10786e110b1))) (q (q (w 0x2132013c13b0d99 0x6c0e480270cc6 0x193400e838d1016 0x10cc28584f50a06) (w 0x19c431e801f0a1e 0x9a00dc3c10a0a 0x198c1c6806f1016 0x6c15080d30756)) (q (w 0x18442eb8065003e 0x1934282863d0ce2 0xf0428584f50a06 0x1400980150c1a) (w 0x174c00540058002 0xf0c28685ff0c0a 0x53428f4005800a 0xb8404886fb0a92)))) (q (q (q (w 0xf3c30f84090ac6 0x404b86150c66 0x1c0028615009e 0x13403040138002) (w 0x6e0228772802b 0x6c1cf800b09f1 0x541dd8627070e 0x11431585e70512)) (q (w 0x15bc2fd400b812e 0x185430f85630016 0x1400380130c12 0x1430a804f0002) (w 0x1ecc30040058002 0xef41dc80230006 0x17fa003c001000a 0x1600280070772))) (q (q (w 0x28a003c5c7013d 0xf04281864d00d6 0x1c62005c005061e 0xb542d640138562) (w 0x145c175866b05d2 0x1418781a50386 0x562f3862b079e 0xfba006c0010019)) (q (w 0xbcc412880f0f16 0x124c01e401b8002 0x3d41ce808d085e 0x17ec10282350092) (w 0x63c208801b086e 0x75c0d08193024e 0x1425d862b0562 0x16c063861f0656))))) (q (q (q (q (w 0x6e00081c3070e 0xf4c41688710d99 0x192c42f83d5066e 0x193431e84f50216) (w 0x11dc23c847d09b6 0xcac02d80c70036 0x18ac30f82b1070e 0x2c3c180010386)) (q (w 0x1f9c005c00b004a 0x2e1dc800b002a 0x2c002800d0c15 0x5c04d820a801b) (w 0x10442bd8437007e 0x6540d186990c7a 0xb041c7838d0a0a 0x1f4405283c110fa))) (q (q (w 0x18142e986090d76 0x1804006836b0386 0x35200ac0010016 0x19c293863d044e) (w 0xedc30181d31056 0x341e7836b002a 0x40e1800b0c02 0x11ec3498002801b)) (q (w 0x2c300800d0286 0x842e1400b8002 0x114a006c0010c42 0x3f4195838b0026) (w 0x202c002800b001a 0x141431e850f0866 0x1934035850b09ea 0xf0428184db061e)))) (q (q (q (w 0x212006c387000a 0x8407c40138016 0x2c00680770026 0x140058145000a) (w 0x1400580770772 0x170c2e38250801b 0x152009c001070e 0x3400083870c36)) (q (w 0x1f3c0c78018802b 0x25c00a836b053a 0x141431e86450026 0x34158800b0782) (w 0x41dd86188027 0xac403a80138026 0x7fc1964015801a 0x1400a87870bee))) (q (q (w 0x18f41b580a50592 0x3400983c10a0a 0x4c1b580a505ce 0xc3c01d4013801a) (w 0x4002800d0c36 0x2c00340138026 0x1e00683c50562 0x341e282b1013d)) (q (w 0x1642fb40158026 0x9ec2af809310aa 0xb2400380150536 0x191427a801302e2) (w 0xf14282850b0c7a 0x1e000800d000a 0x4e00083b90c3d 0x5600583b90b95)))))) (q (q (q (w 0xcb40ff802f04b9 0xd2415b800f0592 0x1b200bc0050026 0x13c4293851d1016) (w 0x2416884d50156 0x44007846b040a 0xf3c1c38089002e 0x25c005801306d6)) (q (w 0xa2004c3b90c56 0x54004800f8776 0x2600680070562 0x13bc17481151001) (w 0x90c26d817106f2 0xdd42c287bd09e6 0xf3c1c383d1018a 0xee4315800f06d6))) (q (q (w 0xac400380130012 0x174c03a4007801a 0x3400386010c0a 0x13ec02340098002) (w 0xc300800d080e 0x16fc00486090056 0x400380050016 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h14 h16 h27 h28 h36 h44 h52 h56 h58 h59 h63 h64 h122 h123
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687961 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R u36 Z1723 36),Z3302,(R Z4125 u43 43)⟩,⟨(R (R Z666 u69 69) u78 78),(R u56 Z2019 56),Z3619,(R (R Z666 u69 69) u78 78)⟩,⟨(R u21 Z1080 21),Z2409,Z3854,(R u21 Z1080 21)⟩,⟨(R (R Z1444 u76 76) u91 91),(R Z2802 u120 120),Z4004,(R (R Z1444 u76 76) u91 91)⟩⟩,⟨⟨(R u65 Z62 65),Z1809,Z3337,Z4146⟩,⟨Z883,(R (R Z2140 u44 44) u58 58),Z3670,Z883⟩,⟨(R u21 Z1140 21),Z2483,Z3879,(R u21 Z1140 21)⟩,⟨(R u14 Z1514 14),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4031,(R u14 Z1514 14)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u101 Z1898 101),Z3508,(R u36 (R u12 Z161 12) 36)⟩,⟨(R u27 Z941 27),(R u37 Z2278 37),Z3759,(R u27 Z941 27)⟩,⟨(R u56 Z1198 56),(R (R Z2589 u113 113) u122 122),Z3909,(R u56 Z1198 56)⟩,⟨(R u27 Z1558 27),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4070,(R u27 Z1558 27)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R u101 Z1941 101),Z3564,(R u14 (R u12 Z470 12) 14)⟩,⟨Z1033,(R u14 Z2345 14),Z3789,Z1033⟩,⟨(R (R Z1311 u28 28) u58 58),(R u37 (R u21 Z2719 21) 37),(R Z3976 u15 15),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1643,(R (R Z3181 u58 58) u64 64),Z4090,Z1643⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u36 Z1728 36),(R (R Z3311 u120 120) u127 127),(R Z4130 u43 43)⟩,⟨(R Z772 u75 75),(R u56 (R u36 Z2028 36) 56),Z3644,(R Z772 u75 75)⟩,⟨(R u21 Z1085 21),Z2417,Z3861,(R u21 Z1085 21)⟩,⟨(R u21 Z1458 21),(R u56 Z2812 56),Z4012,(R u21 Z1458 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3432,Z4152⟩,⟨Z898,Z2158,Z3708,Z898⟩,⟨(R u21 Z1144 21),Z2487,Z3883,(R u21 Z1144 21)⟩,⟨(R u14 Z1519 14),(R u57 Z2923 57),Z4037,(R u14 Z1519 14)⟩⟩,⟨⟨Z300,(R u37 Z1906 37),Z3515,Z300⟩,⟨(R Z959 u3 3),Z2329,Z3763,(R Z959 u3 3)⟩,⟨Z1203,Z2594,Z3915,Z1203⟩,⟨(R u63 (R u27 Z1571 27) 63),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4074,(R u63 (R u27 Z1571 27) 63)⟩⟩,⟨⟨(R u12 Z474 12),(R u37 Z1961 37),Z3570,(R u12 Z474 12)⟩,⟨Z1038,(R u14 Z2349 14),Z3816,Z1038⟩,⟨(R (R Z1337 u89 89) u122 122),Z2753,Z3984,(R (R Z1337 u89 89) u122 122)⟩,⟨Z1655,(R (R Z3205 u122 122) u125 125),Z4098,Z1655⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1737,Z3319,Z4135⟩,⟨Z812,Z2052,Z3654,Z812⟩,⟨(R u85 Z1109 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3866,(R u85 Z1109 85)⟩,⟨Z1501,(R u63 Z2823 63),Z4021,Z1501⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R Z1888 u5 5) 37),Z3437,Z4159⟩,⟨Z904,(R (R Z2167 u105 105) u122 122),Z3715,Z904⟩,⟨Z1180,Z2551,(R Z3897 u15 15),Z1180⟩,⟨Z1533,(R u57 Z2927 57),Z4043,Z1533⟩⟩,⟨⟨Z346,(R u37 Z1913 37),Z3522,Z346⟩,⟨Z990,Z2335,Z3776,Z990⟩,⟨Z1222,(R (R Z2619 u52 52) u59 59),(R Z3966 u15 15),Z1222⟩,⟨Z1606,(R u57 Z3111 57),Z4082,Z1606⟩⟩,⟨⟨Z495,(R u101 Z1985 101),Z3577,Z495⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2366,Z3827,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u27 (R u11 Z1353 11) 27),(R u56 Z2767 56),Z3995,(R u27 (R u11 Z1353 11) 27)⟩,⟨Z1659,(R Z3210 u122 122),Z4115,Z1659⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1761 u100 100),Z3327,Z4141⟩,⟨(R u21 (R u1 Z842 1) 21),Z2117,Z3663,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1129,Z2472,Z3875,Z1129⟩,⟨(R u14 Z1510 14),(R u56 Z2863 56),Z4026,(R u14 Z1510 14)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u101 Z1892 101),Z3491,(R u36 (R u12 Z156 12) 36)⟩,⟨Z923,Z2252,Z3755,Z923⟩,⟨(R u56 Z1191 56),(R (R Z2565 u52 52) u58 58),Z3903,(R u56 Z1191 56)⟩,⟨Z1544,(R u123 (R u121 Z3028 121) 123),Z4048,Z1544⟩⟩,⟨⟨Z404,(R u101 Z1937 101),Z3542,Z404⟩,⟨(R (R Z1013 u28 28) u52 52),Z2341,Z3783,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2698 u100 100) u120 120),(R Z3972 u15 15),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z3158,Z4086,(R (R (R Z1631 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R u12 (R u11 Z567 11) 12),Z2009,Z3615,(R u12 (R u11 Z567 11) 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2382,Z3831,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1431,Z2771,Z4000,Z1431⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4119,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u36 Z1724 36),Z3303,(R Z4126 u43 43)⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z2022 36),Z3620,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1081 21),Z2412,Z3858,(R u21 Z1081 21)⟩,⟨(R u21 Z1449 21),(R Z2803 u120 120),Z4007,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z63 65),Z1811,Z3339,Z4148⟩,⟨Z894,(R (R Z2141 u44 44) u58 58),Z3701,Z894⟩,⟨(R u21 Z1141 21),Z2484,Z3880,(R u21 Z1141 21)⟩,⟨Z1515,(R u56 (R Z2882 u52 52) 56),Z4032,Z1515⟩⟩,⟨⟨Z173,(R u101 Z1901 101),Z3509,Z173⟩,⟨Z943,(R u37 Z2287 37),Z3760,Z943⟩,⟨(R u56 Z1200 56),(R (R Z2591 u113 113) u122 122),Z3910,(R u56 Z1200 56)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4071,(R u63 (R u27 Z1560 27) 63)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z1958,Z3566,(R u14 (R u12 Z471 12) 14)⟩,⟨Z1035,Z2346,Z3791,Z1035⟩,⟨(R (R Z1312 u28 28) u58 58),(R u37 (R u21 Z2720 21) 37),(R Z3978 u15 15),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1644,(R Z3182 u64 64),Z4092,Z1644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1729,(R (R Z3315 u120 120) u127 127),(R Z4131 u43 43)⟩,⟨(R Z773 u75 75),(R u56 (R u36 Z2030 36) 56),Z3645,(R Z773 u75 75)⟩,⟨(R u85 Z1105 85),Z2421,Z3862,(R u85 Z1105 85)⟩,⟨(R u85 Z1481 85),(R u56 Z2813 56),Z4014,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3433,Z4156⟩,⟨Z899,Z2161,Z3710,Z899⟩,⟨Z1154,(R u57 Z2490 57),Z3884,Z1154⟩,⟨(R u14 Z1520 14),(R u57 Z2924 57),Z4039,(R u14 Z1520 14)⟩⟩,⟨⟨Z331,(R u37 Z1907 37),Z3517,Z331⟩,⟨Z968,Z2330,Z3764,Z968⟩,⟨Z1213,Z2607,(R Z3962 u15 15),Z1213⟩,⟨Z1582,(R u123 Z3088 123),Z4076,Z1582⟩⟩,⟨⟨(R u12 Z475 12),(R u37 Z1969 37),Z3572,(R u12 Z475 12)⟩,⟨Z1040,Z2356,Z3817,Z1040⟩,⟨(R (R Z1338 u89 89) u122 122),(R u56 Z2764 56),Z3988,(R (R Z1338 u89 89) u122 122)⟩,⟨Z1656,(R (R Z3206 u122 122) u125 125),Z4099,Z1656⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1755,Z3321,Z4136⟩,⟨Z813,(R (R Z2060 u100 100) u120 120),Z3656,Z813⟩,⟨(R u85 Z1110 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3868,(R u85 Z1110 85)⟩,⟨(R u14 Z1503 14),(R u63 Z2824 63),Z4023,(R u14 Z1503 14)⟩⟩,⟨⟨(R Z139 u75 75),(R u101 Z1889 101),Z3439,Z4165⟩,⟨Z906,(R (R Z2168 u105 105) u122 122),Z3752,Z906⟩,⟨Z1182,Z2560,Z3899,Z1182⟩,⟨Z1537,(R u57 Z2928 57),Z4044,Z1537⟩⟩,⟨⟨(R Z378 u16 16),(R u101 Z1933 101),Z3524,(R Z378 u16 16)⟩,⟨Z995,(R u14 Z2336 14),Z3778,Z995⟩,⟨Z1225,Z2677,(R Z3968 u15 15),Z1225⟩,⟨Z1608,(R u57 Z3112 57),(R Z4083 u43 43),Z1608⟩⟩,⟨⟨Z505,(R u101 Z1986 101),Z3578,Z505⟩,⟨(R u85 Z1065 85),Z2367,Z3828,(R u85 Z1065 85)⟩,⟨(R u27 (R u11 Z1355 11) 27),(R u56 Z2768 56),Z3996,(R u27 (R u11 Z1355 11) 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u63 Z3225 63),Z4116,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1765,Z3328,Z4142⟩,⟨(R u21 (R u1 Z847 1) 21),Z2122,Z3665,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1130 21),Z2474,Z3876,(R u21 Z1130 21)⟩,⟨Z1511,(R u56 Z2869 56),Z4027,Z1511⟩⟩,⟨⟨(R u12 Z158 12),(R u101 Z1894 101),Z3495,(R u12 Z158 12)⟩,⟨Z924,Z2255,Z3756,Z924⟩,⟨Z1193,(R (R Z2567 u52 52) u58 58),Z3905,Z1193⟩,⟨Z1553,(R u123 (R u121 Z3039 121) 123),Z4066,Z1553⟩⟩,⟨⟨Z405,(R u101 Z1938 101),Z3545,Z405⟩,⟨(R (R Z1014 u28 28) u52 52),(R u14 Z2342 14),Z3784,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1288,Z2700,(R Z3973 u15 15),Z1288⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z3178,Z4087,(R (R (R Z1632 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z2011,Z3616,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1076,(R u63 Z2385 63),Z3832,Z1076⟩,⟨Z1433,Z2778,Z4001,Z1433⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4121,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u36 Z1726 36),Z3306,(R Z4127 u43 43)⟩,⟨(R (R u14 Z692 14) u16 16),(R u56 (R u36 Z2023 36) 56),Z3632,(R (R u14 Z692 14) u16 16)⟩,⟨(R u21 Z1082 21),Z2413,Z3859,(R u21 Z1082 21)⟩,⟨(R u21 Z1452 21),Z2806,Z4008,(R u21 Z1452 21)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1814 u100 100),Z3341,Z4149⟩,⟨Z896,(R (R Z2143 u44 44) u58 58),Z3703,Z896⟩,⟨(R u21 Z1142 21),Z2485,Z3881,(R u21 Z1142 21)⟩,⟨(R u14 Z1516 14),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4035,(R u14 Z1516 14)⟩⟩,⟨⟨Z247,(R u101 (R Z1904 u69 69) 101),Z3510,Z247⟩,⟨(R u27 Z945 27),(R u37 Z2290 37),Z3761,(R u27 Z945 27)⟩,⟨(R u56 Z1201 56),(R (R Z2592 u113 113) u122 122),Z3912,(R u56 Z1201 56)⟩,⟨(R u63 Z1562 63),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4072,(R u63 Z1562 63)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R u37 Z1959 37),Z3568,(R u14 (R u12 Z472 12) 14)⟩,⟨Z1036,(R u14 Z2347 14),Z3792,Z1036⟩,⟨(R (R Z1314 u28 28) u58 58),(R u101 (R u85 Z2736 85) 101),(R Z3979 u15 15),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1647,(R (R Z3184 u58 58) u64 64),Z4093,Z1647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1730,Z3317,Z4133⟩,⟨(R Z775 u75 75),(R u56 Z2031 56),Z3651,(R Z775 u75 75)⟩,⟨(R u85 Z1106 85),Z2426,Z3863,(R u85 Z1106 85)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u63 (R u56 Z2814 56) 63),Z4019,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3434,Z4157⟩,⟨Z901,(R (R Z2164 u105 105) u122 122),Z3712,Z901⟩,⟨(R u85 Z1156 85),Z2511,Z3885,(R u85 Z1156 85)⟩,⟨Z1527,(R u57 Z2925 57),(R Z4040 u43 43),Z1527⟩⟩,⟨⟨Z334,(R u37 Z1910 37),Z3519,Z334⟩,⟨Z972,Z2332,Z3773,Z972⟩,⟨Z1216,(R (R Z2615 u52 52) u59 59),(R Z3963 u15 15),Z1216⟩,⟨Z1587,(R Z3104 u122 122),Z4077,Z1587⟩⟩,⟨⟨(R u14 Z478 14),(R u37 Z1970 37),Z3574,(R u14 Z478 14)⟩,⟨Z1041,Z2358,Z3823,Z1041⟩,⟨(R (R Z1339 u89 89) u122 122),(R u56 Z2765 56),Z3991,(R (R Z1339 u89 89) u122 122)⟩,⟨Z1657,(R (R Z3207 u122 122) u125 125),Z4100,Z1657⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1758,Z3322,Z4138⟩,⟨Z823,(R u57 Z2070 57),Z3658,Z823⟩,⟨(R u85 Z1111 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3873,(R u85 Z1111 85)⟩,⟨Z1504,(R (R Z2854 u120 120) u127 127),(R Z4024 u43 43),Z1504⟩⟩,⟨⟨Z141,(R u101 Z1890 101),Z3458,Z141⟩,⟨Z908,(R (R Z2218 u75 75) u105 105),Z3753,Z908⟩,⟨Z1187,(R (R Z2562 u52 52) u58 58),Z3900,Z1187⟩,⟨Z1539,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4045,Z1539⟩⟩,⟨⟨Z401,(R u101 Z1934 101),Z3525,Z401⟩,⟨Z1001,(R u14 Z2339 14),Z3780,Z1001⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2688,(R Z3970 u15 15),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z1628 u28 28) u64 64),(R u63 (R u57 Z3117 57) 63),(R Z4084 u43 43),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R u101 Z1988 101),Z3579,(R (R Z506 u76 76) u78 78)⟩,⟨(R u85 Z1068 85),Z2369,Z3829,(R u85 Z1068 85)⟩,⟨(R u27 (R u11 Z1358 11) 27),(R u56 Z2769 56),(R Z3997 u43 43),(R u27 (R u11 Z1358 11) 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u63 Z3227 63),Z4117,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u36 Z1771 36),Z3331,Z4143⟩,⟨(R u21 (R u1 Z849 1) 21),Z2126,Z3666,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1131 21),Z2475,Z3877,(R u21 Z1131 21)⟩,⟨(R u14 Z1512 14),(R u56 Z2875 56),Z4028,(R u14 Z1512 14)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u101 Z1895 101),Z3500,(R u36 (R u12 Z159 12) 36)⟩,⟨Z929,Z2261,Z3757,Z929⟩,⟨(R u56 Z1195 56),Z2579,Z3907,(R u56 Z1195 56)⟩,⟨(R u27 Z1554 27),Z3052,Z4068,(R u27 Z1554 27)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1939 101),Z3546,(R u65 Z437 65)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2343,Z3786,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1305,(R u37 (R u21 Z2710 21) 37),(R Z3974 u15 15),Z1305⟩,⟨Z1633,(R (R Z3179 u58 58) u64 64),Z4088,Z1633⟩⟩,⟨⟨Z618,(R u36 Z2016 36),Z3617,Z618⟩,⟨(R u21 Z1077 21),(R u63 Z2390 63),Z3833,(R u21 Z1077 21)⟩,⟨Z1435,Z2796,Z4002,Z1435⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4122,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u36 Z1727 36),Z3309,(R Z4128 u43 43)⟩,⟨(R (R u14 Z693 14) u16 16),(R u56 Z2025 56),Z3635,(R (R u14 Z693 14) u16 16)⟩,⟨(R u21 Z1083 21),Z2415,Z3860,(R u21 Z1083 21)⟩,⟨(R u21 Z1456 21),(R u63 (R u56 Z2811 56) 63),Z4011,(R u21 Z1456 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u36 Z1819 36),Z3395,Z4151⟩,⟨Z897,Z2156,Z3707,Z897⟩,⟨(R u21 Z1143 21),Z2486,Z3882,(R u21 Z1143 21)⟩,⟨(R u14 Z1517 14),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4036,(R u14 Z1517 14)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1905,Z3512,(R (R Z298 u69 69) u78 78)⟩,⟨(R u27 Z954 27),(R (R Z2325 u105 105) u125 125),Z3762,(R u27 Z954 27)⟩,⟨(R u56 Z1202 56),(R Z2593 u122 122),Z3913,(R u56 Z1202 56)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4073,(R u63 (R u27 Z1566 27) 63)⟩⟩,⟨⟨(R u12 Z473 12),(R u37 Z1960 37),Z3569,(R u12 Z473 12)⟩,⟨Z1037,(R u14 Z2348 14),Z3813,Z1037⟩,⟨(R (R Z1336 u89 89) u122 122),(R u101 (R u85 Z2742 85) 101),Z3982,(R (R Z1336 u89 89) u122 122)⟩,⟨Z1653,Z3199,Z4097,Z1653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1732,Z3318,Z4134⟩,⟨Z811,Z2046,Z3653,Z811⟩,⟨(R u85 Z1108 85),Z2435,Z3864,(R u85 Z1108 85)⟩,⟨Z1500,(R u63 (R u56 Z2815 56) 63),Z4020,Z1500⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3436,Z4158⟩,⟨Z903,(R (R Z2166 u105 105) u122 122),Z3713,Z903⟩,⟨(R u85 Z1170 85),Z2541,Z3886,(R u85 Z1170 85)⟩,⟨Z1530,(R u57 Z2926 57),Z4041,Z1530⟩⟩,⟨⟨Z335,(R u37 Z1911 37),Z3521,Z335⟩,⟨Z989,(R u14 Z2333 14),Z3775,Z989⟩,⟨Z1219,(R (R Z2616 u52 52) u59 59),(R Z3964 u15 15),Z1219⟩,⟨(R (R Z1601 u91 91) u127 127),(R u63 (R u57 Z3106 57) 63),Z4081,(R (R Z1601 u91 91) u127 127)⟩⟩,⟨⟨Z479,(R u37 Z1972 37),Z3575,Z479⟩,⟨(R u21 Z1046 21),Z2361,Z3826,(R u21 Z1046 21)⟩,⟨(R Z1340 u122 122),(R u56 Z2766 56),Z3992,(R Z1340 u122 122)⟩,⟨Z1658,(R (R Z3209 u122 122) u125 125),(R Z4114 u43 43),Z1658⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1760 u100 100),Z3325,Z4139⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2086 u9 9) u43 43),Z3661,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1112 85),Z2462,Z3874,(R u85 Z1112 85)⟩,⟨(R u14 Z1506 14),(R u56 Z2862 56),Z4025,(R u14 Z1506 14)⟩⟩,⟨⟨(R u12 Z155 12),(R u101 Z1891 101),Z3488,(R u12 Z155 12)⟩,⟨Z920,Z2250,Z3754,Z920⟩,⟨(R u56 Z1189 56),(R (R Z2563 u52 52) u58 58),Z3901,(R u56 Z1189 56)⟩,⟨Z1541,(R u123 (R u121 Z3027 121) 123),Z4047,Z1541⟩⟩,⟨⟨Z403,(R u101 Z1936 101),Z3540,Z403⟩,⟨(R (R Z1011 u28 28) u52 52),Z2340,Z3782,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u57 Z1242 57),(R (R Z2694 u100 100) u120 120),(R (R Z3971 u15 15) u43 43),(R u57 Z1242 57)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R u63 (R u57 Z3118 57) 63),Z4085,(R (R (R Z1629 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R u101 Z1997 101),Z3614,(R (R Z507 u76 76) u78 78)⟩,⟨(R u85 Z1073 85),Z2372,Z3830,(R u85 Z1073 85)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2770,(R Z3998 u43 43),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u63 Z3231 63),Z4118,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1791 u3 3) u43 43),Z3333,Z4145⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2138 u44 44) u58 58),Z3668,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1133 21),Z2482,Z3878,(R u21 Z1133 21)⟩,⟨Z1513,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4029,Z1513⟩⟩,⟨⟨(R u36 Z160 36),(R u101 Z1896 101),Z3505,(R u36 Z160 36)⟩,⟨Z936,(R (R Z2271 u76 76) u100 100),Z3758,Z936⟩,⟨(R u56 Z1197 56),(R (R Z2588 u113 113) u122 122),(R Z3908 u43 43),(R u56 Z1197 56)⟩,⟨(R u63 Z1557 63),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4069 u43 43),(R u63 Z1557 63)⟩⟩,⟨⟨Z459,(R u101 Z1940 101),Z3563,Z459⟩,⟨Z1029,(R u14 Z2344 14),Z3787,Z1029⟩,⟨(R (R Z1310 u28 28) u58 58),(R u37 (R u21 Z2716 21) 37),(R Z3975 u15 15),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1637,(R (R Z3180 u58 58) u64 64),Z4089,Z1637⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R u56 (R u36 Z2017 36) 56),Z3618,(R (R Z665 u69 69) u78 78)⟩,⟨(R u21 Z1078 21),(R (R Z2404 u15 15) u43 43),Z3835,(R u21 Z1078 21)⟩,⟨Z1438,Z2797,Z4003,Z1438⟩,⟨Z1712,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4124 u43 43),Z1712⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
