import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2696164 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 14027448519) (lf 141838207991812) (lf 141838207991812)) (node (lf 47832446984199) (lf 9003074085041039229092) (lf 47832446984199) (lf 47832446984199)) (node (lf 10920940892388331929636) (lf 1007675) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 68723570860061) (lf 3457381) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 11208417415) (lf 761877) (lf 11208417415) (lf 11208417415)) (node (lf 118209782145159) (lf 8389500973) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228259887) (lf 17249050873) (lf 4228259887) (lf 4228259887)) (node (lf 139100905971885) (lf 3391869) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 918828892453707908) (lf 8389369933) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 87421577519247) (lf 679987) (lf 87421577519247) (lf 87421577519247)) (node (lf 3691405331) (lf 3293473) (lf 3691405331) (lf 3691405331)) (node (lf 1441187619047702576) (lf 117657945423896) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 3556941829) (lf 14967070879) (lf 3556941829) (lf 3556941829)) (node (lf 99517145063557) (lf 16443547829) (lf 99517145063557) (lf 99517145063557)) (node (lf 1396146124410372118) (lf 3522871) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 114362498449544) (lf 1376296) (lf 114362498449544) (lf 114362498449544)))) (node (node (node (lf 2483200005) (lf 5436448785) (lf 2483200005) (lf 2483200005)) (node (lf 118207768879251) (lf 1908841) (lf 118207768879251) (lf 118207768879251)) (node (lf 163831125229612) (lf 1711436586065690684) (lf 163831125229612) (lf 163831125229612)) (node (lf 68723839311917) (lf 3408241) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 84122371432583) (lf 999917328870719638) (lf 84122371432583) (lf 84122371432583)) (node (lf 10268885140) (lf 130307430383788) (lf 10268885140) (lf 10268885140)) (node (lf 11745419407) (lf 141304157634752) (lf 11745419407) (lf 11745419407)) (node (lf 4362592311) (lf 3359103) (lf 4362592311) (lf 4362592311))) (node (node (lf 1187857) (lf 14832853149) (lf 1187857) (lf 1187857)) (node (lf 35736342749213) (lf 2007251) (lf 35736342749213) (lf 35736342749213)) (node (lf 12282388627) (lf 3408169) (lf 12282388627) (lf 12282388627)) (node (lf 1441187618913386528) (lf 86871887822876) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 86321931657349) (lf 122610245099679) (lf 86321931657349) (lf 86321931657349)) (node (lf 125906229502117) (lf 2039929) (lf 125906229502117) (lf 125906229502117)) (node (lf 1107989974220161174) (lf 3440961) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 181425459019852) (lf 138550679928886) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 10000375941) (lf 1712333) (lf 10000375941) (lf 10000375941)) (node (lf 100615582834823) (lf 16712016101) (lf 100615582834823) (lf 100615582834823)) (node (lf 3288703013) (lf 9445872513900345131196) (lf 3288703013) (lf 3288703013)) (node (lf 68723570810909) (lf 3375481) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 10268778629) (lf 991319) (lf 10268778629) (lf 10268778629)) (node (lf 87421711769747) (lf 7449976881) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362477613) (lf 3252619) (lf 4362477613) (lf 4362477613)) (node (lf 4228309023) (lf 85771570872336) (lf 4228309023) (lf 4228309023))) (node (node (lf 10134659219) (lf 16980353181) (lf 10134659219) (lf 10134659219)) (node (lf 35736342732817) (lf 2023635) (lf 35736342732817) (lf 35736342732817)) (node (lf 1387137825643986964) (lf 3309867) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6778626117) (lf 1277980) (lf 6778626117) (lf 6778626117))) (node (node (lf 702645114753925252) (lf 14899970256) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 30239724216359) (lf 136905708437736) (lf 30239724216359) (lf 30239724216359)) (node (lf 94905178124558541550665754) (lf 3195211) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832771277) (lf 136352327729216) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 2617434119) (lf 14698602707) (lf 2617434119) (lf 2617434119)) (node (lf 118208171532435) (lf 8389501029) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992677) (lf 210014909087838) (lf 12684992677) (lf 12684992677)) (node (lf 106115557138589) (lf 3473785) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 11342585993) (lf 9224371956933029675162) (lf 11342585993) (lf 11342585993)) (node (lf 1286173) (lf 1657384043480219696) (lf 1286173) (lf 1286173)) (node (lf 864788446912544936) (lf 3482023) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105015642808479) (lf 1179664) (lf 105015642808479) (lf 105015642808479))) (node (node (lf 3556941843) (lf 6376087639) (lf 3556941843) (lf 3556941843)) (node (lf 29139809902597) (lf 16980582645) (lf 29139809902597) (lf 29139809902597)) (node (lf 1098977826827436180) (lf 3473717) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430101703) (lf 117658348077086) (lf 14430101703) (lf 14430101703))) (node (node (lf 30238247673863) (lf 1876069) (lf 30238247673863) (lf 30238247673863)) (node (lf 100616656707719) (lf 1024123) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222026805) (lf 3424597) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906480269) (lf 1867876) (lf 15906480269) (lf 15906480269))))) (node (node (node (node (lf 1106053) (lf 14966989007) (lf 1106053) (lf 1106053)) (node (lf 84023517438318590189256710) (lf 8707908163813707907236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 10920940892388331913224) (lf 16980599003) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 35738221977645) (lf 3539301) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 13355901063) (lf 565269) (lf 13355901063) (lf 13355901063)) (node (lf 7896026205551422750854) (lf 68726792429613) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449485359) (lf 141304224751809) (lf 7449485359) (lf 7449485359)) (node (lf 1564735) (lf 3416479) (lf 1564735) (lf 1564735))) (node (node (lf 96217938927759) (lf 8389369885) (lf 96217938927759) (lf 96217938927759)) (node (lf 999886538786652302) (lf 2023669) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12282405043) (lf 3178789) (lf 12282405043) (lf 12282405043)) (node (lf 1441187619047702560) (lf 125354526933016) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 86321931657363) (lf 14967038159) (lf 86321931657363) (lf 86321931657363)) (node (lf 125906229469349) (lf 16712130775) (lf 125906229469349) (lf 125906229469349)) (node (lf 1396149973036613654) (lf 3391803) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 127556637982856) (lf 1474612) (lf 127556637982856) (lf 127556637982856)))) (node (node (node (lf 9463472261) (lf 1513254010252525584) (lf 9463472261) (lf 9463472261)) (node (lf 87421443301511) (lf 8121032805) (lf 87421443301511) (lf 87421443301511)) (node (lf 1433773) (lf 1711436586065559612) (lf 1433773) (lf 1433773)) (node (lf 68723839311901) (lf 3457393) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10268778631) (lf 1108007568553951382) (lf 10268778631) (lf 10268778631)) (node (lf 10268885128) (lf 138554371571884) (lf 10268885128) (lf 10268885128)) (node (lf 12819226767) (lf 3162371) (lf 12819226767) (lf 12819226767)) (node (lf 4362592287) (lf 3383707) (lf 4362592287) (lf 4362592287))) (node (node (lf 936828446616682632) (lf 139103053766813) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35736342749209) (lf 2007219) (lf 35736342749209) (lf 35736342749209)) (node (lf 1482805) (lf 3522857) (lf 1482805) (lf 1482805)) (node (lf 106115624304816) (lf 100066027552796) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 99516339658901) (lf 1004422578034032798) (lf 99516339658901) (lf 99516339658901)) (node (lf 125905692565637) (lf 25233924200) (lf 125905692565637) (lf 125905692565637)) (node (lf 1107986125593821334) (lf 3473729) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14631420108) (lf 117660629778496) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 11074183301) (lf 14027432081) (lf 11074183301) (lf 11074183301)) (node (lf 118207768879239) (lf 136904835899561) (lf 118207768879239) (lf 118207768879239)) (node (lf 11879686309) (lf 9445872513900345000124) (lf 11879686309) (lf 11879686309)) (node (lf 68723570745373) (lf 3408249) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 11342520453) (lf 712729) (lf 11342520453) (lf 11342520453)) (node (lf 120407194837147) (lf 7449944113) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737416572945) (lf 3260675) (lf 35737416572945) (lf 35737416572945)) (node (lf 106115691405495) (lf 86871082516496) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 7748434236364146507923) (lf 139103053652125) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35736342700049) (lf 2023603) (lf 35736342700049) (lf 35736342700049)) (node (lf 846776247694688404) (lf 3375413) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15369609413) (lf 136349911810076) (lf 15369609413) (lf 15369609413))) (node (node (lf 810733704834072708) (lf 17181688028) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 30239321546759) (lf 140754200477928) (lf 30239321546759) (lf 30239321546759)) (node (lf 12819341499) (lf 3244363) (lf 12819341499) (lf 12819341499)) (node (lf 15906513101) (lf 138551351017536) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 10134560903) (lf 14430134419) (lf 10134560903) (lf 10134560903)) (node (lf 118209782145171) (lf 7315693645) (lf 118209782145171) (lf 118209782145171)) (node (lf 15906218149) (lf 210014909087806) (lf 15906218149) (lf 15906218149)) (node (lf 139101174472885) (lf 3539321) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 11342651529) (lf 1810525) (lf 11342651529) (lf 11342651529)) (node (lf 121506572181645) (lf 1007715) (lf 121506572181645) (lf 121506572181645)) (node (lf 3691421747) (lf 3547567) (lf 3691421747) (lf 3691421747)) (node (lf 864796144299262110) (lf 136349106503696) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 3556974613) (lf 6376054863) (lf 3556974613) (lf 3556974613)) (node (lf 55528894308389) (lf 16712114405) (lf 55528894308389) (lf 55528894308389)) (node (lf 1098981675319459988) (lf 3522869) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14430036103) (lf 1294366) (lf 14430036103) (lf 14430036103))) (node (node (lf 30238650327059) (lf 13134568226422340206660) (lf 30238650327059) (lf 30238650327059)) (node (lf 95668787273862) (lf 8389615707) (lf 95668787273862) (lf 95668787273862)) (node (lf 68723839311931) (lf 3318163) (lf 68723839311931) (lf 68723839311931)) (node (lf 8707854109071898083468) (lf 2031736) (lf 8707854109071898083468) (lf 8707854109071898083468))))) (node (node (node (node (lf 1204359) (lf 13893165199) (lf 1204359) (lf 1204359)) (node (lf 87421443301523) (lf 9003056068993060733092) (lf 87421443301523) (lf 87421443301523)) (node (lf 1044928033423917192) (lf 2072701) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 35738221977629) (lf 3285391) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 13356032135) (lf 1531274456344330260) (lf 13356032135) (lf 13356032135)) (node (lf 1253401) (lf 139104127590605) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 17249050817) (lf 11879702695) (lf 11879702695)) (node (lf 4362592315) (lf 3441021) (lf 4362592315) (lf 4362592315))) (node (node (lf 113810124972175) (lf 68725718491165) (lf 113810124972175) (lf 113810124972175)) (node (lf 999903581552459926) (lf 2056437) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12550840499) (lf 3309861) (lf 12550840499) (lf 12550840499)) (node (lf 11806208975238779502624) (lf 1245208) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 99516071190675) (lf 14967038111) (lf 99516071190675) (lf 99516071190675)) (node (lf 125905424130181) (lf 16712130743) (lf 125905424130181) (lf 125905424130181)) (node (lf 855784546461073558) (lf 3375425) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 127557309087880) (lf 1490998) (lf 127557309087880) (lf 127557309087880)))) (node (node (node (lf 10000343173) (lf 1712335) (lf 10000343173) (lf 10000343173)) (node (lf 100615985504407) (lf 7047258153) (lf 100615985504407) (lf 100615985504407)) (node (lf 1532077) (lf 14020088513050138345532) (lf 1532077) (lf 1532077)) (node (lf 33538661785629) (lf 3482023) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 84122371432581) (lf 1108003719927611542) (lf 84122371432581) (lf 84122371432581)) (node (lf 10268868744) (lf 909391) (lf 10268868744) (lf 10268868744)) (node (lf 4362477615) (lf 3187075) (lf 4362477615) (lf 4362477615)) (node (lf 4228341815) (lf 3408255) (lf 4228341815) (lf 4228341815))) (node (node (lf 936845489248256140) (lf 16980353229) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35736342749201) (lf 2056439) (lf 35736342749201) (lf 35736342749201)) (node (lf 1387141674136125476) (lf 3195179) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 140750441906352) (lf 105563585773596) (lf 140750441906352) (lf 140750441906352))) (node (node (lf 99516071190661) (lf 17248805073) (lf 99516071190661) (lf 99516071190661)) (node (lf 125906229436549) (lf 1153058410315284712) (lf 125906229436549) (lf 125906229436549)) (node (lf 1107989974220062870) (lf 3522881) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1679437) (lf 125357211287616) (lf 1679437) (lf 1679437)))) (node (node (node (lf 13221666949) (lf 14027432081) (lf 13221666949) (lf 13221666949)) (node (lf 118209782161559) (lf 15638241449) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879686285) (lf 9445872513899808129212) (lf 11879686285) (lf 11879686285)) (node (lf 103916399665309) (lf 3424633) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 92919001391241) (lf 991257) (lf 92919001391241) (lf 92919001391241)) (node (lf 120407060603027) (lf 1657385143260479568) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362477609) (lf 3293443) (lf 4362477609) (lf 4362477609)) (node (lf 106115691372719) (lf 100065222246416) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1220629) (lf 1135028616763637916) (lf 1220629) (lf 1220629)) (node (lf 10625473221738958618640) (lf 1859763) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1098981675319574692) (lf 3391797) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15369543813) (lf 92369580261406) (lf 15369543813) (lf 15369543813))) (node (node (lf 1237015) (lf 17181688016) (lf 1237015) (lf 1237015)) (node (lf 1324083581899038726) (lf 140754200461544) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12819325083) (lf 3293515) (lf 12819325083) (lf 12819325083)) (node (lf 15906611405) (lf 1753174) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 11208302727) (lf 14698569875) (lf 11208302727) (lf 11208302727)) (node (lf 100615985488007) (lf 7315693613) (lf 100615985488007) (lf 100615985488007)) (node (lf 15906349229) (lf 210014908956734) (lf 15906349229) (lf 15906349229)) (node (lf 139101174472861) (lf 3219847) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 86321394720901) (lf 8389369947) (lf 86321394720901) (lf 86321394720901)) (node (lf 846763051944411276) (lf 1007667) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3959857203) (lf 3383707) (lf 3959857203) (lf 3959857203)) (node (lf 860289795624386718) (lf 86871619387416) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 29139004465157) (lf 6376054815) (lf 29139004465157) (lf 29139004465157)) (node (lf 55528088969221) (lf 16712114357) (lf 55528088969221) (lf 55528088969221)) (node (lf 1396149973036711974) (lf 3359031) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 117661570228358) (lf 136350046027806) (lf 117661570228358) (lf 117661570228358))) (node (node (lf 30238650327047) (lf 13134568226422340206628) (lf 30238650327047) (lf 30238650327047)) (node (lf 100067236438150) (lf 8389615675) (lf 100067236438150) (lf 100067236438150)) (node (lf 33539064504349) (lf 3391845) (lf 33539064504349) (lf 33539064504349)) (node (lf 6376005711) (lf 2064508) (lf 6376005711) (lf 6376005711))))) (node (node (node (node (lf 9798992004) (lf 1712209) (lf 9798992004) (lf 9798992004)) (node (lf 100615582834835) (lf 9003074085041038983332) (lf 100615582834835) (lf 100615582834835)) (node (lf 1044931881915941000) (lf 1711436586065690716) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 68723839311925) (lf 3375473) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 22541666164741) (lf 1761367) (lf 22541666164741) (lf 22541666164741)) (node (lf 84122707067016) (lf 139104127590573) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819226791) (lf 17249018049) (lf 12819226791) (lf 12819226791)) (node (lf 35738356211743) (lf 3539325) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 927837190414786694) (lf 16980353243) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 999903581552427150) (lf 2007267) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12148170899) (lf 3211559) (lf 12148170899) (lf 12148170899)) (node (lf 1441187619047604256) (lf 136349643374616) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 99516339626131) (lf 14966972575) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517413499013) (lf 16577650871) (lf 99517413499013) (lf 99517413499013)) (node (lf 1107989974220161190) (lf 3408193) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 127557309071496) (lf 136351656640566) (lf 127557309071496) (lf 127557309071496)))) (node (node (node (lf 11074084997) (lf 14027448465) (lf 11074084997) (lf 11074084997)) (node (lf 118208171548823) (lf 8121032745) (lf 118208171548823) (lf 118208171548823)) (node (lf 12483674284) (lf 9445872513900345131228) (lf 12483674284) (lf 12483674284)) (node (lf 68723570810925) (lf 3252619) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 92919001325701) (lf 1108007568553853078) (lf 92919001325701) (lf 92919001325701)) (node (lf 32437673631771) (lf 909359) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416605737) (lf 3227907) (lf 35737416605737) (lf 35737416605737)) (node (lf 4228309039) (lf 3539327) (lf 4228309039) (lf 4228309039))) (node (node (lf 936845489248256136) (lf 14832738461) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35736342732825) (lf 2023651) (lf 35736342732825) (lf 35736342732825)) (node (lf 1387141674136125460) (lf 3244331) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1613893) (lf 117658213859356) (lf 1613893) (lf 1613893))) (node (node (lf 99516339626117) (lf 140752388325584) (lf 99516339626117) (lf 99516339626117)) (node (lf 1026915284316102788) (lf 140754200477940) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 9076653868811560468630) (lf 3547567) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027432133) (lf 1572928) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 7231862348606289805445) (lf 1712273) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100615985488019) (lf 16712016041) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906250925) (lf 9445872510601273245884) (lf 15906250925) (lf 15906250925)) (node (lf 139100906021045) (lf 3449251) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 10268844169) (lf 1794139) (lf 10268844169) (lf 10268844169)) (node (lf 981886983818403986) (lf 1657385143260479536) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362477585) (lf 3416479) (lf 4362477585) (lf 4362477585)) (node (lf 105015911309471) (lf 117657408552976) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 29139004465171) (lf 1826911) (lf 29139004465171) (lf 29139004465171)) (node (lf 29140078370853) (lf 1728691) (lf 29140078370853) (lf 29140078370853)) (node (lf 1098981675319574676) (lf 3424565) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 125358017388676) (lf 100066161770526) (lf 125358017388676) (lf 125358017388676))) (node (node (lf 30238247673875) (lf 17181671632) (lf 30238247673875) (lf 30238247673875)) (node (lf 100617059377319) (lf 2056315) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548349) (lf 3211601) (lf 1548349) (lf 1548349)) (node (lf 14832738445) (lf 136353804124246) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 11208351879) (lf 761925) (lf 11208351879) (lf 11208351879)) (node (lf 118209782210711) (lf 8389501005) (lf 118209782210711) (lf 118209782210711)) (node (lf 15906218125) (lf 210014103650366) (lf 15906218125) (lf 15906218125)) (node (lf 103915996946589) (lf 3375485) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 112710479126669) (lf 68725718605853) (lf 112710479126669) (lf 112710479126669)) (node (lf 52229017165847) (lf 811059) (lf 52229017165847) (lf 52229017165847)) (node (lf 3959873587) (lf 3277079) (lf 3959873587) (lf 3959873587)) (node (lf 1581121) (lf 105563317338136) (lf 1581121) (lf 1581121))) (node (node (lf 3557007381) (lf 14967070935) (lf 3557007381) (lf 3557007381)) (node (lf 10773348923201055662084) (lf 16980549861) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1396149973036711958) (lf 3408183) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 15637995657) (lf 105564391079976) (lf 15637995657) (lf 15637995657))) (node (node (lf 47832447049751) (lf 13134568226422339960868) (lf 47832447049751) (lf 47832447049751)) (node (lf 26940786663461) (lf 1007707) (lf 26940786663461) (lf 26940786663461)) (node (lf 68723570860085) (lf 3424613) (lf 68723570860085) (lf 68723570860085)) (lf 7449862223)))))
set_option maxRecDepth 65536 in
private def p2696164 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5960b282d302d9 0x54e0a982cb02b5 0x39e03780e7033e 0x54a0adc14302d1) (w 0xc720b6c06f01c2 0x10060d883ff85f2 0xc521bec3a306f9 0xd72162c317058a)) (q (w 0xe8c1d043158756 0xa0c1638286862f 0x6bc078815c8507 0xd0c1a780df0212) (w 0xcac197832d0662 0x4ec0af41af8002 0xea2195c07f050f 0xc741cf832d8756))) (q (q (w 0xd0e17c825d0616 0x216042808b000d 0x8a611482d1045d 0xe22117c26303b2) (w 0xc9c1f9435d862e 0xeac1c843898642 0xb6417a439f8752 0xd9a1f9c321052e)) (q (w 0xb0c17944038746 0xea418e42f385ea 0xd5a17ac365067a 0xc541a94357872e) (w 0xf5414b82f2880b 0x100c1aa43d587ba 0x102616c82ee880f 0x8aa1bcc39706f1)))) (q (q (q (w 0xbe418d440b84ca 0x103e0ed8228881b 0xbe4208c1a90639 0x10561d583648827) (w 0xea419e8365038d 0x105e09d8150867b 0xdd21c3c3ab070d 0x4240f4835106f6)) (q (w 0xeae17182ee86eb 0x55a20cc2e505dd 0xa5c178441b828e 0x107e0ed8006883b) (w 0x7960f181ef03c9 0x5920f7c3a306a9 0x10541d4442181ee 0xda41cb8394882b))) (q (q (w 0x108e0e382eb06d3 0x8a2207c25f081d 0xc0c11c442584ca 0xd461a88108884f) (w 0xe1e18d83870751 0xe2c17583390731 0x87405a82388673 0x24c0448006843b)) (q (w 0xea404283d88753 0x10ae173816a8853 0xe921abc3570749 0xd5c185442d872e) (w 0x10be17c830a86af 0xe82218c2f90611 0x10ce0e184038806 0xcba21ac0690159))))) (q (q (q (q (w 0xe3e000834f071e 0x65e0cb81a1021d 0x8e20d0c13b0299 0x572125c0b30496) (w 0x46408744378276 0x56c0ac8157036e 0x19c20d44398286 0x10ee17c83068837)) (q (w 0x70a21ec1a9086d 0xc2221fc14f080e 0xa8418444418806 0xcc419780008887) (w 0xcc60a18154865f 0xd821a5c33b0695 0xcec1ad43618676 0xe3e1c781088677))) (q (q (w 0x422074c0e90661 0xaec13d434f869e 0xdce1b981e884f7 0x6560cf8195021d) (w 0x55a1c5c38d0715 0x4640ab44458026 0x111e15e84108233 0x10ba153c2a70501)) (q (w 0x11261b383370742 0xc1a225c1b10685 0x113614c83370742 0xc2e0a782bd0615) (w 0xcde19b83550742 0xc1a186c2f90619 0x4a402343558532 0xe8601d80ac8253)))) (q (q (q (w 0xbc20e2c1370389 0x10140a7444f85ba 0x11461328270880b 0x114e12e81ab0639) (w 0x54415fc2bf04f9 0xdbc1cb835b06fe 0xada1adc3a7074a 0x4340dd4387870e)) (q (w 0xc9c1d544558216 0xcc222cc2dd08af 0x5aa222c143088a 0x3ea012c023004a) (w 0x7405540fb824e 0x5a401280fa88b7 0x3ee04a822d02d6 0x1b4056800f02b1))) (q (q (w 0x117e12e840088bb 0x1186126821104ed 0x9d21bfc39706fd 0x924139439784ca) (w 0xc421a446384be 0x119614c8308886b 0x2a21c0c38d0701 0xbc21c6c0ab001a)) (q (w 0x10b41ca446785b6 0x340078152872b 0xc1c1ae82b8885b 0xb1c16a815486bb) (w 0xb560f98276858f 0x6ea225c2430895 0x6ac1a1417382e6 0xb8407681588377)))))) (q (q (q (q (q (w 0x81e103827481db 0x50c0ad812702d5 0x5ce0ad8173024f 0x6ea08cc11902b1) (w 0xdb20ddc18b0486 0x44c09c434386de 0x49c21c81728273 0x10621b6c14302ae)) (q (w 0x114a1b7c2dd064e 0x62c1e8441985f2 0x6ac19e443987fa 0x1fc1f2433d8832) (w 0x51c051407f87b6 0x7c09440a38286 0x114e16e83308253 0xa9a234c2e502b5))) (q (q (w 0xcd400042a785be 0x61998000866b 0x5c2084c34d0211 0xdc40f4417186c6) (w 0x5c61d1817083d3 0x7a2084c39d0211 0xe1400041e9873a 0xcce1bd83408003)) (q (w 0x111219ac37b0669 0xb9c07d434185ba 0x244043800681f7 0xd8e06d827e869b) (w 0x3ba1b8c1ab0845 0xdee0ac8119001e 0xcec1bf82bf0299 0xa6418483a7074a)))) (q (q (q (w 0xc4a15fc0db051a 0xcaa1bfc2a9023a 0xda40e143858362 0xe760d5836985d6) (w 0x3860a180e102b1 0xcaa1bfc37f061d 0xe8e0d3813b080a 0xaec1ac838104f9)) (q (w 0xa3415f814d04fb 0xafc15e829901b6 0x4e00981548577 0x5540fa811b0551) (w 0xb3416983110626 0x1de03b832e8237 0x92a0fac1350391 0x92e18182690432))) (q (q (w 0x51c10d809900a5 0x3ba029c0670162 0x3cc0b040998226 0x1de03c80768163) (w 0xc6a03cc2990875 0x572089c1210246 0xc0418e41218242 0x9c0814123834a)) (q (w 0x27c0b7402781ba 0x40e180831a81bb 0x57a0b7c3430385 0x9a618a832d088e) (w 0x10ba15ec30303d5 0xd0407742bf8866 0x5cc22a82dd0662 0x11040e1417388d2))))) (q (q (q (q (w 0x7660ec81ea8627 0xcc61b2831502bd 0x78a1a0c4030391 0x9a20ebc1e503ae) (w 0x4c0ab41e58352 0x9a619182ee8027 0x2e027800b0099 0x9d2026c1870611)) (q (w 0x99e1338275841a 0x314061812b008d 0x3161908408808f 0x440fb80bb0081) (w 0x46025804f022a 0x10614c82f9070d 0x2ee018806d0159 0x2b208ac2e50189))) (q (q (w 0x23c205412b86f6 0xd6604a822a83ef 0x1a41c0c02d0159 0x9a616c8268870f) (w 0x119a205c02b000d 0x77c11644238522 0x22e04580aa83bf 0x6c056422d8052)) (q (w 0x67c074401b8152 0x8a4132817281d3 0xb940a180250142 0x67e0d4815e82e7) (w 0xafa219c1870575 0x90c06481a70316 0x110610b8270857f 0x9c2222c32904e5)))) (q (q (q (w 0xec0534447841a 0x11ae02f814e88ab 0xeaa236c33b0705 0x10ba1d5c32305b2) (w 0x4cc0e3446f874e 0x11ce19382f288e3 0x31223ac02b0155 0xb8c178447785c6)) (q (w 0x11ee16c82f088f3 0x53a23ec13b029d 0xb54162447f830a 0x12061088270858b) (w 0x78610881d303c1 0x7aa241c0cb0385 0x76c0f0822f081e 0xaaa0edc02b0126))) (q (q (w 0x97c213411f823e 0xac04980aa83c3 0x103e0c484428127 0xbba0cfc13b033d) (w 0x47415542ef85ba 0x109e0668370823b 0x3ee0a4821b01f5 0x11d20a4c2190455)) (q (w 0xb9423344438122 0x11d601d80aa88cf 0xe72242c03b03cd 0xb94211439d830a) (w 0x38c0a28154890f 0x91c10c81e0828b 0x2de0ba80b683c3 0x5d6106821103d5))))))) (q (q (q (q (q (q (w 0xbaa244c29108e5 0xa5c239448b851e 0x80e1018276891b 0xaa20e1c1ab0385) (w 0x93416242a9822e 0x47e0fc811e858b 0x512074c2e101d1 0xb0c08d414585c2)) (q (w 0x5ce1b781728237 0x75e0f1801503ad 0x16002800300e5 0x2a20fcc06d0701) (w 0x9ca1c0c08900ca 0xcc40e042038406 0x20a198c1a90276 0x20e0af815d0032))) (q (q (w 0xdd21cfc39f05d5 0x70212cc25904b6 0x7aa12dc3a70686 0x120a107c215041e) (w 0x5bc1d742158356 0x37c19a834482df 0xb9c04d822a81bf 0x36c0a8409b8436)) (q (w 0x53c00480de8437 0x3ac1414009829a 0xc640fe82b481bf 0xe2c1c8832d055a) (w 0x17c18540eb8732 0x7be18b81ef0486 0x11aa0fec06d01d9 0x144056422b830a)))) (q (q (q (w 0xa4417642b58156 0xc2e171842285db 0xbca18cc2a106e9 0x8422d43458522) (w 0xebe06483708043 0x71a22dc39f07fd 0x702235c1ab0196 0xc841794407880e)) (q (w 0xb2e16581668907 0xbee17d823d060d 0x55616182d302a9 0xa6e14e829b06e9) (w 0x53214ec25b08c9 0x3cc197448f827a 0x4d40e04491869e 0x3d408483468927))) (q (q (w 0x10dc07f814c81eb 0xd0c1b0833b0382 0x20c000833e81ff 0x20e15183088003) (w 0x426124824f03d5 0x20a151c2fd0611 0x5ec15140838312 0x6cc0da810e85fb)) (q (w 0x35c0d741b382d2 0xdca0d7c0db0276 0x123a0dac241047a 0x2740b2417f82fe) (w 0xc2609a82b882cb 0x53400481110381 0x44614c827e8013 0x6de0dc81b7021d))))) (q (q (q (q (w 0x59213fc46103d5 0xabc18d416581f2 0xd1e0dc8420867f 0xe3a1b9c2af056d) (w 0xe821c7c05900c2 0x234054442180d6 0x27404b8006891f 0xa0c08f8016892b)) (q (w 0x4640d9836c802f 0x24403841198286 0x1072001c0510006 0x2ec042405185ba) (w 0x43e153810e80e3 0xbe422f844d0759 0x6ce11883fa823f 0x65c0a282c7021d))) (q (q (w 0xa540828107024a 0xd52087c0e30076 0xb54187414584f6 0x44c1b9419786fe) (w 0xa040e9811c8227 0x9ee14f8318823b 0xf1a140c2330789 0x944139429f8466)) (q (w 0xb1e0328006854f 0xb56123824d03d5 0x78c0f3820103b9 0xd0c19d800883bb) (w 0xb0c16782848013 0x96012800683c7 0xdd207ec12501f9 0xd42100c241047a)))) (q (q (q (w 0x9840f542858666 0xcce08a83e48633 0x46a06cc0d9035d 0xf820d7c3230336) (w 0xc42054323851e 0x118410182bc86ab 0xc6215ec251032e 0x94415384610406)) (q (w 0xa94129830e854f 0x8ae09d822a861f 0x101a18cc3d10666 0xccc18c81850352) (w 0xfc0fd431987a2 0xa940e982530426 0x35e06b814c807f 0x4ec0d48407029d))) (q (q (w 0x7ee0a181fc829b 0xc3a0fec2db05d9 0x6440f7421385be 0x94e133827e83df) (w 0xf8c15e81350631 0xa9619082d907c2 0xaf61818247032d 0xa9216fc1850299)) (q (w 0x732152c4830522 0xf6a0e6c3110552 0x11840f58267070a 0x36c0a88353062a) (w 0x5dc20241518276 0xb340d881cd0656 0x94c13483d508c2 0x4ec15e815107be)))))) (q (q (q (q (q (w 0xa9419082790666 0xfe20a8c3e305b2 0x5460a884830522 0x1fc1b2825d03c9) (w 0x4d413381c107b6 0x45419981a903d6 0xb640cb824d057a 0xc841a280c5059a)) (q (w 0xd1408d817707c2 0xfba03fc0c50642 0x3141908345035e 0x1fe1f9815100fe) (w 0x123c1c68443058d 0x111c0f5408d811a 0x1fe03f83fa822b 0xf1a08dc34d0155))) (q (q (w 0x4aa0a8c2330742 0x31616c80c505a6 0x80c15382bd04d5 0xc84113825104e6) (w 0x17c1e8412b85b2 0x1fc09583e3032f 0x4ac06282808257 0xc841a2807f00aa)) (q (w 0x4ae04280a8818b 0xfcc062c0c507f5 0x1fc02a80c502a2 0xa2c1fc407f8462) (w 0x304107804a818b 0xd42060c03d0166 0x79a0a8c17d031a 0x4c40a6418d842e)))) (q (q (q (w 0x8740f541838306 0x2c604080b0835f 0x54402b805d0669 0xb4416b816682a3) (w 0x42c08681bc839b 0x436106826e8217 0xc4a0dec28b07d9 0xe5417541e5830e)) (q (w 0x32c0d581e48407 0x876078849083cb 0x5c20dac32f0369 0xac402640af815e) (w 0xcec19683a70636 0x4ec0a7814d06a6 0xa3415b417185f2 0x91c13942538532))) (q (q (w 0x99e11a83bc84bb 0x9a606980cb0765 0xb2a12ec25f04b9 0x98c086426b8586) (w 0x9d61318274821b 0x9fa13cc3a90155 0xc9413fc27504ba 0x6240bd8258854b)) (q (w 0x35e0c780d684b3 0x63e0d482f90539 0xc6a14ec23107d5 0x1202153c2f9073e) (w 0x18400042a9849e 0x30a15bc13b00b2 0x11e1148047040a 0x9ca061c1ad0205))))) (q (q (q (q (w 0x34c0e4410383e2 0x85c22841ad826e 0x7c604784248393 0x6040c9811306e9) (w 0xcf2089c245047e 0x32c19e4181819a 0x3ac08984648327 0xc5c14c82f90876)) (q (w 0xe2c1c8832d0726 0x1b400340eb8732 0x100c0fa411380ca 0x7d60c580cf061a) (w 0x7da0a4c25f0291 0x1a405341f785ae 0x18c2218006847f 0x802122c34d0152))) (q (q (w 0x4cc0c042bd855a 0x7d612181f48303 0xd6209fc13f0439 0xce415c421d85ce) (w 0x97c13181ea8573 0x704158831a858f 0xe44196839b0686 0xc5c0c382f9009a)) (q (w 0x524107404d8726 0x62c22481c08563 0xb9c06e42cb8352 0x3ae14580ea81bb) (w 0x142168c1d303cd 0xa741f8405185c6 0x4060908100853b 0xe5a090c0d108e1)))) (q (q (q (w 0x1102081c2650206 0x1fc1fa825104be 0x4c410582b884bf 0x7a41ba829b06ee) (w 0xc7c17f82af055a 0x6ac0248123063a 0xfe4062839f07b6 0xfbc19083fb007e)) (q (w 0x9940f581ed064a 0x9c413b825704c6 0xfd4128825f041e 0x1fc1fa403f80fe) (w 0x9ba091c4770093 0xbd40e141318422 0x6741f780cd0356 0x9941ed82c502ee))) (q (q (w 0x94417b813104ae 0x4c6024803f0772 0x3340d580c506d1 0xb140bb819d07de) (w 0xfc1dc826507b6 0x48c1fd82130092 0x4c612882730262 0x974098810d03d5)) (q (w 0x1152086c04904a2 0xf8c143806900ea 0x76c0878315000e 0x71c062832306ca) (w 0xfec10e83e506e2 0x3340d581370246 0xfc1dc832507de 0x12410c81e1016a)))))))) (q (q (q (q (q (q (q (w 0xf14138820d03d6 0x48c1fd8251046a 0x92c08a40b5821a 0x12412880b507b6) (w 0x121205ac049058e 0xa24062832303a6 0x33411a83c506e2 0x124136826507b6)) (q (w 0xfbc09b812307f6 0xfc1dc810d064a 0xaa405a403f816a 0x5240ba403f807e) (w 0xc6018823e816b 0x8e2086c2a903b1 0x105a059c0b30492 0x10aa087c1a102a2))) (q (q (w 0x96c15141158286 0x1a091c17b034a 0x2ac21a82b50046 0x4c612182ca8047) (w 0x62409783410105 0xd841a581008107 0x64423e40f181e2 0x66c1f1410180be)) (q (w 0x7fc19f8374825f 0x4fa09bc3ff0636 0xac045413f8282 0x22e1ad83068057) (w 0xd5a059c2610165 0x40608081910486 0x24c003414185f2 0x66e05d838102a3)))) (q (q (q (w 0x11d41c680fb000d 0x9aa07dc0950126 0x80c21840f781ee 0x8d411883c0833b) (w 0x69611883ce8343 0x7920e1c23107e9 0x113c1f141d385f2 0x27c158827083c3)) (q (w 0x11b408841e584ca 0x512088c0db0436 0x51614c837d062e 0xada0b8c1a902e1) (w 0x4ec0af815d0032 0x35c0bf838e82bb 0xd8419d80f10162 0xa641b181110706))) (q (q (w 0x58a058c0db0276 0xf8a06bc15f027e 0x4ec07f411185de 0x4e00983e281ff) (w 0x9ea03bc07701ad 0x5e421f40d7855a 0x58e0c38170827f 0xfba0bcc42107c5)) (q (w 0x1c4055417f891a 0xf441fa81bb07b6 0xec1f1817900a2 0x1c602a83a080a3) (w 0xf6c1f283a307e9 0x75c042834d0616 0x8c1d0843508ea 0x8e038803b052e))))) (q (q (q (q (w 0x541f280fb03b9 0x1403a8073033e 0xa5c1d08475056a 0xe9c1b0814b0076) (w 0x8c1e88243085e 0xff41e28051030e 0x560bf82970906 0x61c02d817107c9)) (q (w 0x14608b80de8047 0xf8a038c19907c5 0x11a41f1406b80d6 0x45e0a383e281bf) (w 0xf8a0a3c15907c5 0x56c1f140e781ce 0x55e0ab83e282b3 0xf8a0a9c15307c5))) (q (q (w 0x1bc1f1415b82da 0x1ce0a5807280df 0xf8a033c06707c5 0x1b41f1406580ca) (w 0x5b616e83e280db 0xf8a0b8c2e107c5 0x38c1f141438286 0x5e622983e281c7)) (q (w 0xf8a0cac19507c5 0x10b41f1419986de 0x49e09383e283af 0xf8a0eec45d07c5) (w 0x14c1f140ed81da 0x28e05183e280a7 0xf8a0f4c37b07c5 0x5cc1f140bb8176)))) (q (q (q (w 0x3a607483e282e7 0xf8a0f6c38107c5 0x52c00241f983f2 0x52e0aa83e2800b) (w 0xf8a0aac1fb07c5 0x106c1f141198232 0x23604683e283f7 0xf8a0ffc45907c5)) (q (w 0x3841f14115822a 0x66e0cd83e281c3 0x912089c11307c5 0x7440a24203886a) (w 0xc5c17d820106ea 0xcdc1c941458532 0x9340ec41d185d6 0x1fc1fe41d9848e))) (q (q (w 0x6960d283d28403 0x5820dac2ad0369 0x7a2079c0f300fa 0xbcc0b680ad0522) (w 0x2b2088c11105a6 0x7cc155416180d6 0x10640d5816e83e7 0xb8c19081fc82df)) (q (w 0x57602d815c8417 0xa1a0ddc1bb0401 0x12200cc4370032 0x1a106c32504fe) (w 0xb0c0ca81fb0026 0x5940a18159068e 0x38407b81948027 0x4c24a806f02b6)))))) (q (q (q (q (q (w 0x38608383e08027 0xfd405d81ed000d 0x38e07183e081ef 0x3de1fa809301ed) (w 0x41e0328117028d 0x2b208bc1f90775 0x42c0e5414783ae 0x21c0b8809901de)) (q (w 0x3c051800702ae 0x89c00d80ad0152 0x4ac1d0815301ee 0x3c0034099828e) (w 0xf9a007c01b015a 0x69411883dd0896 0x1c40bb80f7044e 0x2a4042812f07fa))) (q (q (w 0x442038c0bb0132 0x1c61d08071064e 0xfea04cc0bb0109 0x3dc11880710332) (w 0x28e0d980f680e3 0xf6c08f848907f1 0x1c221802b07ca 0xff4121806d00ca)) (q (w 0xf4407b82270092 0x1b603880a300d6 0x1c61e8820307c9 0xd141f082bb07f1) (w 0x6440df832702fe 0x22a038c06d00e2 0x36c058821f0446 0xa241f083f90532)))) (q (q (q (w 0x11cc1938015068a 0xbe4038806d014a 0x2240ef82b480e3 0x10d40a083d08147) (w 0xb2404980a3000e 0xb8c036845708e6 0xf92049c07107ea 0xfd404980a381f6)) (q (w 0xeac1fe407180e2 0x1c6038820107ea 0x5600a82bb07c1 0xeca049c10507c1) (w 0x1a058c0d10192 0x8c41ec40ef822e 0x34401683b281ef 0xec2082c3c9000e))) (q (q (w 0x3240668007005a 0x6c0568087020a 0x2c40d241058152 0x5ac08a802905ca) (w 0x44c00180210156 0xeea001c143020a 0xa010c3b70462 0x1ac2474003811a)) (q (w 0x1ac05440298006 0x33407740b18006 0x77400340ef87ba 0x3da082c14302da) (w 0xd340168021019a 0x244043810501de 0x2b401480b1012a 0x462001c00300d6))))) (q (q (q (q (w 0xf12010c16d05ca 0xb606580298006 0xb6016800304cd 0xb9c043c0030341) (w 0x75c06080bc8123 0x9411440b1807a 0x14c0ac81b701ce 0x244043809f04ca)) (q (w 0x2a012c143005a 0x4940038043042e 0x12a005c097013a 0x1bc076803d03d2) (w 0x2cc24a820f0026 0x59c13581cd059a 0x50c0dc80430016 0x1c03780b08017))) (q (q (w 0x2c04b809d032a 0x2c06583da8017 0xee2005c003078a 0x2e005802901a6) (w 0x3e40b98233076d 0x1bc03380e9000e 0x37c010816b036e 0x34c13483bb05ca)) (q (w 0xf1400580250286 0x85c02740038006 0x7400f80f90272 0x19c03781bf000e) (w 0x5ac093819502f2 0x2c0a182e50042 0xe01283fb0006 0xc01480cf07a1)))) (q (q (q (w 0x2e16c83fc8007 0x35a009c0c90739 0xb9c0f2401d855e 0x8614983e0803f) (w 0xf82012c29707c1 0xd41f04029852a 0xd601c83e0805b 0xf8201cc03b07c1)) (q (w 0x3941f0402f805e 0xce01983e08077 0x11e201ec0f907c1 0x1c41f7404385b6) (w 0x11f2027c3c50097 0x75400b4053830e 0xb405540178076 0x10e010804280cf))) (q (q (w 0x61402f824303a1 0x1c601281e080df 0x119a043c02505e5 0x3f404940918042) (w 0x2fc1b4409381c2 0x5ec14280d4812f 0x28408a409d8316 0xfc1e8403d807a)) (q (w 0x2c606883688143 0x2f601c84350235 0x58200bc029002d 0x26405540bf8072) (w 0xf2c1c383b48133 0x4ec078810e8157 0x306175839b0676 0x3fa064c09502b1))))))) (q (q (q (q (q (q (w 0xec07040cd830e 0x4fa067c0330052 0x27c05a40d3827a 0x2d6132827105c6) (w 0x356219830b07f1 0xd94150832d026d 0x37e21983f881af 0x35623b80d507f9)) (q (w 0x8e05a80230789 0x74c10a80d301ad 0xf6c02d80cb0356 0x61c17c8023078a) (w 0x2d615a80068047 0x32e01c843504f1 0x8f412080d50046 0x8e11d847707fa))) (q (q (w 0xf42069c47707f9 0x8c06ac0d30486 0xb34059402387f6 0xaf2059c2190292) (w 0xc9c04340d7855e 0x35606a83fa810f 0x35413b846302e9 0xfbc11d83fb064e)) (q (w 0x5240f540238046 0xcc00b40d5845e 0xce09d821a802f 0x4ec02b805d0001) (w 0x2403e815e8003 0x4ec21783a706c2 0xca004c187034e 0xce06d808b04fa)))) (q (q (q (w 0x6a40c380cd08dd 0xf440cb82de80af 0x4d402b83fd007e 0x17604383ee807f) (w 0x73c1dc80350319 0x16c0a782c1044a 0xe9c19d8343035a 0x61c21783a506f2)) (q (w 0xd6012847b07fa 0xd400a84230785 0x17423d83fd030e 0xfec01282e30046) (w 0xff41c48408806b 0xca02ec3fb05c6 0x7f41fc828d0532 0xb8c1f7832700b6))) (q (q (w 0xfec011805d078a 0x16c0454033806a 0xfe406d828d0532 0x34c17c83e5090e) (w 0xfec0118033078a 0x11dc1fd4033806a 0x16c06f83fc80b7 0xcc1fd80350616)) (q (w 0x61c00a83f88067 0x294005804f002b 0xb8c01282f10086 0x9618583fa8017) (w 0xccc025803f0015 0x12c1fc843307fa 0xfec01980250016 0x8cc1fb400b8046))))) (q (q (q (q (w 0x1440f981e68047 0x5a019c0cf0506 0x1540b1401780d2 0x75401d8032806b) (w 0x105420640338052 0x1241fe403b8382 0xfd2024c00b007f 0x8cc027404b8016)) (q (w 0xf92028c3fb0096 0x5202dc0490282 0x24400583f50466 0x144024805b07f6) (w 0x10cc24383f8802b 0x16c00a80510092 0x2b200ac3d107f6 0x2f401c83e5006a))) (q (q (w 0x540258233078a 0x6d200ac04900a2 0x164030803b0102 0x15c0b181a90662) (w 0x61c1fc848707ca 0x541fa8433026a 0x1241fd800b00a2 0x5600c80f48017)) (q (w 0x67c208809702b9 0xcb41cd83610352 0x14c00582eb0722 0xff201ac18705f2) (w 0x5421e403b8142 0x8d400540158352 0x12e059810c8093 0x27c17382a901a9)))) (q (q (q (w 0x12602483c480a3 0x2a029c2310015 0x5d41684057818a 0xb9c01c814901aa) (w 0x12402b83f5012a 0x4240d740578512 0xacc061801480b7 0x53418a832d025a)) (q (w 0x17c0c283530306 0x16400440158456 0x2a2004c1630442 0x2400b80550852) (w 0xec05083d102c6 0x12402b83e5002a 0x26005828b07f2 0xfbc15280330169))) (q (q (w 0xfe401c81db0012 0x124005828b07ea 0x4c000847e8013 0x4ec19d8049014a) (w 0xe6c1b081a90032 0xf6a000c00b05d6 0x68c0d5816903ee 0x2c200ac2e7012a)) (q (w 0x54026803b030a 0x12404a80670772 0xea00ac00b05d6 0x541f280350002) (w 0x24175839b0676 0x32c02440098016 0x4040518048802b 0xff400a82f907a2)))))) (q (q (q (q (q (w 0xfd400483ef054a 0x5602983f48013 0x2600a82270011 0x2a00ac2650095) (w 0x4cc21340138026 0x1240cf80ab07ae 0xd84003800b0012 0xe6c03a8089011e)) (q (w 0x2c17580a90036 0xca200bc0490172 0x9dc050800b05d2 0x2e406a8175049e) (w 0xb9c02480950292 0xba42224017802e 0x12200cc2650016 0x124031806902a2))) (q (q (w 0x4c1e84017802e 0xfa2009c3db002e 0x89c1e8800100de 0x40a00dc00b002e) (w 0x52400c82550652 0x5c174801b05ce 0x2c0248013011e 0xf4400083e48033)) (q (w 0x29a000c227002e 0x994047809b06aa 0x814094401b8092 0x11c05b80c701ba) (w 0x11416a40338136 0xcc00f820f0022 0x6c0028073001a 0x26c10e814905ae)))) (q (q (q (w 0x5c00c800105ce 0x994024808f03e2 0x2ba000c3ef0026 0x1ec06c830102fa) (w 0x6c4079815f0182 0xe6c1b083930276 0x16005800905d6 0x24005828f0001)) (q (w 0x24147800a8003 0x107c166805a801b 0x8a4018822f01aa 0xa1c12b80750552) (w 0x140d8840107a2 0xff41c8832d07b6 0x2c175839b06c2 0xf940008049054a))) (q (q (w 0x1407d8048800b 0x160058009051e 0x541fe81ef07a1 0xbac1c982a503e2) (w 0x40248005011e 0x14c1fa800d0016 0x1c01780928003 0x260008156800b)) (q (w 0x192005c00102a5 0x40b8400d8002 0x4e00081428023 0x66200ac00103c1) (w 0x405d40178002 0x6e00081ec8033 0x55200fc0010295 0x4046402f8002))))) (q (q (q (q (w 0xce00081fe8063 0x1aa01ac0010335 0x40fc40458002 0x12600080e2808f) (w 0xa025c00100d9 0x408340038002 0x14e00080be809b 0x1c202ac00102c1)) (q (w 0x404c40578002 0xf6000803c80b3 0x12000c0010191 0x44026802903b6) (w 0x4740f140058092 0x8400a82cf003e 0x2a200ac0490022 0x640428007001a))) (q (q (w 0x141e2400d8056 0x1602183fb046a 0xa3c09a83af0075 0xff4106800507de) (w 0x4840e483b88033 0xe6c0f8834303b2 0xbac1e2803b07b6 0xff4002828f0352)) (q (w 0xff410683ef0032 0x82c1fd4019846a 0x7aa00cc01907fa 0xca421c82750552) (w 0x7411b8257037e 0x124c0bd82070612 0xe6412b83430716 0xa9c194845b0736)))) (q (q (q (w 0xc14174828f0916 0x6400281a9037e 0x8d41e24005804a 0xfbc00ec04b0033) (w 0x12c1f7401f800a 0xfbc01983fa8043 0x1600f8005004b 0xe402c401f8386)) (q (w 0x692014c3c707ba 0x12c02983f1057e 0x80400a83c70052 0x7c00283f500fe) (w 0x5400f80050046 0x56002803f060a 0xf6c01b81810771 0xf44140800d00aa))) (q (q (w 0xfc1fa81350262 0xa7a00ac005002a 0x7c1fb829d0096 0xfba002c015000a) (w 0x54002829108e6 0x5606881c4800b 0x11aa002c00507c9 0x134003401f826a)) (q (w 0x140248011005e 0x1e002803d078a 0x1c011c23507f5 0x2441fd81c30086) (w 0x400c4007800a 0xe6c1a181c70346 0xb9c001828f05d6 0xfec0038135000a))))))))) (q (q (q (q (q (w 0x6601f80018616 0x6940bb80450011 0x4c00881bb02de 0xfd411883c70006) (w 0x2600c80050002 0x2600484870009 0x4d401f819307e9 0x1e00380090002)) (q (w 0xf72000c00107e9 0x141e382310062 0x8cc0008231000e 0x8400284870002) (w 0x142438023078a 0x1617180568003 0xf1a003c26500a1 0xfd2004c3f10096))) (q (q (w 0xfe2008c3c5006a 0x8d400840138002 0xbf406b401987f6 0xc5c206840f00f2) (w 0xbe41b28367065a 0x1400c40218532 0xd2401380768047 0xab41a7814506be)) (q (w 0x63c0208189055e 0xa64091828d0352 0x8c00983e5026a 0x8e008801901a6) (w 0xe2c03c80d704a5 0x7c1b3836b062e 0x7e09a82990246 0xf6c00381f507a1)))) (q (q (q (w 0x4c14c8083003e 0xbe40118003000a 0xfd4008801901a6 0xff410683ee800b) (w 0x3c0054007800a 0xf341df80450036 0x6740758177046a 0xfb40de829905d6)) (q (w 0x740008007000a 0x61fa8005004a 0x8c400040058402 0x2e02983c4800f) (w 0xb4023822d0169 0x541ed83b9078a 0xf4421c80210376 0x1418280010352))) (q (q (w 0x2e005801307ca 0x2c007c2330001 0x824119809c8017 0x71c1d6841304b2) (w 0x840a2811f06ba 0x62415782ad01ae 0xf940d4818f0082 0x80417c82990246)) (q (w 0x2c09a8013051a 0x8cc004400b8002 0x2600580070002 0x2c004800f009d) (w 0x1e00383fa8013 0x2400382e500ad 0xf6c00683c48017 0x40058135067a))))) (w 0x8cc0048003000a 0x5c00340018002 0x83ef0012 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2696164 : (runProg 5 (evenMask 217) (s2696164,get4 s2696164 0) p2696164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h42 h44 h51 h56 h58 h59 h63 h64 h80 h92 h100 h106 h112 h115
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u81 := (R (R Z4004 u51 51) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have good : Claims4 f s2696164 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1985 101),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z532,Z2589,Z532,Z532⟩,⟨(R Z1011 u28 28),(R u63 (R u57 Z3118 57) 63),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1510,Z3780,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z128 65),(R u44 (R u42 Z2130 42) 44),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z558,(R u56 Z2768 56),Z558,Z558⟩,⟨(R u21 Z1131 21),(R u112 Z3302 112),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1544,Z3874,Z1544,Z1544⟩⟩,⟨⟨(R Z298 u69 69),(R u42 Z2346 42),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z761,(R u57 Z2928 57),Z761,Z761⟩,⟨(R u57 Z1251 57),Z3473,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3930,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R u42 Z479 42),(R u112 Z2412 112),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z923,(R u121 Z2981 121),Z923,Z923⟩,⟨(R (R Z1365 u28 28) u59 59),Z3579,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z4027 u51 51) u115 115),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z2027 56),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z542,Z2647,Z542,Z542⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z3180 u58 58) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1515,Z3827,Z1515,Z1515⟩⟩,⟨⟨Z172,(R Z2218 u108 108),Z172,Z172⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z2802 u117 117) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u85 Z1167 85),(R (R Z3312 u120 120) u127 127),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u63 Z1560 63),Z3880,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z353,(R u112 Z2359 112),Z353,Z353⟩,⟨Z780,(R u121 Z2933 121),Z780,Z780⟩,⟨(R u121 Z1277 121),Z3509,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3940,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨Z496,Z2421,Z496,Z496⟩,⟨Z927,Z3052,Z927,Z927⟩,⟨(R Z1390 u92 92),Z3616,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z4063,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u112 (R u100 Z2048 100) 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z546,(R u100 Z2687 100),Z546,Z546⟩,⟨(R u21 Z1077 21),Z3206,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1519,Z3858,Z1519,Z1519⟩⟩,⟨⟨(R u100 Z182 100),(R u44 (R u42 Z2226 42) 44),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z645,(R u56 Z2863 56),Z645,Z645⟩,⟨(R u56 Z1197 56),Z3322,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u63 Z1572 63),Z3896,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨(R u65 Z434 65),(R u112 Z2371 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z791,(R u121 Z2937 121),Z791,Z791⟩,⟨(R (R Z1312 u28 28) u58 58),Z3524,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u42 Z1729 42),(R (R Z3954 u51 51) u115 115),(R u42 Z1729 42),(R u42 Z1729 42)⟩⟩,⟨⟨(R Z507 u106 106),(R u112 (R (R Z2483 u80 80) u108 108) 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z941,(R (R Z3102 u92 92) u108 108),Z941,Z941⟩,⟨Z1470,Z3663,Z1470,Z1470⟩,⟨(R u101 Z1933 101),Z4076,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u121 Z2102 121),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z551,(R u56 Z2764 56),Z551,Z551⟩,⟨(R u85 Z1107 85),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1538,Z3862,Z1538,Z1538⟩⟩,⟨⟨(R u100 Z186 100),Z2325,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z671,(R (R u56 Z2885 56) u64 64),Z671,Z671⟩,⟨(R Z1230 u120 120),Z3335,(R Z1230 u120 120),(R Z1230 u120 120)⟩,⟨Z1596,(R (R Z3911 u51 51) u115 115),Z1596,Z1596⟩⟩,⟨⟨(R u42 Z469 42),(R u63 Z2394 63),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z897,(R u121 Z2973 121),Z897,Z897⟩,⟨(R Z1338 u92 92),Z3568,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u100 Z1796 100),Z3971,(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨Z520,Z2541,Z520,Z520⟩,⟨Z970,(R u63 (R u57 Z3106 57) 63),Z970,Z970⟩,⟨Z1501,Z3710,Z1501,Z1501⟩,⟨(R u101 Z1941 101),(R (R Z4141 u51 51) u115 115),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1986 101),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z534,Z2590,Z534,Z534⟩,⟨(R Z1015 u28 28),(R u121 Z3137 121),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1511,Z3783,Z1511,Z1511⟩⟩,⟨⟨(R u65 Z129 65),(R u44 (R u42 Z2132 42) 44),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z564,Z2771,Z564,Z564⟩,⟨(R u21 Z1133 21),Z3303,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1553,Z3875,Z1553,Z1553⟩⟩,⟨⟨Z334,(R u42 Z2348 42),Z334,Z334⟩,⟨(R Z772 u80 80),(R u121 Z2930 121),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u121 Z1265 121),Z3488,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3932,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨Z486,(R u112 Z2413 112),Z486,Z486⟩,⟨Z924,(R u121 Z3028 121),Z924,Z924⟩,⟨(R (R Z1366 u28 28) u59 59),Z3591,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z4043 u51 51) u115 115),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z2033 u36 36) u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z543,(R u56 Z2658 56),Z543,Z543⟩,⟨(R u85 Z1060 85),(R (R Z3181 u58 58) u64 64),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1516,Z3829,Z1516,Z1516⟩⟩,⟨⟨(R u100 Z176 100),(R Z2219 u108 108),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z2803 u117 117) u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u85 Z1169 85),Z3317,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u63 Z1563 63),Z3881,(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩,⟨⟨(R Z401 u80 80),Z2365,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z783,(R u121 Z2934 121),Z783,Z783⟩,⟨Z1288,Z3515,Z1288,Z1288⟩,⟨(R (R Z1653 u80 80) u92 92),Z3945,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩⟩,⟨⟨Z497,(R Z2434 u127 127),Z497,Z497⟩,⟨Z928,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z928,Z928⟩,⟨(R Z1391 u92 92),Z3617,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z4069,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u100 Z2050 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z547,Z2688,Z547,Z547⟩,⟨(R u85 Z1103 85),Z3207,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1520,Z3859,Z1520,Z1520⟩⟩,⟨⟨(R u100 Z183 100),(R u44 (R u42 Z2227 42) 44),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z648,(R u56 Z2866 56),Z648,Z648⟩,⟨Z1199,Z3323,Z1199,Z1199⟩,⟨Z1580,Z3897,Z1580,Z1580⟩⟩,⟨⟨Z455,Z2375,Z455,Z455⟩,⟨Z794,(R u121 Z2938 121),Z794,Z794⟩,⟨(R Z1335 u92 92),Z3563,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u100 Z1750 100),Z3958,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R Z510 u106 106),(R u112 (R (R Z2484 u80 80) u108 108) 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z944,(R (R Z3103 u92 92) u108 108),Z944,Z944⟩,⟨(R u85 Z1475 85),Z3665,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1934 101),Z4077,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u121 Z2106 121),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z554,(R u56 Z2765 56),Z554,Z554⟩,⟨(R u85 Z1109 85),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1539,Z3864,Z1539,Z1539⟩⟩,⟨⟨(R u100 Z187 100),Z2329,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z715,(R u57 Z2923 57),Z715,Z715⟩,⟨(R u57 Z1239 57),Z3339,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1603 u127 127),Z3915,(R Z1603 u127 127),(R Z1603 u127 127)⟩⟩,⟨⟨(R u42 Z475 42),(R u63 Z2399 63),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z898,(R u121 Z2974 121),Z898,Z898⟩,⟨(R Z1340 u92 92),Z3570,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u100 Z1800 100),(R (R Z3974 u51 51) u115 115),(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩,⟨⟨Z524,(R Z2562 u58 58),Z524,Z524⟩,⟨(R (R Z985 u81 81) u115 115),(R u57 Z3111 57),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1504,Z3756,Z1504,Z1504⟩,⟨Z1957,(R (R Z4151 u51 51) u115 115),Z1957,Z1957⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u101 Z1997 101),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z539,Z2591,Z539,Z539⟩,⟨(R Z1039 u92 92),Z3158,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1512,Z3823,Z1512,Z1512⟩⟩,⟨⟨(R u65 Z130 65),(R (R u42 Z2142 42) u58 58),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z565,Z2796,Z565,Z565⟩,⟨(R u85 Z1156 85),(R u112 Z3306 112),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u63 Z1557 63),Z3876,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z335,Z2349,Z335,Z335⟩,⟨(R Z773 u80 80),(R u121 Z2931 121),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u121 Z1268 121),Z3495,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1630 u64 64),(R (R Z3933 u51 51) u115 115),(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩,⟨⟨Z488,(R u112 Z2415 112),Z488,Z488⟩,⟨Z925,(R u121 Z3029 121),Z925,Z925⟩,⟨(R Z1388 u92 92),Z3614,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z4058 u51 51) u115 115),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u112 (R u100 Z2042 100) 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z544,(R u56 Z2660 56),Z544,Z544⟩,⟨(R u85 Z1062 85),(R Z3182 u64 64),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1517,Z3830,Z1517,Z1517⟩⟩,⟨⟨Z178,(R Z2220 u108 108),Z178,Z178⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R u63 (R u56 Z2814 56) 63),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u56 Z1191 56),Z3318,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u63 Z1566 63),Z3882,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R Z403 u80 80),(R u112 Z2369 112),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z785,(R u121 Z2935 121),Z785,Z785⟩,⟨(R (R Z1310 u28 28) u58 58),Z3519,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R Z1658 u80 80) u92 92),Z3946,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩⟩,⟨⟨Z499,(R u112 Z2469 112),Z499,Z499⟩,⟨Z929,(R Z3100 u92 92),Z929,Z929⟩,⟨(R Z1392 u92 92),Z3619,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z1905,Z4071,Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u112 Z2052 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z548,(R u100 Z2689 100),Z548,Z548⟩,⟨(R u85 Z1105 85),Z3208,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1532,Z3860,Z1532,Z1532⟩⟩,⟨⟨Z184,(R u44 (R u42 Z2239 42) 44),Z184,Z184⟩,⟨Z651,(R (R u56 Z2880 56) u64 64),Z651,Z651⟩,⟨(R u56 Z1200 56),Z3325,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1584,Z3902,Z1584,Z1584⟩⟩,⟨⟨Z459,(R Z2380 u106 106),Z459,Z459⟩,⟨(R Z799 u48 48),(R u121 Z2943 121),(R Z799 u48 48),(R Z799 u48 48)⟩,⟨(R Z1336 u92 92),Z3564,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u100 Z1754 100),Z3963,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨Z512,(R u112 (R (R Z2486 u80 80) u108 108) 112),Z512,Z512⟩,⟨(R (R Z959 u17 17) u51 51),(R (R Z3104 u92 92) u108 108),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u85 Z1487 85),Z3668,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z1939 101),(R (R Z4126 u51 51) u115 115),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u121 Z2109 121),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z555,(R u56 Z2766 56),Z555,Z555⟩,⟨(R u85 Z1111 85),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1542,Z3868,Z1542,Z1542⟩⟩,⟨⟨Z284,(R u42 Z2335 42),Z284,Z284⟩,⟨(R Z718 u80 80),(R u57 Z2925 57),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u57 Z1242 57),Z3341,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1605 u127 127),Z3919,(R Z1605 u127 127),(R Z1605 u127 127)⟩⟩,⟨⟨Z476,(R u63 Z2401 63),Z476,Z476⟩,⟨Z899,(R u121 Z2976 121),Z899,Z899⟩,⟨(R (R Z1363 u28 28) u59 59),Z3572,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R (R Z1817 u97 97) u115 115),Z3978,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩⟩,⟨⟨Z529,(R Z2563 u58 58),Z529,Z529⟩,⟨(R (R Z988 u81 81) u115 115),(R u57 Z3112 57),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1506,Z3776,Z1506,Z1506⟩,⟨(R u37 Z1960 37),(R (R Z4152 u51 51) u115 115),(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2011,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z541,Z2593,Z541,Z541⟩,⟨(R Z1041 u92 92),(R (R Z3179 u58 58) u64 64),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1513,Z3826,Z1513,Z1513⟩⟩,⟨⟨Z155,Z2170,Z155,Z155⟩,⟨(R (R Z613 u80 80) u108 108),Z2797,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u85 Z1166 85),(R u112 Z3309 112),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1559,Z3879,Z1559,Z1559⟩⟩,⟨⟨(R Z349 u69 69),(R u112 Z2358 112),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z775 u80 80),(R u121 Z2932 121),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u121 Z1271 121),Z3500,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3937,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨Z491,(R u112 Z2417 112),Z491,Z491⟩,⟨Z926,(R u121 Z3041 121),Z926,Z926⟩,⟨(R Z1389 u92 92),Z3615,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R u100 Z1870 100) u108 108),Z4062,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u112 Z2046 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z545,(R u56 Z2665 56),Z545,Z545⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3205,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1518,Z3854,Z1518,Z1518⟩⟩,⟨⟨Z181,(R Z2221 u108 108),Z181,Z181⟩,⟨Z621,(R u63 (R u56 Z2815 56) 63),Z621,Z621⟩,⟨Z1193,Z3321,Z1193,Z1193⟩,⟨(R u63 Z1571 63),Z3886,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R Z404 u80 80),(R u112 Z2370 112),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z789,(R u121 Z2936 121),Z789,Z789⟩,⟨(R (R Z1311 u28 28) u58 58),Z3521,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1712,Z3951,Z1712,Z1712⟩⟩,⟨⟨Z502,(R u112 (R Z2482 u108 108) 112),Z502,Z502⟩,⟨(R Z932 u81 81),(R (R Z3101 u92 92) u108 108),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1393,Z3620,Z1393,Z1393⟩,⟨(R u101 Z1932 101),(R (R Z4072 u51 51) u115 115),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩,⟨⟨⟨Z87,(R u112 (R u100 Z2055 100) 112),Z87,Z87⟩,⟨Z550,(R u100 Z2693 100),Z550,Z550⟩,⟨(R u85 Z1106 85),Z3210,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1533,Z3861,Z1533,Z1533⟩⟩,⟨⟨(R u100 Z185 100),Z2276,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z669 u69 69),(R (R u56 Z2881 56) u64 64),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u56 Z1202 56),Z3331,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1591,Z3908,Z1591,Z1591⟩⟩,⟨⟨Z465,Z2382,Z465,Z465⟩,⟨Z894,(R u121 Z2944 121),Z894,Z894⟩,⟨(R Z1337 u92 92),Z3566,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z1763 u97 97) u106 106),Z3965,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩⟩,⟨⟨Z515,(R u112 (R (R Z2487 u80 80) u108 108) 112),Z515,Z515⟩,⟨Z967,Z3105,Z967,Z967⟩,⟨Z1500,Z3690,Z1500,Z1500⟩,⟨(R u101 Z1940 101),Z4130,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u44 (R u42 Z2128 42) 44),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z557,(R u56 Z2767 56),Z557,Z557⟩,⟨(R u85 Z1112 85),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1543,Z3873,Z1543,Z1543⟩⟩,⟨⟨Z288,Z2339,Z288,Z288⟩,⟨Z731,(R u57 Z2927 57),Z731,Z731⟩,⟨(R u57 Z1248 57),Z3427,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1606,Z3925,Z1606,Z1606⟩⟩,⟨⟨(R u42 Z478 42),(R u112 Z2409 112),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R Z906 u17 17),(R u121 Z2977 121),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3574,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u100 Z1854 100),Z4019,(R u100 Z1854 100),(R u100 Z1854 100)⟩⟩,⟨⟨Z531,(R Z2567 u58 58),Z531,Z531⟩,⟨Z990,(R u63 (R u57 Z3117 57) 63),Z990,Z990⟩,⟨Z1507,Z3778,Z1507,Z1507⟩,(R u37 Z1972 37)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2696164 ok2696164)
