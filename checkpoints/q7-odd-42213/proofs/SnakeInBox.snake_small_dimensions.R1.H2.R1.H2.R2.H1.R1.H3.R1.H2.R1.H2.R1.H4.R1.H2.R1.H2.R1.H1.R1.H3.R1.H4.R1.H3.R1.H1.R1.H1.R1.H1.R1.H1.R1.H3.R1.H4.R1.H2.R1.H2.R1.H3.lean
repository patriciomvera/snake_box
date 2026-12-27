import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2730338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597475) (lf 57349) (lf 57349)) (lf 811043) (lf 7315529805) (lf 1666398938913718322)) (node (node (lf 84122371432583) (lf 15436636262) (lf 84122371432583) (lf 84122371432583)) (lf 1532079) (lf 120960776175764) (lf 3195139)) (node (lf 10182836931262867980292) (lf 828761849185206420) (lf 53332690001999) (lf 3408193)) (node (lf 7969822190145161576584) (lf 8523341871) (lf 6913040425) (lf 3391869))) (node (node (node (lf 1597575) (lf 16644333688) (lf 1597575) (lf 1597575)) (lf 125906229502117) (lf 7449731143) (lf 2056315)) (node (node (lf 112711552966797) (lf 136353804124246) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 14564384921) (lf 3522833)) (node (lf 12147925125) (lf 105015642841255) (lf 14967070935) (lf 3342667)) (node (lf 85837127537679366701088780) (lf 680003) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 138549740404776) (lf 11074183301) (lf 11074183301)) (lf 100616656707719) (lf 53331750395921) (lf 141304224768221)) (node (node (lf 82209907429036952849055752) (lf 15435915366) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 16846151899) (lf 3326241)) (node (lf 10268893319) (lf 136901614182553) (lf 141302345474257) (lf 3375457)) (node (lf 12819062927) (lf 56630687948871) (lf 69826438291503) (lf 117657945423896))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 101716168335525) (lf 1728659) (lf 1153061709118423230)) (node (lf 12013707411) (lf 3557187603) (lf 14832853149) (lf 3211569)) (node (lf 1261025489527685140) (lf 1024059) (lf 125909249589412) (lf 3309935)) (node (lf 10625756950164750401552) (lf 663561) (lf 16040960177) (lf 117658213859356)))) (node (node (node (node (lf 155655) (lf 14362632278) (lf 155655) (lf 155655)) (lf 1859747) (lf 14832771277) (lf 1859795)) (node (node (lf 92918464454789) (lf 1925315) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 1540282755446358038) (lf 3260675)) (node (lf 99516339626131) (lf 34638307680295) (lf 69825364418639) (lf 3547567)) (node (lf 12550643867) (lf 140200551866551) (lf 991333) (lf 3383707))) (node (node (node (lf 1089541) (lf 17046986878) (lf 1089541) (lf 1089541)) (lf 8412490009117514285188) (lf 16040730831) (lf 8523833403)) (node (node (lf 9731956871) (lf 126458870415456) (lf 9731956871) (lf 9731956871)) (lf 4228243495) (lf 16711950553) (lf 3326229)) (node (lf 47830433718291) (lf 828762948696850582) (lf 17114587351) (lf 3359063)) (node (lf 121506572230797) (lf 1728707) (lf 16980484325) (lf 15771762704))) (node (node (node (lf 1105927) (lf 13087703092) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 14027448465) (lf 140754468946140)) (node (node (lf 6493974569610265067656) (lf 139653412798566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288670225) (lf 9224371956933029675162) (lf 3227943)) (node (lf 118207768879239) (lf 1116994424628641944) (lf 9445746397716005126304) (lf 3490145)) (node (lf 999903581619568790) (lf 118211393151111) (lf 17114718439) (lf 10201423896))) (node (node (node (lf 1122313) (lf 12214689846) (lf 1122313) (lf 1122313)) (lf 101716168319113) (lf 14832836819) (lf 17249067261)) (node (lf 12013756563) (lf 12550840499) (lf 15101304989) (lf 3391797)) (node (lf 101715094462613) (lf 1024053) (lf 7449927751) (lf 3391859)) (node (lf 10805780625) (lf 745539) (lf 17248919729) (lf 10469859356)))) (node (node (node (node (lf 548883) (lf 15302156388) (lf 548883) (lf 548883)) (lf 88255274378863047984037892) (lf 13758931085) (lf 2039929)) (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (lf 892973) (lf 119311441649815) (lf 3449251)) (node (lf 99516339658901) (lf 1396149973036711958) (lf 15101321435) (lf 3457353)) (node (lf 120409073885339) (lf 17114325175) (lf 893035) (lf 3539327))) (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 13893165199) (lf 16980598971)) (node (node (lf 13892722831) (lf 138553498501216) (lf 13892722831) (lf 13892722831)) (lf 12819243183) (lf 1117015867454570648) (lf 3277079)) (node (lf 47832446984211) (lf 101717107974297) (lf 53332690051153) (lf 3539287)) (node (lf 990879889489084556) (lf 15369609413) (lf 16980484269) (lf 85772107743256))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 15101206673) (lf 1720444884832075870)) (node (node (lf 7674638256168252850312) (lf 16913358972) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702673) (lf 68725987057741) (lf 3522857)) (node (lf 118209782145171) (lf 1007675) (lf 15504023779) (lf 3359079)) (node (lf 1318945) (lf 963883583311200390) (lf 17114718383) (lf 139648178307096))) (node (node (node (lf 13745036271621) (lf 139650191573046) (lf 13745036271621) (lf 13745036271621)) (lf 828759099802173576) (lf 14832836805) (lf 17249067233)) (node (lf 15944596496403) (lf 12550824083) (lf 16980353229) (lf 3408183)) (node (lf 101715094446217) (lf 8389042221) (lf 131407143297191) (lf 3424633)) (node (lf 123705863938201) (lf 1794253) (lf 1153052362329948336) (lf 139648446742556)))) (node (node (node (node (lf 1335429) (lf 1925155) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 1695823) (lf 17181909176)) (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 999917878962077846) (lf 3293453)) (node (lf 12147957909) (lf 101717107957927) (lf 140202833862863) (lf 3195211)) (node (lf 981886983818403986) (lf 175926021586976) (lf 1941739) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 126455112319016) (lf 11074084997) (lf 11074084997)) (lf 88859811120685952352403462) (lf 8781650092566125265038) (lf 9372081034554964132026)) (node (node (lf 927837190414786694) (lf 15772450916) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 14967087323) (lf 3473689)) (node (lf 10256777044238822162438) (lf 136901614297241) (lf 1585320401457250336) (lf 3293533)) (node (lf 12819112091) (lf 1630279) (lf 130307497500845) (lf 98966247473176))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (lf 3288670247) (lf 5839151123) (lf 141304358985919)) (node (node (lf 3422724115) (lf 139654620758136) (lf 3422724115) (lf 3422724115)) (lf 797232803100295312) (lf 15101305051) (lf 3260715)) (node (lf 118209782145159) (lf 16845856923) (lf 125909316706469) (lf 3342701)) (node (lf 2214797329) (lf 5436399625) (lf 131407143362735) (lf 98966515908636))) (node (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 120960776290500) (lf 17249018081)) (node (lf 29138736029701) (lf 101716973740197) (lf 9298167940976811278492) (lf 3522871)) (node (lf 6789122479188201341064) (lf 4228341815) (lf 130857387475110) (lf 3187075)) (node (lf 1335331) (lf 1794243) (lf 1007699) (lf 12080930868))))) (node (node (node (node (node (lf 155653) (lf 1335363) (lf 155653) (lf 155653)) (lf 1351843) (lf 6241755205) (lf 2056419)) (node (node (lf 92918464454791) (lf 876611) (lf 92918464454791) (lf 92918464454791)) (lf 1925295) (lf 1761367) (lf 3219847)) (node (lf 86321931657363) (lf 99517749035156) (lf 69825498701911) (lf 3440961)) (node (lf 7969822190145161560200) (lf 69823216705591) (lf 991335) (lf 3416479))) (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 7449862223) (lf 8523849851)) (node (node (lf 918828891648401540) (lf 138552827412566) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 136904298930391) (lf 3178773)) (node (lf 6641530511650192507012) (lf 105015642742935) (lf 17114587355) (lf 3162451)) (node (lf 88521223397525) (lf 811075) (lf 68726792429645) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 139649252048936) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 6510223377) (lf 141304224653533)) (node (node (lf 88520417992845) (lf 15772467302) (lf 88520417992845) (lf 88520417992845)) (lf 3288719401) (lf 14967070875) (lf 3227941)) (node (lf 12282175639) (lf 833265998702641304) (lf 9445746397716005191888) (lf 3408225)) (node (lf 14966841499) (lf 56630687883271) (lf 69826438094895) (lf 123155503644696))) (node (node (node (lf 13355901063) (lf 123157516910646) (lf 13355901063) (lf 13355901063)) (lf 101716705222823) (lf 14698602707) (lf 1153061708313116862)) (node (lf 14161191059) (lf 3959873587) (lf 139103053766813) (lf 3244337)) (node (lf 1261021641035644936) (lf 8389091381) (lf 1062975421309026468) (lf 3342703)) (node (lf 10805813401) (lf 1477224662940811272) (lf 17248936145) (lf 123155772080156)))) (node (node (node (node (lf 286727) (lf 15033172003) (lf 286727) (lf 286727)) (lf 1351717) (lf 15906513101) (lf 1859763)) (node (node (lf 92919001325701) (lf 16643981379) (lf 92919001325701) (lf 92919001325701)) (lf 401453) (lf 1540278906820018198) (lf 3293443)) (node (lf 10537312403) (lf 34638307680279) (lf 12913288357382577635406) (lf 3178821)) (node (lf 14698127515) (lf 17114325179) (lf 8120999977) (lf 3408255))) (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 8412526037914533249156) (lf 14027448463) (lf 114248139091603012690067514)) (node (node (lf 96216999387271) (lf 15033262176) (lf 96216999387271) (lf 96216999387271)) (lf 7449468967) (lf 15101272217) (lf 3162391)) (node (lf 30238247673863) (lf 855785096552431766) (lf 17114587343) (lf 3424599)) (node (lf 720662262378037388) (lf 1859779) (lf 15906676941) (lf 136349106503696))) (node (node (node (lf 1543577607) (lf 117659824472116) (lf 1543577607) (lf 1543577607)) (lf 127005338427527) (lf 15101206733) (lf 139105000063196)) (node (node (lf 7674566190327676371080) (lf 16643981419) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11215841098488869093392) (lf 1810525) (lf 3309863)) (node (lf 118209782161559) (lf 1116994424494424216) (lf 9445746397715736690848) (lf 3514795)) (node (lf 999903581619568782) (lf 127007486173319) (lf 16040911055) (lf 15771828248))) (node (node (node (lf 22541666164743) (lf 15772074038) (lf 22541666164743) (lf 22541666164743)) (lf 828759099802173604) (lf 14564352197) (lf 141304359002337)) (node (lf 14161240211) (lf 12148170899) (lf 139103322218701) (lf 3506485)) (node (lf 101715094462601) (lf 368669) (lf 61029808136231) (lf 3252619)) (node (lf 15100813465) (lf 12175328519692063703106) (lf 140753462198480) (lf 15771861020)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435874339) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 15906611405) (lf 3080313)) (node (node (lf 9887797121270329483268) (lf 17046683715) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686309) (lf 999917878962176198) (lf 3514795)) (node (lf 10537345173) (lf 1396146124410372118) (lf 123710025162959) (lf 3490121)) (node (lf 12550627475) (lf 17114325167) (lf 909419) (lf 83572547584016))) (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 16040845519) (lf 17114816731)) (node (node (lf 11745222791) (lf 139653010145376) (lf 11745222791) (lf 11745222791)) (lf 16040468655) (lf 1794139) (lf 3375385)) (node (lf 47832446984199) (lf 136901614297269) (lf 53332689952801) (lf 3440987)) (node (lf 990878240020267148) (lf 13758931077) (lf 15906480301) (lf 10200834072))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 8486322024707295297670) (lf 1008921229322190992) (lf 1720444884832075838)) (node (node (lf 7674638256168252833928) (lf 17046683755) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686313) (lf 53332555702301) (lf 3162411)) (node (lf 12282159239) (lf 12819325083) (lf 8634112179769926238370) (lf 3457383)) (node (lf 2214830105) (lf 1035941177349128326) (lf 16040714415) (lf 10469269532))) (node (node (node (lf 22541666164741) (lf 14362001475) (lf 22541666164741) (lf 22541666164741)) (lf 828759099802157192) (lf 14832836757) (lf 17249050873)) (node (lf 29138736029715) (lf 6863008549520194945170) (lf 14832738461) (lf 3424567)) (node (lf 101715631349897) (lf 8389042205) (lf 130857387704518) (lf 3449251)) (node (lf 123705863938193) (lf 1695939) (lf 140753461969072) (lf 11274616867)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 5436465223) (lf 140754200232120)) (node (node (lf 112711552868493) (lf 126458199326806) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 999917328870719638) (lf 3211535)) (node (lf 99516339626117) (lf 105015777091751) (lf 15101321423) (lf 3244363)) (node (lf 1286173) (lf 1597507) (lf 1958123) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 11275165736) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 1712209) (lf 2072701)) (node (node (lf 1187857) (lf 136354743648356) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 14832853203) (lf 3490073)) (node (lf 10268893331) (lf 101716973658265) (lf 1585320401323032608) (lf 3342685)) (node (lf 14966595739) (lf 5839118407) (lf 9298226494919463764140) (lf 100065759117336))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 12470404365078690807826) (lf 141304358887615)) (node (node (lf 5570224147) (lf 139654889193596) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 139103322218715) (lf 3309867)) (node (lf 1253401) (lf 1126004372998078618) (lf 130307497435301) (lf 3211631)) (node (lf 53328528744465) (lf 581641) (lf 9372022478413690945710) (lf 100066027552796))) (node (node (node (lf 1677860873) (lf 15301640259) (lf 1677860873) (lf 1677860873)) (lf 1433773) (lf 120960776290452) (lf 1157564759124410592)) (node (lf 29139004465157) (lf 101716973625493) (lf 1826911) (lf 3277117)) (node (lf 7969714099905612644488) (lf 8523341883) (lf 1071983720075411622) (lf 3219847)) (node (lf 303139) (lf 1053962173398220994) (lf 1007667) (lf 12214255651))))) (node (node (node (node (node (lf 286725) (lf 1597603) (lf 286725) (lf 286725)) (lf 1368227) (lf 7315497029) (lf 2056403)) (node (node (lf 92919001325703) (lf 1925187) (lf 92919001325703) (lf 92919001325703)) (lf 1925307) (lf 52232641470487) (lf 3227907)) (node (lf 99516071190675) (lf 101167217803412) (lf 69825498701903) (lf 3506497)) (node (lf 1269787) (lf 69823216672815) (lf 8121016361) (lf 3441021))) (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 14027448519) (lf 8389615707)) (node (node (lf 918828892453707908) (lf 139652339056726) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 123709622509721) (lf 3277077)) (node (lf 1237015) (lf 855785096552530086) (lf 140202699579599) (lf 3277139)) (node (lf 88521223397517) (lf 1614019) (lf 13429720636300764741676) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 100067638165556) (lf 13221798021) (lf 13221798021)) (lf 127004935774343) (lf 15101206735) (lf 1153060609606910172)) (node (node (lf 97317584773263) (lf 136354877866086) (lf 97317584773263) (lf 97317584773263)) (lf 3288719377) (lf 14698569883) (lf 3326245)) (node (lf 14429659287) (lf 1116994424628740264) (lf 8302034753247350751392) (lf 3440993)) (node (lf 855771900466610318) (lf 98531217821735768159698950) (lf 13503516619794991923246) (lf 125354526933016))) (node (node (node (lf 13356032135) (lf 125356540198966) (lf 13356032135) (lf 13356032135)) (lf 101716168335497) (lf 14430134419) (lf 1148555359906676926)) (node (lf 10403111059) (lf 3691405331) (lf 15101305037) (lf 3326257)) (node (lf 1261025489527685128) (lf 434221) (lf 129757741613220) (lf 3482023)) (node (lf 10805813393) (lf 630851) (lf 17248936113) (lf 125354795368476)))) (node (node (node (node (lf 548871) (lf 15033720928) (lf 548871) (lf 548871)) (lf 55528894275589) (lf 14832738501) (lf 1728691)) (node (node (lf 92919001391241) (lf 16644595832) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 1540282755446259734) (lf 3326211)) (node (lf 12147925139) (lf 34638307581975) (lf 123710025195735) (lf 3211591)) (node (lf 102814874558611) (lf 12819292335) (lf 827433) (lf 3441023))) (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 14966972615) (lf 17114833147)) (node (node (lf 113809185431687) (lf 15772418144) (lf 113809185431687) (lf 113809185431687)) (lf 7449600047) (lf 16711884953) (lf 3211543)) (node (lf 47830433718279) (lf 855784546461073558) (lf 9371954918371161194702) (lf 3473751)) (node (lf 8117288054694580748428) (lf 1613893) (lf 15906676909) (lf 138548129792016))) (node (node (node (lf 2617319431) (lf 123157382692916) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 123709085556881) (lf 140754468831452)) (node (node (lf 7674638247921714299016) (lf 16644923512) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 68725987057755) (lf 3326247)) (node (lf 12282159251) (lf 516155) (lf 9445746396616225063072) (lf 3539297)) (node (lf 999903581619536014) (lf 127008023044231) (lf 16040911023) (lf 136349643374616))) (node (node (node (lf 1677795335) (lf 136351656640566) (lf 1677795335) (lf 1677795335)) (lf 792726454291169416) (lf 14832787653) (lf 17249067257)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 123709890863261) (lf 3522869)) (node (lf 119307280507017) (lf 1024045) (lf 13208364209366475784230) (lf 3375481)) (node (lf 15100813457) (lf 1695949) (lf 140753462198448) (lf 136349911810076)))) (node (node (node (node (lf 1106053) (lf 15436374118) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 14832738445) (lf 141303956054201)) (node (node (lf 86321394720901) (lf 17047249022) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 999917878962176150) (lf 3547567)) (node (lf 99516071190661) (lf 1396149973036613654) (lf 140202833862871) (lf 3539273)) (node (lf 14698111123) (lf 1144019321196298414) (lf 876643) (lf 85771570872336))) (node (node (node (lf 9463472261) (lf 123156577386536) (lf 9463472261) (lf 9463472261)) (lf 56628540137479) (lf 14966972559) (lf 17114816699)) (node (node (lf 13892706439) (lf 126459138850916) (lf 13892706439) (lf 13892706439)) (lf 12819226791) (lf 6376087635) (lf 3408153)) (node (lf 10256632912558071889926) (lf 101717107875993) (lf 1585320401457348688) (lf 3178845)) (node (lf 990879889489035404) (lf 15369543813) (lf 139104127590605) (lf 10939990040))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 1728595) (lf 1720444884831944766)) (node (node (lf 1204243) (lf 17047576702) (lf 1204243) (lf 1204243)) (lf 11879686289) (lf 68725987057693) (lf 3195179)) (node (lf 14429642887) (lf 16845889723) (lf 1876069) (lf 3178861)) (node (lf 53328528777241) (lf 1035945575395639430) (lf 140203773452495) (lf 10940022812))) (node (node (node (lf 1677795333) (lf 14362894422) (lf 1677795333) (lf 1677795333)) (lf 483373) (lf 14564237461) (lf 141304224751841)) (node (lf 15944596496389) (lf 1482805) (lf 16980353181) (lf 3473719)) (node (lf 119309428072601) (lf 11658900732827557789724) (lf 130857387704486) (lf 3506553)) (node (lf 123705863905425) (lf 1794255) (lf 140753327751344) (lf 11275624488)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 7449747535) (lf 16711876792)) (node (node (lf 95118293049477) (lf 14362173526) (lf 95118293049477) (lf 95118293049477)) (lf 15906218125) (lf 15101272279) (lf 3326223)) (node (lf 10537312389) (lf 105015777091735) (lf 17114603743) (lf 3260747)) (node (lf 6241361941) (lf 565315) (lf 1925347) (lf 100065222246416))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 6510223439) (lf 8389615709)) (node (node (lf 44533509398537) (lf 138553766936676) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 16846135515) (lf 3522841)) (node (lf 100615582834835) (lf 136901614280873) (lf 123709890961617) (lf 3211615)) (node (lf 10403111055) (lf 6912925767) (lf 1957999) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 10920688686960707141640) (lf 1761491) (lf 1153061709118554334)) (node (lf 10134659219) (lf 3691421747) (lf 123709890977949) (lf 3326251)) (node (lf 18143619768341) (lf 483381) (lf 129757741859012) (lf 3244399)) (node (lf 6509830169) (lf 663621) (lf 17248936173) (lf 10469531676))) (node (node (node (lf 2751602697) (lf 15302418532) (lf 2751602697) (lf 2751602697)) (lf 1532077) (lf 118761350267028) (lf 3162371)) (node (lf 10182728842672787832836) (lf 101167217918116) (lf 53332690034775) (lf 3350935)) (node (lf 7969822190145161576596) (lf 4228309039) (lf 8121016421) (lf 3277179)) (node (lf 319523) (lf 1679437) (lf 811091) (lf 12215148598))))) (node (node (node (node (node (lf 548869) (lf 14362001443) (lf 548869) (lf 548869)) (lf 1466531) (lf 14027432133) (lf 2056371)) (node (node (lf 84122371432581) (lf 1597547) (lf 84122371432581) (lf 84122371432581)) (lf 1053944579064430754) (lf 1540282755446358086) (lf 3252619)) (node (lf 10268876947) (lf 1499191) (lf 69825364451415) (lf 3522881)) (node (lf 10537361555) (lf 12819325111) (lf 843817) (lf 3359103))) (node (node (node (lf 873787397950718084) (lf 17046683683) (lf 873787397950718084) (lf 873787397950718084)) (lf 6641602578041397330052) (lf 14966989007) (lf 8523833435)) (node (node (lf 1216014783430647814) (lf 125359358771296) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7449485359) (lf 136903762043033) (lf 3293461)) (node (lf 30238247673875) (lf 855785096552530070) (lf 14967038159) (lf 3342675)) (node (lf 121506840682651) (lf 1630403) (lf 13429788191944845393964) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 12080144436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360903) (lf 123709085573265) (lf 140754468946156)) (node (node (lf 114909770817679) (lf 138553901154406) (lf 114909770817679) (lf 114909770817679)) (lf 3288703017) (lf 16846119067) (lf 3211559)) (node (lf 100615582834823) (lf 1116994424628740248) (lf 9445746397716005191840) (lf 3473761)) (node (lf 999887088542466190) (lf 127008023109831) (lf 13503584176538449985582) (lf 126454038577176))) (node (node (node (lf 7305658333200028598407) (lf 126456051843126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101716705222821) (lf 14698569875) (lf 141304359002361)) (node (lf 12013723795) (lf 12282405043) (lf 16980386013) (lf 3375413)) (node (lf 1261025489527668744) (lf 434205) (lf 1892455) (lf 3359091)) (node (lf 15100813469) (lf 647235) (lf 17248919761) (lf 126454307012636)))) (node (node (node (node (lf 286739) (lf 15301640227) (lf 286739) (lf 286739)) (lf 88253503491431971867082756) (lf 15906480325) (lf 137454121795762)) (node (node (lf 756688309476966532) (lf 16912449603) (lf 756688309476966532) (lf 756688309476966532)) (lf 368677) (lf 122610110881991) (lf 3350935)) (node (lf 86321931657349) (lf 1396149973036711974) (lf 140202833862875) (lf 3424585)) (node (lf 120407060603027) (lf 140200551833775) (lf 991273) (lf 3506559))) (node (node (node (lf 1409392645) (lf 11274838056) (lf 1409392645) (lf 1409392645)) (lf 1368103) (lf 16040714439) (lf 16980599003)) (node (node (lf 11745239183) (lf 136354475212896) (lf 11745239183) (lf 11745239183)) (lf 11879702695) (lf 136904298930329) (lf 3227927)) (node (lf 47832447000599) (lf 101717107974313) (lf 1843297) (lf 3490135)) (node (lf 990879889489084564) (lf 11953940561512599404548) (lf 16980484301) (lf 139647641436176))) (node (node (node (lf 4764803079) (lf 125356405981236) (lf 4764803079) (lf 4764803079)) (lf 6715398561535624495238) (lf 14027432081) (lf 2089087)) (node (node (lf 7674638256168252850316) (lf 16912449643) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702697) (lf 53332555816989) (lf 3424553)) (node (lf 14429642899) (lf 483379) (lf 6913040483) (lf 3391845)) (node (lf 999903581216882830) (lf 1035945575865442498) (lf 17114718415) (lf 138548666662936))) (node (node (node (lf 2751537159) (lf 138550679928886) (lf 2751537159) (lf 2751537159)) (lf 828755251310133384) (lf 14161584277) (lf 141304358969569)) (node (lf 1220629) (lf 12282388627) (lf 139103322218653) (lf 3359031)) (node (lf 119309428007063) (lf 1024029) (lf 127008828350631) (lf 3408249)) (node (lf 88521223381137) (lf 1679555) (lf 130857723101360) (lf 138548935098396)))) (node (node (node (node (lf 1204357) (lf 876579) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 15906480269) (lf 17181909208)) (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 972895731106496662) (lf 3383707)) (node (lf 10268876933) (lf 11437260579116744491030) (lf 15101321431) (lf 3162443)) (node (lf 14698373275) (lf 516129) (lf 1007723) (lf 9663963152))) (node (node (node (lf 10000343173) (lf 125355600674856) (lf 10000343173) (lf 10000343173)) (lf 88859811084653856798556166) (lf 16040714383) (lf 16846119099)) (node (node (lf 13892968591) (lf 15301697636) (lf 13892968591) (lf 13892968591)) (lf 11745419407) (lf 104576584825608357357961242) (lf 3424537)) (node (lf 10256777027746147745798) (lf 136901614297257) (lf 1585320401457348640) (lf 3277149)) (node (lf 10805797015) (lf 1026932878448541828) (lf 139104127590573) (lf 92369177608216))) (node (node (node (lf 9597689991) (lf 136351522422836) (lf 9597689991) (lf 9597689991)) (lf 22542605918217) (lf 6107619411) (lf 1720444884026638398)) (node (node (lf 1543675923) (lf 138555109113976) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 12839492372788972978204) (lf 3244331)) (node (lf 14429905047) (lf 12550824091) (lf 13134568224772871192612) (lf 3244397)) (node (lf 6509830173) (lf 663623) (lf 140203773452463) (lf 92369446043676))) (node (node (node (lf 2751537157) (lf 15033172035) (lf 2751537157) (lf 2751537157)) (lf 876603) (lf 14832672917) (lf 17249050849)) (node (lf 29139004497941) (lf 1387137825643986964) (lf 139103053652125) (lf 3506487)) (node (lf 119309428007049) (lf 1564735) (lf 127008761233574) (lf 3539321)) (node (lf 1008894837687255184) (lf 1925327) (lf 1007715) (lf 12080021539)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 99517413499013) (lf 6375989319) (lf 140754200232120)) (node (node (lf 112710479093893) (lf 15772336214) (lf 112710479093893) (lf 112710479093893)) (lf 1062946280693858444) (lf 16711885015) (lf 3457297)) (node (lf 12147990677) (lf 101717107859607) (lf 140202699612375) (lf 3293515)) (node (lf 6241361933) (lf 581699) (lf 2056427) (lf 9664225296))) (node (node (node (lf 13221601413) (lf 136350717116456) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 6510223437) (lf 1711436586065690716)) (node (node (lf 82209907356971112272592904) (lf 139653278580836) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 8781505959783715618958) (lf 14832853147) (lf 3522845)) (node (lf 118207768879251) (lf 136901614280857) (lf 123709890961569) (lf 3318163)) (node (lf 14966546583) (lf 5839052807) (lf 69826438291535) (lf 13087473688))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (lf 97318121824421) (lf 1794259) (lf 1153061709118554302)) (node (lf 10403094675) (lf 3959857203) (lf 16980353243) (lf 3178801)) (node (lf 10330320810210796666888) (lf 483357) (lf 129757741858980) (lf 3285391)) (node (lf 6509830161) (lf 565257) (lf 16040960209) (lf 13087506460))) (node (node (node (lf 2751668233) (lf 15435874371) (lf 2751668233) (lf 2751668233)) (lf 1925293) (lf 120960373522580) (lf 3187075)) (node (lf 10182836929063844724740) (lf 101167217918100) (lf 69825498701915) (lf 3375425)) (node (lf 7969822186296669536392) (lf 8523341879) (lf 843877) (lf 3375485)) (node (lf 417827) (lf 6241787981) (lf 679987) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121a315c5970c55 0x4cc00948dd877a 0x13d43f648df8262 0x9a470c3670c96) (w 0x1d12471c081010e 0x14dc472c6b70ee6 0x23a6173832691cf 0x23ae08d82190609)) (q (w 0x6aa476c6230ca9 0x17e432a48ef8532 0x1d3e3c1874e91e3 0x1acc34b87290919) (w 0x28a47ac16511e7 0x1e2439448f78822 0x23ee3c486ee91f3 0x58418888fd8d66))) (q (q (w 0x1e0c3c048ff85ba 0x14dc31f87430f03 0x104420681b29203 0x2e615e80b89207) (w 0x582482c60b0ae9 0x2b40664907825e 0xeda056c3fb014a 0x11e423d85a90086)) (q (w 0x242622f862f0c8a 0x242e24488f90d65 0x243632a85fb0621 0x1a44349878d0dee) (w 0xfea487c72b0e5e 0x1222488c51b0a22 0x42c01349138bfe 0x245623c847b0086)))) (q (q (q (w 0x191448bc60508f5 0x246e16e83109233 0x125248ec62d0c89 0x1e243c3491f828a) (w 0xbbc17681989243 0x21642d4884e9247 0x249e19e861c924b 0x1db2494c1eb0301)) (q (w 0x24ae30987870f12 0x1c62496c11908f5 0x18b4324492f8ef6 0x24ce3c487409263) (w 0x24de29c89358f0e 0x1d9e34b87670c01 0x24e619d833f107d 0x185a49dc393050d))) (q (q (w 0xe44193493d8cce 0x25062d4855c927f 0x1d22499c9330e51 0x17e432849438e96) (w 0x251e349878e928b 0x24e4415834110ad 0x252631686469273 0x84c10d88b9050d)) (q (w 0xdfc32a494b8406 0x253e3c486fe929b 0x4d24a8c66b1261 0x23ec37f46ad8d5a) (w 0x255608c87d892a7 0xbda4abc1e3038d 0x16a4326495985ba 0x257610d827292b7))))) (q (q (q (q (w 0x1d2430986930ee9 0x1b6c39f871e92bf 0xa1a4b0c27907d6 0xbfa4b1c59b0ba2) (w 0x9a4b2c10d05d6 0x1a3c36e4967821a 0x1e0c3b746dd84f2 0x25ae30989698dd2)) (q (w 0x117423d496d92b2 0x25c6478848692df 0x5ea48fc529123d 0x1dac357497383c6) (w 0x255608989548d5f 0xfea4bac4f508f5 0x21124bbc4e109e6 0x20b24bcc82b066a))) (q (q (w 0x25e64bc833b0662 0x1ba24bdc293050d 0x2234013497d8f06 0xcd4434488d9042) (w 0x16bc326497f9076 0x61c013498189ee 0x261628185389307 0xa1a4c3c23b0655)) (q (w 0x253c3c349898712 0x262e3338618929f 0x9ba4c6c33d0c31 0x1dc24c7c203040a) (w 0x5ea4c8c7030ee6 0x145c24c499383e2 0x1d463c48750932b 0xca24cbc6270ca9)))) (q (q (q (w 0x13ac2a149998c1a 0x1b6e36d82789337 0x26760f5851d0a95 0xfea4cfc4ef0c91) (w 0x13224d0c4b9081a 0x12224d1c467031e 0xb9c17f49a591e2 0x1a5c3778312934f)) (q (w 0x24564bb89149353 0x259a3c2c7730f09 0x16ec2f749678242 0x45c083802692ef) (w 0x11f44d0847a9357 0x238a4d5c9ab1343 0xecc4bb48e3830e 0x9c090847d076a))) (q (q (w 0x26b622e83a7029e 0x24544d7c36f0f61 0x26c614187cf08ba 0x26ae22e89ab0929) (w 0x1eea4d9c66d0fa1 0x21124dac7b90666 0x26d64da8339067e 0x183a4dbc3690f9d)) (q (w 0x4fc23d82f30c82 0x5a622e89ab02d2 0x9a4dcc37f061d 0x14b24ddc10f0206) (w 0x714216852d8986 0x190423d49bd839a 0x18dc30749bf8c1e 0x270e33987ce9383)))))) (q (q (q (q (q (w 0x73a4e2c6730c2d 0x26dc3dc49c78636 0xfac497875a9393 0x27361c089cb8b8a) (w 0xe9c1e8845d1229 0x27224e7c065040a 0x25c24e4c6170ce6 0x1a44349878d0e5e)) (q (w 0x140c18786f30dee 0x19b430b469386fe 0x274e3b9872a93a3 0x275e24389d58f1a) (w 0x1a4c2fd85ff129a 0x19cc4d846938a06 0x1f4434987c1078e 0xccc4da824f13a2))) (q (q (w 0x185c4e482f5067a 0x8141dc83a70c3a 0x1ec24d8c065045e 0x7340f289c986ce) (w 0x17cc2f5829705b2 0x276e3b9870e93b3 0xc6c4ec49dd8e8a 0x1eec18f83370492)) (q (w 0x27661178693136a 0xad412782630be5 0x27643e886630636 0x18b432e49d9840a) (w 0x1e343b986f293bf 0x278632a830f0de7 0x183a4ecc61513b1 0x1a4c3dd49e38c72)))) (q (q (q (w 0x72a4f3c24313cb 0x12dc29b818503a2 0x1c641f584cd08ae 0xe042e2875b0d06) (w 0x1e34476865106ee 0x1ef43e487330e8a 0x171225bc6230a06 0x188c47686510702)) (q (w 0x73c0f289228e67 0x278a4f4c327039a 0x1eec4f48321070e 0x1ef43d987cb11be) (w 0x1dfc31f48df824a 0x1e1c20184050d2e 0x1d6c38d873307d6 0x1a0434286830d0e))) (q (q (w 0x1f2422a845711be 0x1f3c311864f0f7a 0x12dc2018534880b 0x1cac34b86910e82) (w 0x972399c5030e52 0x14e43a286910d9e 0x3b2367c2c903be 0x43417580a5034a)) (q (w 0x23c11380d1019a 0x1e4c2028029004e 0x82c22a81250d9e 0x121c24685ad0bd2) (w 0xf7c399855d0ac2 0x8141dc83a7075a 0x1f3c2818065045e 0x6963db858d0f8a))))) (q (q (q (q (w 0x1d1425b84d10a69 0x1a0c35643df8a06 0x121a202c0130d02 0x1dc349840501b6) (w 0x1cac1f1848d00de 0x6941ef86910e1e 0x1ef43d9822f0772 0x1be3db87cf0a06)) (q (w 0x183c19383550c71 0xa401389e505de 0x1c6c343868511be 0x115422b812507d6) (w 0x1a443958487091a 0x10fc22184b70f26 0x8bc10283b900de 0xfb43de87c90f96))) (q (q (w 0x1094218841907ea 0x1941d383d1085a 0x1f3c3e085030c9e 0x1de1ac863880df) (w 0x159c33989e700dd 0x10b44ec8619045e 0xe9c1e88431084a 0x15bc4d8849f0f82)) (q (w 0x1be1dc80650ae2 0xc0206dc6070cc9 0x1bc4d941a585ce 0x109421689d90c32) (w 0x127c3e083d10862 0x1941dc83a71362 0x140c243406f8ae2 0x1016044827287bf)))) (q (q (q (w 0x12de0c584e30991 0xc3a2f4c37f0731 0x24d432a468385ba 0x71c1a983948d5b) (w 0x1a3c34646cf839a 0x1a3e17580ec8d1b 0x18dc387c2ed0c1d 0x1e3c4a185348e57)) (q (w 0x88e11185608e67 0x1bdc397c74b0e5d 0x1e1e17682868eff 0x1a0a46fc6230c7d) (w 0x18bc30749b186fe 0x276610582f69367 0xfea4f1c1dd0a6d 0x17cc2f684250b66))) (q (q (w 0x279e13189e5874e 0x27ae2f982970bd5 0x185a4f6c9330a6d 0x185a4f7c663091e) (w 0x25c06649f1893e 0xa1c4f3861893e7 0x814127859f0c66 0x10b41e849e780ca)) (q (w 0xe2c4f3865d13eb 0x120c03283a7056a 0xabc131824e93cf 0x27d64fa866293ef) (w 0x120c03283a713ce 0x27e61d389f493cf 0x279c4fc831b0c31 0x279e2b880650906))))))) (q (q (q (q (q (q (w 0xabc4fcc635050d 0x10b42f989eb0cba 0x27c444f83d1084a 0x19410283a713ce) (w 0xda442549e78ae2 0x17cc131824f0666 0xabc2f949fb840a 0xe9c1e8842513f6)) (q (w 0xc4a4fdc57100ca 0xb7424689fd8efe 0x280628189ff825e 0xf44501c4250be5) (w 0xabc503c3a7140b 0x28260328205049e 0x282e3cf81e50fb9 0x28360c489eb050d))) (q (q (w 0x135450683690fb1 0x183a506c7410a6e 0x121c22a807780ee 0x73c50686970e52) (w 0xfd41fb8425085a 0x18ec1dc83a707a2 0xccc0ee83d10862 0x92418d831f0632)) (q (w 0x8141d385031412 0x15c44fd856f00ca 0x6241b787f093f7 0x17cc4f582af050e) (w 0x1c4a504c8d5040a 0xc7c4e347138e96 0x17cc50482af049e 0xf442188425085a)))) (q (q (q (w 0x19410283a713f6 0x98c50349c78ae2 0x271e2b88065138e 0x271a35ec6950d79) (w 0x148424a49c793e2 0x279c4e3806e93f7 0x279e0928164938f 0x4a4e3c9c70c31)) (q (w 0x59a343c6870d0a 0x163442748e791ce 0x592506c82b1413 0x118c4e04a0f80f2) (w 0x284e36e87629423 0x1f5a50ac43b0bdd 0x1e1c1934a1780fe 0x20aa50cc2050492))) (q (q (w 0xb9c17e4a1b8b1a 0x287e1aa860e943b 0x1be2368c6950da1 0x27741f146f98d2a) (w 0xbac01349dd8a76 0x288e11f82869443 0x1bb2512c3770ca5 0x110c4ee46958d2a)) (q (w 0x2776178860e8ddb 0x19b442d4a278c6a 0x1b5e36b82789453 0x2882515c71b07d5) (w 0x288618282ff0432 0x22fc516c58d1085 0x19b433988da945f 0x93c318870e9463))))) (q (q (q (q (w 0x27ac1578263050e 0x1322519c2050be6 0x18cc2918a358316 0x28e62d4855e946f) (w 0x1ba637487830d69 0xbfa51dc1e501a5 0xe40474a3d8082 0x290616d82fc947f)) (q (w 0x1ae4388c7650e21 0xbce07482f29487 0x2872522c0950369 0x1c0c1cc4a478666) (w 0x292e0c4835a9493 0x293603f807b0f31 0x293e0b388e50a75 0x157a528c33311d1))) (q (q (w 0x19cc30c4a538b6e 0x295e2fd865494ab 0x23f40b24a599372 0x19f400948fd862a) (w 0x163445e467d8cfe 0x296e0ee81648cff 0x122a52ec1d50a6d 0x4bc16e89fd93fa)) (q (w 0x2986092848c94bf 0x5924fcc59f13f1 0x62c1fd4a638256 0x1dce3b986b694cb) (w 0x299e28189ed07bd 0x27da534c62d0cbd 0xe9c1e849f7840a 0x280c536c9f114d7)))) (q (q (q (w 0xabc2b8806514df 0x183c234864894e3 0x17141bd8a1294e7 0x284e3288655055a) (w 0x59a503c483140d 0x18145394a7580ea 0x93c18c8a739466 0xf441fb8425040a)) (q (w 0x15bc0328483074e 0x15c430c8a710c2e 0x29dc1318a0694ef 0x281e30c857100ca) (w 0x15c4032826314dd 0x10945394a6f8c32 0xc6424f8a6b113e 0x29c45038a6f049e))) (q (q (w 0x15bc2b88065040a 0xc4a503c6190c2e 0x7940da4a6f85ba 0x281a539c09714e3) (w 0xcf45104a078ce6 0xe9c102806512ce 0x8144d3824e9443 0x1d0429b4a7780ca)) (q (w 0x1ca40ed869714f3 0x33424684cb0f32 0x11401e850308fe 0x28fc33280271086) (w 0xc14303860d05d6 0x924416812f05fe 0x10b453b82b5055e 0x20cc1e88431084a)))))) (q (q (q (q (q (w 0x15c41dc861d093e 0x814032896700de 0xc4a066ca21074e 0x29de2458a3f8bfe) (w 0x20cc349866d1085 0xdbc3eb4a7b8772 0xf1c22e891514fb 0x20f40328205074e)) (q (w 0x1854199882d14f6 0x8bc42089c7019a 0x1582066ca071442 0x9c4bb8a7b876a) (w 0x8944bb4a7f85d6 0x122a540c02712ef 0x1ca453b4a838bfe 0x1fc0b24a778dde))) (q (q (w 0x26b2543c6b3150b 0x1a443a2853b0876 0x4940ee81650d6e 0x11ec24a807f0996) (w 0xf1c24f845d1342 0x259c503806f0ae2 0x3341d3820500ca 0x33614182af04f6)) (q (w 0xf442b886151405 0x2a02348c065074e 0x1ade17f830505d6 0x17ba4d0c2f914fd) (w 0x118423e89ad8ab6 0xc0c4bb80270452 0x15c435b86911342 0x288410289670ade)))) (q (q (q (w 0xfb4157827b140e 0xe9c06683d1084a 0x269a066c0650506 0x33412786918666) (w 0x8141d389671442 0x3e40b340cd80ca 0x259e1b4886e8d6f 0x23441b389150fdd)) (q (w 0x19410283a706d2 0x1fba48ac45d093e 0xf1c48a497786ce 0x28044374915940e) (w 0x61c0d749a19146 0x24541b489a09403 0xee4117806f140e 0x280e0328a6a922b))) (q (q (w 0x273e501849f139d 0x2454510c3691461 0x6bc04a8982922b 0x260e23a8471036a) (w 0x123453fc9330a71 0x2a2616a80ce9503 0x11fc2c683b51179 0x248c01381a70346)) (q (w 0x26f40e7860d05de 0x68e29783a7064e 0x9c2c682231179 0xa1c307846108d6) (w 0x68c19083870c72 0x19410283a70c3a 0xed424041a391a2 0x163407788bd0447))))) (q (q (q (q (w 0x132c34b86b302ce 0xf7c53380270e52 0xee41d3845508c2 0xc640e7807700fe) (w 0x4940d186150636 0x19b4518850311ea 0xfd4218842d00fe 0x15bc03282050772)) (q (w 0x234403781dd0492 0x228c48a82431082 0x1941d383d1140e 0xf1c4e7897680ef) (w 0x1de50388d100ee 0x1da0d1c58d0fc9 0x69c0e6407786d2 0x163444c4319839e))) (q (q (w 0x20cc28188428643 0x1ca62c688be8d2f 0x26f623082ef0c1d 0x2a2e266845714cd) (w 0x1d2c1b6878f1425 0x140c31185370e92 0x2a360c380ec8e93 0x11841778a8f8216)) (q (w 0x4c01480271523 0xfac38d876b0d0a 0x1d2426a84d10fb2 0x494094812d1516) (w 0x1a4c281884511ea 0x20ac03f866d10b6 0x21643fb884710a6 0x8bc0ee80771096)))) (q (q (q (w 0xe9c1dc8567040a 0x334503806f00ca 0x1992342c3c70832 0x1a4c514471b8716) (w 0x245442588450e93 0xee411786850486 0x1eb2342c3c7019a 0x5943f7807b13e6)) (q (w 0x1acc13281dd06ce 0xad43c48287049e 0x19743318a770c6a 0x21bc4fb88db025e) (w 0x228c102822f1342 0x7340f2897684cb 0xc7c2f989eb05b2 0x99419b82490636))) (q (q (w 0x1a144e3861910b2 0x10b42128431078e 0x15c403283b907ee 0x1be0668a0700de) (w 0x273c3ec836f10b1 0x334503807710aa 0x1be032806f14da 0x1a4c42583c702d1)) (q (w 0x93c333828110b6 0xcfc1a0885910aa 0x187430b8339136a 0xee4102822f095a) (w 0x56c2b78065074e 0x129c30e407780de 0x32a0b4c339019b 0x12b430e4265810e)))))))) (q (q (q (q (q (q (q (w 0x1bc342c3390adf 0x268625389c4922b 0xd0452a49c780de 0x19cc2f949cf80de) (w 0x273c12782af13e7 0x109448a8571040a 0x1941d389c707a2 0x273e0c581ae938f)) (q (w 0x5140e288e302f5 0x281e0ef88e38f5a 0x281c1cc82c911c5 0x1941d382051376) (w 0xee434988a306fe 0x26c437787890dfe 0xb243d648e3845e 0x238c0e881ef0732))) (q (q (w 0xadc15a83670fde 0x1bfc1a0824f1082 0x1bbc25387890c3a 0x1a4c1bf89b11146) (w 0x1941dc8205045e 0x1dc0378a3110de 0x73203bc915138e 0xf4415b82b5085a)) (q (w 0x129c0ba816f049e 0x1dc30c86170682 0x1bc03283a7040a 0x16344204077922a) (w 0xade1a0856e82df 0x26aa1e8c45d0929 0x1da377c3a7078e 0xd5c307407786d2)))) (q (q (q (w 0x24bc39e435986b2 0x992285c50b07d6 0x18d438d4265812a 0xc5c3bf848a8e37) (w 0xe4406d893e862f 0xcfc30e40db8286 0x21540a286ee8e7b 0x19410284a70e7a)) (q (w 0x212a377c07700de 0x8bc4da833f0e92 0x1dc037815b0772 0x1de037856f0dde) (w 0x93c377c3410c31 0x1dc0378065040a 0x1dfe19c86188e93 0x140c3c4c6231299))) (q (q (w 0x24be256861691c7 0xe9c4d5c9ef13e9 0xe9c2538a049377 0x1d2415780650c2e) (w 0x15c40378077122a 0x22cc257861680df 0xce41a0824e80ef 0x1dc4dd82b50c32)) (q (w 0x26aa03bc065040a 0xe9c102824f056a 0x27944fc474980ca 0x81448ac59f0c66) (w 0x26ec28e865c9377 0x15c44fb8749047e 0x27fc42649c780ca 0x271c3e18863112e))))) (q (q (q (q (w 0x8bc4dd865d09f6 0x263403289f70772 0x15c40378749047e 0x14a448a865c9377) (w 0x1d2411f89bb040a 0x1d262b8806513ee 0xe9c3a4831b1355 0xc6e30c857100ca)) (q (w 0x22cc3a4c4a90c2d 0x15c403780770636 0xc6e199861880ef 0x7340e4843114c9) (w 0x157a48ac3a71222 0x1fc24d5c561081e 0x19e445949bb89d2 0x1dc336807700de))) (q (q (w 0x271e22e847c80ef 0x3424f7c49f0c39 0x251c47649f5815e 0x19e430c49478d76) (w 0x28162a8857693ff 0x124a503c0970369 0x28f45234a658a26 0x14342494a3d85ce)) (q (w 0x119424b4a7788c6 0x14743304a8b82a2 0x18c03283289527 0x2a5e2a88574952b) (w 0x4540c180390601 0x212442a89109533 0x1d4e3b287529223 0x152a54dc4450a95)))) (q (q (q (w 0x144c2a54a9d8a2e 0x13b42a64a9f888a 0x16f41dc857a9543 0x60401b817c9547) (w 0x2a9e05782be954b 0x1dc2554c2490649 0x23e43b647718f0a 0x2aae24e83d08f0b)) (q (w 0x2ab601b80390609 0x191a557c189035d 0xac44bd4ab18b52 0x2ace02e857692f7) (w 0x11f255ac0b30399 0x180c32f4ab78232 0x2aee30582fc9573 0x2ada55ec60b0601))) (q (q (w 0x1a340094abf88ba 0x2b0602d83288d1b 0x342561c24d0651 0xe3c4c44ac58152) (w 0x2b1e11283009313 0xe3c32f82b90649 0xad4194438f8c5a 0x195a564c2e711d2)) (q (w 0x1c243834acb929e 0x2b3622880d28e0f 0x15ca567c4e708f5 0xec23e4ad18aa2) (w 0x2b56311865295a7 0x264630989910731 0x2b5e437836f0fb5 0x198c33085d113f1)))))) (q (q (q (q (q (w 0x2b6e1b787e695b3 0x50c49f4add918e 0x24ec56c4adf85ce 0x198249dc5c90e36) (w 0x2b864fc82870716 0x2b8e01e82990451 0x23da05cc4370171 0x80c57148f7807e)) (q (w 0x18e62cf863895c7 0xf3a2edc59b0bb5 0xe9c1e943cf874e 0x154e1d5855287a7) (w 0x93a1dbc3a5076d 0x814129424f840a 0x946102825084a7 0x16ea1eac3a707a9))) (q (q (w 0x80c11445bb8b32 0x89e10182268453 0x8b2115c2030455 0xd5c179422d8406) (w 0x2b7e1988ade85e7 0x25ea55fc4a1157d 0x16442d3497b8406 0x16962c885a48b4f)) (q (w 0x8da11cc1fd0471 0xe8422d423783fa 0xebe1ce83ae88b7 0x83a1e2c39f0789) (w 0x164c2e3420f83f6 0x17162c985c48b8f 0x28f2108c1fb0421 0x7bc1324a3d8666)))) (q (q (q (w 0x279613f89e484cb 0x242248ac1e71229 0xe944c1490987f2 0x2b601080ac9307) (w 0x4a345c68b0025 0x1a2400946818d02 0x1a2636982788027 0x9e2369c6d504f1)) (q (w 0x1c5c1f542798db2 0x1b6638c83ea8dab 0xfaa38bc71d07d5 0x1c841f547198e3e) (w 0x1c76392845a87d7 0x116a38fc72708b5 0x1da4300445b8e46 0x18ae3be862a8c03))) (q (q (w 0x1a7a300c7830c01 0x1d2c35d469f8eca 0x1afe38486be8d77 0x1aaa350c7090d41) (w 0x1de434446ab8ef2 0x1b563bc86d48d13 0x1a0222dc77908b5 0x1dec36946818ef6)) (q (w 0x1b663bd86d88da7 0x1b22361c76b0d85 0x1d7c00946c98ed6 0x9e63af82788027) (w 0x1a62384c75f0e2d 0x1cfc35346998e7e 0x1c5e39f87388d4f 0x1c62345c73f0d15))))) (q (q (q (q (w 0x1bf434e47198e7e 0x1b1637e86c48d3b 0x1aa2366c6fd0d99 0x1bf436046a98dfa) (w 0x1b9637e86e48d83 0x9a37ec889004d 0xea401343f387e6 0xe961d280268753)) (q (w 0x9a390c801004d 0xe6c0134723910e 0xe9e1d380268737 0x9a1d5c3ab004d) (w 0xfe401343ef87de 0x1c96418802687f3 0x9a393c87d004d 0x225401347399122))) (q (q (w 0x1d2e43a80268e7f 0x9a3afc85f004d 0x1efc01347659102 0x1dae43c80268ed3) (w 0x9a3bcc849004d 0x941fd40278fbe 0x1dee40283fa804b 0xfea00dc01b07f5)) (q (w 0x20743bd40218042 0x1bf640e86fc87f7 0xbca2a9c2090aa5 0x7e439042f3840e) (w 0x1c8e40d87228e43 0xeaa1cdc8030735 0x1fd439243ab8412 0x1c9e40887268e4b)))) (q (q (q (w 0x1cfa39cc8250e71 0x20243a5473f9052 0x1d7e3fe875e8e97 0x1da23b2c8150ec9) (w 0x20343b547698f6a 0x1de63fc87788ed7 0xcaa013c7d5004d 0xfc4484477b9432)) (q (w 0x1e0e0f289828efb 0x1fba056c0150159 0x22323dfc36706d2 0x233400d8021004a) (w 0x51c09e83a48fbf 0x201612185769003 0x20763c886f90621 0x17aa418c21b0609))) (q (q (w 0x82424c5ab0896 0xbfa42fc50f0a32 0xbac18048758c0e 0x262419348798436) (w 0x22061de885090fb 0x1a1a443c5c90bd9 0x12242468459077e 0x224610c83009113)) (q (w 0x219244ac589117d 0xdbc3ec49098b12 0x150a50cc3691307 0x11841d24ae5888a) (w 0x213a573c481125a 0x162445e4ae98b12 0x2bb62e4890495d7 0x1724577c2430ae9))))))) (q (q (q (q (q (q (w 0x1932579c55115e3 0x132c29b4af589ea 0x15ec2de865295ef 0x253257cc6030c42) (w 0x14a44ef4afb8c52 0x2bfe02082fc95fb 0x2c061828ae30369 0x1982581c4fb0935)) (q (w 0x49c3434b058c5a 0x2c2621d80ce960f 0x59a4cbc4ff132d 0x1ac409c4b0b81ea) (w 0xba452541398026 0x148423184b6961b 0x53c07644b78c5e 0xbac588c465161f))) (q (q (w 0x1c9c589c109030e 0xb941884b15812a 0x14da58cc127162f 0x14a45824b1b89fe) (w 0x147e28f87de963b 0x192258fc5ff0621 0x9e437d4b218c62 0x4c352437586ea)) (q (w 0x1bee2678b1a8027 0x2c6e2078045076d 0x2c8e08681210735 0x13d4592c11f08f5) (w 0x2ca62098648964f 0x1f7a595c12108f5 0x1a2a596c5270a42 0x17ec1874b2f81e2)))) (q (q (q (w 0x6c010873e9663 0x4ac5834b3391aa 0x2436490890c960f 0x2cd63a687410df2) (w 0x6d410f8413053d 0x2c54143801b0236 0x2bc0c581890e4e 0x7340e480a90162)) (q (w 0x2c5658988b91022 0x11fc208803f076d 0x180259bc11f036a 0x149c24c4b3985c6) (w 0x2cf627987de9677 0x223259fc36f0fd9 0x194a5a0c14f02aa 0x195a5a1c2a5054e))) (q (q (w 0x59a5a2c2a5054e 0xb9c1a44b4781de 0x125a5a4c3050606 0x2cc45a14b4b82ae) (w 0x1942598c2a50546 0x1a2436f4b4d8b8a 0xa3614685a6969f 0x277a2d3c38d154d)) (q (w 0xe445824aa78cd2 0x1b9637283ea96a3 0xa9615282a30629 0x1b8a009c0130201) (w 0x17242f946e38d0e 0x2d5621e8a2a96a7 0x1a1c39b80f109ad 0x19225abca2b0e12))))) (q (q (q (q (w 0x1d625acc3030c0e 0xa362c8828d0dba 0x1d662cb85930ca1 0x2d6e1bd86290ca9) (w 0x11fa5aec5c90cc5 0x10743284b5f88ba 0x4a5b0c5050a72 0x1141d24b6381ae)) (q (w 0x2d9e077830296cb 0x1992531c06b14c5 0xeb45af4b698b92 0x95e12b831296d7) (w 0x1dd25b6c6bb02c1 0x17242bc4b6f8e26 0x117408f847e96e3 0x2dd61bb865496e7))) (q (q (w 0xcb25b2c20316c9 0xb542f84b7782ae 0x2de628286548be3 0x13e25bdc6290ca5) (w 0x277a5bec47d081a 0x16c44a44b7f8b9e 0x17c62de85f09703 0x2e0e0588449019d)) (q (w 0x10e2512c5bd1449 0x2c422485cb078e 0x13d43d64b858a4e 0x19a44984b878f2a) (w 0x2e2e3b185c49713 0x5925c6c01b0e4d 0xb1c36d4b8f91ca 0xe041cc42c78586)))) (q (q (q (w 0x173412485749723 0x2e563348b809727 0x19925cbc1e50f55 0x163445d4b998c06) (w 0x19525cec58f1737 0x2d6c4b04b9f8f22 0x2e8e49086569743 0x1f7a565cacb0731)) (q (w 0x192a5d2c4f709c6 0x23ec4864ba78c62 0x2ea61cc86ff121b 0xa1a5d5c5bd0ca1) (w 0x18c42bb85730572 0x193432485b10c06 0x11f420683b6975b 0x5c0868baf88f6))) (q (q (w 0x2ece31886469763 0x2c144ef82bb15c1 0xccc4f74b819702 0x287451e8228976b) (w 0x16c43234a3d8666 0x21925dcc287176f 0x845b24bbb8b1a 0x2efe00d83b6977b)) (q (w 0x2f0623d847d081a 0x2f0e5ce8bb51775 0xe625e2c66d13e1 0x22fc1bf831504b2) (w 0x1c0c35988fb0b1a 0x125409281650ee6 0x9665e2845d093e 0x172432e86030ae9)))))) (q (q (q (q (q (w 0x180c2b94bc78cda 0x17240378bc98cba 0x2b625e3c66d178e 0x13fc38c4bcb8726) (w 0x13fc5154bcd8a0a 0x9645ce4bcf8a0a 0x2cca12ccbc300fe 0x15e2599c8d5004a)) (q (w 0x2e325e8c5cb078e 0x1d025c6c8b90042 0x248452c4ba39746 0x117424f847a94b3) (w 0xdfc29488be97a7 0x2f1445f4bd58b1a 0x1e4432b4bd78b1a 0x59c4a388bc97b3))) (q (q (w 0x2f0430b80ef0ce6 0x1484293845d093e 0x13ec5eb858d1172 0x2f0c03f8b9d17aa) (w 0x14a4449425984b2 0x2e7601483b6928f 0x19925e1c6671291 0x110429d4bd5885e)) (q (w 0x2f6e26a853697af 0x14e25eec3b90935 0x9a5efc16711ca 0x9625f0c11f0242) (w 0x2b8c0d5425983ba 0x23ec1884be38606 0x2f9e08683a697cb 0x24325f0c10d17c1)))) (q (q (q (w 0x2fa6359890d86fe 0x15dc2b982b9049d 0x29263b98a4897d7 0x2ea25f6c59d0aa5) (w 0x43423e4ba986fe 0x2bfe57f82fe97df 0x18e2594cb291785 0x11941d44bf1897a)) (q (w 0x14dc49a865097e7 0x2fd63118650926b 0x27e4143838b0cbd 0x6d25fbc2d505a2) (w 0x13c448e4bf98132 0x2bc0674bfb8b5e 0xe4c32f4bfd85a2 0xe345544bff8ba2))) (q (q (w 0x300608f82fe9553 0x322601c2590641 0xa6c5234c058152 0x199c3168a3d0c8e) (w 0x2fde5fb85f2947b 0x2b8c603c60d0605 0x302e23b83029813 0x30361978589107d)) (q (w 0x2192607c90910d9 0x3032608c837065e 0x300c6088c0f1806 0x303e4af8536981b) (w 0xa1a609c95f0a75 0x1c6c60ac2d3059e 0x6243f64c178bde 0x2bb41b7837706b6))))) (q (q (q (q (w 0x98c1cc828713f2 0x208416082d3059e 0xf344464c19919a 0x986130821916e2) (w 0x84c14f80970fd9 0x19941c9828706de 0x306e22787df0c66 0xa1c1d3809d053d)) (q (w 0x2bb42b9823f048a 0x2c4c13083030c16 0x1fb408f85290e36 0x1724466882106de) (w 0x223260ec7071832 0xa41758aed048a 0x1b1408f820f0606 0x155c1f587ed0416))) (q (q (w 0x17dc312836d06de 0xb5c2f785a10c7e 0x110c21e83dd0f56 0x232c17a843b087e) (w 0x15fc46285c91116 0x83e3c0874f0b12 0x1c6c46688211835 0x14ec60e874c87bb)) (q (w 0xc3c1178aec8bef 0x199413083770606 0x172408f85291626 0x17ec31087ed0df2) (w 0xdbc2fb85a10c7e 0x83c462853b0e9a 0x83e2c4857f0f02 0x1f7c209840f16bd)))) (q (q (q (w 0x59c25980ef170a 0xf8428585ef0f56 0x10ec21f8443087a 0x1d0c60c853b0a6e) (w 0x172410787010d6a 0x15fc465888b118a 0xc1c1a4864f0b12 0x14bc33d8c0302b6)) (q (w 0x252c5b3420f981a 0x1d416d838b02ce 0x494583830f162a 0xdf44c882a50546) (w 0x1d5c0f286890542 0xdbc2d287e50eaa 0x189416b863f0522 0x10f427d850b0f4a))) (q (q (w 0x14ec29b843f0886 0x1af43c0894306c2 0x1ddc3b787750df2 0x22dc407887b0c26) (w 0x19ec327820f1176 0x303418383490a5e 0x103c1db420f82b6 0x101c1ee84528523)) (q (w 0xf764668821182e 0x1f7c2d2c6331469 0x1e0a2fbc3dd081e 0x17bc20783b7002a) (w 0x10ec22187ab05ae 0x193c28546259042 0x1e0a362c8cb1116 0x1ec13687ab048a))))))))) (q (q (q (q (q (q (q (q (w 0xf12380c82100d2 0x1c040b283e30256 0x276c60c8b1304c2 0x1d343a287070d7a) (w 0x1b6438686c50a72 0x232c0ad83070692 0xeb43f688c51116 0x4ac5ce8b62878b)) (q (w 0xf740b28167081e 0x1c041f187150d7a 0x1fb4445881f05ea 0x98460a83ad0b92) (w 0x13ec20f871b1626 0x1fb446688210a5e 0x17da130c4190b92 0x1d343838c190a52))) (q (q (w 0xf1420c82610a72 0x47c2e4847b0c4a 0x1fb4462845d16e6 0x14bc33d85890afe) (w 0x56c60683070692 0x133426884d50996 0x79459b4261841e 0x305a1e2c4430f4a)) (q (w 0x101c20788b50b92 0x142c20c8b8d0b06 0x2c4c2d283c50a72 0x184c3ba89430a52) (w 0x1f941e2c45d16e6 0x22ec45c88b710f6 0x134426682611022 0x193c10784cb09aa)))) (q (q (q (w 0xc1c1a4852f0cf6 0xb2a107c15b181a 0x8cc1874261969e 0x8d418943dd86fa) (w 0x1b5c3458b070a17 0x77410745a58db6 0x17de2c48836841f 0x2b12312cc03107e)) (q (w 0x79447587270106 0x110c58987a505ae 0x1dd44a1853b0876 0x3002362c5890c26) (w 0x21ec1e246d985ce 0x162440888b9116e 0x1b1426584d1099a 0xd406743c58c9e))) (q (q (w 0xf345b846c581a2 0x2c4c475888d048a 0xf1445d857f118a 0x1c061b787e4878b) (w 0x16243f2470d8b12 0xf143868b3e8e87 0x14bc33d820f0c4a 0x1dc2ba420f83ba)) (q (w 0xf16327857300ef 0x136406e801b074d 0x18c23c847d09ca 0x19641aa86388c4b) (w 0x1d564a187748cb3 0x76c3abc4430a71 0x2b1609982368f07 0x33c06880350149))))) (q (q (q (q (w 0x2bb6300878a806b 0x1c9258ac6750c35 0x19125a7c13b0282 0x139c2404b678cee) (w 0x2e762d48644971b 0x1222559c05b1565 0x24cc2444c0d8bf2 0x1d5429c49338a6e)) (q (w 0xae42b882508eab 0x21c0c14c1580ca 0x52c4cc8496982f 0x125421683d29833) (w 0x160c41c4c1b892e 0x5f402c8182983b 0x308655e8560983f 0x157a611c45f08fd))) (q (q (w 0x15d2612c5ad0442 0x157a613c57300de 0x19b430c4c298aa2 0x43c04381789857) (w 0x30be2a8855c985b 0x30c60a681530e49 0x1c92619c45d092d 0x94261ac121021a)) (q (w 0x1ab429b4c3780c2 0x30e62a88c268d5b 0x2224094812d0d19 0x25ba61dca2b07d6) (w 0x139c3264c3d893a 0x30ce0ac8c32987f 0x13f4620c4571265 0x24ac3294c43899a)))) (q (q (q (w 0xc3a623c623188b 0x122a624c1fd03fe 0x1ec3cf4c4b825e 0x10ec22883e3189b) (w 0x592627c39d073e 0x1e143094c4d989a 0xe841cf8c4b18a3 0x315647d876c98a7)) (q (w 0x31661888c578c26 0x15443074c5b85ba 0x317e1bf889298bb 0x21fa5b6cb6d0dd5) (w 0x10c23d4c618aa2 0x62c3ee4c6388f2 0x394631839a98cb 0x131425f84c3092a))) (q (q (w 0xbac5b24c67893e 0xeda634c30505fe 0x3192635c01710f2 0x7740b08c6d81ee) (w 0x312c39886bd025e 0x582637c39f0742 0x7546324c7183ba 0x31a6634847e98cb)) (q (w 0xcf40b2807f105d 0x27f4117826e98e7 0x31ac5b2830105b6 0x594034807f105e) (w 0x1cc435e8c731646 0x4bc1cf83a11896 0x211c6328b2308fe 0x12fc26283f118de)))))) (q (q (q (q (q (w 0x2c8c23d4c6590e6 0x21dc25f84c50952 0x3bc254847a98d7 0x151c3378c5e98df) (w 0x31bc0b081d10952 0x31ac42382dd0622 0x1be435e8c6510ee 0xe841cf8c4b0e62)) (q (w 0x4bc25f84c3098a 0x37c1cd4c5f90e6 0x140c1bf890e98cb 0x4bc333889318d7) (w 0x31be1cf83a11896 0x319263ac66d1125 0x1314256847b18c6 0x319c62f87bd097e))) (q (q (w 0x16f461c4c5f90ba 0x31de339888e98cf 0x31e61d0839f1895 0x319263dc5d10cc5) (w 0x23e41ef4c65822e 0x128430988730eda 0xe841cf8c6508f6 0x31fe3b6861298fb)) (q (w 0x12ac4964c818ece 0x32162c4887a9907 0x21ca643cc4b10e5 0x322e24e8c8998a6) (w 0x474646c3670fb9 0x37c591839b108e 0x32462d48c84991f 0x12fc2638c938c96)))) (q (q (q (w 0x19dc3244c95911e 0x3266632847a992f 0x326e33b84510a91 0x317e62f8c951115) (w 0x62c64ac36f0fb9 0x2da443f4c5f98be 0xf9c1cf85c70ada 0x1b743b188930746)) (q (w 0xddc44187ff06da 0x1d441bc837f06fa 0x180431086130eda 0x121c185830d09f6) (w 0x1dbc3b688f90916 0xe8c1d0839f0c26 0x171e334866287cf 0x122a05cca450171))) (q (q (w 0x327e0928c9d98a2 0xe6c2e380b9039a 0xe7c0f1818709ea 0x224c63283770742) (w 0xe7c64f40b986fe 0xdac13c45c78742 0x122c18586010c56 0x184c3b7876d11f2)) (q (w 0x220c3ff83a1073e 0xdfc1be83e90746 0x31ec5dc430b86f2 0x18b444288030cd2) (w 0x2e418587dc87d3 0x192205cc3e7111e 0x29141cd430b8cd2 0x1f743cf818709ea))))) (q (q (q (q (w 0x121a1f3c1d703be 0x2e427d862b98a2 0x324a05cc3a1073e 0x3fc0d04c9f8c5a) (w 0xb2434c86a70126 0x1c44187ff058e 0x662650c3e50022 0xcec17f82e905d6)) (q (w 0xd7c4238ca1105e 0x132c27a87dd06ce 0x1afc1cc828b193e 0x56c0c287770e0e) (w 0xcec4184ca398ca 0x329e2e4865c994b 0xf7a651cca30c25 0x32a61d0839f18a2))) (q (q (w 0x2e46548ca31125 0x328c0e883e69947 0xf9e42e8c5f18ca 0xcec651c58f105d) (w 0xe6c0438cab82f2 0x77c3ee879f030e 0x32b663281d103ae 0x34c058844f0035)) (q (w 0x1e7c04380950192 0x78c16088850592 0x20bc19d88ea995f 0x1f740c3839b195e) (w 0x211c656899106de 0x23e4245812506d2 0xf9c44786130eda 0x317c1d0839f0172)))) (q (q (q (w 0x1ddc30940b990ba 0x4dc35786d687cf 0x220c3ff8c5b06ba 0x31f2656c011001a) (w 0xbfa63ec4cb08ba 0x3284632882f0676 0x4dc18882db18fa 0x1ffc13c83750d62)) (q (w 0x614008800d1106 0x32b442386bf10e6 0x1db449086f91662 0x184c3bb89910516) (w 0xd4459c400d82b6 0xc0a358c3a30742 0x2afc58982db16ca 0x211c4aa87dd0c02))) (q (q (w 0x34656836f0c46 0x56c1d183a11662 0x1db449086f910e6 0x1ddc35889910516) (w 0x247a006c6130ede 0x224c48fc45d0942 0x36439800d1673 0x43c04384a102f5)) (q (w 0x1f743cf81870736 0x5140e881d703be 0x341bf8b3898fb 0x2e4439887718fa) (w 0x3262006c85d10ee 0x184a05cc4a508ba 0xe7c2454b6f96de 0xec0bd4c7d8742))))))) (q (q (q (q (q (q (w 0x4942558c650902 0x2e443981eb18fa 0x12ac23d40b9801a 0x2e41cd80df01d6) (w 0x198a05ccc51001a 0x31962e78c518a32 0x3266012801b0735 0x19c44ce4ca1888a)) (q (w 0x32b664a888e933b 0x2e42738caf89d2 0x61c3ee400d801a 0x32862258ca08173) (w 0xbfc11282eb0735 0x156c23f4cb1860a 0x173c29586629967 0x32de27a864a996b))) (q (q (w 0x32e606f811d0735 0x894181860b14f5 0x31862c18c609977 0x32540c38cbb0735) (w 0x37c08d839a9977 0x211a65dcc951976 0x321465d8cbd86d2 0xa2c1464cbb911e)) (q (w 0x1dbc3a785570d62 0xe743ff86131322 0x21ec15083e50746 0xfa2146c21b050e) (w 0x22144018bb90726 0x84c1464cbf8c5a 0xbfc18183490416 0x217430888851006)))) (q (q (q (w 0x224c4a383e8851b 0x21cc146837706fe 0x74c31d885d18a6 0x61c3ee81930f7a) (w 0x3a406f8cbb001a 0x211c1b380b88327 0xed464241938326 0xfa6647847f051b)) (q (w 0x139c1f4845d1911 0x8641a443e98736 0x1ef2647c2ff0606 0x32ec42e800d07d2) (w 0xa2c1ba43e98326 0x248459882e305ba 0x1dbc3b686f90c02 0x188430989910eee))) (q (q (w 0xe843ee84f51926 0x18ec1d188830ffe 0x2c8c6474cc186fe 0x330e1b38846991f) (w 0x66c0cc8357191e 0x64c1cd861118be 0x327c4494193801a 0x64c3ee8cc109ea)) (q (w 0x32ec1f4887703ba 0x3642e800d0f7a 0x199c0c9c4f50c91 0x14ac00d43e98c5a) (w 0x9f41408ae11652 0x199c44288030332 0xe6c1f48c9f8c5a 0xf7c281890e9977))))) (q (q (q (q (w 0x33161d0839f025e 0x211c35982dd17c9 0x11f40778b2318e2 0x4941e38553076a) (w 0xd6429384950926 0x13d427881990036 0x21cc24f845d18c6 0xdfc1cd8885198a)) (q (w 0x19222a9ccbb1126 0x12a42738c630c0a 0x20ba5f2c39b0cea 0x60c1a08cbb8b1a) (w 0xec43d81e3198b 0x45c27a8481076a 0xc0c6614cc7895a 0x33261cd811716ca))) (q (q (w 0x11742658a6710e5 0x224c664847d0902 0x331c3ee8c9f03ae 0x154c3de8117095a) (w 0xe841cf8be510ee 0x18843b345538736 0x21725f2c3a30742 0x344458c5f0aa6)) (q (w 0x327e33a899e8aa7 0xe741cf807b0dd9 0x14ec1608b08998f 0x1c4438387470732) (w 0xb445dc47478e2a 0x2214401843b019e 0x1fc4c6882e9613 0x2c43a38b0907c6)))) (q (q (q (w 0xe741cf8cc70f3e 0x32fa3a3c37f03ba 0x1d1e3a388930a56 0x1ef4584c33f0c31) (w 0x69c00d8747197f 0x192426584f70352 0x6a664f8877110a 0x32c44758259105d)) (q (w 0x12523a3c8730236 0xfc29381b5036e 0x300c2da85610036 0xbe430a833d105e) (w 0x221463788730e8e 0x327c43b811b0c16 0x192c30683570352 0x2c020d4c60709ea))) (q (q (w 0xcfc0f18cb111d6 0x46c27a81a90f7a 0x154c17983570332 0x344458c5f10ba) (w 0x10b424b41a98736 0x127c24a41b7892a 0x394075852705e7 0x19221abc885004a)) (q (w 0xd5c27885538ce6 0x75c533889286af 0x104c43b87dd1786 0xe7c26584eb09ee) (w 0xbfa3a3c5530742 0x14ac3304b01867e 0xddc1bf88930cce 0x299c49e889298df)))))) (q (q (q (q (q (w 0x2e2533c3a1073e 0x132c53380b983ae 0x299c273887694cf 0x31cc3de45538aa6) (w 0xb7442382ff1602 0x299e35e86f90622 0x4bc64fc4ad0f79 0x327a533c73114ce)) (q (w 0x21dc05c8a671896 0x154c63783a1073e 0x37c0748747004a 0x21cc2a984a9110a) (w 0x12a4567435786ae 0x17d22a9c0df01d6 0x1e7c2da8673089e 0x20bc3de82c904b2))) (q (q (w 0x211c17f833d1602 0x1c1c1cc83670582 0x149c32a80250f22 0xbcc439888509f6) (w 0x195212cc37f10e6 0x1f7412c850313ae 0x154c43b80b9030e 0x37c1d0839f06fe)) (q (w 0x224c07480e501d6 0x2e61ab86210c5a 0x37e0f4808d02f1 0x6a2072c6671609) (w 0x222c62f885d0172 0x103423e40b9801a 0x2df423d40e988f6 0x6a61b7888e81d7)))) (q (q (q (w 0x1a404386ed0f3d 0x1e7a12cc39d073e 0x966043825903be 0x60c1abc33f1979) (w 0x2e4447825903c6 0x222c256839b1972 0x331443d4553801a 0x132c24083b50076)) (q (w 0xe6c65c81e30aa6 0x154e006888b095a 0xda4423833d1975 0x11f444783b510f6) (w 0x222c05c8cad1972 0x32f2376c39b001a 0x11f45b286ed060a 0x2e4656888f1972))) (q (q (w 0x18746398cbc8ddb 0xe8462587310d7a 0x21cc09781dd073e 0x1ef444786ed08ba) (w 0x222c05c8cad0aa6 0x1bb643b885d001a 0x20bc65e8c7311d5 0x1af40ee816500fe)) (q (w 0x21cc0978c4b0e62 0x154c3de86ed093e 0x223c1d0839f0736 0x222c05c8cad10ee) (w 0x32b40c3885d001a 0x77463945538172 0x1d1e0ee853a8ddb 0x30aa475c2c90731))))) (q (q (q (q (w 0x275e2c3882f0682 0x1e22533c8851941 0x185a580c72f0f1e 0x1e225bec8930cde) (w 0x1872576c62315da 0x154c1ab8c6f895e 0x3444580b9111e 0x150c0d38c9486af)) (q (w 0x194a0d3c6790a96 0x128c6434c9f86fe 0x2c0430b83a1073e 0x69a580c4fb0cf2) (w 0x69e58084a914ce 0x223a580c4e50901 0x1ef462f80b9034e 0x222c42e855306ae))) (q (q (w 0x222c2a98b7d001a 0x222c2a984a9001a 0x19bc3a4400d801a 0x124c03184948173) (w 0x6fe0df8496834f 0x5541abc3c90931 0x19be27580210aa7 0x69a5bec9b1108d)) (q (w 0x251a62fc45d093e 0xe8c1d082dd15da 0xcf44f74aed89f6 0x161c4178aed108e) (w 0x127c4e24aed98be 0x2174576888f190f 0x109c0104aed801a 0xa1c22e83589943)))) (q (q (q (w 0x26c4423855f0442 0x177432987910df2 0xdfc3118c390b7a 0x19b433c889310ee) (w 0x27c42a888851006 0x914417858d10f6 0x321c447822f0496 0x32b60aa849a8497)) (q (w 0x128c658c6790c2d 0x127c0df8c5e9973 0xf3412585770c12 0x3442e8aed10fe) (w 0x92e2dc8226837f 0x1cbc3c7878918ed 0xe841cf83df0a06 0x2bb633c88768b73))) (q (q (w 0x274430b88930b72 0x31de0df887310ba 0xb7465dc37f0621 0x1af43768847198b) (w 0x4bc39886190df2 0x12b443b87bd07be 0x21cc1d0839f0952 0x17246278bf69993)) (q (w 0x200c63981d90f3e 0x1cc435e812f110a 0xe84625872d0e22 0x18625fbc619073e) (w 0x1af45fb88770dda 0xe7c0978c4b0e62 0x332444988730742 0x172461c4bf7997e)))))))) (q (q (q (q (q (q (q (w 0xd04417858d10f6 0x31ce25788770c32 0x197c65fc6030789 0x33361bb8ccb8b92) (w 0x312c39886f90622 0xb7463987bd025e 0x33244498bf7108e 0x2fde43983a1073e)) (q (w 0x21cc2dcc5b918e9 0x31dc42e81bf17ee 0x6fc63b8bf715da 0x12a443b4aed90ba) (w 0x31ce28d854297ef 0x31d62d485af076d 0x130c213844b0041 0x73263bc5470a9a))) (q (q (w 0x592664c1eb0282 0x7b46264ccf80f6 0x1af454d8c4d83a2 0xe841cf8c4b0e62) (w 0x33243de812f0a36 0x66428d80b506a6 0x12fc27284e90042 0x19e45fb801d110a)) (q (w 0x313463b4cc990ee 0x4bc62587310d7a 0x31361d08885073e 0x31343de81eb18ed) (w 0x21dc33c8cc9110a 0x6fc006887317ee 0x8c43494bf790ba 0x31e437787bc8d27)))) (q (q (q (w 0x77409781648ddf 0x8bc13883410f7a 0x20c2f985bd0ada 0xf84221879f05ae) (w 0x1af41d1839f0876 0x1bbc39687530e62 0x9c419e8cbc989b 0x16a42b6888f045e)) (q (w 0xe7c2f985f50b7a 0x26144494c778746 0x77c03d87bd13ae 0x2df24c2c2d70f3e) (w 0x9cc449822f0436 0x21ec1a089d704e2 0x1bb44ae49d78afe 0x846388c6d108e))) (q (q (w 0x1ec3cf844f0892 0x31dc4eb87bd025e 0x31341f18069130a 0x1d4c3a0857f10f6) (w 0x23e437c86bd0e22 0x20bc37787310e5a 0xe74442839f0b0e 0x21740df8873001a)) (q (w 0x16e45fb8aed10fe 0x21740df887317ee 0x17241228a96837f 0x1624417887f10f6) (w 0x224a1cec58f0b06 0x341cec39d1952 0x6a2376c1bf1116 0x2a40e68a0b0cd2))))) (q (q (q (q (w 0xdfc449894702aa 0x6a63cf887306ee 0xa9414582e304c1 0x1ec0d483990622) (w 0x1be435e81650b1e 0x3444187ff0e0e 0x6fc445885d0dda 0x222c1f387bd03ba)) (q (w 0x17ec62c41a9837e 0x1bbe1e4849a87cf 0x131e31884c70331 0xf34396c58310fd) (w 0x4944aec45d0936 0x222c37688730352 0x33020d4c00d037e 0x13c432584c70336))) (q (q (w 0x8433d85af003a 0x130c4a385270a52 0x22143de81dd0352 0x21740df888b001a) (w 0x6a637688730a5e 0x24a4c2c11312e9 0x132c29d81a10886 0xd9c42380ff125a)) (q (w 0x9e436d86a50d32 0x250c59886b10516 0x1dd437c86bf1242 0x26443bb876f0eda) (w 0x1c44187ff0c26 0x56c0c283e50022 0x1f74250845d06fe 0x21cc22e84a1130a)))) (q (q (q (w 0x117425089848127 0x24c0eb87dd01ff 0x14bc445867b0127 0x32020c2c89310e6) (w 0x6861d183a105ba 0x21cc0d4891f0309 0x61642e81bf0dda 0xf2407484bf0041)) (q (w 0x211c24c8119125a 0x188c3c481a109f6 0x128422e8149110a 0x6a6309876d1242) (w 0x120c0d48093111d 0x6fc445800d1672 0x12fc23d409390ba 0xe7443941a9898a))) (q (q (w 0x6fc445800d0126 0x314c4ae88728127 0x13ec3c4894684f3 0x1db40aa892104f2) (w 0x223c629861310e6 0x222c04987bd001a 0x330213cc85d037e 0x131c0cd87bd03ba)) (q (w 0x222c3168893003a 0xf962788648873b 0x221426185270042 0xb5c22480ac8987) (w 0x7dc2c7882f0106 0x9f41a980b5039a 0x104c0cc802102aa 0x22143248647097e)))))) (q (q (q (q (q (w 0xe74261852f003a 0x21740c2809304f2 0x64c00681bf1116 0x614049800d073a) (w 0x322413c885d037e 0x6fc44580930f7a 0x314c3de409390ba 0x139c2638648815b)) (q (w 0x21dc006801d0cee 0x103c65041858126 0x19dc322854d0a8e 0x6a423d8b8d0c0a) (w 0x22140f884ab0226 0x21dc0c284ef001a 0x6fc44580ad0126 0x2d40e640ad90ba))) (q (q (w 0x664010815506a6 0x12fc337853f09d6 0x325a0c2c01d0a2e 0x22140c2801d098e) (w 0x2b424e8872830b 0x21da0d4c09310ee 0x18140d342798cee 0xe7413c899e873b)) (q (w 0x2b443981850352 0x145c006809310ee 0x2b4439809310ee 0xf341228a04815b) (w 0x6a62c1887f030b 0x163c417858910f6 0x31f213ccc5310e6 0x52443986130f0a)))) (q (q (q (w 0x44c50c439d824a 0x328a261c17b0232 0xe761ce84c3010a 0x12ac13c87bd03d6) (w 0x2b444782790f7a 0x217400681bf1116 0x2172006c09310ee 0x12ac3de40939916)) (q (w 0x2d1c23d40938126 0x21cc3bb845d0d7a 0x1e7c03d8c530c26 0x7ac3de81d103da) (w 0x2532056c85d0126 0x224c0dfc6231256 0x13ec33b8671111e 0x299a13cc5450a9a))) (q (q (w 0x1dd430944c38042 0x9e45b78c4e898b 0x112c22284c2898f 0x16a4322854d0c5e) (w 0x130a29fc8850cee 0x151c22584450a22 0x2b9a323c8850a9a 0xe741128b65021a)) (q (w 0x9e42f3855f0aba 0x14fc44786471006 0x217405684c70f7a 0x3b2056cc610126) (w 0x4fc08282eb08ca 0x14fe230847a898f 0x139c056c0ad1909 0x3262056c0ad195e))))) (q (q (q (q (w 0x16a45d946478042 0x111444284c28cdf 0x191e44286468987 0x15821abc14906ad) (w 0x74c0b046998aa2 0x112c27682788d63 0x143424388728d7f 0x1db426488f909f6)) (q (w 0xe7c0d086130c42 0x130c22f800d0742 0x79c35f84e904f2 0x217404980ad108e) (w 0x109c21486628127 0x211c0498c8c84f3 0x19e44454093815a 0x24c44586170126))) (q (q (w 0x130e0978cc4815b 0xd043de812f1975 0x1bb623181a68d7f 0x24c44584a90159) (w 0x2b637c8bd88127 0x32f23c2c9370cad 0x185c339888f0e7a 0x16e430c492d895a)) (q (w 0x251e42e809310ee 0x113c4aec09901a5 0x14ac2918647130b 0xb5c13688ef15b2) (w 0x1ec3ee879f1416 0x59407780f700d2 0x1afc44981dd18e2 0xc441178377128e)))) (q (q (q (w 0x263442382dd14be 0x341d08803073e 0x1af437c812f0b72 0x24b43de8c790e62) (w 0x16e642e809310ee 0x16e4417807f14b5 0x31e409787310d7a 0x21dc49687bd10ba)) (q (w 0x27c443945b98126 0xd0c4f746bf8b72 0x251e2dc8873125a 0xdbc16386a70201) (w 0x1af41b0839902ce 0x1c44187ff0e0e 0x319c43f40078022 0xdfc3c885870ca6))) (q (q (w 0x224c339888f0c46 0x1afc4a38c030cda 0x16e4049887704aa 0x1c42e892d0f7a) (w 0xdfc0ee894705ea 0x19cc336888f1126 0x95404988770d7e 0x217449687bd00fe)) (q (w 0xcf465e888e800f 0x21cc4f889ef0ce6 0x1e003882f0b72 0x1c0ad82db191d) (w 0x1c0ad8c8e8023 0x1c309888a8b73 0x220c3ff82608d7f 0x1f741af8b3104c3))))))) (q (q (q (q (q (q (w 0xdfc1cc828b196e 0x24c43b81dd10ba 0x19a45c048838c0e 0x331c27d88831126) (w 0x324432584cb0a6e 0x163c0ee88851006 0x1c445809310ee 0x2540d548838c0e)) (q (w 0x1f74663879f1416 0x223c3b3836f0c7a 0x1dd438389431106 0x442dc86bf0eee) (w 0x77400683a30742 0x21dc49088fb1646 0x1c4458c7f0126 0xe6c1758b0e8023))) (q (q (w 0x11740068b230022 0x1c642888a8023 0x1c44581a90747 0x1c4458ca30022) (w 0x1c445885d1912 0x6a61b4888e8023 0xd9c3ee84f51925 0x6843108369111e)) (q (w 0x1c4458011108e 0x174c2f6401190ba 0x1c2c4888a8343 0x157c10d8cc28b73) (w 0x160c417887f0aa2 0x16e443d85a90b1e 0x13d43ee80071116 0x1e7a0d4c1a90c7b)))) (q (q (q (w 0xe741cd46bf8886 0x1284003888b076a 0x1ef455f800d098e 0x5140bd439d8022) (w 0xeda263c0110f7a 0x3a41ce84c70076 0x12841cec45d157e 0x121c29b887303a2)) (q (w 0x24c43b83a1073e 0x131e00887bd0232 0x443de81190739 0x440f487bc873b) (w 0xe740e8853b0d7e 0x1dd44a1809310ee 0xe76003888b0c26 0x443de81e31929))) (q (q (w 0xe6c230868e8d7f 0x71c0bd805704b2 0x21cc63e81250d7e 0x24c43b800d073a) (w 0x13ec00887bd0232 0x23e43ba8943098e 0x1c44586130eda 0x222c02b8caa873b)) (q (w 0x15e00887bd000e 0x15c1cd82591955 0x1afc09281c70d1e 0x1284234887318fa) (w 0x46426384fb073a 0x23e44a181a9108e 0x34309876d0eea 0x443de809310ee))))) (q (q (q (q (w 0x222c31e888f0996 0x22c1cd400d800e 0xf4c2494057810a 0x6a6122826e8127) (w 0x4642dc8ca510f5 0x222c65180110f7a 0x223c65e8011800e 0x464250896e84b3)) (q (w 0xb745f2864a873b 0x184c3b68011108e 0x3442e80071116 0x1e12c83a30b52) (w 0x1872006c46313f5 0x118c24a40118672 0xe8e3aa861284b3 0xca419582ed12f5))) (q (q (w 0x90c19a826f04e2 0x160c2c7887f105e 0x52c234c007110a 0x131e00380111116) (w 0x16c2b080390735 0xc9c195860b05de 0xcd4651439b800e 0x15c17783288b73)) (q (w 0x163c43f882f0486 0x52c31ec0070b06 0x1c008888b098e 0x1c008888b0b72) (w 0xce42dc888a898f 0x276235fc0070b73 0x182c0bf856101de 0xe4449f839b05b6)))) (q (q (q (w 0x122c1ef81251126 0x1ddc3b6869511f2 0x1c1d0839f0c26 0xe6e26388730d7e) (w 0x1c2818adf1125 0xe7c1cd88470c56 0x21dc26388730742 0x1afc2e389288737)) (q (w 0x131e1cd84c710e6 0x7ac0be81131919 0xbfa1cdc6bf0736 0x211c17385c78232) (w 0xe6e35f80070736 0xe6c09e80571945 0x9ba02bc007098e 0x1874445439b8486))) (q (q (w 0xcb202bc6bf00ae 0x50c00344c78722 0x18f631e84688eab 0x1d5402b846902ee) (w 0x11a633b895a82ef 0x18b42d486690c89 0x5dc256888a8c8b 0x172406d405780ae)) (q (w 0x1c27d85031126 0xe841cf887f0c56 0x12b430d40db8afa 0x186e2b7888a82ef) (w 0x36e02b887b01b6 0xcd4445858b105d 0x1c06d862b8672 0x1a06dc05710f6)))))) (q (q (w 0x15c642462b8c56 0x1e7e03283d28eab 0x18ac3aa80cd1115 0x36c439805710f6) (w 0x1c19c8c6e80af 0x222a02bc05710ee 0x11e202bc0570eaa 0x19ac48e40cd89ce)) (q (w 0x90c19440db89ce 0x1d5608c83008c57 0x10e01d804302fd 0x1f7602d805d1831) (w 0x16e42b7863d1115 0xa3440045b9800e 0x15c40180070b72 0x2bc6bf0c36)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1491011),(6,120411020517526),(8,136903694672025),(9,163423802475829895813851561988),(13,1053962173398220933),(16,1053962173398220935),(18,1053962173398220947),(19,702641815212294172),(26,515044718053547161499015979150),(33,7969880750134456926341),(43,1253443),(55,1121523314164293729),(59,9187550532427432124542),(73,69521425955105635693084806),(86,1400689310483333182),(92,17114800353),(102,1139534415280095428),(109,140204713017569),(111,6789163011584847675537),(114,1148557009912316094),(116,118761350340756),(117,76170591758970140002320532),(127,139102650605721),(156,212945636025510543657585917956),(180,136903627563161),(183,138549740404837),(187,140754199969945),(194,1040457422433755271),(201,140754468946077),(208,1153051260871901359),(209,125354794885148),(210,828762948898160788),(211,999917878962176135),(212,8523224517304988532871),(219,972895731106570390),(223,572025880273731639),(263,42706561145897718828163458685402267673),(264,10773348923201055662084),(273,1031445275443626117),(275,810742502202318980),(276,1026915284316102788),(277,1026919682362613892),(278,1026919682631049348),(283,10847144907794660253702),(284,10847144912193109417990),(293,71637304344289428509073540),(295,819750800968704134),(296,1035923583082487942),(297,1035927981531652230),(299,93693780387184392930508809),(300,999919528296767638),(304,20251647521559262446026768),(306,7674552683927042113669),(316,1153061706366836926),(328,130307430326404),(338,1396146124343336982),(347,16711491737),(355,14905446625006944854050),(377,1121518367436062870),(389,140204713132252),(395,215426352397781691466688806934),(396,8191349768708831756430),(397,140754199961781),(400,125358687567913),(427,8191327264457945718919),(428,124258908332187),(442,307041168417050620870764281884),(455,77380661434325732129390767),(461,8523224525001905701000),(462,120960708944025),(465,544988887534665760),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(471,1459221259950268420),(475,125358017388676),(482,1148554810150936802),(487,126458200178887),(488,122060287959190),(489,126457663250566),(490,126458200121478),(494,1396172513025081391),(495,12618144956902162448454),(498,140754468946125),(499,554009278781251606),(500,140204713123997),(501,15053020595190753755202),(503,923326993851793540),(505,932334193106534532),(508,986377388634980484),(509,119860593524899),(514,6789194545579271790725),(557,1751949738842415122),(564,139103590686940),(603,139102919516317),(609,11437553330685045284889),(610,3506297),(611,1148518522240155798),(645,11437445226701466550279),(655,77078171589914098054824056),(662,9371954918370892693659),(671,120960775782547),(681,999917878962151559),(695,16711614617),(722,28317776302989068642130713059196548773031746617348),(723,8781474434586324025489),(733,1135037413527748780),(738,1648378493358686254),(739,101167217918105),(749,1144045712428351662),(756,1441221703438303264),(760,9445795929612170174575),(763,125355600846888),(768,1878068121400131634),(786,4746640985561912119879232652591255),(789,8523224525002509721750),(796,1144052860663316666),(802,140204712960220),(803,119860593524803),(812,1157563659545428159),(823,140754468774075),(830,14351864145614343290884),(831,138553766936617),(832,14499438098204019703812),(833,1396149973036736550),(834,16711606425),(835,14647012050793696116740),(836,14352044302795457003554),(837,14942159955973048942596),(838,15089733908562725355524),(839,7748447747163028619411),(840,136901480063124),(841,38387195238940657773371433),(842,3547445),(843,9371909852130196578344),(844,127008962543780),(846,3350799),(847,3481873),(848,3547409),(851,3318037),(852,3350805),(853,3186967),(854,38387896215219308503482400),(855,3252503),(856,1261023840260243476),(859,10330415389651463372805),(861,3514649),(862,3547417),(864,3350817),(865,3252517),(866,7674638256168252850309),(868,3252519),(870,3350823),(871,76774980719648480066453646),(872,3547433),(873,14499618255385133416482),(874,14352044320389790793794),(875,14610298719827390726178),(876,101167352160413),(877,14905446625006743552034),(878,15089914065743839068194),(881,11252811141231138619396),(882,11252991316006586122306),(884,2531609),(886,999919528296767623),(887,8191322758109539254407),(889,3137847),(892,3547447),(893,12987079838376621506589),(894,129202415255684),(896,125354795573348),(899,3547457),(900,14794766178158820032578),(902,125354795573369),(903,1126024165750956215),(904,3481929),(905,3514697),(907,3318109),(908,14942340130748496445506),(909,140203706269883),(910,1801489334743490578),(911,1837518131762454546),(912,80273342496803),(913,80273342496875),(914,756685010740740136),(915,1026900988382969956),(916,139653278580777),(917,1017933926403367095),(918,15436030019),(919,3514711),(921,1724931989905834064),(924,1134987379439861884),(926,136903694655641),(927,1143994578694602878),(929,125354795540508),(931,1585320401323032601),(932,17181909217),(933,963850593599782998),(935,3416421),(936,3383655),(937,3481959),(938,828761849185206425),(939,1585320401456857105),(940,210015244607582),(943,819735405523927094),(946,1035908187637710950),(947,1860053722890649650),(948,684627416702812184),(949,1008886589873487968),(952,3121529),(953,3449113),(956,810728206269186100),(957,70730683699002957085638806),(958,1153060607593504984),(959,140754199961753),(960,3416445),(961,1585320401456799761),(962,38387453493361538668937248),(963,8633900483645847994530),(964,1720444885033271351),(975,126457663250599),(991,16912711733),(1006,65289927187904617560219783),(1007,1117012568181407864),(1024,7268841412844082880644),(1026,1040455772025577641),(1038,1724912745834758166),(1048,1031425481885687956),(1060,1153052361860325581),(1071,9408893443614701092999),(1082,138001058799764),(1084,8449437547607555735699),(1086,631420148985217471730276384918),(1088,1035926876180766772),(1091,1153061708178972848),(1092,983027757818548724375484547076),(1094,1116972980930379896),(1096,6789217068525546537093),(1098,139653278580857),(1134,1540287703718486098),(1135,1711437685778645084),(1136,9335178537559156260917),(1137,14093884498192760496183),(1138,2892057),(1139,29319919527889374464344072),(1140,855785096552554646),(1141,1441185968370745361),(1142,1720444885033271358),(1143,6383316631413488566420),(1144,1720444882952806462),(1145,1265563178176659478),(1146,28412966809682178847457288),(1147,108313439240333),(1148,3383639),(1149,3383607),(1150,18740379517029239962648584),(1151,18740379584583234373206036),(1152,37783433354953239219109920),(1153,923346236043640980),(1154,130857387319462),(1155,10330568524683647590420),(1156,125356540370998),(1157,1265563178176757782),(1158,1860056471401062422),(1159,12655038443398636167190),(1160,1013432525396541492),(1161,1540282755446104086),(1162,70730462401132714161053846),(1163,138003475005588),(1164,9445872506202152960148),(1165,1396149973036736534),(1166,1153061709319864540),(1167,17114521753),(1168,3383679),(1169,981885336094474395),(1170,1067452076055625780),(1171,136903694655657),(1172,8302007711854148894856),(1173,3137657),(1175,17181909145),(1176,140754603188444),(1177,29319919527919614859411478),(1178,38387896273767753061204000),(1179,1724931989905735712),(1180,833250051756556328),(1181,77380661348783180349800610),(1182,140204713124056),(1183,1148519072331612310),(1184,139103590695108),(1185,3514721),(1186,1720444884026638419),(1188,140754603188460),(1189,6863004042621361627236),(1190,1720444884831944759),(1191,3137857),(1192,140204712927452),(1193,2629943),(1194,84122639171612),(1195,8191061518541202309262),(1196,1387138925356941332),(1197,140754468774108),(1198,62871706577752443885592712),(1199,2891897),(1200,2150158270771006118241827568320546),(1201,1148549309102653602),(1202,12349513875),(1203,138550679355445),(1204,3088693),(1205,2531449),(1206,544965795038658580),(1208,115465033918152339079348286),(1209,7969700589106730533000),(1210,1139529467074683028),(1211,138548935098421),(1212,833250047327371304),(1213,1053947328648847525),(1214,3416373),(1215,833250050884157480),(1216,140754468577437),(1217,98966516506676),(1218,7563957791726800871560),(1219,7010591510958125162646),(1220,9408893424920318804130),(1221,140204713124024),(1222,140754199945385),(1223,101166412488840),(1224,66524614623264),(1225,68010047053911997807755400),(1226,1013428677844189334),(1227,1720444883154198590),(1228,950360688727212182),(1229,77380587521269540660576461),(1230,1148541614534819993),(1232,139104932782233),(1233,9224371956933029240979),(1234,115465033918152339079282710),(1235,101167352160404),(1236,1860016886029533206),(1237,125909249663140),(1238,8781681617762845589669),(1239,85772108537880),(1240,1396185707164639270),(1241,1139534965237235890),(1242,1121498015665127448),(1243,138548666081304),(1244,1396185707164614694),(1245,1144038015242321948),(1246,137454121574547),(1247,77682818980673498643841172),(1248,1017933926403367090),(1249,1157562003633438744),(1250,16980582616),(1251,118761685811348),(1252,85772107948056),(1253,274854729019115366590001463342),(1254,2576140874392781259207890914787391),(1255,990912325283455124),(1256,17114800344),(1257,3449175),(1258,3137879),(1260,1387199398496583700),(1261,3449161),(1262,1126024165750956179),(1263,1153061709319880926),(1264,38387896201690914952200230),(1265,1585320401457348633),(1266,9445804942310728138925),(1267,1261090910939324424),(1268,549711270910469350301679886478),(1269,140753461969069),(1270,1544788004811014176),(1271,16711868600),(1272,17181909207),(1273,1139547610896007344),(1274,7674638264415596716168),(1275,833265998501306502),(1276,1148555905367113890),(1278,26297162157928486757777430),(1279,16711950520),(1280,990879889489035411),(1281,117661570228391),(1282,127008962560166),(1283,8117346603139205333137),(1284,125356405588009),(1286,125356406538292),(1287,10330361346455935041553),(1288,1017933926738911410),(1289,7748194942241065255946334895439906),(1290,130857722839121),(1291,756690501184462857),(1292,12080873597),(1293,98967321616436),(1294,101167352160420),(1295,1017928977325973682),(1296,141303955308597),(1297,70730683680981960566825122),(1298,1720506462113882234),(1299,1148542163887808659),(1300,1157562005512503348),(1301,14610298737421724516418),(1302,139649252048997),(1303,139653278924926),(1304,141303955308668),(1305,42540427904077221004701742842340761734),(1306,9224371956933029675165),(1307,1148538865957093533),(1308,139103590695076),(1309,7674638254518985392264),(1310,77078356174455570743861416),(1311,1396161517908705302),(1312,101167217803315),(1313,2695449),(1314,8117288054694178070661),(1315,136901480063140),(1316,154485544845344),(1317,1126004372998078621),(1318,92368640614409),(1319,29319845686869884097691656),(1320,1121500773102297238),(1321,1139536614974136484),(1322,16980582584),(1323,1720444882952634419),(1324,124833028428544996094173222),(1325,1261061223655587848),(1326,12986944728738600034329),(1328,1540314091997552710),(1329,10330424401798990340103),(1330,8302007728900404797638),(1332,1153061709319880894),(1333,117661570228358),(1334,1153058407630561414),(1335,1396146124611698710),(1336,990878239617589388),(1337,990887036314615953),(1338,1261025489527668741),(1339,1013430327178879174),(1340,1855536379099578400),(1341,125909249327237),(1342,92369446740008),(1343,1544788004810915872),(1344,29319919505397767626555414),(1345,1540278906014556182),(1346,1261030437799796758),(1347,1855505588612702230),(1348,7674624745369370738828),(1349,972895730301067411),(1350,7748434238013413949587),(1351,945853788819996819),(1352,100615851262099),(1353,1153061709118447806),(1354,896317493198864519),(1355,130857387729062),(1356,65288783476258500376731781),(1357,9445746397715736682656),(1358,9445746394417134698656),(1359,9445746394417134690464),(1360,77379554463061318959366301),(1361,1040455769877504071),(1362,7969822190145161576581),(1363,140204713033950),(1364,1040432681274720431),(1365,123709958054038),(1366,101167217582213),(1367,990894733097410708),(1368,140754468946149),(1369,127008760733831),(1370,8191210148874247389319),(1371,972892981387763865),(1372,1153061708313157822),(1373,124806919266468),(1374,1022418282630906004),(1375,118210654806169),(1376,6789226075723526119559),(1377,8523224525002509566087),(1378,727939573918184966781059522583),(1379,8449437547608159715461),(1380,828762948898250902),(1381,4685968442362444513312),(1382,8301827554674377588872),(1383,1139534415280095380),(1384,130857387729094),(1385,972892978166177925),(1386,1720444885033402430),(1387,138550680191030),(1388,9445881505702812680354),(1389,126454307201126),(1390,138553901416550),(1392,77380661348778229326250146),(1393,125355601207437),(1394,9445746397716005191887),(1395,544758905958277532876113232004),(1396,125356406153268),(1397,138553766936697),(1399,1071983720075288745),(1400,1148544913740587177),(1401,1148544913941913769),(1402,140754468831389),(1403,1585388571379613728),(1404,115461677079162465094197310),(1405,1720444882952609847),(1406,1153061709319880919),(1407,101167217918085),(1408,1013428677173084308),(1409,968389381894357087),(1410,1153061709319749822),(1411,119988322814686348131360772),(1412,140754199945369),(1413,10330320812410021150725),(1414,1126004372998103197),(1416,968371786755506323),(1417,118209647976595),(1418,1139547610023657656),(1419,1396149973036482579),(1420,1396149973036507155),(1421,130307430326437),(1422,1153061709319692478),(1423,1396161518378606614),(1424,140754468700347),(1426,990910679371653277),(1427,1139529467074879645),(1428,9445881522749270073549),(1429,990910679371653253),(1430,1117015317564457080),(1431,1002751380351690879196421210116),(1432,14094708658021262041135),(1433,1144034165945630846),(1434,13023973324872827199510),(1435,8412706204990445977757),(1437,972895730905170070),(1438,9150580475938179620984),(1439,136349911851128),(1440,1117010915222388856),(1441,1720444884831576111),(1442,1720444882952527919),(1444,9150400304462475493524),(1445,972895731106496695),(1446,945896811412547758550583722030),(1447,756688860172288040),(1448,1153061709319749815),(1449,1153061707843240112),(1450,119687567288490562035482690),(1451,1382790497486574173689316830798016512346079236),(1452,9445872497403442266260),(1453,210015244501051),(1454,1153061707843354814),(1455,120960709066900),(1456,115465402853049207104331808),(1457,163423802475829896913564516356),(1458,108312969494662),(1459,1139548160517742812),(1460,1148555359436914878),(1461,120960708673605),(1462,1391629878721429524),(1464,140203236311206),(1465,990910128676315293),(1466,1720480069539807326),(1467,968378385771675814),(1468,14093884496543492988990),(1469,1720444884026376251),(1471,1153061709319749839),(1473,932341890627543180),(1474,127008023109777),(1475,995374690807808016),(1476,17114833116),(1477,1837529677708247086),(1478,1139534415279980692),(1479,1589788262325731336),(1480,1441221702968533024),(1481,127008761110703),(1482,17114833069),(1483,1116981228810993680),(1484,1148548762098712766),(1485,136354743648297),(1486,1153060609606852828),(1487,1945624866200469566),(1488,519972560299795235629690440237427221430306),(1489,1589840494832894014),(1490,9335169515514481582200),(1491,139104060407995),(1492,4685896363326990188566),(1493,1720506457818873950),(1494,77380587561806885377589410),(1495,1026939476390346884),(1496,1026939476390617235),(1498,136903627563189),(1499,140754468946093),(1500,77380587633866126401061026),(1501,125356539822121),(1502,70730204155725630730969234),(1503,8634103167071704154309),(1504,70730573144656898392965268),(1505,140204713124076),(1506,17114800343),(1507,1148554809681100897),(1508,9445881514501657575622),(1509,9445881505701806047394),(1510,122408425186410819356295234),(1511,119688342092277903713206338),(1512,127008023109798),(1513,136903963369620),(1514,9408965499558397796542),(1515,12986944727638081798161),(1517,12987070831177568092189),(1518,999917328870326343),(1519,29319919473846178935898120),(1520,99515802632220),(1521,564555368375268550273622294676),(1523,7342619381939397771396),(1524,1265581320588156950),(1525,8523413684433464918150),(1526,15436906723),(1527,972892981387763859),(1528,1144052860663341242),(1529,968389929234120836),(1530,1720444885033402462),(1532,8117490718327281189009),(1533,140754603188429),(1534,936844940499099788),(1535,140754603163823),(1536,101167217918109),(1537,8412530502476195242009),(1538,6493974569610130817159),(1539,116010624778388),(1540,8412665656650008526989),(1541,995403831692378276),(1542,1540298698834763798),(1543,544988887534764064),(1544,8412548563055132721192),(1545,544988887400448032),(1546,131404995559591),(1547,65288783381669163501232261),(1549,8486475169637499846790),(1550,126455112474664),(1551,7969822190145161560199),(1552,8449491592453157060756),(1553,120960977502356),(1554,125909249466541),(1555,1121527164602957921),(1556,129757876101284),(1557,17114800312),(1558,55616491367525793297211525),(1559,129757876101316),(1560,824251100920053800),(1561,972895730301067399),(1562,815243901531111464),(1563,1035923583082487959),(1564,1121527164602982497),(1565,465523892125557326400555437714272176775172),(1566,123709823836308),(1567,140754468831457),(1568,29319919527921814218211350),(1569,4612122917624860639254),(1570,572024231006421054),(1571,572025880273862718),(1572,170428463505443),(1573,12617964804669589348377),(1576,9445881514501254799550),(1578,3088695),(1579,2547833),(1581,544969643463712790),(1582,1126026915805282482),(1583,136904097587335),(1585,120960776290437),(1586,1153061707440578750),(1588,8117513249521168187526),(1589,12655038445049581330454),(1591,136904298659993),(1592,1261061223655587860),(1593,9445746396616225063119),(1594,139104127328388),(1597,1153061707239112879),(1599,3375225),(1601,1013430876531761305),(1602,15301812291),(1603,16980582615),(1606,10469531701),(1611,139104999973084),(1613,9335065933273747423377),(1614,544983389171138582),(1615,1720444884832075831),(1617,11275280451),(1619,1153061709118496990),(1622,999917328870719623),(1624,16711950552),(1625,8744788136213368578196),(1626,140754602811582),(1627,139105000063133),(1628,16711950551),(1629,1396185707164614678),(1631,1148555910400819431),(1634,1396185707164639254),(1637,1153061709051388094),(1638,1153061709051387967),(1639,1261025489527685137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730338,get4 s2730338 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730338 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc02146c5dd0abd 0x2dfa2dcc21b020a 0xa64113461b8a32 0x15c29784b08c7b) (w 0x1c121872c8d7f 0x7340f38c8c90bb 0x15dc2178a6b00be 0x182c2c1887f0aea)) (q (w 0x217427d8007065a 0x21762d6855e80bf 0x160c43f887b8aa2 0xe341c38287042e) (w 0x21dc2c7882f00be 0x1c44288030d7e 0x122c09284870c22 0xe84309876d11f2))) (q (q (w 0x17e6428873073e 0xb9c194832f1945 0x494003805f108e 0x17c1218ca280bf) (w 0x32742c1887f000e 0x17e43983a1073e 0xa1c32386371379 0x157410b83b116ca)) (q (w 0x1c44288030abe 0xa1c39586468d7f 0x173435f85ad0b56 0x28142ba83c7079a) (w 0x117444288030aa2 0x20bc64280070486 0x17e02f872d0b1e 0x696197821b0349)))) (q (q (q (w 0xc4a323c4750ac1 0xe2c58646bf9226 0xb44143872b93f2 0xf345f9472d85aa) (w 0xbf2401c499092a 0x89a441c21b05d2 0x19cc4ad4885808a 0x251e2a88804925b)) (q (w 0x1da24b7cba7050d 0x1f2c00d8021004a 0x275e1a98198933f 0x23ec09789130621) (w 0x5044b949fb91f2 0x297e4eb81c69417 0x299e1bf85031349 0x1b6256fc3690fed))) (q (q (w 0xdbc3e946d98666 0x2952576c8230db2 0x2b1a576caed0666 0x51c09e8721022a) (w 0x54c3904b0d85ce 0x2c8e199856e961f 0x224259cc14b092d 0x90439048918242)) (q (w 0x6942dc8329022a 0x2642586c2e7161a 0x15f44094b4786ee 0xb9c0a183290486) (w 0x207c1978b0d101e 0x4543904b0d95da 0x2fb450f4b6f820a 0x7e4109821b050e))))) (q (q (q (q (w 0x2b2407182fd1032 0xb9c194824311d2 0x2bfc39040e3865e 0xb9c194824101c6) (w 0xdc13740e3865e 0xcbc1918b0f0432 0x1aec262403781ba 0x74c262c1610647)) (q (w 0x184390811b0fa6 0x49406e8037064a 0x2bb440f82e701c6 0x3bc58687b3065e) (w 0x8ec1c6832a806f 0x6942c4880e81c7 0xde576881f006e 0x1fca0d2c249152d))) (q (q (w 0x207c01b8a978b1e 0x7d4068403795da 0x251424441f588a2 0x2bb662b89b8928b) (w 0xcfc19d8a97103d 0x2c3e2d48c28961b 0x203c4098b7d8436 0x2a5c5bfc5890b06)) (q (w 0xddc28a8b049703 0x7f44dc8c49104e 0x1834180451583fe 0x24a60928928974f) (w 0x2140f58b6f02f9 0x207a494c1251252 0x207c54b8b1516fe 0x943904b15962a)))) (q (q (q (w 0x2c525b7c01b0042 0x2e0440f4b0d961a 0x2c3658684af162b 0x19ac40f8aed104d) (w 0x1fec0ff81fd0cea 0x4bc4034aed806e 0x7fc0fe85150626 0x2c343d98aed18ae)) (q (w 0x1d2228ac0370ff6 0x145628a881f15da 0x294a576c12f0625 0x27c44034b0d8442) (w 0x1bdc35d8a8496ff 0x7745bf812f0626 0x7f430c833f0f66 0x202c01b87fb03fe))) (q (q (w 0x14564c687f30a2a 0xc4a1a4c2550691 0x17245344b7f98ae 0x2ece309881e9703) (w 0x2f660ff81fd1371 0x241228ac5151629 0x19cc5d942b38566 0x7f44dc88fb0eda)) (q (w 0xdc3fd851503fe 0x145628a8669104e 0x2c5619e85870fe5 0x26e41bf86f30ca5) (w 0x1fec0ff81fd0c46 0x2f9628a8823006e 0x16f45f285c9104d 0x300c58a88131872)))))) (q (q (q (q (q (w 0x1fcc3d98cb91016 0x1874241833d067e 0xee45814b15893e 0x14842938b6e9607) (w 0x19e43a44be59032 0x7fc0fe8aec97e7 0x188c281865095db 0x306619f856e97ef)) (q (w 0x1fcc626c66d1319 0x594533807f104e 0x1be435d872f0f22 0x4bc57681dd0dee) (w 0x2fcc4058c190f66 0xdc3fd8b15100e 0x110c26a853a962b 0x37c0f187970fa6))) (q (q (w 0x61c3474c4f82f2 0x135439087d308c2 0x313c29d808b010a 0x37c3cb81df0886) (w 0x4943ba89430676 0x184c3bb86f90626 0x2c5440f85151046 0x7fc0fe80370ff6)) (q (w 0x2bb43d98119152e 0x207c30987770df2 0x313e01b87fb162a 0x7f419d892916fd) (w 0x1fec58a881f03fe 0x313c40584ab006e 0x2dfe58a8bb29253 0x2d763388b5d1025)))) (q (q (q (w 0x209c1bb85850a3a 0x1ddc37c8bd91892 0x207c49487f316fe 0x202c01b87fb162a) (w 0x315c5764929989e 0x2c5440f89290f66 0x15b2494c0370ff6 0x2a4c2de860517ba)) (q (w 0x14a410081fd0cc6 0x201c2948b5d0ce2 0x16b44fc4a939252 0x180c10d823f0abe) (w 0x180c1078575152e 0x7e42e486650cc6 0x201c29485151046 0xddc549880b1252))) (q (q (w 0x7f418981251892 0x1be45ec882703fe 0xdc3fd8b15103e 0x1ecc3bb876d0ea2) (w 0x2c542c1881e841f 0x145410788128a2b 0x83e58a881f0c26 0x1be45ec891f104d)) (q (w 0x2c5440f86130eee 0x201c10780370ff6 0x110c29d40379252 0x1456092849a841f) (w 0x15d43a8c42f14d5 0x24a601b8ade923f 0x206427984e116dd 0x2b7e2e483c49527))))) (q (q (q (q (w 0x2b7a58ac3370c39 0x25a417b4b5d8aa2 0x1fdc0fd81ff0c26 0xcdc30c4969806e) (w 0x2f6633a874896ff 0x1f4a5eec9291046 0x31261b3864909ea 0x13d45338931104d)) (q (w 0x1e4463880f70fa6 0x1bdc37c86bb0e5e 0xdc3fb8aed025e 0x30ba627c9291046) (w 0x24b42d48c5388e2 0x161c407881318b3 0x1fec19b87f30b1a 0x24bc30b87b3189e))) (q (q (w 0x202c49488230c32 0xee41ef4bdd97ba 0x208c3398bdc989f 0x31243fb4bdd9252) (w 0x209c3168c49806e 0x1fdc49488231362 0x209a630c1fd006e 0x7f463089b10cd2)) (q (w 0xdc3fb89291046 0x319e5ee8bb298c3 0x2f7440f8c5718c1 0x16842ab880e98c3) (w 0x11fc326895b075a 0x31243e9860509ea 0x1fdc10081fb06ce 0x3bc4948823006e)))) (q (q (q (w 0x1dbc34a874f05ee 0x7ec0ff8c670eee 0x1532633c0370fee 0x19dc4114c6d884e) (w 0x180263bcc671252 0x8040ff84570c4e 0xe5c09a89a498f3 0x3c0058539026b)) (q (w 0xffc26b4c7d8a06 0x320409a85369903 0x209c2818c7918fa 0x1aa4355873b0cd2) (w 0x250c1b380fd0d46 0x1db43ba88f91242 0x202c4b486130ede 0x146308c6718ee))) (q (q (w 0x24a4411800f0016 0xdc3fb8bdd103e 0x2e28189e2800b 0x54c409891515a1) (w 0x10441db87210b06 0x11fc1bb85bd007e 0x17e422a88f10ca2 0x24845ee881f1032)) (q (w 0x24a441184f50eda 0x1ddc37c8aed0ff6 0x188433b8c48801f 0x8040078601026b) (w 0x6bc0c381b50ede 0x24a441184f503ce 0x1f4c0ff861301de 0xdc3fb896901ee))))))) (q (q (q (q (q (q (w 0x3e0028bdd103e 0x204c3f983cb128d 0x1c842c1807f0042 0x59401f8411076e) (w 0x1d9c22a848508fe 0x1db41008819026a 0x1be457687fb0d7a 0x6bc0c58187036a)) (q (w 0x24a441184f503ce 0x7fc309877701de 0x1fdc4b480f70fa6 0x145ee881f006e) (w 0xe340e64135801e 0x1c8414381530156 0x7643cb8095012e 0x62400784fb026a))) (q (q (w 0x79c0da81af030e 0x2bb43fd800b1016 0x1f4c37c894309ea 0x3bc07b87770eea) (w 0x20640fc89690c26 0xdc3fb89291046 0x2ae5ee881f000a 0x2d8420d85f907bd)) (q (w 0xffc39a86d503f3 0x250c0ee85391902 0x1dd463c88f91242 0x184c07b876f0eda) (w 0x205c3ff850312d2 0x1401b87f71252 0x12160558bdd103e 0x7440ec8c9b0f2d)))) (q (q (q (w 0x202c007813509f6 0x208c05584cb090a 0x207a007c0051252 0x292a055cbdd12d6) (w 0x10ec29c413585da 0x1f4c27a830a890b 0x18b405582f701ee 0x7fc002800f104e)) (q (w 0x1fdc494882303f6 0x2a8c4a24005806e 0x90c1e9400f891a 0xda441140ab885a) (w 0x27c401b87f70ce6 0x2dba185c005100e 0xc2c5d946019032 0x52c18987fa8d53))) (q (q (w 0x201c0ff81fd024a 0x315c34146ab800a 0x1fdc185881f03fa 0xcd454b4735806e) (w 0x207c4b480ef02fa 0xd9c3e981e30616 0x1cd43fd80370fee 0x1458e88068e6b)) (q (w 0x28cc204864c8f2f 0xcb419a8065182a 0x18143038497064e 0x2f942d783e50c06) (w 0x1e5c413837f0ff6 0xddc00288071032 0x1440383d10e6a 0x1aae62b86aa8e6b))))) (q (q (q (q (w 0x1284185881f0e6a 0x256a39ac005100e 0xeb42ab479789ea 0x1dbc3a7845d08fe) (w 0x7ec4b4861301de 0x207c00288070402 0x203c32685a10616 0x1932100c4f50f2e)) (q (w 0x112c2fa45578b62 0x3dc4b4474f8b5e 0x1cd43d982010fa6 0xdc3fb830b103e) (w 0x207a100c9291046 0x208a355c30b0d56 0x1cd610089290cd2 0x1fec30083c7128d))) (q (q (w 0x2d7c4dc862f0762 0x7f427a85a90c96 0x19ec002880703fe 0x204c4078735104e) (w 0x3bc37c85830b12 0x1f4c0028807093a 0x1ddc34a82f701ee 0x8042c787f30d52)) (q (w 0x7ec0ff830b103e 0x28520fdc0370fee 0x12843d942018b7a 0x7ee002880703f6) (w 0x207a300c735104d 0xca2354c30b18fe 0x2a2c17784950156 0x1f74045872108ca)))) (q (q (q (w 0x26e43fd833502fe 0x7f435586a911f6 0x7ec002880703fe 0x10b4549847a8157) (w 0x11740fd8495092e 0x1fea0fdc005100e 0x23ec0fd89b902ae 0x1ecc07b87d30d52)) (q (w 0x7fc0fe80ef0156 0xdc3fb8005100e 0x1804185881f12d2 0x16185881f152e) (w 0xbca01bc0570f79 0x19a45c0405788ba 0x7ee19d85b88157 0x2ca20fec4df0ef9))) (q (q (w 0x46457341ff8c5a 0x7ee17581fa85e7 0x7fa185c4611761 0x10440d841ff8cce) (w 0x3d45974411881a 0x181465945b9800a 0x13d4324864d16b2 0x945de4601823e)) (q (w 0x181458d847e8d53 0x47c3248b590c9a 0x163c60e46ab89ea 0x1cd610682f68e43) (w 0x17d23bec66b13bd 0x183a3cbc5b105aa 0x103c32647b397da 0x23ec47c86be8f7b)))))) (q (q (q (q (q (w 0x1164094848a8fa7 0xb2c13086e28fbb 0xd3c1874261800a 0x4bc0b1430f869a) (w 0x1fce09484888dc7 0x1fde0a4813f0e7d 0x2f9a3fdc3bd0915 0x78c0cc47ff8242)) (q (w 0xc4a0ccc1cd039e 0x305a403c13105ca 0xedc23f4115822a 0x174c1e780669017) (w 0x175c2bc4067857a 0xf3e2eb8664857b 0x203e0a0813b0ed5 0x277a409cc6d0a8d))) (q (q (w 0x13bc32548178cce 0x112c27685489033 0x208e24e80cc903f 0x200a25ac4b50e39) (w 0x8c00b8517029e 0x189c28386508e3b 0xf9e1f38652904f 0x245622684470035)) (q (w 0x14da494c60908fd 0x284a4b4c53907fe 0x1433e496b800a 0x1a0600286808cfb) (w 0x1a1a346c0050d19 0x143454687800a 0x1b6e00286da8d17 0x1b5a36ec0050db9)))) (q (q (q (w 0x1434446d7800a 0x1b4e00286d28d13 0x4e2444c0051111 0x145d04139800a) (w 0x2586002896093c7 0xdd2163c005058d 0x145ab4375800a 0x4e00280129427)) (q (w 0x2c1a50ac00516c5 0x142d24a33800a 0x160028c3a8b4b 0x2582525c43b0be9) (w 0x12844504a93887a 0x12b43e04a978f9a 0x2a5e54b8ae7893e 0xfaa576c67316fd))) (q (q (w 0x1b2c11b4b0792d2 0x1c2439b4b1b8d16 0x1b6a58ecc810e6f 0x1a1c3ae4b298d16) (w 0xf7c21083bf0b8a 0x24141944b2f91ba 0x2d662a88aee96af 0x2d8e14d82930bdd)) (q (w 0x2dbe438881710dd 0x1daa5c0c5030cad 0x22b4012801b0042 0x2ec634683ea9743) (w 0x138e27b84e3133d 0x12525d9c1d717b5 0x6d25dec46502a2 0x1ef25edc1b30376))))) (q (q (q (q (w 0xe413547bd881a 0x8145114bdd84e2 0x200c1e984989447 0x2f961978a1c8933) (w 0x2f9e12283cd0aed 0x305628084fd1455 0x1e1a60bc2a70b89 0xcac19387878476)) (q (w 0x1e1c43e4c1d866e 0x262433247878656 0xb74097831090fb 0x312602e8a6a9877) (w 0x315e2ba80650ae5 0x32b2630c59d0b36 0x52c1944c67879a 0x317c22e809298db))) (q (q (w 0xc9461b83268127 0x31de1dc8578986f 0x123263cc12f0fa5 0xee45304c7d825e) (w 0x32dc3f54a61865a 0x17fc6254c8191a2 0x22142ae4c858626 0x4c424448858abe)) (q (w 0x322e0a38a6a9913 0x22b433c84510bd5 0x16742cc859b184e 0x23342c7883c991b) (w 0xa0c13f82d9191a 0x7740978ba884ff 0x31ac24642d98a06 0xdfc4c84ba98a06)))) (q (q (q (w 0xb042ba824310d6 0x166c61388cd04fe 0x2d1c3324c8d8b3a 0xb042cf8c8d11aa) (w 0x16742cd8c27119a 0x77c16b87a8968f 0x1ea6456827f168e 0xa0c45c894b0abd)) (q (w 0xa0e2ce8599050a 0xa162ce859b15dd 0x1ddc3b686f914b1 0x1bf252cc6131297) (w 0xc143f5811b0212 0x166c3be88d106de 0x97c13182450f52 0x29044dc46fd84fe))) (q (q (w 0x98c12f86fd11aa 0x1ddc37c827f045e 0x1df658f8c4a8dfb 0x23e43bb86f9025e) (w 0x1bf42ba4a418eda 0x1faa37ec59d0b36 0xda41b388d11032 0x1bf442a85990b3e)) (q (w 0x29aa37ec7a90c26 0x15cc131861d0946 0x1bf4466857518c2 0x9fc2ce83f70b36) (w 0x117441146fd8f52 0x139c22e8c628f53 0xa16142886a8fd7 0x15d237ec27f0dfa)))))))) (q (q (q (q (q (q (q (w 0x20662ce859b00ca 0x2962411c5290df9 0x13ec41188d506fe 0x16742ba822f0dfa) (w 0x187446648238b36 0x166c2ba82631046 0x1bf4247827f0b3a 0xfdc40c8a6b050a)) (q (w 0x166c2b9426384fe 0xa0a131c2630b3a 0x320213fc8550afa 0x16642cf836706d2) (w 0xfde1be8960850b 0x9fa37ec2e70649 0x9fe13188c3050a 0x215240cc5991785))) (q (q (w 0x23444c6882386d2 0x258240cc66d1032 0x20644664a59855a 0x19e45bf481984fe) (w 0x9fc25488cc95df 0x2f0e2bf88c2968f 0x31861ae83650db9 0xb9c142c28510a9)) (q (w 0x23c446e4c81864a 0x1bfc46ec8f91242 0xcdc64083770732 0x140c0ee82d910d6) (w 0x127c256889f0f96 0x230c1608b47115a 0x235413f88cd04c6 0x19e44564b479032)))) (q (q (q (w 0x27bc44f82d91903 0x21ac142833d0c3e 0x23545a382c1162a 0x206613f88cd1032) (w 0x1872646c1430651 0x20643e58c8f8682 0x9fe13f88cd168e 0x230a40cc45d113d)) (q (w 0x20f4131889f8b0e 0xdb44b0427f84fe 0xe62648c361168f 0x97c2af4c9383ba) (w 0x9fe13f859d0b32 0x230c13f857f1171 0x227c41e427f84c6 0x157a131c26304fe))) (q (q (w 0x17b213fc59d0b32 0x98e2cc859b04c6 0x31ac489881d0cad 0x1666281812f06fe) (w 0x98a64ac67304c5 0xcfc4114c998cda 0x326e64a88d10ade 0x12a44568c271785)) (q (w 0x2f0e30e859d0b36 0x12a44568c27113d 0xa0c41e859d0b36 0x234244fc61d1786) (w 0x227c42a8c9506d2 0x244c2b589e090ab 0x16642818c6b1752 0x300c44fc12f06fe))))) (q (q (q (q (w 0xccc19e886b107a 0x188c42a8c9b0f96 0x309c4618c9511a2 0x326446a859d0b36) (w 0x325446885551046 0x183c44f8818915b 0x167c19982f910d6 0x188c42a8c9b0f96)) (q (w 0x309c4618c9511a2 0x167464c88d50b36 0x208c45688b904fe 0x98c6408c9511a2) (w 0x11f408984f884c7 0x244c40e427f88f2 0x4bc2cdc789121e 0x31f22cfc37f0b3b))) (q (q (w 0x16fc32847cb8a06 0x12742a248198a0a 0x121a40ec4e90a2e 0x208e1de84570a0e) (w 0x1184177814d151d 0x98c2c788cc90ab 0xa0c142483d907a 0x1b434086e08507)) (q (w 0xa0a142c2cb00ea 0x20f413188cd0b12 0xa0e1bd8b7a84c7 0x1b86094812d0d19) (w 0x29aa41ec32f11d1 0x135452e486b80c6 0x13c0268c84915b 0x12c44ba48b9825e)))) (q (q (q (w 0x8dc36986c69187 0x23460ab8aaa919b 0x23561c0837b0db5 0x88a474c03b0901) (w 0x2045054913823a 0x297611783149417 0x6ba547c4cd1525 0x10fc29d4a938996)) (q (w 0x13445eb4aab89a2 0x2f5e09986869787 0x2fd2475c1df11d5 0xe440554c7d8842) (w 0x192c31086509903 0x32662b58314992b 0x29a62eb839314d1 0x44464dc331134d))) (q (q (w 0x32861988328993b 0x1d9a651c60b0659 0x9342bb435186a2 0x18845ba8326994b) (w 0x32861738ca096eb 0x16562cb85950ecd 0x2b423b3c62707d5 0xda44674ca98b92)) (q (w 0x32b62fd863e9957 0x15d201ec03d0c79 0x32be2a8863d8b92 0x1572659c6771099) (w 0x19dc4314cbd8c06 0x2c5e0988b169983 0x30ba661c5b7044d 0x24964278851124a)))))) (q (q (q (q (q (w 0x1dea143c263050d 0x98c49d477b84c6 0x25ee131897a9277 0x2b824c4c2631311) (w 0x98c00d4ae184c6 0x8613180208037 0x217a012c2630049 0x98c5d6485f84c6)) (q (w 0x2ee61318bb8975b 0x2efa5e0c2631781 0x98c3124bbf84c6 0x1cb6131872c8c4b) (w 0x24524b7c26312dd 0x98c354491584c6 0x30761318c1c8d53 0x288a43ec26310f9))) (q (q (w 0x98c3c34a2384c6 0xd46171835084c7 0x20444148caf1029 0x6c3bc4787840a) (w 0x33260a9832a998f 0x1d7a668c37d0db5 0x169a669c01b004a 0x169e12482d10b9a)) (q (w 0x1d9266ac0250e71 0x335e00d80250042 0x331a610c21b1841 0x217266cc0250042) (w 0x80c1804cdb842e 0x4940be4cdd840e 0x85c2d6856499bf 0x50c1c8826299c3)))) (q (q (q (w 0x6c012872484c7 0x33965ff8ae099c7 0xa1a63dc39318f5 0x297c0e64ce78726) (w 0x11a52fc141016a 0x8466a4047812a 0xd9436d4cd58036 0x7643ca4ce986ba)) (q (w 0x4cc1df848a99d7 0x33b60f385488917 0x1d7a1e7c393079d 0x1d7a677c0230032) (w 0x6240c38287013a 0x33be67781b5035e 0x33c60f181eb0fc5 0x1e560f181e90f29))) (q (q (w 0x1f5a679c36512c1 0xb4c1434cf583c6 0x6241434cf7859e 0x33e60da81af012e) (w 0xa1a5f2c21b17c9 0x232267dc38d070e 0x32744154cfd928e 0x9a64ec82d0fae)) (q (w 0x33fe00d80250042 0x34062e482d30bd9 0x334a671c02119c5 0xb9c3154cd38042) (w 0x2abe55782869a07 0x2c5c682c2a9046d 0x90c1924807900e 0x33261208cc89a0f))))) (q (q (q (q (w 0x34260a681530ed5 0x33be11f824519dd 0x19dc685c4450a91 0x81c31588149a1b) (w 0x2e742d48cbc9a1f 0x34464908c9e997b 0x344e0a9814d1119 0x9a68ac91f0aed)) (q (w 0x50c3dc4027829a 0x346633389309a2f 0xa1c1698c4904e1 0x241440282bb085e) (w 0xca4176860b0656 0x347610b8a529a37 0x223268fc07b0f55 0x15d2690c13b0282))) (q (q (w 0x13743ef4d238b9a 0x1cae39582869a4b 0x1f7a107c1df041d 0x15fc4624d278a36) (w 0x34ae28d8d0c9a53 0x2e72696c5230fbd 0xac40e64d2f8cee 0x2aec52982868563)) (q (w 0x9bc13982af1106 0x294e09d875e9107 0x34c632985bd0ae9 0x220e10d898f1105) (w 0x23b2699c2a1050d 0x84c1434d358702 0x34de17f830505d2 0x194a69cc13b0ef1)))) (q (q (q (w 0x15e44624d3b8556 0x292652481649a7b 0xeaa5e5cbcb15c1 0x220c51c808b010a) (w 0x3492441c21b03f6 0x14ac6964d2589da 0xa1c5118d229a5b 0x336269fc6030c62)) (q (w 0x346a6a0c4db09d6 0x1b40b14d438486 0x351e2de85789a8b 0x22326a4c5d514d5) (w 0x90c68a4d4b830e 0x307667d8c1c9a9b 0x2412529c14114a5 0x90c315832b0cb6))) (q (q (w 0x94e15782528cb7 0x353e0a681530e71 0x15326a8c4450fbd 0x54c6a64d538896) (w 0x355e0c581ac9aab 0x2ec26acc6c91829 0x351a1e0c3c30782 0x29ac2bd4d478772)) (q (w 0x33461bc8cd09ab7 0x34bc6aec6031471 0x85c3058a389abf 0x98e0a18263127e) (w 0x182c1768d23050d 0x23626b0ccfb065a 0x358e27d850316a2 0x29126b2c3371a85))))))) (q (q (q (q (q (q (w 0x294e529810f821e 0x152a6b3c6f91989 0x14ac6694d69895e 0x80c51c4d6b8a46) (w 0x2eae5d58c269adb 0x15cc11783b913f9 0x17644cf49fd8aea 0x10dc3674d6f850e)) (q (w 0x2c1221bc5d90866 0x1766316865f0866 0x283a32fc75117d5 0x8bc5024a0f83b6) (w 0x12e466c4b058772 0x157466185609ae3 0x35ce03085769987 0x35d641a858b114d))) (q (q (w 0x1fd42c58a391021 0x8b26bbc2030412 0x175c2ba4d798b52 0x35f62c587c49af7) (w 0x35fe427858b1055 0x35ea680c5b11a01 0x17d26bdc2871446 0xfec1434d818b5e)) (q (w 0x18c461385cd0b96 0x16bc2d886030c5e 0x17242e58b329b07 0x361e2d882869b0b) (w 0x180c3188b930c9a 0xe2c1434d898c92 0x27d616889f49b17 0x1f8a6c6c135050d)))) (q (q (q (w 0xa4c2af4d8f83a6 0x8bc6a34885910a 0x339e1c58ce69b23 0x364e2c685871169) (w 0x2542349c3bd0d25 0x2e4c1434d9589de 0x22a26cbc6030c62 0x33ec0e64d998b0e)) (q (w 0x36762c388509b37 0x6aa6cfc5871189 0x18845d54da1853a 0x13ec5a84bab8c06) (w 0x368e67d877a96a3 0x25826d2c68b19d1 0x36a620c8da78542 0x192c2db8cfb1b19))) (q (q (w 0x36ae2918ce29b1b 0x19226d6c71911a9 0x3942ec81ff1ae2 0x35c63168c9306ee) (w 0x2f7a035c06b02c9 0x335a6d7c1dd00fe 0x36ce2ec8db18a46 0x24426dac58d114d)) (q (w 0x19d42a68d6909d6 0x22326dbc1eb095e 0x12743f54db98102 0x340e1978d028fd7) (w 0x1d3a30dc66b0c35 0x79c40e466b8cee 0x20761048d6c8e9f 0x2492049c49f0125))))) (q (q (q (q (w 0xcdc32d49258c76 0x337666e8d368cb7 0x297a441c33b1105 0x175421b4a5f803a) (w 0xf061cf83c0886f 0x2dd2033c5cd00cd 0x244034b758c0e 0x98e19a8262900f)) (q (w 0x294a677c24319dd 0x1d644b54a5383ca 0x34de00a829092d7 0x183423f855b18d2) (w 0x13d417f86070c96 0x187a634c11f060a 0x1aaa6b6c6750952 0xfd452f46018c02))) (q (q (w 0x297e0818a008d57 0x294a033c2b900cd 0x79452242b98286 0x294e03f86e2948b) (w 0x1eda6ddc58d0f89 0xcfc1bb84fb13f6 0x18b461580ab194e 0xe4461b4dbd8cce)) (q (w 0xb9c1998667071e 0x30de2c38842871f 0x2ee2672cd6b19c9 0x161c4334dbf8716) (w 0x370e1108cfa9b83 0x1f1c6e2c57f0f89 0x37262c387c69b8f 0x192432686311b0d)))) (q (q (q (w 0x18c468e82869b0f 0x312a6e5cd8d0c06 0x1ec0b34dcd87b6 0x313c46c4dcf83b2) (w 0xcb2627caf1100a 0x14446934dd18c0e 0x374e63d8d869a4f 0x251c6a1842f10d5)) (q (w 0x163441f486b96b2 0x29a46df80aa9bab 0x22ea534c6690c5a 0x26a43594dbf8afe) (w 0x75c0ee87b09353 0x1e40ec8a489baf 0x37662bf88a89493 0x22d26edc5871191))) (q (q (w 0x15fc41b4ddd8b1a 0x9726f0c8391bbf 0x283c5cb425d858e 0x1cc426586bd036a) (w 0x22ea499c4891266 0xfec5704a0f9baa 0x199c4ef85cf0ba2 0x15fc3f349df89f6)) (q (w 0x15442ea83c4972f 0x37562238548878b 0x1522158c2b10d9d 0x1bfa6f1c1e71a4e) (w 0xf726f2cc9313f6 0x2b61bf85c1015a 0x143c42f8025198d 0x15fc427485f8a32)))))) (q (q (q (q (q (w 0x20d42c288a8998f 0x35f66be87b69bcf 0x26222fbc58f0bed 0x18b433480ab176e) (w 0x252c6c88656976f 0x248447c850307be 0x163c421494b8eda 0x252e1bf894a9bd3)) (q (w 0x20b26f5c58f1069 0x182c1934ded8b1e 0x2ac68089889bdf 0x27946bd4d018cd2) (w 0x15cc2918df199ee 0x2ac2e48ca70716 0x13226f9c62d0cd2 0x8245784197832e))) (q (q (w 0x160c45a4af19a02 0xcb41bb86569a03 0x15dc2bc860b0b7a 0xf7c24483b9024a) (w 0x37d628188f91242 0x221a6a1c3351a85 0x30a43348caf04be 0xcd4435425f8b52)) (q (w 0x16a4277864c90d7 0x160c45448878cee 0x37e62c188509bef 0x219a6fdc1530e7d) (w 0x1ff45344dfd8b06 0x38062c488a69bff 0x2052701cb21050d 0x3402702c8110afa)))) (q (q (q (w 0x18f44144d018b12 0x1f1231ec2050412 0x16244084e078b12 0x382e30186489c13) (w 0xf7a69cc1411a71 0x140c1ed83e114fe 0x38361eb853894ff 0x1af447c874d07be)) (q (w 0x140c53f81670d66 0x383e27a8d8894ff 0x1af40b38367142d 0x19445b089cc942f) (w 0x25a43ac89cd91e2 0x285c708c74d0f22 0x17e41d084571c1e 0x7742b38a0d14fe))) (q (q (w 0x17e47084a178a06 0x285c5174a7f8742 0x19cc5074a17976e 0x2f6446c4a17942e) (w 0x36d441a4e119166 0x384c2738d889c27 0x13d42d38d869c2b 0x22ba70bc7a30fc6)) (q (w 0x285c70a86730cee 0x1fd42c68810942f 0x36ec3db4a17942e 0x295250bca171c2b) (w 0x285c4368e198686 0x242e4858160942f 0x242a5b6cb6d05ed 0x2a32485c4590252))))) (q (q (q (q (w 0x23cc0b04a8d88c2 0x22ec5ec88a691e7 0x20fc5ec88349c37 0x316662c89c49c3b) (w 0x195c4b4843d1b59 0x248428188271b5e 0x59c35e874d0d66 0x285a6d6c1dd00fe)) (q (w 0x8046d74e1f98b2 0x221446c85031b5a 0x232c2a885a9176e 0x21b41b288211116) (w 0x2ede27384688403 0x387c1008dad915e 0x13c46714201942e 0x316441f4e1f89be))) (q (q (w 0x215a100ca170402 0x80650b820118b2 0x285c1008c590f99 0x42c23089748403) (w 0x38862e685f2942f 0xed453d80410901 0x2dd62818b749c47 0x2c29b8b511085)) (q (w 0x38965ba864896a3 0x2d4426589311086 0x24844a18161024a 0x1ddc3b687750d7a) (w 0xd2c2c7882d0c26 0xf7a5a8c2010c22 0xf640028e2788ae 0x1f52714c075087a)))) (q (q (q (w 0x7745a847d589ea 0x38ae2ea866496a3 0x248c0e44e2d8722 0x14dc09284fb064e) (w 0x1dd435e894302c2 0x330c11549238eee 0x2c414f801b0d52 0x7dc4f480c3018a)) (q (w 0x49429789231bde 0x13ec3bb86bd02c2 0x30e3ba89430a6e 0x3161c8836710b5) (w 0x368c0fbc5b10c95 0x81c10283288457 0x27a62c782009247 0x2c3eb80c50185))) (q (q (w 0x190c27884f509be 0x368c3ba89430996 0x1ddc35e8161024a 0x1fd4308834b0c26) (w 0x1fd4303822a8187 0x210c5ba822a9987 0x1db44908cc3127e 0x49406187f50c26)) (q (w 0x184c3bb86bd02c2 0x18445a8834b13d2 0x7741008ded0402 0xb0c20e89e28187) (w 0xddc1cc89970cae 0x25a426581f70ef6 0x140c5ba85370a72 0xd943e480370fa2))))))))) (q (q (q (q (q (q (q (q (w 0x13ec57b893096a3 0x1ec257bc62d194e 0x19a457b4b758326 0x2d463db8b5115ef) (w 0x11e465b8d8d0521 0xca44cc84b10c0e 0x6d408e8769049a 0x9ec04b84f51522)) (q (w 0x77c6d187b10f26 0x120c5a881d103ae 0x26663da852f0c22 0x115c478842114b1) (w 0x25a4244848d128a 0x1f42210c50316b6 0x1f2401b842115ee 0x25408e81b48843))) (q (q (w 0x1e4c3b484f514b3 0x77c0a9814d0f62 0x49421081d103ae 0x1ee41a583651332) (w 0x248447c87770e0e 0x184c3ba89430eda 0x256c2fb44218c22 0x30c21087ba9333)) (q (w 0xd9c3f140c38402 0x2bde27384f50843 0xc9c1bb825b0731 0xd2c57b86490c0e) (w 0x1af40b38707024a 0x96e30886130eee 0x20d46d185b1187d 0xd2c092892304b6)))) (q (q (q (w 0x19a4459425b8c22 0x19dc41a4af78cee 0x804061825b0b1e 0x2d462c7882a84b7) (w 0x5846f6820104b6 0x80430987770d7a 0xa5c55980c884b7 0xca4303860b0c96)) (q (w 0x368a064c24d0152 0x32439249239246 0x2a4404b81b5023a 0x32627387f51b46) (w 0x62c0de89150195 0x25408e8069035a 0x3240928c3102c6 0x74c27387990fae))) (q (q (w 0x30c4f4883503b2 0xd2c30987770d7a 0x96c0e882010c22 0x732064c2011bda) (w 0x6f628d81ad8162 0x73412dc42701a1 0x139c4cc49158162 0x32406187c30cee)) (q (w 0xd9c3f640c38402 0x346a100cb7f0193 0x23841218337131e 0x263e35e816700d2) (w 0x159c19b8d0f1a35 0x38b446c49998486 0x13ec28189990fbe 0x190c4c7874d0a6e))))) (q (q (q (q (w 0x120c09282010c82 0x77427884df0996 0x2dfc6b1420189ea 0x27a631d8a30931f) (w 0x31646c80c51c55 0x19044f487ed0fbe 0x14dc27d8503131e 0x8040b086bd0e9a)) (q (w 0x13d426f84f103ba 0x16c467d42018996 0x374431583371042 0x27a63038243024a) (w 0x1acc47c8921001d 0x2dfc46c81dd02c2 0x19244c7862d13d2 0x3e1218e0b0c9a))) (q (q (w 0x9ac5ee829b0459 0x8b414b8cfa845b 0x8242a8864b064a 0x26646aa86030c16) (w 0xa5e1218483066e 0x1a2c10685a91175 0x16c414382a119d2 0xb6c176864b05ee)) (q (w 0x222c465832d1ba2 0x17fc4ec420d9042 0x274c0508c4f053e 0x1954217878d0fbe) (w 0x188431788050aea 0xd9c32587ed0c06 0x236428185b119ee 0xddc1c88cfb070e)))) (q (q (q (w 0x494094812d041a 0x29fa094c8210486 0x140c244820d88ae 0x23e457888d913b3) (w 0x4a40b086b30d7a 0x159c100829703ba 0x13c43ef41298186 0x132c007420189be)) (q (w 0x3e4c781dd0a6e 0x120c4cc812518e1 0x13ec28180c4852f 0x190410085370fda) (w 0x37d2062c4cb09ea 0x90c2b388d9041a 0x7dc143420195e2 0x18b426383cf05da))) (q (q (w 0x80427d850311b2 0x7740b08125018a 0x250c00782971042 0x1b9c37586950d76) (w 0x3e06182430252 0x30c0078aed115d 0x3c5768856801f 0x16f44a2400f8186)) (q (w 0x1d042bc88f91242 0x140c54085390772 0x4a61b387da818b 0x13c466941f789ea) (w 0x2dbc2ea864909be 0x806438862d0c76 0x18b410083e51ad5 0x360c324420190e2)))))) (q (q (q (q (q (w 0x10ec26582d70bea 0x1e0c29c85370f3a 0x2eac0fb8648841b 0x77410687411242) (w 0x7de42282010a06 0x1acc35e88f913b1 0x218c33981f68403 0x3e061800f10da)) (q (w 0x36220fbc67516fd 0x7de27381f71042 0x33a40c4809d1a65 0x47434581af036a) (w 0x19dc0fb420d8052 0x7dc5ec886c83ef 0x33ca007c0c3001e 0x115c4788b610702))) (q (q (w 0x37d45ad89690bf2 0x250c3b689210a06 0x33fa0fbc6130eea 0x13d414bc4df09e2) (w 0x1f8c00587f087cb 0x3532263c4cb09ea 0x19066c48e0b003e 0xd9c3ba8943098e)) (q (w 0x1b9e57884830c26 0x77428184cb181d 0x1fe4426885b1b12 0x385a373caf10dce) (w 0x372c44a46eb901a 0x20a43f88d6104f6 0xe840fb498f8486 0x248428187591bea)))) (q (q (q (w 0x263a0fbc6130eda 0x1dd44a18367098e 0x7740fb8161024a 0x184c3bb86bd0486) (w 0x3744512857483ef 0x16c432586030c42 0x29143d1498f9ac2 0x34240b0811d03b2)) (q (w 0x131c3f1898f024a 0x1dd44a1876d1242 0x1af40fb880d0486 0x7dc57b86130eee) (w 0x27320fbc3670cd2 0x24846fa85f908ae 0x257c4b486130eda 0x213442d81dd0a06))) (q (q (w 0x19a40fb8853108e 0x29ea0fbc2430ace 0x1b9a263c551043a 0x7de061800f03ee) (w 0x16f42bc890514c1 0x17e4478865106ee 0x248447c85031bea 0x19dc27386408dcf)) (q (w 0xe9c40246418906 0x8541cd49cd8756 0x5344e6831d19f6 0x19dc6c4431d82a6) (w 0xb5c2288e2093b3 0x30a4f4c6771b0e 0x192a0fbc1f70c82 0xdac36d46418522))))) (q (q (q (q (w 0x101c1db4a2586be 0x29862788d6a948b 0x29fe27384691211 0x140c29c89691c51) (w 0x1db447c8869000e 0x7740b387751286 0x2a4630987770d7a 0x37cc6538a611c15)) (q (w 0x2a44438862d0cd2 0x7dc3fe8a7f10c6 0x2762007c0c3001e 0x3c27387bb0f6a) (w 0x276612186e683ef 0x1eec4ec8af10fa1 0x29863e186130eda 0x29fe30989d90ed9))) (q (q (w 0x3c06181f714c1 0x15ec305832483ef 0x23c41dc85bd06ee 0x2484244848d128a) (w 0x2bb43e6457b91f2 0x30c00787bb03ee 0x184c6b38776801f 0x31dc52040c3825e)) (q (w 0x24841f386130b7a 0x27a43cd41f7825e 0x7da530c7f91b9e 0x7de09788fb14ba) (w 0x31c442684e714c1 0x30c1bf81f70d66 0xe5c0b04a5d825e 0x1ddc37c86bd0622)))) (q (q (q (w 0x298609782dd0c26 0x31c442684e712a1 0x298442d8323025e 0x7dc63f4a5d94ba) (w 0x297652e800e94c3 0x1b1c22c85950da5 0xa3c1a682371636 0x1b8c154802d1172)) (q (w 0x1af447c8c3b0626 0x184c3bb876d0df2 0xc1c00382dd12da 0x36444a2402d825e) (w 0x1de2147c7cb0fa6 0x95c01647cb8216 0xb609782dd12da 0x1b8c0168a531055))) (q (q (w 0x184c3bb86f90d7a 0xb6007856714ba 0x27a212bc10b1401 0x1eac5ec882109ce) (w 0x58c03d802d17b2 0x33123e9c00f025e 0x1f4c4f4c6b311f6 0x9b23e9c00f025e)) (q (w 0x95c3b5824505ae 0x13d417b820b14b2 0x1bc43d187e312fa 0xb746628c710d62) (w 0x5840e8816300d2 0x4bc0b1807b025e 0x3c09787d313d2 0x1bc64a888d882c7))))))) (q (q (q (q (q (q (w 0x22ca3e9c4e717b2 0x31c43f188af07d2 0x23621f4c12f0d62 0x30ec4a8c3770156) (w 0x1f4c1f486b311f6 0x27a6007802d02c6 0x176429181ff1741 0x1766459866701ca)) (q (w 0x14ec1df840307c5 0x2584364843f046e 0x222427e85010dae 0x1b2411b80011172) (w 0x4bc18380070dae 0x100c05588d28807 0xc4c2b381dd06ca 0xde41bb82dd025e))) (q (q (w 0xddc2ec8c3b06fa 0x1c443a689e91876 0x1ae435e88fb11f2 0x1f4c12a83e90d66) (w 0x58e007802d02c6 0x4bc47c8921051d 0x1be45cf428f8a06 0xb8c145840287d3)) (q (w 0x23e40ee8311062a 0x1af43a686b90e22 0x31c435988fb054a 0xddc0554403825e) (w 0x216c3338d710806 0x1acc35d828f0e0a 0x214c5ec884d18e2 0x159c12a816310ae)))) (q (q (q (w 0x58e016800f025e 0x20fc37b86bb14a5 0x139c66286f08807 0x2542201c12f0806) (w 0x1acc47d8c3b198a 0x4bc20188af18e2 0x33141bb85d88807 0x4bc35988fb1876)) (q (w 0x18622ecc83514a6 0x23ec662863b1462 0x17640978c710d66 0xc1c1a184031ada) (w 0x100e0168163001e 0xb442b83071c31 0xb600781630806 0x267c0b1c3fd12c1))) (q (q (w 0xf2c28385090556 0x18bc57c894d0ca6 0x1f2418380070c42 0x1da464b822f06fe) (w 0x26c40998131041a 0x79c3e88257198a 0x1ed418380071b2a 0x13d41b2835d0f92)) (q (w 0x2532201c3670f62 0x188431687d10a06 0x1bc6478894a8bb3 0x1db4490837f0a06) (w 0x1c4433487d08e23 0x24843e185d90c92 0x13d43e686130eda 0x248420183670f62))))) (q (q (q (q (w 0x184c3bb876d0df2 0xb43dc800f0f9a 0x1db449086f08807 0x15424646f18a06) (w 0x2dd2388c1330626 0x17662ec87d386ce 0x22263248d830c99 0x13d429b81d70f61)) (q (w 0x1e3c4a188890996 0x2f643e185030bb2 0x3c01687b90806 0x331456289b0801f) (w 0x100c339800e8bb3 0x18b43e987b8801f 0x100c00787d10cce 0x8fc6c3400f805a))) (q (q (w 0x1884698402d840a 0x33dc33544038c06 0x172c5358bbf003e 0x18bc2ba857708fe) (w 0x139c30186050c62 0x3bc241802d0c92 0x29aa444c55509ce 0x15dc2ba842f0042)) (q (w 0x18bc23f8a230762 0x252e2a886050c62 0x256c43288111b11 0x2226007888909ce) (w 0x218c4068e0f0fc5 0x222600780f71112 0x25463eb858f0fd9 0x18143178bbf08fd)))) (q (q (q (w 0x79c40f8d2b0c92 0x11a6273846909ce 0xfec01080250749 0x28061da83b113d3) (w 0x11fa529c98119c5 0x6c5df80250752 0x294a52ec3fb0042 0x11a428d85110b1e)) (q (w 0x361a234c00f01de 0x54c6ad4a538492 0x2aa44918d2b0c16 0x1734124827b03ce) (w 0x11a443688211b0e 0xd2c4a884e70906 0x248a234c00f01ee 0x9ec03c81d913ce))) (q (q (w 0x1ddc35e8d870dd6 0x20343f1861309ea 0x11a443188af106a 0x3c07b88890696) (w 0x8b6167822c80f3 0x19346c3802d0b52 0x1ff43ed834709ea 0x208470787ec88d3)) (q (w 0x11a44ec876d0c26 0x11a603c800f01ee 0x294a375c58f0fad 0x37b43738889840a) (w 0x184c3b686eb09ea 0x1834258847a8dd7 0x1fb427a8d871552 0xd2c375886d1042)))))) (q (q (q (q (q (w 0x3dc077848308d2 0x1e603c852f001e 0x11a61cf83a1090d 0x1bae03683bf11e9) (w 0x18246a68153131d 0x90c27a84b112ea 0x2546121898e9247 0x248e40684831245)) (q (w 0x248c41a858f115d 0x1f8c309876d1242 0x3bc33b8cc1115e 0x248e03c800f01ee) (w 0x18242ba85dd0c95 0x230e461898f8c0a 0x1db430987ed09ea 0x14bc24189d90486))) (q (q (w 0x1e740f28cee93cf 0x12c44ba8783131e 0x1dd44a184f50a5e 0x279c43687db0c26) (w 0x140c07b80ef0906 0x265c1c08b2e931f 0x10f40028457104e 0x1d640ee853912d2)) (q (w 0x3cc07c850308d2 0x250c3b6892111f2 0x24ca4f3c6130eea 0x8ac0928d13007e) (w 0x11ec30284551042 0x14bc24184b10902 0x1fb441f81dd09ea 0x140c07b80ef13ce)))) (q (q (q (w 0x20b42c7886c9267 0x263c1a5898f1266 0x1e600780791246 0x248e06086a10e99) (w 0x211427387f91b11 0x132c712493380f2 0x250c542800b024a 0x1db43ba86bd1242)) (q (w 0xd2c41586130eee 0x77442b884514fe 0x24ce03c8933109a 0x1baa035c12d00d5) (w 0x29fc5a8412d825a 0x215c42289331966 0x117c51a407980f2 0x8b2499c4f50c5e))) (q (q (w 0x221c6c3864d047e 0x4bc533422d8cee 0x18bc6a88de2910f 0x22bc33b86491302) (w 0x1be43978791110e 0x1fb427a8cc50dee 0x30e09780f70186 0x30c42b837f14c1)) (q (w 0x1f8a03cc079001e 0x29e2061c7db13b2 0x77406189818a06 0x30e26584f50fc6) (w 0x10941db801514d9 0x16bc2d489f31252 0x17341dbc2cf1a46 0x1ff46c3864d175a))))) (q (q (q (q (w 0x30c3398b7f005a 0x3c07b80ef17b2 0x163470d402d80f2 0x1e43088e1d18b2) (w 0xe841ef40c3805a 0x68c3eb439f873e 0x3dc4908bab0326 0x1e3c5a641a38a06)) (q (w 0x1cbc3ad86270542 0x12343408a131b0e 0x10f4417883b0fea 0x18ec03f83d90dd6) (w 0x132c28180f301f2 0x14dc29c896902ca 0x35821d0c5030ace 0x1e643adc8890f2e))) (q (q (w 0x1d6c3d247978fea 0x1e0c3cb858d1022 0xe84265843b024a 0x1d040ee85370a72) (w 0xd0c62c81a30d66 0x30c2818a550ce6 0xb6016800f00f2 0x331463586f31349)) (q (w 0xeda061c50306fe 0x17343268bad047e 0x68e33984f51b0e 0x1f8c40683a18686) (w 0x30c4e284a914aa 0x3c07b807901de 0xb6016812f060e 0x28221dbc1d9199d)))) (q (q (q (w 0x68c326c82b18b2 0x1e400780ef0ff2 0x2dfc32641a3805a 0xb403c8673108a) (w 0x1bec21e8a128c9b 0x1d0429c853712d2 0x1934097828f0dd6 0x68c3ec80f503aa)) (q (w 0x140c42388530c76 0x3c03c8bd9109a 0x117c500402d805a 0x68e316819280f3) (w 0x186c2d7850f19fd 0x1f8c31680db194e 0x37a2326caf70fe2 0x20a47078347045a))) (q (q (w 0x193457b84f511b2 0x8b6016800f01ee 0x19142d7850f14b9 0x18b406d8ca70c36) (w 0x13d457b80ef045a 0xb400780f70c9a 0x36c0d188b281b7 0x2bdc00780f70c9a)) (q (w 0xe4c15f40db805a 0x175c11f82cd015e 0x296a116c1e519f2 0x230c70743479172) (w 0x13d464088290486 0x494302822a8c37 0x1fc258816512ea 0x1af41a581dd09ea)))))))) (q (q (q (q (q (q (q (w 0x210c41486130eee 0x14bc07b87f10c36 0x120c00780ef01b6 0xd1a115c02d1902) (w 0x23e43bb86bd0df2 0xaa46d2812f0eda 0x4bc16e8c3b0626 0x3e401688d310e2)) (q (w 0x1be406d800f01e6 0x8ac00386130eee 0x30ec0d187da81b7 0x36c33480ab06ee) (w 0x1ddc37c800f01ee 0x68a06dc22b0c26 0x23643f6822b8cd2 0x3c07b802d01b6))) (q (q (w 0x11401d839a81b7 0x35540a9873f1252 0xee19b8999029a 0xec4218c590e51) (w 0x3dc3f884f50906 0xb400780ef01b6 0xaa61d08a548077 0xb441487f10076)) (q (w 0x3c07780db01ee 0xd1e29588168077 0x68c14b439b8baa 0x18b407b839b0c92) (w 0x36c007803b0cce 0x36e2788cd88077 0x329c32485230a56 0xb442d862d0cd2)))) (q (q (q (w 0x27ec3b6402d8076 0x137c06d439b8c26 0xe8622b848881b7 0x1b242ec461b8a0e) (w 0x256c3e245d98dae 0xb43e684e70b12 0xd9c07e464d8cee 0x1bae01b867d0d46)) (q (w 0x1936016864d0f85 0xdc33e86a301f9 0x19f622c8c8881fb 0x2d52351c1e519f1) (w 0x1bce4b485390df6 0x1edc3adc58f0f99 0x1f34309876d13b2 0x31d465b4797805a))) (q (q (w 0x25d401484810c0a 0x3bc3d880fd09ea 0x222407d86ea9113 0x19f429784830962) (w 0x1be43b688f90e22 0x1f3428186130eee 0x19343cb87bb05ba 0xb43dc87d1001e)) (q (w 0x8bc6a383de81f7 0x24844dc88f10cae 0xdfc28188fb11f2 0x1edc62c8dba8c9b) (w 0x1bae07d802d15da 0x1ee437582a91391 0x3c07780fb0f6a 0x13d4116400f805a))))) (q (q (q (q (w 0x1ee433487d281f7 0x3e007862d005a 0x23c432b8aa3090d 0xaa605480ca805b) (w 0x1082375c4290ae5 0xd9c67844218226 0xea41d280cc8e23 0x8400d802507f6)) (q (w 0x153440981fd0896 0x7ac33b84ab09ce 0x37aa3cbc00f019b 0x3c40681431a86) (w 0x9f405147d38906 0x9f636e8b8a8147 0x9b465b82991af1 0x37ac67b80850806))) (q (q (w 0x6d410681890ed6 0x1f8c27a81af04ae 0x22ac0ad803706ce 0x10843b68921101a) (w 0x4cc1bf8b17001e 0x1be44d8822f198a 0x1f4c43186130eee 0x22cc0078711115e)) (q (w 0x1e5c426420d8f2e 0x12b44e2420d841a 0x836007820d0e23 0xc0a3cbc45f08f5) (w 0x14b40e647d38452 0x7160578915038a 0x32d2296cc0b0ac5 0x173c1a348138716)))) (q (q (q (w 0x32f43178a00868f 0x18bc5ce4889973a 0x30bc2e584711402 0x230e4e285a91872) (w 0x24c41a384df133d 0x543e9491597f6 0xad4701824f08e6 0x1f4458489148fa7)) (q (w 0x2ac46ef49159612 0x11fa494c62d0b0e 0x387c535891d1a6e 0x31c45b880ef085a) (w 0x182c30486b30fa6 0x2b7c4e280ab1b7a 0x2e542418839178e 0x36ca3e9c12f060e))) (q (q (w 0x1eca48ec0e50156 0x277c16d8bc708be 0xddc4fd831109f6 0x59435988fb123a) (w 0x2fec31687d300fe 0x1ece09781dd172a 0x20523e9c62d1561 0x1ecc48ec20915be)) (q (w 0x1ece3e989151252 0x159c1c787fd19c9 0x219a1c7cb950c5a 0x1ecc1c78a3d1bfe) (w 0x329a1c7cbfb0fa6 0x14ac63d450f8a1e 0x137c2788ba08f67 0x33dc0d082869253)))))) (q (q (q (q (q (w 0x16a430186311a3a 0x1d76364875c8343 0x22221eac3d50871 0x37409149758342) (w 0x26962228c72931f 0x1df24efc3fb0751 0x15e447d88f90772 0x23f40b2822f0d66)) (q (w 0xb5c138477d825e 0x32d43d98d8a93cf 0x27ce2b387208f67 0x335a509c52b1b61) (w 0x31ec26f8bb91026 0x18b440a8a131712 0xb4401a481397f6 0xa84512403584f6))) (q (q (w 0x133c38c85571c06 0x14dc4b4843d0996 0x14ea509c1d70a72 0xe6251ec43f09a6) (w 0x28941be82c38586 0x13f451e871914a7 0x1fc40eb8a130a02 0xb0a509c8d31052)) (q (w 0x17c432842c38702 0x2ac43378621050e 0x296e1b387f08be3 0x256c27a85a91292) (w 0x2c401a85f094cf 0x77c3ea8297170e 0x14dc21d81d103ae 0x250c53385030a6a)))) (q (q (q (w 0x184c3b687751242 0x13d426585a90c76 0x37a22f8c95b09e2 0x303a4a4c5a91292) (w 0xd41434a678a06 0x14b422480b10442 0x1f643ea8297170e 0x299c0e881d703be)) (q (w 0x2ac433786030c0e 0x13d427885f11292 0x16a431d895b0996 0xb44143452d8bee) (w 0x14b62968dea8be3 0xa5a3eac0b10395 0x46423f42978a56 0x38a458580049293))) (q (q (w 0x1bec4b4853903f2 0x120c33488430d2e 0x1ddc35e883b105e 0x250c3b6892111f2) (w 0x342533c1d70eea 0x26404080210892 0x6d412b818b0e4a 0x43e08981af021e)) (q (w 0x29e659b8c090369 0x1b8239bc73709ad 0x1cc5854a9180e6 0x1ce03986b69547) (w 0x248447c81f90a71 0x1dd44a1876d03f3 0x2b163ac88d29553 0x184a57bc43d0a71))))) (q (q (q (q (w 0x17ba554c5031552 0x15444428c950b7a 0xab42e248858b52 0x17e447882ad8ca2) (w 0x32722e2c7190ec2 0x20e44a6888505ea 0x181465b45f99086 0xb440e24651964e)) (q (w 0xd45b182868ec3 0x280405884490b96 0x7a432586310c5e 0x15442ae83b11852) (w 0x132c22187990b52 0x1c844af85370a72 0x1f5c0eb85f71aee 0x27542fc40358b1e))) (q (q (w 0xf5c22b8627090e 0x14e44b4843b163a 0xdc31d8aa90a6e 0x17e6421883b02b6) (w 0x1a8c05782d1021d 0x257c2fc81df0f32 0x14b43348d7719ea 0x1c842b3819b0a5e)) (q (w 0x17dc01a84f50226 0x299c30940358b1e 0x14b401a87b70fae 0x3a087c58f0a5e) (w 0x120c39084b10ca2 0x14bc2d4810f0c22 0x1a5a01ac0350bee 0x120c01a86690b1e)))) (q (q (q (w 0xfaa01ac52f0a5a 0x24c43f8410f887e 0x195c15585d885a3 0x2d6c4d8837f06ca) (w 0x115c2e2452d8eb2 0x37e15c80de8b8b 0x17664388d431191 0x21c206fc0df0f4d)) (q (w 0xaec0e245f999fa 0x1a8c15c8579059a 0x1e7467780fb011a 0x3ee08987fd10ce) (w 0x1a1a098c13117ad 0x15fc46042cd809a 0x22161bc86d28ca3 0x7a43ed811319f1))) (q (q (w 0x1f9a533c7fd0f3a 0x28fa57cc1d70326 0x2be251fc48b009a 0x2be63168669194e) (w 0x2c2e07c80f30d19 0x305429c83d90919 0xac0788687147a 0x2d363348dd2965f)) (q (w 0x13c59784590025 0x584244848d0056 0x37ea234c46902ca 0x3c3e34489829a) (w 0x2d562b38d00965f 0x34045adc6690fa5 0x121624285f296c7 0x26443ba82c11286))))))) (q (q (q (q (q (w 0x329c1bb84fb0c26 0x19a45b185c90156 0x101c2ae4b638c5a 0x13d455744078816) (w 0xb7432688948817 0x340448486130eda 0xf5c4b84b6f96c6 0x2324281837f0a72)) (q (w 0x1db449088f910ce 0x32da4b8c7751286 0xd9c3f884f51296 0xb744b6864d01de) (w 0x3474309876d0906 0x121a4a5c0350aa2 0x14e44b483d70b8a 0x21a443885031552))) (q (q (w 0x25c4614820b1296 0x24844a18b6f0b52 0x184c3b6877511f2 0x121e2c18b63000e) (w 0xdfc2e2c6f10c25 0x211442d88510de3 0x121e2c18b63090e 0x29a2409c6691025)) (q (w 0x2d8e32788130c7a 0x22524b8c9710c25 0x2d8c4b88b7d0de2 0x25c62c18487006a) (w 0x25c43dd88831211 0x11a24b8c487006a 0x243459a890f0d66 0x204c464850306fe)))) (q (q (q (w 0x204e09782f51182 0x329c1bb84fb0735 0xe6e31686690156 0x243c359859308d1) (w 0xdfc1478599166a 0x22fa234c12f0a06 0xe6c234858916fa 0xe6e17a80351026)) (q (w 0x219c2c48b7d10c9 0xd42c189710736 0x140c296439b890e 0x1db446486f91242) (w 0x13d430986450eee 0xd412a87e710a2 0xe6c68081d70b06 0x160c44187c6890f))) (q (q (w 0xd46808dfd090e 0xb42243c39b03ba 0x19a457c81a3052e 0x2ba416e864d112a) (w 0x184c3b6856703ae 0x252c378885a852f 0x97c2d48c290416 0xf7a12fc035052e)) (q (w 0x23e449083b911e2 0x1db407d850306ee 0x184c53385d9038a 0xae404682d7045a) (w 0x1f6c3ce84f50226 0x120c007825f0ffa 0x75c0e880350a5e 0x121c2b3839b03be))))) (q (q (w 0xcec634874281f7 0x1bc43dd41c596fa 0x7143da8a690fa2 0x7740eb848701f6) (w 0x3a07dc39b006a 0x7165be881d10d6 0x2322116c81d04c5 0xd9c428425f8b06)) (w 0x389c58e42638b06 0x14dc29c896907ae 0x14bc5031552 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,56826646987983072070380302455355416580),(3,1491011),(5,12987079838376689066009),(6,120411020517526),(7,1139537711398584407),(8,136903694672025),(9,19949194611137382822494212),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,6752210975541687255068),(22,7748727289405614060789395989651518),(26,1139503072822435927),(27,548888),(29,76473081297118850762317849),(30,98967322140813),(33,7969880750134456926341),(35,59243416400319521383055493),(43,136904097587350),(47,14563614787),(51,8818507533770757832839),(53,10330568516987066195975),(55,1121523314164293729),(57,10330415394599735599109),(59,9187550532427432124542),(60,125908243038405),(73,1121522765952377038),(81,918837137985609860),(85,140204712976574),(86,4685936917164583174191),(92,17114800353),(97,4685909891718528278550),(98,571978473257269585834351525910),(100,136349911810101),(102,16980385945),(109,1139532215585505332),(111,38219767464542152079343151882344775696),(113,828762948495548566),(114,1148557009912316094),(116,118761350340756),(117,76170591758970140002320532),(125,1139510769403830359),(126,1033125766064871882756),(127,139102650605721),(135,123314344747334449559617602),(138,65288783476248604302254213),(148,100066027552821),(150,423386195876323335),(152,14647106643980540108804),(154,1126004372998119581),(156,25994340335139282386731012),(177,507587455961990950708201242668),(180,136903627563161),(183,138549740404837),(187,140754199969945),(194,1040457422433755271),(201,140754468946077),(203,9224371956933029675195),(204,549711270910478341008260219022),(208,77380587638366978658607266),(209,140754603188381),(210,1071983720276615343),(211,999917878962176135),(212,8523224517304988532871),(214,8191286718314249896081),(219,972895731106570390),(222,8301967182756507205777),(223,572025880273731639),(226,76473081517829323807334487),(250,8301827550826086908040),(251,1022608292601824830011570839577),(252,1022644862607760090003017424928),(253,1031423831812808851),(254,140754468692184),(255,140204713124045),(256,84931724760342915893690390),(262,9372085527155850346583),(263,193520556802065),(264,10773348923201055662084),(273,1031445275443626117),(275,810742502202318980),(276,1026915284316102788),(277,17114833053),(278,9408979014203959746713),(283,10847144907794660253702),(284,10847144912193109417990),(293,71637304344289428509073540),(295,819750800968704134),(296,1035923583082487942),(297,1035927981732978822),(299,120957017759891),(300,999919528296767638),(301,67405252188283597323616392),(302,1000345016164209719624771862536),(303,139653412798585),(304,1176501089039917271056484411686916),(305,126455917781021),(306,7674552683927042113669),(316,1153061706366836926),(318,33551602663459632861003820),(319,623989487689483386902231416985),(321,210015244632123),(322,1338760365869130634451910846971913),(323,102266259734690),(326,1157556511243518116),(327,124830113842983000930181145),(328,130307430326404),(331,479174399697674227077420193148388522590236),(338,1396146124343336982),(340,7674566190327542120583),(342,945896811412547758550583722047),(344,76774980719650129333895310),(345,1040429932092973222),(347,16711491737),(350,1148544911861473446),(353,1441221702901375008),(355,1819512527466668073),(358,14647012053542475210756),(364,4685909891718528237593),(377,66498889887485050399801476),(389,125358822563987),(391,170428262178854),(395,215426352397781691466688806934),(396,8191349768708831756430),(397,140754199961781),(398,69822513563232643302219912),(400,125358687567913),(401,2302073),(419,140204713124047),(420,1116994424628510761),(424,1860040527677186103),(427,8191327264457945718919),(428,124258908332187),(442,37480611379034499618013212),(455,5192928284428608556888597526749271),(462,120960708944025),(463,1540300898059345987),(464,1540282755714834454),(465,544988887534665760),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(471,1459221259950268420),(475,153933305790481),(480,262474421489161483201370275844),(482,1148554809681158351),(487,1148555359436914863),(488,122060287959190),(489,126457663250566),(490,589328980125787105439928926342),(494,1396172513025081391),(495,12618144956902162448454),(498,139103053660188),(499,115457101791187840623108118),(500,1400689311288639550),(501,15053020595190753755202),(503,923326993851793540),(505,932334193106534532),(507,2150158270771006118244577152786476),(508,986377388634980484),(509,119860593524899),(513,14094443002825301549118),(514,6789194545579271790725),(515,125909249695949),(517,76470978332271153312407700),(520,923346236244992154),(528,1008890439170523189),(539,8818584112558756855958),(557,1751949738842415122),(564,571966685123678645186986246169),(578,106394917931006581512323104),(580,1144014920800567422),(581,1540278906819895303),(588,549710667369995814319500083332),(602,1801492083522560018),(603,139102919516317),(609,11437553330685045284889),(610,544953148775776276),(611,127008962322565),(625,9335047910074916995096),(645,11437445226701466550279),(647,9445881521098727366875),(650,999917328870719511),(655,77078171589914098054824056),(671,120960775782547),(681,999917878962151559),(683,140754468700333),(695,16711614617),(701,8377207150223629689048501349703702),(714,227056332455986),(716,4685968444013389733913),(717,38388006882169101574660118),(718,38388006882169101574660121),(719,4686035996358532849689),(722,3456759802610970293228846808983953707041439748),(723,127005875363985),(732,14942159953224739758086),(733,1135037413527748780),(738,69820152100728444130148407),(739,101167217918105),(749,1144045712428351662),(756,1441221703438303264),(760,837766849014022289),(763,15302197369),(764,76775239046120354976940086),(768,140754468380829),(781,1540300897656692758),(786,557138307421240675575851663511),(789,8523224525002509721750),(796,1144052860663316666),(798,15503483006),(800,9335178526562966872196),(802,140204712960220),(803,1031448574045749397),(808,15435915365),(812,1157563659545428159),(813,77682892871240829436764310),(815,72241841135667322746634374),(821,139103322087600),(823,140754468774075),(830,1540282755446136851),(831,138553766936617),(832,1769950938648330244),(833,1396149973036736550),(834,16711606425),(835,1787965337157812228),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,7748447747163028619411),(840,136901480063124),(841,4685936918815998140457),(842,3547445),(843,9371909852130196578344),(844,127008962543780),(846,3350799),(847,3481873),(848,3547409),(849,8117351107838344331409),(851,3318037),(852,981897982156251301),(853,8191286701821307068551),(854,38387896215219308503482400),(855,3252503),(856,1261023840260243476),(859,10330415389651463372805),(861,3514649),(862,3547417),(863,103374594981762691779313686),(864,3350817),(865,3252517),(866,7674638256168252850309),(868,3252519),(870,3350823),(871,76774980719648480066453646),(872,3547433),(873,1769972931565568044),(874,14352044320389790793794),(875,1783483730447679532),(876,136901480063133),(877,1819512527466643500),(878,1842030525603495980),(880,15089828501747556081668),(881,10330568524683177787400),(882,11252991316006586122306),(883,124830114095222515898785879),(884,2531609),(885,1040455772763971782),(886,999919528296767623),(887,8191322758109539254407),(889,8032705751221024315005588545470493),(892,3547447),(893,12987079838376621506589),(894,855785096552554662),(896,125354795573348),(899,3547457),(900,14794766178158820032578),(902,125354795573369),(903,1126024165750956215),(904,16980582553),(905,3514697),(907,3318109),(908,14942340130748496445506),(909,140203706269883),(910,1040455223477985427),(911,1837518131762454546),(912,15436415097),(913,80273342496875),(914,756685010740740136),(915,1026900988382969956),(916,139653278580777),(917,9408654724793481052317),(918,9408654726442077364369),(919,3514711),(921,1724931989905834064),(922,11363649242107861958661),(923,307041169708493860410606764060),(924,1134987379439861884),(926,136903694655641),(927,1143994578694602878),(929,125354795540508),(931,1585320401323032601),(932,17181909217),(933,963850593599782998),(935,123709488234653),(936,131406002446470),(937,3481959),(938,828761849185206425),(939,1585320401456857105),(940,210015244607582),(941,136349642727448),(942,3006759),(943,819735405523927094),(944,5152286701149666038394332898271368),(946,1035908187637710950),(947,123315119627687931564097602),(948,684627416702812184),(949,1008886589873487968),(952,3121529),(953,3449113),(956,810728206269186100),(957,8523251547150365327510),(958,589329277375936477927898816520),(959,140754199961753),(960,3416445),(961,1585320401456799761),(962,38387453493361538668937248),(963,89618654216292),(964,1720444885033271351),(970,88520953921552),(971,120960977666196),(975,126457663250599),(980,139103322169540),(985,1153061706232332450),(990,140754468577477),(991,16912711733),(997,6641535013599545688116),(1001,140754603188453),(1002,8191286718314249928849),(1006,1540278906014343187),(1007,1117012568181407864),(1013,139103322169477),(1017,12617996332616565071891),(1019,9371914347487110922366),(1021,1540287703248683030),(1023,896315842521899142),(1024,7268841412844082880644),(1025,69823657410009289765077124),(1026,1040455772025577641),(1027,93702598165064096694992915),(1029,8412706204991989383300),(1031,1008890439305035872),(1035,1148557009912447198),(1036,14093884496543895789647),(1038,16980418723),(1039,9445746397714998100125),(1041,1540300898462031959),(1043,1720444884026613847),(1048,1031425481885687956),(1054,855784546662424726),(1060,1153052361860325581),(1066,12282208403),(1070,125909249400996),(1071,9408852910117267865652),(1082,138001058799764),(1084,8449437547607555735699),(1085,127008962355364),(1086,77078245444448234050519202),(1088,1035926876180766772),(1090,14499618258134516482092),(1091,115465033918153988346667033),(1092,1153060608197492942),(1094,1116972980930379896),(1096,828761849185247365),(1098,139653278580857),(1103,38387896242242555199545369),(1110,12987070831177568067609),(1116,103374594950219900188172295),(1121,9445872513349716844641),(1126,262474118076930293647676858374),(1128,123709958054071),(1130,1819524075560099884),(1134,15237582618667923464254),(1135,1711437685778645084),(1136,9335178537559156260917),(1137,14093884498192760496183),(1138,2892057),(1139,29319919527889374464344072),(1140,990910675210543237),(1141,1441205211233591313),(1142,1720444885033271358),(1143,6383316631413488566420),(1145,28412966809682178847457300),(1146,28412966809682178847457288),(1147,108313439240333),(1148,3383639),(1149,3383607),(1150,18740379517029239962648584),(1151,18740379584583234373206036),(1152,37783433354953239219109920),(1153,923346236043640980),(1154,130857387319462),(1155,10330568524683647590420),(1156,125356540370998),(1157,3468379716618840866835),(1158,1860056471401062422),(1159,12655038443398636167190),(1160,1013432525396541492),(1161,1031445275443699845),(1162,9445872513346360557592),(1163,138003475005588),(1164,9445872506202152960148),(1165,1396149973036736534),(1166,140204443983974),(1167,8523413693230698774662),(1168,3383679),(1169,106690655276233193636855816),(1170,9334935305786890158132),(1171,136903694655657),(1172,1139533865859792992),(1173,3137657),(1174,139104932896988),(1175,17181909145),(1176,140754603188444),(1177,139103120875677),(1178,38387896273767753061204000),(1179,1724931989905735712),(1180,833250051756556328),(1181,9445881510652762488994),(1182,140204713124056),(1183,1148519072331612310),(1184,139103590695108),(1185,3514721),(1186,115465033918161135642271766),(1187,1040457421293019305),(1188,990907379897245849),(1190,1720444884831944759),(1191,3137857),(1192,7748506936078399978755867404320895),(1193,2629943),(1194,84122639171612),(1195,8191061518541202309262),(1196,1387138925356941332),(1197,140754468774108),(1198,62871706577752443885592712),(1199,2891897),(1200,262470492037476332793191841836),(1201,1148549309102653602),(1202,12349513875),(1203,138550679355445),(1204,1585320401457225760),(1205,115457101795687044351639596),(1206,544965795038658580),(1207,9335115471767049961634),(1209,7969700589106730533000),(1210,77380587638366979531022498),(1211,138548935098421),(1212,833250047327371304),(1213,105015844151461),(1214,3416373),(1215,833250050884157480),(1216,15200689127221835259936),(1217,98966516506676),(1218,7563957791726800871560),(1219,7010591510958125162646),(1220,1148522920622260386),(1221,140204713124024),(1222,140754199945385),(1223,6641530511650326749316),(1224,66524614623264),(1225,68010047053911997807755400),(1226,1013428677844189334),(1227,1720444883154198590),(1228,9187518997881305768086),(1229,77380587521269540660576461),(1230,1148541614534819993),(1231,981897982155882520),(1232,139104932782233),(1233,9224371956933029240979),(1234,1153045214430691535),(1235,101167352160404),(1236,1265541735216627734),(1237,125909249663140),(1238,8781681617762845589669),(1239,85772108537880),(1240,1396185707164639270),(1241,1139534965237235890),(1242,1121498015665127448),(1243,138548666081304),(1244,1396185707164614694),(1245,1144038015242321948),(1246,137454121574547),(1247,77682818980673498643841172),(1248,1017933926403367090),(1249,1157562003633438744),(1250,16980582616),(1251,118761685811348),(1252,85772107948056),(1253,274854729019115366590001463342),(1254,69822218352273219801628804),(1255,990912325283455124),(1256,17114800344),(1257,3449175),(1258,3137879),(1259,981889732597473426),(1260,124830114095224165166227543),(1261,3449161),(1262,1126024165750956179),(1263,65894242622850078675615876),(1264,38387896201690914952200230),(1265,63473212927221098099327446318045315116),(1266,9445804942310728138925),(1267,828755251309977736),(1268,981897982156251268),(1269,140753461969069),(1270,1544788004811014176),(1271,16711868600),(1272,17181909207),(1273,11275280487),(1274,936844940499099784),(1275,833265998501306502),(1276,1148555905367113890),(1277,15237433991081979469849),(1278,589329282504243935254789111830),(1279,16711950520),(1280,125908712800453),(1281,117661570228391),(1282,127008962560166),(1283,8117346603139205333137),(1284,125356405588009),(1285,7969700589106596290695),(1286,125356406538292),(1287,136354744041592),(1288,1017933926738911410),(1289,3925366758911496697744967627076926027778678825),(1290,19949194611138482535448580),(1291,139102717714579),(1292,12080873597),(1293,98967321616436),(1294,101167352160420),(1295,1017928977325973682),(1296,141303955308597),(1297,1040433780048076967),(1298,222108462727197),(1299,1148542163887808659),(1300,1157562005512503348),(1301,14610298737421724516418),(1302,139649252048997),(1303,139653278924926),(1304,141303955308668),(1305,14647012062339038109700),(1306,9224371956933029675165),(1307,1148538865957093533),(1308,139103590695076),(1309,7674638254518985392264),(1310,1585320400316006429),(1311,103374594950219899986845703),(1312,13909236883231651323929),(1313,2695449),(1314,125358352932996),(1315,136901480063140),(1316,2287612460463764455441),(1317,140753327489105),(1318,92368640614409),(1319,29319845686869884097691656),(1320,1121500773102297238),(1321,122113314174696520581120029),(1322,16980582584),(1323,1720444882952634419),(1324,990879889489010821),(1325,139648446742581),(1326,8412706209390170570900),(1327,990879889489076371),(1328,69820152100722944894230553),(1329,10330424401798990340103),(1330,8302007728900404797638),(1333,117661570228358),(1334,1153058407630561414),(1335,1396146124611698710),(1336,990878239617589388),(1337,990887036314615953),(1338,1261025489527668741),(1339,1013430327178879174),(1340,68916889100670197430460564),(1341,125909249327237),(1342,92369446740008),(1343,69822218352253976670117975),(1344,29319919505397767626555414),(1345,1540278906014556182),(1346,1261030437799796758),(1347,1855505588612702230),(1348,7674624745369370738828),(1349,972895730301067411),(1350,801727055402270867),(1351,20771337609745775726571586984662646828),(1352,123615875086324775648419849),(1353,720662262378037341),(1354,896317493198864519),(1355,119305065381912),(1356,65288783476258500376731781),(1357,9445746397715736682656),(1358,9445746394417134698656),(1359,9445746394417134690464),(1360,77379554463061318959366301),(1361,10330361346456203501573),(1362,7969822190145161576581),(1363,140204713033950),(1365,1585335794821341216),(1366,101167217582213),(1367,66497340320450462621081748),(1368,140754468946149),(1369,127008760733831),(1370,8191210148874247389319),(1371,972892981387763865),(1372,1153061708313157822),(1373,124806919266468),(1374,1022418282630906004),(1375,118210654806169),(1376,6789226075723526119559),(1377,8523224525002509566087),(1378,210023767433310),(1379,8449437547608159715461),(1380,828762948898250902),(1381,4685968442362444513312),(1382,8301827554674377588872),(1383,1139534415280095380),(1384,130857387729094),(1385,972892978166177925),(1386,1720444885033402430),(1387,138550680191030),(1388,9445881505702812680354),(1389,126454307201126),(1390,138553901416550),(1391,140204444541154),(1392,9445881505701738938530),(1393,125355601207437),(1394,9445746397716005191887),(1395,136903760986136),(1396,125356406153268),(1397,138553766936697),(1398,139104932520105),(1399,136904298651817),(1400,1148557008704037033),(1401,1148544913941913769),(1402,140754468831389),(1403,1585320401457242144),(1405,1720444882952609847),(1406,1153061709319880919),(1407,101167217918085),(1408,1013428677173084308),(1409,968389378672681031),(1410,127008961519655),(1411,8276094660117651752209828521984032),(1412,140754199945369),(1413,15089733919008555704326),(1414,1139536614974202029),(1415,139103724937380),(1416,968371786755506323),(1417,118209647976595),(1418,136903694672041),(1419,1396163717401862163),(1420,1396149973036507155),(1421,252559716987521837668862312452),(1422,2515281262251981717995589676318748),(1423,1396161518378606614),(1424,140754468700347),(1425,136901480063129),(1426,990910679371653277),(1427,1139529467074879645),(1428,262463237744553761983627837444),(1429,990910679371653253),(1430,1117015317564457080),(1431,9334863232799689334808),(1432,14094708658021262041135),(1433,1144034165945630846),(1434,13023973324872827199510),(1435,8412706204990445977757),(1436,7969961829224420925593),(1437,972895730905170070),(1438,9150580475938179620984),(1439,136349911851128),(1440,1117010915222388856),(1441,1720444884831576111),(1442,1720444882952527919),(1443,309517049676330112222436474926),(1444,9150400304462475493524),(1445,972895731106496695),(1446,1148557008100360354),(1447,756688860172288040),(1448,98967321780276),(1449,1153061707843240112),(1450,15301812327),(1451,8781690611767021191318),(1452,1071983720276615337),(1453,17114833125),(1454,140204444541157),(1455,120960709066900),(1456,115465402853049207104331808),(1458,108312969494662),(1459,1139548160517742812),(1460,1148555359436914878),(1461,120960708673605),(1462,16020111946448387969302548),(1464,140203236311206),(1465,990910128676315293),(1467,968378385771675814),(1468,14093884496543492988990),(1469,1720444884026376251),(1470,1139537714687156393),(1471,140754199961769),(1472,14093884489946423287870),(1473,932341890627543180),(1474,127008023109777),(1476,17114833116),(1478,1139534415279980692),(1479,1589788262325731336),(1480,1441221702968533024),(1481,127008761110703),(1482,17114833069),(1483,126454307004444),(1484,1148548762098712766),(1485,136354743648297),(1486,1153060609606852828),(1488,1008926177124515936),(1489,1589840494832894014),(1490,9335169515514481582200),(1491,950360688592978068),(1492,4685909891719534927894),(1495,1026939476390346884),(1496,262470492037476332790507159556),(1497,1585335794821480477),(1498,136903627563189),(1499,16980418785),(1501,125356539822121),(1502,999917878961954963),(1504,8412697201091672653972),(1505,12987070831176427241489),(1506,17114800343),(1507,1148554809681100897),(1508,9445881514501657575622),(1509,1153061707238965410),(1510,122408425186410819356295234),(1511,119688342092277903713206338),(1512,127008023109798),(1513,136903963369620),(1514,9408965499558397796542),(1516,16980582625),(1517,1004423673719980172),(1518,828759099802173573),(1519,29319919473846178935898120),(1520,99515802632220),(1521,564555368375268550273622294676),(1522,125906363785385),(1523,1040455773166313607),(1524,1265581320588156950),(1525,8523413684433464918150),(1526,15436906723),(1527,972892981387763859),(1528,1144052860663341242),(1529,2040033),(1530,1720444885033402462),(1531,14093884498193632993367),(1532,8117490718327281189009),(1533,140754603188429),(1534,936844940499099788),(1535,140754603163823),(1536,101167217918109),(1537,8412530502476195242009),(1538,6493974569610130817159),(1539,116010624778388),(1542,1540298698834763798),(1544,8412548563055132721192),(1545,544988887400448032),(1546,119687567288493311217205314),(1547,1648378493358686257),(1548,16711590041),(1549,8486475169637499846790),(1550,9187302802008508219542),(1551,7969822190145161560199),(1552,8449491592453157101716),(1553,120960977502356),(1554,125909249466541),(1555,1121527164602957921),(1556,129757876101284),(1557,17114800312),(1558,55616491367525793297211525),(1559,129757876101316),(1560,824251100920053800),(1561,972895730301067399),(1562,815243901531111464),(1563,139649252048999),(1564,1121527164602982497),(1565,11437373172956055117849),(1566,123709823836308),(1567,140754468831457),(1568,29319919527921814218211350),(1569,4612122917624860639254),(1570,572024231006421054),(1571,572025880273862718),(1572,117661570228361),(1573,12617964804669589348377),(1574,140204444131497),(1576,9445881514501254799550),(1577,1062976521022185689),(1578,3088695),(1579,130857387704455),(1580,139104932913381),(1581,544969643463712790),(1582,1126026915805282482),(1583,136904097587335),(1584,224857241853998),(1585,120960776290437),(1586,1153061707440578750),(1587,1040453574143393927),(1588,139100570427549),(1589,12655038445049581330454),(1590,7932928714643804045465),(1591,136904298659993),(1592,1261061223655587860),(1594,139104127328388),(1596,15237433991081509568537),(1597,140754602934447),(1598,14093884498192559104071),(1599,3375225),(1601,1013430876531761305),(1602,846844681832268992830538719254),(1603,16980582615),(1605,7896134314484615553175),(1606,828762948696850585),(1607,136903694557337),(1608,37782842978067640652152878),(1609,1441205211233648665),(1612,93695846661227923003334678),(1613,100617461899412),(1615,1720444884832075831),(1616,824258248752439446),(1617,1022421581300023446),(1618,1040455772025577607),(1619,1153061709118496990),(1620,140203236565190),(1621,16912310325),(1622,1711436585126035507),(1623,140203236565158),(1624,16711950552),(1626,140754602811582),(1627,139105000063133),(1628,16711950551),(1629,1396185707164614678),(1631,1148555910400819431),(1634,1396185707164639254),(1635,125356406005812),(1636,855785096552456327),(1637,1153061709051388094),(1638,1153061709051387967),(1639,1261025489527685137),(1640,1819512527802261548),(1641,981897982156128310),(1642,1135026966690889852),(1643,1035947774888738918),(1644,981897982156111924),(1645,125909249401001),(1646,828761848916811924),(1647,7969822190145161560087),(1648,125907236135081),(1649,981897982156013608),(1651,140200551743650),(1652,222108462784558),(1653,702640708921819161),(1654,9445746397716005126301),(1656,88520954478620),(1658,756693258352263196),(1659,102266461036706),(1661,105015642783906),(1663,981897982155915292),(1664,15436906617),(1665,1040432131384615062),(1666,10847144917140509089798),(1667,8523251547150365376681),(1668,1008906931979452512),(1669,9445746397716005118112),(1670,9335065933273747808416),(1672,1860056473280561207),(1673,1116993323036344440),(1674,1040455773099180166),(1675,824257697989165080),(1676,140204713124060),(1678,1139536614974136489),(1679,1116971880478351369),(1680,1116976830361927800),(1681,127008761045158),(1682,9150598491985956544632),(1683,1117016417612955768),(1684,136354877866085),(1686,1148554259388268664),(1687,1139548160047980764),(1690,1720444885033271343),(1692,810732055700734004),(1693,14093884496541143916583),(1694,9150657026134043983974),(1695,9335183031808640229538),(1696,9335065932723052249140),(1698,1261021641035644935),(1700,9408915964910768808070),(1701,9150292210922579591288),(1702,8523413693229625057414),(1703,1135007721545826428),(1704,9150598490336890814584),(1705,9445746396616225038496),(1706,8523413693229625057431),(1707,8117553768722064375948),(1708,89162190343223924555874370),(1710,139105067114660),(1711,1139536614907412644),(1712,8523220015354763034774),(1714,75264155630643656852258966),(1716,77380439947316950446899353),(1718,139104932864184),(1719,4848067889464883355353859535077400),(1721,1040455772025315463),(1722,1026943871618064480),(1725,77077544414110445611589794),(1726,1026913084218744856),(1727,1026919682362253364),(1728,1153060606788083888),(1730,1076487319165960318),(1731,1153060607593136290),(1735,1008892084880678937),(1736,127001042673703),(1737,15436906537),(1739,9335183031809378451618),(1740,126458870366249),(1741,67102135271651103980306574),(1742,126455917215785),(1743,136354877866025),(1744,8744535901645330137236),(1745,8523224525002107011222),(1747,433311053604868139712348897324),(1748,512560070679870683213390626860),(1749,9408843893572164190248),(1750,1139547060535492704),(1751,3579091732647842619412),(1754,125359358738473),(1755,76473745582598280105369652),(1756,74959046177398833338679416),(1757,125354526449688),(1759,136354743648359),(1760,126456051449897),(1761,8449469073905264402594),(1762,125354526957592),(1763,126459139260440),(1764,126454038077464),(1766,12617964804668582469641),(1767,153933305774097),(1768,1130507972356915350),(1770,77379554490089513927573649),(1771,85772108308513),(1772,126458870407264),(1773,139653412798505),(1774,126459138850857),(1775,125355600699432),(1776,126459139391528),(1777,633900261816956547207403905144),(1778,29319919505387871015403545),(1779,1035951070872805472),(1781,123156577591392),(1783,1022421581367271574),(1784,42540468468895521613713903614246068386),(1787,126458870571104),(1788,126455917781044),(1792,125359358943328),(1794,126459139350649),(1795,125354527105048),(1796,15302156409),(1797,140754468757724),(1798,1585320401457176608),(1800,1144053402029719648),(1801,125359359328352),(1802,125355601100824),(1807,1139532215585407016),(1809,1031448574247501957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730338 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250c14b81df01bd 0x184c3b6877511f2 0x23043f384f50226 0xcd4183863b0b06) (w 0x56c01b80fb006a 0x3404116825f04c6 0xa5a06fc03501f6 0x8b62818759073e)) (q (w 0x774131c5830f8d 0x2d6c12f8367045a 0x37c47c89211286 0x37e4309876d0eea) (w 0x34045f28d010c76 0x225206fc0fb006a 0x3ec06f8af114fe 0x120c06f81c5006a))) (q (q (w 0x289201ac0fb006a 0x117c51b40df8b72 0x7160a9832c81f7 0x1b5c34581310a15) (w 0x1da2116c37919a2 0x11643f942978242 0x139c4ba8d2e8573 0x29d2168c677103a)) (q (w 0x1b1c36586810b72 0x22a41688d008737 0x121e01a87210b06 0x142e2b98a030ae9) (w 0x38020fbc37f03ed 0x29d4345452d806a 0x103c32545b98b72 0x71612681c4881f)))) (q (q (q (w 0x361c2e68e0b0ae9 0x90c19786fc8bb3 0x288c70485d88c9b 0x19dc2fb85571642) (w 0x14b629684e7090e 0xc0a2ecc0351bd5 0x33c4205455b8ab6 0x203421083670fc6)) (q (w 0x8346bd8281006a 0xd4406800f109a 0x121c29685511a3a 0x121c29685d916fa) (w 0x241a01ac52d176e 0x161c415440b83a6 0x121e09780c28843 0x14b616586890dbd))) (q (q (w 0x1eda2eccd931bc1 0x210a340c83f1612 0x4bc5d446cb871e 0xe3e327838e8de3) (w 0x4bc44f8c6b1819 0xd450746fd8a06 0x80610081648eb3 0x1a8a3f9c0351735)) (q (w 0x77410045a78b4e 0x2eea100cdbb00fe 0x159c1008dbb025e 0x806339800f0636) (w 0x1a0441681dd08d1 0xc6c01a820105ea 0x19cc2ec892f001e 0x17344948d868403))))) (q (q (q (q (w 0x74c1bf877d0b96 0x1f0c3f1886300fe 0x1804100880d106a 0x1764497800f0636) (w 0x1df2100c7590ce6 0x2ac03f81d306ee 0x1f0c3f188630b92 0x3c18d88351c22)) (q (w 0x1d3450940ab8ce6 0x59435d86bd0e0a 0x21c403f81dd025e 0x2ac1c789150d96) (w 0x180418d80070402 0xd4339892f001e 0x20b2055c5d90eb2 0x2aa100c84306fe))) (q (q (w 0x20ea055c75917b2 0x11a6579838f8b1e 0x18622ecc32f04d5 0x22da32dc3370cb6) (w 0x196c41d858d16ba 0x21a40ab88d310d2 0x11a445b465b913a 0x234c460865b1196)) (q (w 0x1624465446990d2 0x11a623488c10cb6 0x232a32dc121158d 0x22744698bc50b06) (w 0x90c1c7446988d2 0x662340c14b0656 0x1a043cf83f50862 0x183419584fb0936)))) (q (q (q (w 0x52c19382ed05de 0x6644958ac48333 0xddc62241998c9e 0x6662c985970332) (w 0x21a40cc858f12fd 0x5a643481691196 0x22720ccc5cb15a1 0xe3a340c86911a2)) (q (w 0x1a02365c377107a 0x1c8a340c89d0a2e 0x2302391c15102b2 0x163c2c1883b16fa) (w 0x370c52347599196 0x55c40d875914a2 0xb9c44887228eb3 0x18ac3284723865e))) (q (q (w 0x300c41d832f0e46 0x22ac1738759116e 0x311a391c7c9113a 0x55c5da88cb0d96) (w 0x22742c98723119e 0x160c4a888c08d97 0xd9c46787e909ea 0x24840ab881b06d2)) (q (w 0x214c1c786130eda 0x22740b486810d96 0x2d2a1c7c86908d2 0x1c8e465845d093e) (w 0x15a3acc33713dd 0x230a3cfc4fb02ae 0x132c49a48138ce6 0x32ac2c98597125a)))))) (q (q (q (q (q (w 0xf34328483d90a6 0x318c23c810b074a 0x1fa422e849f17a6 0x164448084d50996) (w 0x233a2c8c5971036 0x20f445b8591190e 0x232c39181dd0f3e 0x1a0445586cb071e)) (q (w 0x227423481690f92 0x16f4565416990d2 0x11a633c88b0871f 0x164628884d90a89) (w 0x29aa328c14b0659 0xca42e58491152a 0x93a340c5750aee 0x1b2e2ba857300ca))) (q (q (w 0x1c8e44d857f1131 0xe523cfc5891131 0x841e9481b8576 0x1fc5c7483d884a) (w 0x3ee27080fa90d7 0x220e2ea83c70ae5 0xae0b2802b02c1 0x1d040b280bd0a71)) (q (w 0x224609789fb0d66 0xc5401582cd02c9 0x1d3437c86bd1632 0x224428083eb1786) (w 0xd8416286d70dba 0x4bc621839906da 0x2f0c0268bb0859b 0xc54280802b02ca)))) (q (q (q (w 0x27ec3b989431632 0x1bfc381870511f6 0xb360978c43059a 0x22466548065195d) (w 0x22de50084e508f1 0xa92461c11f1879 0x23464c8861318aa 0x594171804d1651)) (q (w 0x234418883150056 0x1ddc37c8b190d7a 0x7744c8404d8c26 0x24064958b3091e3) (w 0x241e1d383a90925 0x9243bd82bb16ad 0xccc30e477b84f6 0x24a61698cfa922b))) (q (q (w 0x300c419492b97ba 0x254601a884a9297 0x1de24b8c4a713a1 0x64011873d06d2) (w 0x20924bac4a7003e 0x25d62538975138a 0x8142bf8d151029 0x7c41089750412)) (q (w 0x7c48f8a0492ff 0x203248fc209040a 0x1d7c41487250d26 0x1a144e883410cf2) (w 0x8c256856f125e 0x247c3b2801f0032 0x25d4404897f1022 0x8c00c801f1042))))) (q (q (q (q (w 0x2c3c70448118f6a 0x18f248fc8250406 0xddc328875f06fe 0x7c00c82070046) (w 0x311c31e4651840a 0x81410485750b7a 0x194640a891f0ca2 0x824102801f1a29)) (q (w 0x194640a8651123f 0x157a40ac37f07cd 0x19424bac2090406 0x194640887b50b06) (w 0x82410185a90ac5 0x13de27b8b888ac7 0x82610482031355 0x20463fc8be10605))) (q (q (w 0x324a1c1c38316f5 0x12024a9c31112a6 0x10242a3497f89d2 0xda41b788109357) (w 0x81e101801f040e 0x230a408c4d90a8d 0x5144ca48c389d2 0x199c4f84995894a)) (q (w 0x283e24f847c9407 0x11fa509c49d08f1 0x28de26584d517c2 0x3a523c57f0ec9) (w 0x12b413f4a67856e 0x25fe255897e84ff 0x1aae28d81eb0d55 0x15ca534c50d034d)))) (q (q (q (w 0x180c31986351be2 0x29d63388ca70b92 0xdb41638cd10731 0x59435d870506c2) (w 0x210c438807f025e 0x103a163c98d0636 0x1d2a206c603081a 0x1d2a207c13d028e)) (q (w 0x4a53fc0850116 0xc1c0038b171876 0x111c2268b32952b 0x201c6ac867c888f) (w 0x2aa6253873c889b 0x22fa562cc1910b5 0x122460e4ac78afe 0x279a244c8711052))) (q (q (w 0x1cfc0418245067a 0xcf410c87af12ca 0xacc66e4acb91b2 0x67c29d42b385fe) (w 0x1af434f874d0182 0x47c0af87f10d72 0xcf416082b301de 0x14ec26a8a308183)) (q (w 0x57c3f886bd0e9a 0x110c09780ef023e 0x304138415f80f6 0x1cfc305823f1566) (w 0xcf44b282ff19ba 0x2b2c221807b02be 0x1864244812f03ba 0x22cc4528ac71192))))))) (q (q (q (q (q (q (w 0x84c49384a9093e 0x216c19e821b0432 0x30646c8ac50fa2 0x30ba0afc1d31375) (w 0x186445f8c390bba 0x210c23a82fb0b1a 0x236a0cfc4a91166 0xbfc30a866f06de)) (q (w 0x30e42e6828705d2 0x20a42c688bf0442 0x67c42184a91166 0x23d2159cc371192) (w 0x1c62244c5010776 0x310c3a684891556 0x236c0b282c70d7a 0x18544388601025e))) (q (q (w 0x22cc44988d30666 0xb1e24f88a50952 0x173414382210e51 0xbfc30582e9184e) (w 0x67c15987f1058e 0x1fc25488b31052 0x1f4461b88c91086 0x1f4425488b303ba)) (q (w 0xace1e38198833f 0x2c4c2938c5f0e7d 0x26fc25e80eb1402 0x11f42ac86170c1e) (w 0x300c5e9845d044a 0xb1e2978843114a 0x13ec3d781e50fa9 0x1d3429d85370886)))) (q (q (q (w 0x196450086bd0312 0x12f40b2863901d6 0x1564236860f00fe 0x11b6265852f1086) (w 0x15742ee8c271bb5 0x210c236847d0c12 0x361461c446d825e 0x1acc47c87fb1192)) (q (w 0x117c1d8807f02ca 0x11b423d848108aa 0x28bc163812f1086 0xbe417d833310e2) (w 0x28c430b42c78c2e 0x1f44163846d8c76 0xb1e42d8ac5033e 0xb1c0cf861d11b1))) (q (q (w 0x236442d8ac50182 0x236456287d103ba 0x3045f988b28183 0xda446d40c191b2) (w 0x236c27a892c833f 0x1ca41b387f106d2 0x16ac2ae42c79086 0xb1e16388d88c73)) (q (w 0x2fac500800d1891 0x15440b98ab3086e 0x196633c892e82e7 0x19be16382b711b1) (w 0x27c4452812f16d9 0x1a7e3e8820b05ba 0x2a0235ccb7f10e1 0x5923eac501087a))))) (q (q (q (q (w 0x1b411a892d9352 0x1a2c4698ce8846b 0x224c16e812f046a 0x1d4c153856c9353) (w 0xc5c37a89530bfa 0x4bc11983dd06fa 0xb741de89a90467 0x15b6007819e862f)) (q (w 0x22cc45283171192 0x3cc07c874913e2 0x1f4417a86b90d3e 0x111c0ec87ae862f) (w 0x7442a3854d0a22 0x57c0ee88b30952 0x1f4418b81dd1166 0xc5e22e8a0e82bf))) (q (q (w 0x111e0a781550e7d 0x11740228041141d 0x19bc510815e8bfb 0x30646c80c1058e) (w 0x163c2a88be71085 0x87439f415f84be 0x57e2c7815f1086 0x90c14383550659)) (q (w 0x5445c982ef137a 0x19be30980c0858f 0x210c34fc58f0181 0x10b45de46b98436) (w 0x13d459981231516 0x1bd623984f109be 0x1cfc59983c91865 0x1fc408584f309c2)))) (q (q (q (w 0x11cc37a88db06e6 0x1304599447390b6 0x15641d883c90c1e 0x117423c81a71866) (w 0x1bd61b4885a834f 0x1b5c15085a912dd 0x210c03a82170d0e 0x7741b2858f02ce)) (q (w 0x1240d3849d1166 0x224c46988290e7e 0x1bd446d82df05c2 0x1044b6887108e6) (w 0x3bc42d82f705b6 0x296a020c7d10416 0x1af434a80410216 0x1ae442d866f0eee))) (q (q (w 0x41c0af40418182 0x2802020c0c10082 0x200c24b84b9085a 0x1143fb825f034f) (w 0x20a4250847d08f6 0xb7e020845d0182 0x28020d3c45d034d 0x39c30784bd0566)) (q (w 0x20a412f815f034e 0x11ce2ac804508ba 0x1ae62b984330925 0x117423e847308f5) (w 0x2842239c0c10082 0x15cc5118d8505e2 0x181c07646f5940a 0x1aa44d1818f0ea7)))))) (q (q (q (q (q (w 0x1fc437a848f078e 0xb1c438895901ee 0x210c10d821710b6 0x1a5412f815f0b1e) (w 0xec4238866f0eee 0x117410588290ab2 0x30416f87d10082 0x13843f8418f88e6)) (q (w 0xf1c4b68b3301ee 0xb1c37a885b10e2 0x210c14d85ab0436 0x57c2c78551185e) (w 0x2d7c105882904be 0xb7c3e8818f0082 0x161442140418182 0x1040608447043a))) (q (q (w 0x23ec3b6866e82bf 0x15dc16e822f0626 0x49410d85f910b6 0x154423980410922) (w 0x2faa0c7c15f1192 0x55c2a8825f9ae6 0x12440af88c9031e 0x6a020c4730082)) (q (w 0x29920afc4f309c2 0x10444a418f878e 0x13946a940418182 0xb1e2308bee8537) (w 0xda442d821b1129 0x104452803511b6 0x10634f88430182 0x1b8c0e988070201)))) (q (q (q (w 0x341400088b902ca 0x334436986a70d8e 0xc441be83790626 0x78c52f40c1825e) (w 0x966286825885bf 0x111e22286790a85 0x11ea239c5211401 0xed4023448f89c2)) (q (w 0x17e6089897e8ab3 0x19be230810d08f5 0x1de2a8807715a1 0x231a24cc5170931) (w 0x2d4a34fc8bd0afe 0x184c42b46a78ce2 0x1b8e09f84968d53 0x1bd61f683f509f1))) (q (q (w 0x12e4213840919b1 0x21ae43585388fef 0x2442449c3b11601 0x22e62a3854d0896) (w 0x21644a9c4dd1431 0x112c2228d4119b2 0x25fe25781eb1172 0x216448884ed1431)) (q (w 0x22e44bf8db71ad2 0x12be33c81eb095e 0x282245cca6b17d5 0x323c415847d076a) (w 0x309a488c4ad1a72 0x182422e825f0ea2 0x12bc42680111222 0x34e400a84ad191e))))) (q (q (q (q (w 0x12be497800e8023 0x21623a8ca0310b1 0x15fc4284911927a 0x216448884ad001e) (w 0x1d4642787511096 0x1d4442c86670fa5 0x24e437e87b88ea3 0x21623e9c2550c22)) (q (w 0x19cc257491194aa 0x12be42c842110a2 0x299c42287d310a1 0x216448884af066e) (w 0x212a257c75110b6 0x12be42c84af190e 0x1d4604c844f17f9 0x36022edcb830bb5))) (q (q (w 0x55c31547d3889e 0x5540a789069223 0x5409148039006 0x35046a98cd88247) (w 0x336249ec1fd153e 0x21624bfc4450896 0x12be257884d17b2 0x30ca4d1c5170a8d)) (q (w 0x2ae461349a9879a 0x113e2278cd89377 0x27da2cec5030b39 0x26fe2b9857500ca) (w 0x3362076c2f101d9 0x37423d48b7916e 0x1de445b84d904b2 0x63c4158be7098e)))) (q (q (q (w 0x37e4574858f0aa2 0x183a45bc45d093a 0x37407084950982 0x69c073860e81c3) (w 0x38423d847d097a 0x30ba073c55108ba 0x12f650081a78b56 0x1de407382b319b2)) (q (w 0x15444158be7098e 0x13063fc8df90b1e 0x2ba2191c32302c9 0x1d4c26444c18982) (w 0x11c45008521032a 0x1f62264c45d08ea 0x132c26a847f0216 0x188c3b787810c7e))) (q (q (w 0x157442c85a10c26 0x162422e84c9124a 0x1de40a782b30b06 0x163c4158be7098e) (w 0x13045748df90aa2 0x13265138d7a8983 0x336c26484c110b5 0x20ac5f384c70ef2)) (q (w 0x37e4574858f0aa2 0x2132260c45d0ff2 0x39a260c4c1116e 0x55c24d4017802e) (w 0x1d403686868993 0x37e45688ae88ea7 0x36e06d8429084a 0x22de654889114d5)))))))) (q (q (q (q (q (q (q (w 0x304a492cdf915d2 0x25fa4fbc79b03be 0x36e06d885912a6 0x10ec66c844913ed) (w 0x36c42684090996 0x140c4af853492a7 0x254c1fa892510b6 0x36c42684cb0876)) (q (w 0x71a06dc4c11096 0x150430b49258152 0x36c42b884d0a7a 0xb360ee82cc8a7b) (w 0x12bc2a0c4e11431 0x257e06d885712a7 0x59a4fbcb7f1089 0xbe03880bf005e))) (q (q (w 0x12bc47189b50c31 0x336205fc7411242 0x280e204895f0892 0x5dc1bb88eb1271) (w 0x2fc383885b04f2 0x14f44af8cd90e9a 0x1ee406d88570812 0x132c21d81df0a76)) (q (w 0x280c3cd40bf8a7a 0x117424940bf817e 0x12b405f884b02ef 0x36c42b87f70f72) (w 0x10244af8cd9084a 0x5de24f8176817f 0x9e403683771529 0x216c0b081650056)))) (q (q (q (w 0x13e40cd8887025e 0x23e43a686bd0df2 0x132c29d87411242 0x212c05f81dd0876) (w 0x1fdc66c842502ee 0x102429e852f12be 0x36c42b84af0c76 0x283461c8850817f)) (q (w 0x2fc4fb882b0b0e 0x10244af8cd90852 0x2fe06d88570a7a 0x368c50685ad185d) (w 0x4946ce88450ff2 0x1d3435e882b150a 0xeaa13cc1dd0a76 0x1594664814d043a))) (q (q (w 0x179c67d8c1d0aba 0x21442bf884f19c2 0x11c413c88450ff2 0x215c29e80bf0c2a) (w 0x10a621d84cb01b6 0x9e421489d91451 0x14ec3a0884508e2 0x14f40ee843b0996)) (q (w 0x2fc06d88570c2a 0x10ac18c86f484f3 0x73c06381c88633 0xc6466c8453097e) (w 0x216c28188ed06ee 0x1fdc54281250cda 0x2fc297863b0812 0x1d04490874d0d7a))))) (q (q (q (q (w 0x77421d84cb0a76 0x36c42b84af0a7a 0x73e6638850818f 0x31c18ccb151055) (w 0x211406d885704f2 0x31c34287b8818f 0x31e06d8857108a 0x132c281873311c5)) (q (w 0x12bc29e843b1452 0x31c05f80db10ae 0x31e2128176817f 0x1fdc063895319b1) (w 0x212c06d88570812 0x149c66c40bf817e 0x2c466c40c78a42 0x173c2928aa681b7))) (q (q (w 0xab6156865484f3 0xaa2204cae910ad 0x10f429a44298102 0x2fc2a3442b8a0a) (w 0xf3424b40bf8a96 0xbbc0a8832888a7 0x12fe08b8ad28927 0x27a229ec11711d1)) (q (w 0x2f4c18b80e90972 0x6dc02e8779020e 0x215c02b84bf092e 0x514250845d0982) (w 0x179e08989928a97 0x19563ec895512e5 0x12bc32a819b1431 0x152c0a284c110ae)))) (q (q (q (w 0x4743e5454b8942 0x15c06e83a68cab 0x2112399c17718be 0x59c4a6807f0632) (w 0x1d343a086bd1242 0x77425786230a6e 0x24c32a86f48633 0x3bc18c84fb18be)) (q (w 0x12bc31d854b0f72 0x132c4f88679109a 0x15c0a783a68f97 0x31c3fc817718be) (w 0x1f2c074847d076a 0x31a3e5c1cf08ba 0x2f4c23c87330762 0x1fe40e787cb18c6))) (q (q (w 0x55422947cb88ba 0xc62474c45d0fef 0x23a432a87d909aa 0x2134257854b0f72) (w 0x3bc3e589f10cf2 0x195450c431989f6 0xc66257831918be 0x5dc1e3854119b1)) (q (w 0x3a423d80c7095e 0x31e22e87cb0632 0x48a18cc4e11469 0x130442b4123803a) (w 0x355a063c0c70a83 0x76c667454b89c2 0x1f2e5e786f28cab 0x15020cac1951621)))))) (q (q (q (q (q (w 0x2c72063c0c7093e 0x150638c836d144a 0x2d7a4a9c1dd0a71 0xa2c026495f876a) (w 0x264e3348bfa92e7 0x127c631873317a5 0x258c43e49e988ba 0x1bbe0aa86ee90fb)) (q (w 0x31c4b1c9d110b5 0xdfc47549f7893e 0x21041a087ce9407 0x7e628181f89413) (w 0xcf4613860b1801 0x29ac2168bd4941f 0x119e23389c09447 0xb9c17f831f0d1d))) (q (q (w 0x69415d832c9383 0x54453541a58492 0x15dc2ba832d085e 0x11843078355003a) (w 0x270215dc55105ce 0x11841ac82bb021a 0x43418142bb8aa2 0x92414382211383)) (q (w 0x289e15d802305ce 0xca414382fb10b9 0x8c17380dd034a 0x21762a88a270576) (w 0x692513c2210605 0x21745138287029a 0x69617380230576 0xaee4128203161d)))) (q (q (q (w 0x177e2ee85df0a85 0xc6c42ec58f1119 0x18e40104a278bba 0xd54307845f1402) (w 0x15c45358063065a 0x2e4c612828705ce 0x15c62e5891f0aa2 0x934112885d0e49)) (q (w 0x158453d83a490bb 0x177418d885c9453 0x15dc1268a29128e 0x247c2a881a50ae2) (w 0x9345148b650aba 0x6942a885710aee 0x8945144571923e 0x15d42b9824d074e))) (q (q (w 0x15c448f81a50aa2 0x157451385728ae3 0x8945b28725074e 0x15440d28a290436) (w 0x163c2ec872490bb 0x17742f0831b1042 0x80c10289750aea 0x15440d2885d0032)) (q (w 0x17661e68ca4834b 0x1786309877111bd 0x15442b885d90349 0x15c623189b2834b) (w 0x15723b8c1471585 0x92c34c485d9402 0x92e2a88a0110ba 0xcb419582e70695))))) (q (q (q (q (w 0x13642728ce291bf 0x26ce176897a928f 0x28fa14bc10d052d 0x1db447c87770df2) (w 0x2a8c0358686944f 0x16242c187869453 0x2a3c29c47878c9e 0xc4a51ac9690a6e)) (q (w 0x265251fc3111a0a 0x6240e54a5f878e 0x103e0a5840e8397 0x6f214bc119052d) (w 0x118c53441bd83da 0x1b8e23286e294cb 0xc622f3c4ab0bcd 0x20740d0431988be))) (q (q (w 0x156608e85588343 0x9f235cc3c70d71 0xeec3ea427d8b26 0x1f561648a488777) (w 0x23421ffc3ff1639 0x47c53c481d86fa 0x8d6095823491a3 0x6d2524c583118d)) (q (w 0xb744fe48f791ee 0xabc36549fd825e 0x143a533c5ef0aea 0x33b2287c6710c66) (w 0x231a26ec4dd0a22 0x147453a4a698b0a 0x27e4157857494eb 0x160c3f342af8c06)))) (q (q (q (w 0x2a2e2c7884094f3 0x163c41681a51055 0xfac28382ac951f 0x1d7a156c7670ec6) (w 0x1d8e1d383a91672 0xd361a7834d0621 0x8941da86991b31 0x841e58198869f)) (q (w 0x30fa0ccc5510c72 0x11142a247678cee 0x14fe085853e953f 0x26ae28b89ab1539) (w 0x2a940c0805d0931 0x5144ca84a503d6 0xd45ec88c48933 0x79c4d14aa39136))) (q (q (w 0x2a8c251867509de 0x112c6868cd68947 0x34bc680467589de 0x19dc2a486750c5e) (w 0x145c27784a3118a 0x31f2251caa303ce 0x336c143441f883e 0x15266f7898709df)) (q (w 0x13be30582ed09dd 0x152619382ed0a91 0x235a33ac0351081 0x281457549879516) (w 0x144440849a39492 0x2a8e2bf88bc9023 0x11a629784690e91 0x132552c587118d))))))) (q (q (q (q (q (q (w 0x9d613b827506f2 0x1a0213bc0891a9d 0x1d340fc46818486 0x8b2553c6b30d7a) (w 0x17244dd422d87ba 0x148c33049bb8cda 0x30ac46d4ab98c66 0xcec4188aea958b)) (q (w 0x2a62418c2b711ae 0x2a2a54cc4bf0c1a 0x12c5134a8b9062 0x126c264825e8097) (w 0x320a264c4630a42 0x261a513c45f09b2 0x4645454987867e 0x12fc01c8ba69517))) (q (q (w 0x187446b44bf8232 0x46441889871516 0x12b454588d69063 0x1c1c47548319062) (w 0x261e173832891d7 0x239a545c4f516e5 0x2a440b348e780fe 0x105c2dd4a9182c2)) (q (w 0x140c69a429d853a 0xa6c42f80be882f 0x140c2cf40bf8ce2 0x2b2e2b3888090bf) (w 0x23ec47c8a830621 0x2b4e1d984809507 0x2a822f8c2d50be1 0x1ccc5d74aa183ce)))) (q (q (q (w 0x1c1c501473388ba 0x23ac3a64af18f22 0x211442f885a91d7 0x21342578b1513a2) (w 0x2bce4fb884b17e6 0x253e161894f082d 0x1bfc382894303f1 0x286e5798a1a95f3)) (q (w 0x2fd42de8c391b39 0x216c490884b0a06 0x20ac50d884f13a2 0x213425789f715e6) (w 0x172c61c4b0197e6 0x117c010858710a2 0x14fc23d83b10ef2 0x132c3ec84810052))) (q (q (w 0x14dc5d980ef142a 0x1d04035816502ce 0x7744238b010d66 0x213c4e8885b0a06) (w 0x12bc579882b1436 0x27dc4258bf3109a 0x1ae579882b00fe 0x5ea50dcaf111c5)) (q (w 0x255442887950022 0x274442d86931436 0x212c2578bf3109a 0x18443dc893913ee) (w 0x30e2008c06b136a 0x11845d7847d02e6 0x1e6c04380810ef2 0x21343498a1b10a2))))) (q (q (q (q (w 0x27dc42584af17e6 0xce430889390682 0x1ee40b8816b136a 0x1874008896300d6) (w 0x12b4008c4af06de 0xc411c825c80d7 0x774548894f06c2 0xc600086cd10be)) (q (w 0xc44158d551ac9 0x1c6451580050ea6 0xae429c843d07d6 0x1af436889d31286) (w 0x1e343c784cd09a2 0x16f45fb89350f22 0x217c2818845184e 0x212c56f885b0c46))) (q (q (w 0x12bc42388530ff2 0x2fcc42687b903ba 0x1232002c9f70ace 0x23b43c689d307ae) (w 0x216c1bb8503018a 0x35943368d07024a 0x1fe45bf83370486 0x212c2578bf3109a)) (q (w 0x21343dc81dd141a 0x1d04242408197e6 0xddc6f289fb0582 0x2f1c2e489bb09f6) (w 0x211442f885b0cda 0x774257884b0102 0x127c5f9884d0f72 0x44002860b0aa2)))) (q (q (q (w 0x2060e7800580d6 0x19b4062cb7f0841 0x99c5258a8082d7 0x16ac56c856509f6) (w 0x2ae45008cd919c2 0x2fcc42687f9196a 0x28020b8c66d1856 0x17b42e78a1901f6)) (q (w 0x339c67b85ad19c2 0x5ac1a181710716 0x21340ee84af0ff2 0x1ee43368c2b17e6) (w 0x4bc062884482d7 0x3163dc866d02d6 0x13543bc88550fb1 0xca41da86ad0482))) (q (q (w 0x15242778ce106ee 0x21343fc80e3183a 0xcdc257862317e6 0x1e6c16b840481c7) (w 0x2a043bc8443043a 0x38c0928153029a 0xcdc5f9884d0a06 0x188c44f88450842)) (q (w 0x12bc44080c510b6 0x213403587b903ba 0x204002885117e6 0x1424f884a800b) (w 0x2d4442b40058022 0x24141964011800a 0x123409280110486 0x2fd420f83770b7a)))))) (q (q (q (q (q (w 0x1db447c892111da 0x14240ad800f10b2 0x1ae00288570c26 0x2862040c0050d51) (w 0x1c641fe8cd90632 0x194c14484fb11aa 0x172c1438bf5104e 0xbb44828d230b7a)) (q (w 0x214c3fc86070c16 0x90c0358623108e 0x2164040876d1242 0x3532035c15b001e) (w 0x16f43298377038a 0x31612184830aea 0x312071c0050811 0x248431180e30aa2))) (q (q (w 0x3c42c80810eda 0x2a22035c06b02b6 0x1ac5a84081812e 0x1ae42d800510ae) (w 0xcb2062c55501c5 0x11940a882ef143e 0x87410b8779050e 0x13bc5bb40e38ff2)) (q (w 0x2c3c42c8c4706ee 0x61469185bd01c6 0x314427855116b2 0x1ac42587f90486) (w 0x1ae002885710b6 0x215c062c307151d 0x162c035884f000a 0x1442b806b1056)))) (q (q (q (w 0x215c12a80c480d7 0x1442b8d7f000a 0x2a3c6bf40c584aa 0x1ac68b40e3860e) (w 0x1dec2778ae882a3 0x20ac4bc81510c56 0x1fe403587b9018a 0x1ae183800510ae)) (q (w 0x1442b8caf15d1 0x215a035c06b0486 0x1ae035800501c6 0x215a062c1df0ead) (w 0x1ac071c0051bf2 0x123401583c080d7 0x14d4200863e82a3 0x140c0df416b89a2))) (q (q (w 0x113a0b9c85902e3 0x13344e541bf8892 0x212c4a88172838b 0x21340358845018e) (w 0x215a0b9c00510ae 0x25720e7c00518fe 0x1e6c16b808d037e 0x10f466c853903be)) (q (w 0x216c008884d01f6 0x1f640f1841902e6 0x184c3ba89431766 0x215c241895110b2) (w 0x8e64268501000a 0x1dd420d894312a5 0x1ee40978613091a 0x14040e788f90472))))) (q (q (q (q (w 0x1442b806b108a 0xf6c3ee41cf909a 0xac3b688f90d1a 0xc8c02587770d7a) (w 0x214c0878613025e 0x4bc62181cf108e 0x1ac422884d0f72 0x215c241895110b2)) (q (w 0x21343dc81dd000a 0x1dd44a187b90e8e 0x1442b884d0c26 0x1ee40ee884c821f) (w 0x113456587dc8473 0x584015804b0026 0x134426a82390646 0x1be435e88f9021e))) (q (q (w 0x4bc30987770eda 0x211442388530f72 0x2164008825500d6 0x1442b848312a2) (w 0x1fec226410f909a 0x4c6098868d08b2 0x162442788911bf1 0xfac09880290ef2)) (q (w 0x214c42384d11456 0x4412a81cf099a 0x1ddc37c817310b6 0x2164309876d11f2) (w 0x1442b848312a2 0x8e6426806b108a 0x12c1f18589075d 0x1c4c11c8001077e)))) (q (q (q (w 0x14c416f86130eea 0x132c087806b108a 0x1b5438584d50fb2 0x1334429884709a2) (w 0x120c4a88859109a 0x73e0e7800510ae 0x34c068809901b5 0x34e0f182d7011a)) (q (w 0x213421d84430f36 0x3ec0e783a30022 0x1f64087817310b6 0x254442c884d09aa) (w 0x36e00288570906 0x34e07d81bf01a5 0x1f6406d81df0f36 0x216c008884d09aa))) (q (q (w 0x120c4a8885902e6 0x36e087800510ae 0x5cc42d80d30021 0x250c107879b1306) (w 0x254442c86130eea 0x213400288570906 0x212a069c0db021e 0x1442b80d30982)) (q (w 0x34c25580be81a7 0x34a05fc0d303d6 0x129449e40db83d6 0x1442b89510cee) (w 0x1e5c4bf410f81a6 0x248447684fb0a8a 0x255427486130eda 0x1ac422837f01a6))))))))) (q (q (q (q (q (q (q (q (w 0x1442b80bf10b6 0x43c42c8a190336 0x12ac06940bf81b6 0x31c42540bf817e) (w 0x1ac422837f14c2 0x2fc3dc800510ae 0x29d442d400581c6 0x1fe400880e3000a)) (q (w 0x4ac6a2400581a6 0x1ae31b835a8023 0x342a05fca9905e5 0x154461240c78a32) (w 0x2aec323830481a7 0x38e33b899a81b7 0x5ec0be808d0689 0x5ce27089ce821f))) (q (q (w 0x2b4a0dfc5250a3d 0x52422941cf89ca 0x97643a80048473 0x99e17383310ea9) (w 0x2f3a1adc5c900ed 0x1be458f438b9466 0xebe20985ba8747 0x1cda1e0c8310f9d)) (q (w 0xd444d43d792d2 0x100601a889687b7 0x259a202c0351131 0x185c19e80050ce6) (w 0x36842af44098c3a 0xda4002441b91de 0x2172226c86f0843 0x132c17d847b08be)))) (q (q (q (w 0x17742e589350abe 0x140c61381dd0b7a 0x19e443888630c46 0x113417a89b50cda) (w 0x185c30e855110c2 0x97c229444f90de 0xb1c125425f879a 0x1d7c0738cd31402)) (q (w 0x117412f86b90ffa 0x29ea204c5510812 0x113c2a884090bfa 0x12a44314409938a) (w 0x114e2048813089f 0x1022242c9bf0be5 0x86c210444f889e 0x114c43785dd0abe))) (q (q (w 0x12be2a8844f184e 0x21bc257898d0841 0x114c22644af88a6 0x130624f8860889b) (w 0x24d228fc49f0811 0x77456f88710a06 0x16f420484ad0f76 0x21842a8844f184e)) (q (w 0xd6c438451f8a3e 0x114c437851f0c46 0x1c6401883ea8a3f 0x14e40b3843d0026) (w 0x172c45c804903ba 0x1b444e989430572 0x1e443c6878f0d7a 0x2d744388bf70a06))))) (q (q (q (q (w 0x127c3dd886100fe 0x135426684d1095a 0x21a400385670a3e 0x16f4229886f0812) (w 0x20b42a8844f184e 0xc622682f5095e 0xd9414182c30db9 0x10fc4908705055a)) (q (w 0x36bc35986bb154e 0x140c03f81dd02ce 0x10261618ce88507 0x24844a189690559) (w 0x102437f870515f2 0x3e4079868b0d1a 0x228c281812d0506 0x774467888f093e))) (q (q (w 0x210419c87cf055b 0x159c5bf86190c2e 0x309c2de81a5000a 0x11362a88adf11b6) (w 0x2d9414185d91145 0x138423d853f01de 0xd9c3f7885d08be 0x172c2de8567055a)) (q (w 0x2b7c46d88cf111e 0x11342ee855d0abe 0x6940028551184e 0x13bc34042839082) (w 0x1f3c1418337162a 0x15445c982bb0d0a 0xab623380248507 0x69400283690505)))) (q (q (q (w 0xaee34287ce8507 0xa0a226cd551331 0x125a141c0311026 0x11a4458431f863e) (w 0x114e0d28420889f 0x3172233cc59089e 0x113a257c6370976 0x119c01844bb86d2)) (q (w 0x124422640318506 0xc94195860b100a 0xa0e58a8243066e 0x28a2226c9ed0919) (w 0xc45dd44678572 0x13be1b686dc8923 0xac0b0836f0025 0x23e415c874d0d7a))) (q (q (w 0x147e0ee85370e82 0x14961e385270935 0x36d2298cc030009 0x24ac68445358062) (w 0x20343ac8d650506 0x14d441a83370486 0x283a29acbf310c6 0x16ee66e85498b9a)) (q (w 0x141b787db023e 0x14d4248882d06d2 0x17f619e84208be7 0x1246248882d0be6) (w 0x2ac256833d001d 0x21bc4e28a550062 0x1ec5ef45f38922 0x27142f984c08c57)))))) (q (q (q (q (q (w 0x2dfc248c49110de 0x14d4037831e8983 0xc84419431f8922 0xc6c018800f0643) (w 0x124430c83390982 0x17ce018867e8673 0x27c419c84c11082 0x13062c687b68673)) (q (w 0xc6c00283690671 0x57c63143398922 0x17945ee83a68c7f 0x14d461388050bb2) (w 0x124419b84930672 0x1082323c9110c16 0x194e29a80311806 0x1f5c42a811d074d))) (q (q (w 0x3424b8bc106de 0xc7c4d48bd102ae 0x1fd44f7849f08ba 0x385424880310ca6) (w 0xc7e01883210062 0x54c141892b1399 0xcdc4048d65029a 0xcdc4f784910486)) (q (w 0x1a1418f43218922 0x17ca18fc4910642 0x191a190c3390ce6 0xc8442083370486) (w 0x124418f88251146 0x279a18fc3390ce6 0x1d043c187ad04ee 0xcdc12189d91aca)))) (q (q (q (w 0x120c15d891f0a06 0xce43398491063e 0xc445e816f0a6a 0xda413bc3390ce6) (w 0xc8636c84908577 0xaec0028b230921 0x269c5618be0892f 0x383424645f385ce)) (q (w 0x1e343c789d31286 0x17cc09283bb12d6 0x188c281856706da 0x125c190836f1bae) (w 0x9dc15d80050666 0x9de2488535063e 0x22fc2488b151459 0xce433682770062))) (q (q (w 0x9dc01887288577 0xa0a018c3390cda 0x18f4020826b1252 0x210c12182bb0c2a) (w 0xce433682770062 0x8fc69140318922 0x2702141ce0b04ef 0xa3430b42bb85d6)) (q (w 0x163445f855100ee 0x249c21040778082 0x1dc42186171462 0x9b218fc47500ef) (w 0xecc1d482451566 0x144fe85e51b0a 0x1154304846108be 0x20a423d89270c2e))))) (q (q (q (q (w 0xc7c5e988a50082 0xc8601882b70fa2 0x9ac034822f1259 0xbd42b6426b84e6) (w 0xc1618280048673 0xadc02086150672 0x125e2b680048923 0xc842488535931a)) (q (w 0x2f4c4528843056e 0x67c0024321863e 0x229424b84ad08da 0x11ea0cfc31f17a6) (w 0x1ca2236c041180e 0x3172248c5cb1402 0x34c14382e90c6e 0x5424883f11016))) (q (q (w 0xc1c613865f0b9a 0x2f4c01882551052 0x1ca2235c46d08d6 0xe82235c46b0aa2) (w 0x11ac0cf43a189fa 0x2fcc459831f0642 0xf1c2938176833f 0x67c2388076863f)) (q (w 0x117424f8478833f 0x24bc29a88428643 0x22fc2c689f1114a 0x11ae020819f0d32) (w 0x236a236c49f11d1 0x1fc459984f106e6 0x3740858005036e 0x12e4236873f0616)))) (q (q (q (w 0x10434c88290e66 0x67c18b832108ba 0x47452d4373893e 0xc5c1b98121000a) (w 0x1a645174373833e 0x9aa0cfc041033e 0xbf416d82e919ee 0x77419c80051052)) (q (w 0x22cc23586150082 0x12b43e8812f0952 0xc41b988a500ee 0x32fc3324077833e) (w 0x6ca0cfc5d50a56 0x13cc05081b50372 0x33542958bc68367 0x3ec4dd8ce70366))) (q (q (w 0x1fbc0778567123a 0xec07b807706d2 0x33520dcc15b05ea 0x1c643f783fd01f6) (w 0x23cc28084fd06ce 0x67c3638a3f00aa 0x159c4678cd10da6 0x77412a8307000e)) (q (w 0xc4c0ad82f50076 0xde41be837705ba 0x31c435988fb1876 0xd941b48031025e) (w 0x1202ac0770372 0x15603b8055189a 0x2a5a0cfc55110b9 0x17f450489c5001e))))))) (q (q (q (q (q (q (w 0xd0419e82550c22 0x9ae5f987c28373 0xbfc11f860b1a45 0xdbc3d8811f19ba) (w 0x6e41b48005056e 0xadc4e1861885b7 0x13040dcc2db0372 0xc41bf8076856f)) (q (w 0xbf62ea8c5085b7 0x19b416dcccd05b5 0x20d41ad8db48673 0x121b9c1b90c9e) (w 0x11b61b4846b9832 0x83444b447184d6 0x271452a84a7067e 0x9ac1b98471089e))) (q (q (w 0x2cea106c26b0cb2 0x3841d2426b828a 0x388c12f86b91402 0x2a5c22e832117a6) (w 0x6e401883070c22 0x117c24740e18aa2 0x70e0e18be28643 0x26bc50d81e50f25)) (q (w 0x11c625e899e86e7 0x1edc08f837302e6 0x1dc1b787b10b96 0x6e4018855115be) (w 0xda4002820d1872 0xdce3e082b70f8a 0xdca214c1e90851 0x1774497437388da)))) (q (q (q (w 0x83461c85510abe 0x123e4dd807688db 0xada248c37706fe 0xade21083731552) (w 0x10861b98aa90841 0xa1c1748a1108e1 0xacc0028c250b9a 0x1f141b485511872)) (q (w 0xdcc10686510842 0x2ac44c42b7856e 0x6e44b88b5d117a 0x12bc4cf4373856e) (w 0x192414381ff05d2 0x262c2eb8343161a 0x30e41e2862d0cce 0xdcc3e287cf0aa2))) (q (q (w 0x8340dc8031060e 0x1f3a0ffc2b70ca2 0x35ba1b9c2b71562 0x19441b9862f0c62) (w 0xd0c586820d1872 0x6e401883070c32 0xdce2a882b70f9e 0xdcc2da87bd185d)) (q (w 0x1f3c33982b70f9e 0x18bc26f864a86e7 0xadc1b987c4878b 0x22641e3826a86e7) (w 0x30e445e84ad0156 0x83415b81b90b96 0x1c441b9426b86e6 0x9fa210c2b7117a))))) (q (q (q (q (w 0x217422e86430826 0x83429780e11402 0x185c24185510ca2 0x10841358373094e) (w 0x12b439e824a81c3 0x38445c80150042 0xdcc0dc8031060e 0x386210855104d6)) (q (w 0x1c1c50184290f59 0x2e042f1803d0f22 0x2714451884108da 0xdfc15b86170e7a) (w 0x16f41b981ff00ee 0x154445c820d1872 0x6e407083f50842 0xdcc2568031060e))) (q (q (w 0x1140738b64807b 0x97c2ee855f185e 0xf425384630c2e 0x38421085511872) (w 0x6e4018830706e6 0x5ba01ec651041a 0x271401e82b70372 0x5be27a87e081c3)) (q (w 0x6e426084ad01c1 0x6c4ef403d807a 0x6e61b787e281c3 0x1bc431e41ff889e) (w 0xee41d3876b0e96 0x92e53e8840841b 0x300a12fc28f1301 0x15d424185dd12ea)))) (q (q (q (w 0xe9c0378617123e 0xf43b587250756 0x309c709406f924e 0x120453583b5085e) (w 0x2cac090860908ba 0x1be337892700de 0xc1c595860917d5 0x9ae03789270062)) (q (w 0x1bc13583ab17d5 0x19bc4938031060e 0x9ae4938e1280df 0xade097828f150d) (w 0x252c15b89d100ed 0xf40ee89270062 0x217c3368076856f 0x2ac30b82b71082))) (q (q (w 0x249c018803d1296 0x310c1fb82cc856f 0x21043cc83610776 0x4bc18380071076) (w 0x23a415b826a86e7 0xbec146426b80de 0x154430e861708f6 0x172c5008198851b)) (q (w 0x1834237855a8333 0x120417d869887ef 0xa3422f819885f7 0x104e037826b15a2) (w 0xbee30e8a0105f5 0x117c17d82b71c25 0x104c03783cd0796 0xa342ba42b7924e)))))) (q (q (q (q (q (w 0x19415b826b0aa2 0x1f82032c06f0826 0x32c4032406f86de 0x9ae21286ea80cb) (w 0x292032c0650009 0x29606880cb052a 0x12ba065c94b112d 0x30a442e828705f2)) (q (w 0x15442e685dd12ea 0x30e40ff428d81a6 0x92a14ac6f5051a 0x7fc0ee825f1806) (w 0x185c3368077052a 0x32c4265861d138a 0x14493803d00ca 0x13ec0bb41ff8062))) (q (q (w 0x338c31183c70d5a 0x97c0658c031082 0xc401e81dd06fe 0x185c3368077124e) (w 0x9ec1d78a6682ef 0x172c2b986cb084a 0x2ebc022847c84bf 0x97c30586090606)) (q (w 0x32c426581771742 0x5de0188307124e 0xbac2308bf118b9 0x315c365876b0502) (w 0x20d41a78ba10b96 0x97e2a88031060e 0x97c61c85cb0519 0x185c336861d02ee)))) (q (q (q (w 0x13842798cb1124e 0x1940ff84f5023e 0x1a6c0534065800a 0xc545828c4a82ef) (w 0x1e443c686f913a6 0xf4097837f193e 0xe8c3c841ff8062 0x4bc1bf8c9f03fe)) (q (w 0x7fe3118031007a 0x70a12fc51511f9 0x7440e987e3023e 0x180c305877d194e) (w 0xd6c56f85c91996 0xb6c03f80050c9e 0xc424f8897106a 0x70e03284a9007a))) (q (q (w 0x6245d085f11705 0xc0c5f184f315c6 0x182c2a8831911a2 0xa3608f880d0c06) (w 0x315c2b9844914d9 0x74c3f1828d090a 0x1fc183877d03a2 0x1f543d180050c32)) (q (w 0x225c097883505b6 0x12a4018803d093e 0x7fc6da428d80ca 0x13ec14685bd03ff) (w 0x225c0e180770b3e 0x20d4018803d093e 0x4a0e1c0650952 0x1c2ff82e50916))))) (q (q (q (q (w 0x10944fa428d860e 0x315c36588b9011e 0x229c2a8834f15a2 0x16f43be81d10b1a) (w 0xdfc3ea87a303fe 0x1fc0e1866d00ee 0x140ad8307106a 0xf424f8897025e)) (q (w 0x70e03284a90062 0x33740ffc11f0371 0x194254833d04ee 0x7fc17f4277800a) (w 0x70c19e82770c16 0x70e03284a9000a 0x2ac2d48c5312b5 0x113c52a8673067a))) (q (q (w 0x127c44b80050386 0x123a0e1c0650952 0x1acc542884110be 0xf409781c303ff) (w 0x221c03b42778062 0xa5647c89211376 0xf4018860104ee 0xc213bc0050386)) (q (w 0x7fc0e1803d052a 0x1413b861518d2 0x19401e8031025e 0x185430041ff8386) (w 0x7740ff427798d2 0x16ea0ffc1c3007a 0x140e1811f067a 0x1aa0ffc1ff052b)))) (q (q (q (w 0xa1c22f82e906b2 0x30e432f85cd0332 0x20244a5855101a6 0xf40188307093e) (w 0x7fc0e18065000a 0x1ac2a4800480d7 0x47c66e41998386 0x1ac002833d0332)) (q (w 0x66608f800480d7 0x4c37b872f0cf9 0x1acc03a8161152a 0x4bc4fd877d025a) (w 0x32a0ffc307000e 0x140ee81ff0a52 0x1ac1bb819b0a5e 0xd6c018803d052a))) (q (q (w 0x2f1c27d85c90c9e 0x7740e141ff8386 0x240c31c42b7807a 0x38601080e085b7) (w 0x29340b342f9855a 0xb6c20880ef03ca 0x317422f82f90c72 0xa5415b803d0aa2)) (q (w 0xd4c1aa800505d2 0x127c06542db80d6 0x1e4435e82db0197 0x16f42e5881b193e) (w 0xf42978065000a 0x1ac14a8031060e 0x7fc03b86230386 0xb6c61c80ca85b7)))))))) (q (q (q (q (q (q (w 0xf42978065000a 0x228a065c1c3052a 0x9dc0658065093e 0x2102065c065000a) (w 0x27ec13b86b3150a 0x32c09785030b3a 0xa540ff8077056e 0xf4018806b06ee)) (q (w 0x1ae0e18065000a 0x27ec2e4850300ed 0x70c01e80310efa 0x1acc03f84910197) (w 0x4bc0e181dd150a 0x32a0ffc031007a 0x221c3a980770672 0x23ec47c8921100e))) (q (q (w 0x77418380070ace 0x1b24018803d0386 0x59407887528197 0x28ac06586b30816) (w 0x70c0ee8307000e 0x20ec018803d025e 0x3102065c06b0fae 0x373213bc4fd099e)) (q (w 0xe6c51f82958bfe 0x102c0b280f100da 0x1d0437c86bd11f2 0x9dc0658a3d0e9a) (w 0x4bc0ff87d70776 0xc418380070ace 0x70c01e806b03ba 0x1be03788a28197)))) (q (q (q (w 0xf4065894b1026 0x127c03581c3000a 0xf645d440cb80ca 0x1acc3a081650a72) (w 0x1bc097828f0a06 0x30ac52a8077093e 0x1ac0ee80650062 0x1419e81c3007a)) (q (w 0x2e8c29b40658196 0xd0c1418d8680d7 0x56c1838a550ce6 0xf4018806505ea) (w 0x20241b387e109ea 0x56c03282f50076 0x1ba439a403b807a 0x1e12037c0750d6e))) (q (q (w 0x127c01d40cb8b86 0x1be07c806e8077 0x27120e1c36700c9 0xbc4156403b8076) (w 0x1774073885c83ff 0x30e415981850e72 0xec4128551098e 0xc418383430c2e)) (q (w 0x127c30e806505ea 0x18fa073c03d02b6 0x61622e849f063e 0x2ebc08587f70e71) (w 0x61422e849f0076 0xda401d87ef01ce 0x192073c0650386 0xec227810b86d2))))) (q (q (q (q (w 0xda445140e781ce 0x39e07380650076 0x193c61580550685 0x19417a815b060e) (w 0xf422780e70062 0x30c03b40558076 0xec032844f00aa 0xc401e80e7025e)) (q (w 0xcf400240318216 0xf6274853e8077 0x156232814f0929 0x2102032c1d319d5) (w 0x17c436240778ce6 0x118c290819681cf 0x61650084788217 0x36aa0cbca370009))) (q (q (w 0x2bfc00241c38a56 0x6b629581ac84ef 0xa0e39082b30bed 0xab652c82570e49) (w 0x257c1d9854b14b9 0x7940af809516be 0x15041b08a34856f 0x1344417843d03ba)) (q (w 0x1216dc4cd1076 0xda40cc42f19186 0xbee31d824b05f3 0x38a18fcb8319c5) (w 0x16a40cf40e38896 0xce62948bca833f 0xfb401885290125 0xd0e1b48840867b)))) (q (q (q (w 0x1ab41bb8a510401 0x30d43eb815509aa 0x24c07484fb023e 0x188c01883ed08ba) (w 0x1edc0ee833d1086 0xd0c24f80051552 0x1cb451d40939082 0x1bf442188f500d2)) (q (w 0xc441c87f5025e 0x47e3eb81dd000a 0x47c100c6911059 0xef43c187990132) (w 0x22b429c87d70876 0xbec00280311072 0x80208fc83303ba 0xae40a8433d825e))) (q (q (w 0x1d343a086bd11f2 0xcf4621883b023e 0x20e400283fd05f6 0x47e41981dd0062) (w 0x210408f8c2b0d2d 0x29c41b941518126 0x31ec39582890142 0x20cc1fe87f50cda)) (q (w 0x13ec27981dd0126 0xccc416811f0d2e 0x1442082fb02a2 0x1eda049c24b0126) (w 0x14049811f9832 0x5462808af68127 0x24e42083690125 0x2102088c1110009)))))) (q (q (q (q (q (w 0x294400242fb85f6 0x32d455c8ce2869f 0xd561da8dde86a7 0xd6625c852719c5) (w 0x317c0a783550e49 0xc441c835900ae 0xbec5e983170126 0x1edc2cf882c829f)) (q (w 0x20cc4218b4f1862 0x14ac421435589f6 0xbae175800486b3 0xef4226833d023d) (w 0x47e00280311072 0x12b4132835502f9 0x1e643db852b1272 0x47c0e881df03ba))) (q (q (w 0x13e421a842706d2 0x210426584b919c6 0xbec049852f0c22 0x99627d814f1066) (w 0x12b460f80bf0305 0x7440ee87b71272 0x2fe00286110fea 0xd5630889390add)) (q (w 0xccc41686fd06b1 0x11ec22f8ce30c3a 0xd543db80311072 0xddc1a94359800a) (w 0x20b437e8a951086 0xc441c83330c2a 0xf7416d4353800a 0xc441c89a7105a)))) (q (q (q (w 0x1d041a987b709f6 0x1cc447c80d90df2 0x23cc51580750ea6 0x134454088f5091a) (w 0xef409683bb09aa 0xcf46218359023e 0x1405f83550f6e 0xc441c883b105e)) (q (w 0x2104132836909f6 0x53c41982fb0126 0x11341e1851e817f 0x1a5c2cf820081b3) (w 0x9963db88331086 0x21041b683730401 0x29cc0a7883305f6 0xeec4b082a10e56))) (q (q (w 0xd543db833d04ca 0xda41b68361000a 0x20cc3fa883b105e 0x133426582fb029e) (w 0x210426a87d709a2 0x12b450582ac8403 0x77c0ee87990f6e 0x13543eb820103a2)) (q (w 0x80642082fb0996 0x24e40be8115169d 0x18442568343000a 0x77c3cc81d105f6) (w 0x47a08ac1dd0f6e 0x20cc07d869706d2 0x12fc5a7411f99c6 0x1449c818302fa))))) (q (w 0x184467a84ad06d2 0xab63368cb484cb 0x2e0a132c19b04c9 0x1e64149829903ca) (w 0x20b430382cd0606 0x1a4432e837719ce 0x20bc2e7866d055a 0x149c7f51076))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1474612),(3,1491011),(5,12987079838376689066009),(6,120411020517526),(7,1139537711398584407),(8,1261038133911388167),(9,19949194611137382822494212),(11,69823915677937673893593235),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,6752210975541687255068),(21,1261025489527685125),(22,7748727289405614060789395989651518),(23,693328631907169929454030012421),(24,2040039),(26,16979533911),(27,548888),(29,136901614182452),(30,123709554925715),(32,17047003262),(33,7969880750134456926341),(35,59243416400319521383055493),(37,1697904891965546503),(38,2454434025279744289544588295872534),(42,122060287959187),(43,136904097587350),(47,14563614787),(50,85771570913305),(51,8818507533770757832839),(53,38387453493361539474243616),(55,3726481021159518445573),(57,10330415394599735599109),(59,1157562004707180584),(60,125908243038405),(64,7674624745370176069774),(73,9298280522168046198824),(81,918837137985609860),(82,515044717463179285298995593348),(85,139103523110999),(86,4685936917164583174191),(92,17114800353),(95,9298280532063650848808),(96,3813849425608848561353409218004527771942191129),(97,4685909891718528278550),(98,193520556818449),(99,9445881507354093674656),(100,136349911810101),(101,314466089897960461844319952928),(102,16980385945),(105,127008962420909),(108,170158299238541454613652504717810961948694),(109,1031443624028971172),(111,32038969397186930246066182),(112,981900731069595794),(113,1139534415682797773),(114,1148557009912316094),(115,62871005538427247334113413),(116,118761350340756),(117,76170591758970140002320532),(118,7748474768760792842387),(125,17114554525),(126,1033125766064871882756),(127,139102650605721),(133,1126020867820282043),(135,5030572426815351890409900714655889),(136,86321931657268),(138,9298280501822315888673),(143,2776734093154905823461959240755095307714625568),(145,810733705035423879),(148,100066027552821),(150,423386195876323335),(152,37364062767750901858131376535997798576900618108932),(154,1126004372998119581),(156,25994340335139282386731012),(167,9298280527665604337704),(168,1585320400987480096),(175,121509860581509),(177,507587455961990950708201242668),(180,7181353014),(181,114860939934234693262360653),(183,1139532216121606172),(184,4686036011202611175479),(185,120407261946004),(187,1765453937969848326),(194,8449599697538260811982),(199,8523409190731657134287),(201,140754468946077),(202,986406527840714899),(203,63475837256996001871011892),(204,10537312308),(207,1139537714687459534),(208,9445872514449094074537),(209,140754603188381),(210,127008962437301),(211,127008962617540),(212,8523224517304988532871),(214,9408771827179080302737),(217,923342938582524052),(219,972895731106570390),(220,123155772317792),(222,1013423728363749521),(223,9408956492909435781240),(225,1148540514217558056),(226,20771439044079435365527062735395242030),(229,8191210155471317213326),(231,1013428677172691077),(250,8301827550826086908040),(251,124830113842996195069714457),(252,124834577955048838641868832),(253,1031423831812808851),(254,140754468692184),(255,1017926779175133331),(256,9298280501822316322856),(259,1335421),(260,15369609379),(262,4685791280266009529418188837019673),(263,193520556802065),(264,10773348923201055662084),(273,1031445275443626117),(275,810742502202318980),(276,1026915284316102788),(277,17114833053),(278,421967749342211455522458759613479662010372),(281,255044967753962742426009722905),(282,3800277004653611393031),(283,10847144907794660253702),(284,8523368657784918974599),(293,138549740666920),(295,819750800968704134),(296,1035923583082487942),(297,1035927981732978822),(299,120957017759891),(300,1013430327178879126),(301,67405252188283597323616392),(302,138001058529332),(303,36890438121090861197796418195944579080),(304,1176501089039917271056484411686916),(305,126454038732824),(306,75261831084168696604631080),(307,100617461989529),(309,127008761323727),(314,36572441279302878927986710),(315,101167016222772),(316,140204712845519),(318,4095636594410358423596),(319,623997043697225914418342690969),(321,118211392897145),(322,1338760365869130634451910846971913),(323,102266259734690),(326,846777283037152789543650500612),(327,124830113842983000930181145),(328,130307430326404),(329,23295459089943621593168772041980196383986142216217),(330,12617964789824907059209),(331,99515802632216),(333,1153045214162165920),(334,138554371768461),(338,1396146124343336982),(340,7674566190327542120583),(343,77078282337941328869294242),(344,76774980719650129333895310),(345,127008962699471),(347,7933027779539941597317),(348,1540282755445891091),(349,12148048019),(350,1148544911861473446),(353,1441221702901375008),(355,118760410620051),(360,139103590686889),(364,4685909891718528237593),(367,120956816400531),(373,12013690932),(376,123709487816756),(377,66498889887485050399801476),(380,10537312381),(381,138549740609576),(382,9445881510652964102334),(386,101166076821556),(389,125358822563987),(391,170428262178854),(395,136903627669652),(396,137453853434013),(397,140754199961781),(398,69822513563232643302219912),(399,539803518839236752597750743080),(400,120411020042388),(401,544953148775776264),(412,1153061706769203362),(414,616548849656229528212619862039),(417,138549739823144),(419,140204713124047),(420,1116994424628510761),(422,170428262178838),(423,1121500773102043188),(424,1860040527677186103),(427,8191327264457945718919),(442,37480611379034499618013212),(449,1720444884026351671),(453,21103644608692608973194863281422131204),(455,8818115676067049373728),(462,120960708944025),(463,1540300898059345987),(464,1540284404982276118),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(475,153933305790481),(477,436896997912608790),(480,138550612819992),(482,16980476123),(487,1148555359436914863),(488,122060287959190),(489,126457663250566),(490,589328980125787105439928926342),(491,479138177808791629520348145693450481958940),(493,1139537163924217958),(495,12618144956902162448454),(498,139103053660188),(499,115457101791187840623108118),(500,1400689311288639550),(501,15053020595190753755202),(503,923326993851793540),(505,932334193106534532),(507,1067479019929772213),(508,986377388634980484),(509,119860593524899),(511,307041169708493862060008423452),(512,1139533865389334624),(513,14094443002825301549118),(514,1139536064412590180),(515,125909249695949),(516,122113314269300151107788832),(518,139103456305349),(519,824242854582845526),(523,14093884498192760496175),(525,69219341880469543971930260),(527,1720444885033148487),(533,1585336894333091919),(539,8818584112558756855958),(547,9187491980684071469263),(550,29319919527919614054105110),(551,138555176222816),(553,127008962437245),(557,1751949738842415122),(563,65969876568185734030741041998471602201),(564,138555177050236),(565,16711360564),(569,1031446924644434117),(579,4685909891718528278553),(580,29319661214925547374821384),(581,1540278906819895303),(585,968375087236694163),(588,8302003220351229903001),(593,1139537164662710374),(602,1801492083522560018),(603,139102919516317),(605,138555175993397),(606,1040457422635385037),(609,11437553330685045284889),(610,544953148775776276),(612,8523413695980551848104),(622,1153045214363517085),(625,9335047910074916995096),(631,1842040974185283630),(635,140204712763549),(645,1071983720075542734),(647,140203236532443),(658,1040449725517127830),(662,32038674262801896899411984),(664,8412152194057900466201),(670,990910675546087557),(677,986376289861664908),(681,999917878962151559),(683,140754468700333),(684,8449347462419258081413),(689,139103590449315),(695,16711614617),(696,1139534965237276850),(701,8377207150223629689048501349703702),(712,1013430327178821792),(714,227056332455986),(716,4685968444013389733913),(717,38388006882169101574660118),(718,38388006895679900456771609),(719,4686035996358532849689),(722,3456759802610970293228846808983953707041439748),(723,69823583474385069829947537),(732,1002816059063645395572853194758),(738,69820152100728444130148407),(739,101167217918105),(748,1040455773166428295),(749,628945781760990156851004973196),(751,8818611144054810575064),(752,572025880273846364),(755,1013396238090027144),(756,1441221703438303264),(760,102266460979345),(763,15302197369),(764,123708212748441),(766,136901614182525),(768,140754468380829),(781,1540300897656692758),(786,557138307421240675575851663511),(789,29319919473846178935898129),(796,125909249663172),(798,15503483006),(800,9335178526562966872196),(802,140204712960220),(806,1040435979809628329),(808,1335320),(810,1261061223655587857),(813,1031425481885761669),(821,139103322087600),(826,756672915240050728),(833,1396149973036736550),(834,16711606425),(835,1787965337157812228),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,7748447747163028619411),(841,4685936918815998140457),(842,3547445),(843,9371909852130196578344),(846,3350799),(847,138553902006396),(848,3547409),(849,8117351107838344331409),(851,1148544913673683120),(853,1013423726082072711),(854,38387896215219308503482400),(855,3252503),(856,1261023840260243476),(860,8523413694331284504783),(861,3514649),(862,3547417),(863,103374594981762691779313686),(864,3350817),(865,3252517),(868,3252519),(871,76774980719648480066453646),(873,1769972931565568044),(875,1783483730447679532),(877,1819512527466643500),(880,15089828501747556081668),(881,972895730300821651),(882,11252991316006586122306),(883,124830114095222515898785879),(886,999919528296767623),(887,999917328870793351),(889,8032705751221024315005588545470493),(892,3547447),(893,12987079838376621506589),(894,4685936918815998140441),(896,125354795573348),(899,3547457),(900,14794766178158820032578),(902,125354795573369),(903,1126024165750956215),(904,16980582553),(905,3514697),(907,3318109),(908,14942340130748496445506),(909,140203706269883),(910,1040455223477985427),(911,1837518131762454546),(912,15436415097),(913,126459139768406),(914,756685010740740136),(915,1026900988382969956),(917,9408654724793481052317),(918,9408654726442077364369),(919,3514711),(922,11363649242107861958661),(923,307041169708493860410606764060),(924,1134987379439861884),(927,1143994578694602878),(929,125354795540508),(932,17181909217),(933,963850593599782998),(935,123709488234653),(936,923334141617086609),(937,1787965337627672585),(941,136349642727448),(942,3006759),(944,5152286701149666038394332898271368),(945,534855082711522775972787028022),(946,1035908187637710950),(947,16980476129),(948,684627416702812184),(949,1008886589873487968),(952,8523224525002509590663),(953,3449113),(958,589329277375936477927898816520),(959,140754199961753),(960,3416445),(961,1585320401456799761),(962,38387453493361538668937248),(963,17114095737),(964,1720444885033271351),(975,125358687854678),(980,139103322169540),(985,1153061706232332450),(991,16912711733),(997,8032705751221024314995692940820509),(1001,1153060606586519697),(1002,279245718563242001),(1006,1540278906014343187),(1007,1117012568181407864),(1013,139103322169477),(1017,1139547060468113449),(1021,1540287703248683030),(1023,896315842521899142),(1024,7268841412844082880644),(1025,8523395679932774629508),(1027,93702598165064096694992915),(1031,1008890439305035872),(1032,1153045214363582624),(1034,14093884495994609393686),(1035,1148557009912447198),(1036,14093884496543895789647),(1038,544965794635972630),(1039,9445746397714998100125),(1041,1540300898462031959),(1048,138550613057660),(1054,1035947775090065607),(1060,1153052361860325581),(1066,12282208403),(1070,1062975421309206734),(1071,4686035998007800291353),(1077,29319919473851127208026134),(1084,8449437547607555735699),(1085,127008962355364),(1086,77078245372370848803291298),(1089,1148544913740849359),(1090,14499618258134516482092),(1091,115465033918153988346667033),(1092,1153060608197492942),(1094,1116972980930379896),(1096,140203236565127),(1097,1031448024223162516),(1098,139653278580857),(1115,1148544913942167758),(1126,262474118076930293647676858374),(1128,8412706189046654959773),(1130,1819524075560099884),(1134,15237582618667923464254),(1135,74960411403106120388247702),(1136,9335178537559156260917),(1137,14093884498192760496183),(1138,2892057),(1139,29319919527894322736472084),(1141,1589823998936817681),(1142,1720444885033271358),(1144,544988885386919961),(1145,28412966809682178847457300),(1146,28412966809682178847457288),(1147,66498188870676753547427984),(1148,3383639),(1149,3383607),(1151,18740379584583234373206036),(1152,11437553349376742924335),(1154,130857387319462),(1155,67103352950414751847989380),(1156,125356540370998),(1157,3468379716618840866835),(1158,1860056471401062422),(1159,12655038443398636167190),(1161,1031445275443699845),(1162,136903694672053),(1163,138003475005588),(1164,9445872506202152960148),(1165,1396149973036736534),(1168,3383679),(1169,106690655276233193636855816),(1170,8191075029339883053191),(1175,17181909145),(1176,140754603188444),(1177,139103120875677),(1179,1724931989905735712),(1181,9445881510652762488994),(1183,1148519072331612310),(1184,139103590695108),(1185,3514721),(1186,115465033918161135642271766),(1187,1013431426019033128),(1188,990907379897245849),(1190,1720444884831944759),(1195,8191061518541202309262),(1196,1387138925356941332),(1197,140754468774108),(1199,1031445275376517253),(1202,12349513875),(1203,138550679355445),(1204,1585320401457225760),(1206,544965795038658580),(1207,9335115471767049961634),(1209,2454434025279744289547337074941974),(1211,138548935098421),(1212,833250047327371304),(1213,105015844151461),(1214,3416373),(1218,7563957791726800871560),(1219,828762948898177174),(1220,1148522920622260386),(1222,140754199945385),(1223,6641530511650326749316),(1224,66524614623264),(1225,17114833101),(1226,123709488152729),(1227,1720444883154198590),(1230,1148541614534819993),(1232,139104932782233),(1233,1135015968889602169),(1234,1153045214430691535),(1235,101167352160404),(1237,9445746394417134674080),(1238,8781681617762845589669),(1240,1396185707164639270),(1241,860288146155643045),(1242,1121498015665127448),(1243,138548666081304),(1244,1396185707164614694),(1246,137454121574547),(1250,16980582616),(1251,118761685811348),(1252,85772107948056),(1253,274854729019115366590001463342),(1254,69822218352273219801628804),(1256,17114800344),(1258,3137879),(1259,981889732597473426),(1260,124830114095224165166227543),(1261,3449161),(1262,1126024165750956179),(1264,38387896201690914952200230),(1265,63473212927221098099327446318045315116),(1266,9445804942310728138925),(1268,1121518367771648162),(1269,140753461969069),(1271,16711868600),(1272,17181909207),(1273,11275280487),(1274,936844940499099784),(1276,1148555905367113890),(1279,16711950520),(1280,125908712800453),(1282,127008962560166),(1283,8117346603139205333137),(1284,9298280511169976664088),(1288,1017933926738911410),(1289,1013430876867543236),(1290,19949194611138482535448580),(1291,139102717714579),(1293,38388006895679899986894865),(1294,101167352160420),(1296,141303955308597),(1297,9408965495159814340742),(1298,222108462727197),(1299,123709756448921),(1300,8052809885368284702762095335383058),(1301,14610298737421724516418),(1304,141303955308668),(1305,14647012062339038109700),(1306,58488567378209363114481932416573603872),(1308,139103590695076),(1310,1585320400316006429),(1311,767611684168060962188527058950),(1312,13909236883231651323929),(1313,2695449),(1314,125358352932996),(1315,1035908187637710949),(1316,138553901154425),(1318,92368640614409),(1319,29319845686869884097691656),(1321,122113314174696520581120029),(1322,16980582584),(1323,1720444882952634419),(1327,1040455223410811033),(1328,69820152100722944894230553),(1329,10330424401798990340103),(1330,1013430327178879111),(1332,1135033558257049641),(1333,117661570228358),(1335,1396146124611698710),(1339,1013430327178879174),(1340,126454307168284),(1341,125909249327237),(1343,7895967656007152246870),(1344,29319919505397767626555414),(1345,15237402456538739040278),(1346,1261030437799796758),(1349,1139528916379541661),(1350,801727055402270867),(1353,720662262378037341),(1355,119305065381912),(1357,9445746397715736682656),(1358,9445746394417134698656),(1359,8302034753247350743200),(1360,9445746394416664912029),(1361,138553766936679),(1362,138553901154345),(1363,10367642179909597126688),(1364,136903627546777),(1365,1585335794821341216),(1366,101167217582213),(1367,66497340320450462621081748),(1370,8191210148874247389319),(1371,972892981387763865),(1372,140754602909886),(1374,1022418282630906004),(1375,118210654806169),(1376,6789226075723526119559),(1377,8523224525002509566087),(1378,1135044007644086396),(1379,139653278580839),(1380,828762948898250902),(1382,8301827554674377588872),(1383,1139534415280095380),(1386,1720444885033402430),(1387,138550680191030),(1388,9445881505702812680354),(1389,126454307201126),(1390,138553901416550),(1392,9445881505701738938530),(1394,9445746397716005191887),(1395,136903760986136),(1397,138553766936697),(1398,139104932520105),(1399,136904298651817),(1402,140754468831389),(1403,1585320401457242144),(1404,11843381705806361255968),(1405,1720444882952609847),(1406,1153061709319880919),(1409,968389378672681031),(1411,8276094660117651752209828521984032),(1413,15089733919008555704326),(1415,139103724937380),(1417,118209647976595),(1419,1396163717401862163),(1420,1396149973036507155),(1421,252559716987521837668862312452),(1426,990910679371653277),(1427,1139529467074879645),(1430,1117015317564457080),(1431,9334863232799689334808),(1432,14094708658021262041135),(1434,13023973324872827199510),(1435,8412706204990445977757),(1438,9150580475938179620984),(1439,136349911851128),(1440,1117010915222388856),(1441,1720444884831576111),(1442,1720444882952527919),(1443,309517049676330112222436474926),(1444,9150400304462475493524),(1446,1148557008100360354),(1447,756688860172288040),(1450,15301812327),(1451,8781690611767021191318),(1453,17114833125),(1455,120960709066900),(1456,115465402853049207104331808),(1458,108312969494662),(1459,1139548160517742812),(1460,1148555359436914878),(1461,120960708673605),(1464,140203236311206),(1467,968378385771675814),(1468,14093884496543492988990),(1473,932341890627543180),(1474,127008023109777),(1476,17114833116),(1478,1139534415279980692),(1480,1441221702968533024),(1481,127008761110703),(1482,17114833069),(1483,126454307004444),(1484,1148548762098712766),(1485,136354743648297),(1486,1153060609606852828),(1488,1008926177124515936),(1490,9335169515514481582200),(1495,1026939476390346884),(1497,1585335794821480477),(1502,999917878961954963),(1504,8412697201091672653972),(1505,12987070831176427241489),(1506,17114800343),(1508,9445881514501657575622),(1510,122408425186410819356295234),(1511,119688342092277903713206338),(1512,127008023109798),(1513,136903963369620),(1516,16980582625),(1517,1004423673719980172),(1520,99515802632220),(1522,125906363785385),(1523,1040455773166313607),(1524,1265581320588156950),(1526,15436906723),(1529,2040033),(1531,14093884498193632993367),(1532,8117490718327281189009),(1535,140754603163823),(1536,101167217918109),(1538,6493974569610130817159),(1544,8412548563055132721192),(1546,119687567288493311217205314),(1547,1648378493358686257),(1549,8486475169637499846790),(1552,8449491592453157101716),(1553,120960977502356),(1554,125909249466541),(1556,129757876101284),(1557,17114800312),(1558,55616491367525793297211525),(1559,129757876101316),(1560,824251100920053800),(1569,4612122917624860639254),(1571,572025880273862718),(1579,130857387704455),(1581,544969643463712790),(1584,224857241853998),(1585,120960776290437),(1586,1153061707440578750),(1587,1040453574143393927),(1590,7932928714643804045465),(1591,136904298659993),(1592,1261061223655587860),(1594,139104127328388),(1596,15237433991081509568537),(1597,140754602934447),(1599,3375225),(1602,846844681832268992830538719254),(1603,16980582615),(1605,7896134314484615553175),(1606,828762948696850585),(1608,37782842978067640652152878),(1609,1441205211233648665),(1612,93695846661227923003334678),(1613,100617461899412),(1615,1720444884832075831),(1616,824258248752439446),(1617,1022421581300023446),(1619,1153061709118496990),(1620,140203236565190),(1622,1711436585126035507),(1623,140203236565158),(1627,139105000063133),(1628,16711950551),(1629,1396185707164614678),(1634,1396185707164639254),(1636,855785096552456327),(1640,1819512527802261548),(1641,981897982156128310),(1643,1035947774888738918),(1647,7969822190145161560087),(1649,981897982156013608),(1651,140200551743650),(1652,222108462784558),(1656,88520954478620),(1658,756693258352263196),(1661,105015642783906),(1663,981897982155915292),(1664,15436906617),(1665,1040432131384615062),(1668,1008906931979452512),(1672,1860056473280561207),(1673,1116993323036344440),(1676,140204713124060),(1679,1116971880478351369),(1680,1116976830361927800),(1681,127008761045158),(1682,9150598491985956544632),(1683,1117016417612955768),(1684,136354877866085),(1686,1148554259388268664),(1693,14093884496541143916583),(1694,9150657026134043983974),(1695,9335183031808640229538),(1700,9408915964910768808070),(1701,9150292210922579591288),(1704,9150598490336890814584),(1710,139105067114660),(1711,1139536614907412644),(1712,8523220015354763034774),(1718,139104932864184),(1722,1026943871618064480),(1726,1026913084218744856),(1731,1153060607593136290),(1735,1008892084880678937),(1736,127001042673703),(1737,15436906537),(1739,9335183031809378451618),(1740,126458870366249),(1741,67102135271651103980306574),(1743,136354877866025),(1747,433311053604868139712348897324),(1748,512560070679870683213390626860),(1750,1139547060535492704),(1756,74959046177398833338679416),(1759,136354743648359),(1760,126456051449897),(1762,125354526957592),(1763,126459139260440),(1764,126454038077464),(1767,153933305774097),(1768,1130507972356915350),(1770,77379554490089513927573649),(1771,85772108308513),(1772,126458870407264),(1773,139653412798505),(1774,126459138850857),(1777,633900261816956547207403905144),(1779,1035951070872805472),(1787,126458870571104),(1792,125359358943328),(1794,126459139350649),(1795,125354527105048),(1796,15302156409),(1807,1139532215585407016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730338 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf4149869701b1 0x9943db8343000a 0x20e4049882f023e 0x53c41980bf0062) (w 0x454100884105f6 0x45c0e740938496 0xd446740bf8956 0x45610f800481b3)) (q (w 0x1208fc2130009 0xc0400241cf867e 0x84e17f80048403 0x1210fc3330009) (w 0xc0c00241198232 0x46e08d800484cb 0x12084c1090009 0x4340024105820a))) (q (q (w 0x4860908004821b 0x12149c33b0009 0xcbc00242198432 0xab619880048533) (w 0x12166c2e70009 0x86c00242db85d2 0x88611080048437 0xd2a112c2250009)) (q (w 0xbd41a242e785ea 0x89e17a822685d3 0x1217dc98d0009 0x269c00242ff943a) (w 0xc0e18d80048603 0x1218dcaad0009 0x2afc002432f956e 0xcce56480048663)))) (q (q (q (w 0x1219dcabd0009 0x2c4c002433d964e 0xbce1798004867f 0x121a1c8790009) (w 0x2cdc00243459692 0xc2e18580048697 0x121a9cc010009 0x3044002435597c2)) (q (w 0xd6e347800486b3 0x121b9c39d0009 0x1cb400241fb83f6 0xe7630080048737) (w 0x121d1c7ff0009 0x340c00243af9942 0xf76610800487b3 0x12205c72b0009))) (q (q (w 0x1934002441197ca 0x108617a8b2e8827 0x3a214c8d10009 0xbd44c7400f85ea) (w 0x11b6554800488c7 0x12237c5c70009 0xb1c00244719292 0x11f64b28004858f)) (q (w 0x12242cc250009 0xbd40914297852e 0x123e32d80048247 0x120d2c1a50009) (w 0x261c0024491944e 0x129e4188004892f 0x12257ca8b0009 0x2454002426784ce))))) (q (q (q (q (w 0xf061e08004897f 0x43a260cc9b0009 0x36c002410f85ea 0xaee15d800481b7) (w 0x12069c0d30009 0x2c9400242f587ee 0x54c0a6874a800b 0x18d416d860e87ef)) (q (w 0x1346503840a898f 0x61226ac2db04c9 0x13ba0c2c49d08ba 0x45c11144ef86c2) (w 0x23e43b984668447 0x278a233c6ff0e06 0x24843a686fb12d2 0xdac35986bd154e))) (q (q (w 0x3c448545158586 0x95432280aa8a3f 0x2ecc46b85370996 0x1af428a874d11b2) (w 0x222c46584671452 0x79c40f44678a3e 0xc7418d89cc8a2b 0xf64209814d02a6)) (q (w 0x31d43d4431b8532 0x28aa18ec7670fd6 0x3e40ae868712d2 0x29c220802e87b3) (w 0xd9446640a78596 0xd341ba441386ba 0x228a1a6c6f9198a 0x5be1b4836702de)))) (q (q (q (w 0x1c8a220cbcd1469 0x15fc44d45358062 0x2b9c30e453f8062 0x1506450834102b6) (w 0x2eba29fc53f1141 0x161c44d454988c2 0x22842b6c0310ab7 0x2a322a0c5411066)) (q (w 0x163c2a045b585d6 0xf761da83dc8b77 0x6a42e1c5831135 0x7ec53f83dd0e96) (w 0x15042dd88330436 0x13a445841a98232 0x3820fdc3690f7e 0xa1a070c46108be))) (q (q (w 0x14ac21c871b016e 0x8842b243dd8b9e 0x8c469e44398b5a 0x140c4a24231845e) (w 0x92a22fc92111f2 0x1c8441f452b8336 0x17565008a448b8f 0x24fc17381150689)) (q (w 0x27e43928607023a 0x1fd4124824d16d2 0xd429587d710aa 0xe4446f883f1066) (w 0xb9e17c86748493 0x934392809f17b5 0x215427982e70b8e 0x20cc01a852b0fae)))))) (q (q (q (q (q (w 0x237c41f85290386 0x15f441f409f8722 0x20b20e1c2491072 0x184c3b681a503ee) (w 0x20e433a83690852 0xdbc33a424993e6 0x12f467142e78fae 0xbe639085f70506)) (q (w 0x318c23d80dd120d 0x251c12c8a650a1a 0x11743fa828305f2 0x19c463240dd893a) (w 0x146c0f38a9e84b3 0xb9c419428389d2 0xa0e14182e781ba 0x27cc41c84bd0bed))) (q (q (w 0x1eda141c28319c6 0x1e6407781131b9e 0xa0c2c884510642 0x184c3bb86bd03ce) (w 0x37441980350496 0x31c45b87208507 0x13a40f384290ce2 0x20cc33a836905ce)) (q (w 0x924421434581ba 0xb9c0f384e9068a 0x20cc14184ab0f6e 0x27cc0e240dd81ba) (w 0x20bc41d841f0016 0x1db4490841717ee 0x1dbc3c0850302d6 0x20d430987751286)))) (q (q (q (w 0x2e33a862301ba 0x7744f981f91395 0x105c5fb882f1076 0x140c0b5876d1242) (w 0x1dd44a1876f0f02 0x115c33a86230c26 0x1db447c800b07be 0x2e06e88350c26)) (q (w 0x184c3ba894302a1 0x71606e883503ba 0x7e613282210815 0x20dc12382cd0332) (w 0x70c39288df06d2 0xa41c88855013e 0x49409786e1105a 0x56c241882f0fea))) (q (q (w 0x594027868c813f 0xfac04f848d0056 0xae429b8969099a 0x19d4308882f1076) (w 0x1db447c87770d7a 0x210c30987751286 0x2c29587d703ba 0x71401a80dd106a)) (q (w 0x14ec21d83dc809f 0x181423f819702be 0x250c33a8b6510fa 0x13ec0ee86130eea) (w 0x102c140801510aa 0x14ac3eb88430fea 0x20d402780350016 0x57e166826501ba))))) (q (q (q (q (w 0x57c08ac11504c9 0x884132415f859a 0x20dc12381f8832f 0x30c439281c311be) (w 0x4c3ee83b902be 0x184441787f5059a 0x13ec0ad876d11f2 0x1b40b080ef0056)) (q (w 0x184c3bb86bd02ca 0x2154421839103ba 0x2c29587d7009e 0xd406e88350906) (w 0x57e33a882d06d2 0x3cc0e1c5a51199 0x9d416e8a6f06ca 0xef406041f9903a))) (q (q (w 0x4c17287dd06da 0x594036815f03f2 0x20bc41d81610056 0x1ddc35e86f90cea) (w 0x14ac309876d11f2 0x37441a81dd006a 0x27c55583ea8183 0x71402784fd0182)) (q (w 0x210c29581dd0fae 0x1844417883b0016 0x1dd44a180350cea 0x2e06e88350c26) (w 0xd429583530fad 0x2c3db8979059a 0x13cc18f404f905a 0x3ec1cd84d1012e)))) (q (q (q (w 0x31204fc7f50816 0x20d430987751286 0x1d4467140c181ba 0x8bc35f8125035a) (w 0xe4c2e880af057e 0x3ec3fa839b013e 0x1f5c67a80c10f32 0x2c3db81190a56)) (q (w 0xd43bb86f911f2 0x1db433a81711086 0x37441a804f0c26 0x11c422a848a8183) (w 0xff401483b30262 0x1c945a78ab48263 0x30541f582df0262 0x20bc41d83fd09e6))) (q (q (w 0x4c627e850109f6 0x57e1cd80951705 0x1e640ef8bc31921 0x2dc0e68b4f02be) (w 0xa841c9813119c6 0x3ec41787f51076 0x2de27e850109f6 0x33444c882c509dd)) (q (w 0x77c5e1871907d6 0x102c04f82890f32 0x30428084fd016e 0x14ac42187d719ea) (w 0x20ec08c804f02e2 0x19d401a882f0fea 0x1db447c87770df2 0x20d430987751286))))))) (q (q (q (q (q (q (w 0xda400587b701ba 0x133429b400b8cea 0x514419404f89fe 0xc8467181b70016) (w 0x117408c84a101d2 0x92c1b4800b1066 0x13cc5fc409f8c76 0x2c17c8832816f)) (q (w 0x1c841dc84c88183 0x1e64526844307c6 0x37441a800b1066 0x1c940aa892481bb) (w 0x1c4c06e81e5056e 0xeb430186130eea 0x14840c58c230632 0xcfc06083f509c2))) (q (q (w 0x27c3db800b1066 0x18ec12583690332 0x3042d483c48017 0x2e00588410bee) (w 0x20fc24f80770c2d 0x92a03bc63b0016 0x20d43fa89e909d2 0x1dc005883f029e)) (q (w 0x1dc0a788350a2e 0x373a03bc00b107e 0xeb407783e31486 0x3841de847908f6) (w 0x112c3db8799149a 0x150c0f581ed0876 0xc441c84470a8e 0x19e425480771066)))) (q (q (q (w 0x13a404fc00b107e 0x27a060c63b0496 0x20fc060846909ce 0x173c70f409f8016) (w 0x24c33388171262 0x2c41f809f106a 0x19cc1b383028183 0x12b43db86fd105a)) (q (w 0x24c41980311072 0x304421800b107e 0x271404f883500ee 0x20d4005883f0126) (w 0x256c05540c1813e 0x1f5c27a80771066 0x27c41a80930182 0x24c339800b107e))) (q (q (w 0x2c41f809f106a 0x109c21985ea813f 0x27c2d4895b1c3e 0x2ac005883f0ce6) (w 0x20d203bc0771066 0x20fc03b809317e6 0x46c0da400b8016 0x29941e94077812a)) (q (w 0x14448d409394ee 0x146c6ea40518d06 0x1f7c0188cd6812b 0x30601d8d6c813f) (w 0x15fc46285571a7d 0x192401a88211176 0x22642c488a081bb 0x19dc06084e701ba))))) (q (q (q (q (w 0x3762c484048183 0x1f7c2258aa10191 0x139c33b81fd134a 0x12ac0078d288263) (w 0x4c65ec88bb0262 0x4c40a7cbd91141 0x14446640c18182 0x1b1c1be88848263)) (q (w 0x2406b8a3f1236 0x11643fd400985ba 0xc1c003822d061a 0x30606e80c081af) (w 0x37606080ab029d 0x3040a7c58f0015 0x23405540c181ba 0x16345f3800a8157))) (q (q (w 0x248469d868281bb 0x10220aac38511f6 0x22320afc0730d16 0x6b600580890106) (w 0x35f20e2c11d056d 0x98c3da81a50636 0x1f14229826283f3 0x104400542218b12)) (q (w 0x15d46a48576845b 0x14e0298138848f 0x28f403a8a330f95 0x1aec4a1816702c2) (w 0x2e740d0888882c3 0x19cc0b782fa8343 0xbea0b7c56d0016 0x3cc47f42498ce6)))) (q (q (q (w 0x33a436b868b1466 0x22946c3837f0542 0x1bc1ae83651a32 0xb7411a81a11132) (w 0x21cc44e816f0492 0x225c0ee86731012 0x2184018889b17b2 0x1f042b6800b15da)) (q (w 0x53a037c6110a82 0x1e7c03788a105a2 0x2e420d0c54102df 0x13c1f584ef1686) (w 0x1c1c31181df1786 0x250c3b689210eee 0x2a124c6130eea 0xd0c453424b84e6))) (q (q (w 0x9ce2c785890016 0x80210dc21b0015 0x223213ac10505d6 0x1f7a09fc13f0292) (w 0x21400542818892 0xa0e1668770810b 0x2dc2137c26f0015 0x123415bc22f0772)) (q (w 0x380445742b998f2 0xee41178c8485a3 0xb7e09785730aea 0xddc52082b70629) (w 0x172409782df1732 0x1db447c87770df2 0xb961d18264856f 0x352a173c2c318c1)))))) (q (q (q (q (q (w 0xbe60e681c90152 0x295c64f842304f9 0xfa448d42fb8bf6 0xc661668276861b) (w 0xc6e6eb8d8f0f85 0x1daa18fc1190981 0x16c154427384e6 0xd0e16683528553)) (q (w 0xd163f681d30f99 0x26c067897b05fd 0x275c0e3851b19fe 0x7c67d8153003a) (w 0x29200ec0a9070e 0xb3400e83f11582 0x11440548153002a 0xc6c0e881d300ca))) (q (q (w 0xc7c0fc831f0686 0x544ff8344802b 0x5618f83430636 0x7e40e985850fcd) (w 0xd3c66483450016 0xb340a98ac3002a 0x1f9200ac31f0686 0x1f8200ec1a50b16)) (q (w 0xd541094065806a 0x7e400a82cd03a6 0x2bbc128409b863e 0xc416683290666) (w 0x53418c8768814b 0xd1400a831b014a 0x29618f83430136 0xb34194833304a1)))) (q (q (q (w 0x33c18c8026819f 0x2940e98aef0062 0xc6c00a809b068a 0x1f9a00ac31f0686) (w 0xa640058585003a 0x5410f834503a6 0x7e41a2401d863e 0x7418f8015043e)) (q (w 0x87c0fc87cc803b 0x53a013c31f002a 0x29600a809b8532 0x2232067c07705f1) (w 0x349c04c80770552 0xcb40de8d25019e 0x6c2067c451059a 0x2045c181c11a4a))) (q (q (w 0x114467d809705aa 0x1dc68980ce829b 0x72c0734077829a 0x349c0de80b11a26) (w 0x33e22884ed1a4a 0x39e0c38109035d 0x1eac0a680cf00ee 0x5410f81d1014a)) (q (w 0x7601381d9003a 0x7410f809b1041 0x6946f3401d802a 0x77400e88af1aea) (w 0x5410f8299004e 0x7601a8860802b 0x9e286851307f5 0x32e444685830ec9))))) (q (q (q (q (w 0x22343c383a480ef 0x132c2ef409b9972 0x1cfc03b85e10aea 0x223451c8739040a) (w 0xeac2af85a11972 0x82424e802716ca 0x2232013c09b074a 0x9c3938cb90b12)) (q (w 0x1de0188a46804f 0x81c39c409b9042 0x33e1d28035014b 0x1d2c0678bf31041) (w 0xe92013c3a5004e 0x17f44f741099c12 0x16044e2800b0e72 0x2084018849f0eca))) (q (q (w 0x1d2c39383a50212 0x53632883a48213 0x13e5b0804f13c5 0x53e393863d148d) (w 0x1ff203bc0770e4d 0x184c3b6828f13b2 0x2234702858b0016 0x4240a6814f00ee)) (q (w 0x9c3b583a50e4e 0x2d9451c80a4804f 0x9e01383a50756 0x1de01885870ec9) (w 0x1ce401385631c11 0x9c2b187270136 0x1624393409b8e72 0x9c1d58940814b)))) (q (q (q (w 0x33a2052c739014a 0x15fc04f4109815a 0xfcc1f783f9014a 0xeac4a087270136) (w 0x42a04dc739004e 0x149c2a9409f8c6e 0x42e0ab83f6814b 0x30b20a6c2ad0505)) (q (w 0x19c4063414f83de 0x54e1f684bc818f 0x272a04ac1ed0129 0xd0400541b18b26) (w 0x2a0e0c61f037b 0x85400541c785a6 0x47e08f800a8397 0x2a0f6c3370015))) (q (q (w 0xb3c00541f985ae 0x236046800a840b 0x2a045c08b0015 0x20c00540898112) (w 0x81e10c800a8107 0x2a104c3350015 0x8ec00542158532 0x8ee11e800a8433)) (q (w 0x2a11ec23f0015 0x90c005423f848a 0x85e10b800a8487 0x2a10ec21d0015) (w 0x904005424584d2 0x946149800a8483 0x2a01dc03b0015 0x9b4005426984e2)))))))) (q (q (q (q (q (q (q (w 0x93e12a824e8017 0x89a114c2550451 0x954047422784aa 0x95612a82e8811f) (w 0x2642136c1dd08cd 0x86c2b0427192e6 0xa3e2bf87268507 0x11c416d835309f1)) (q (w 0xa4e31d84ab06d2 0x26c1498369065d 0xfe41f783a9004e 0x26a101c203050e) (w 0xa0c393429386d2 0xaa615a824e8533 0xeac01385890531 0x31ba14cc2930b1e))) (q (q (w 0x18ec013827f037a 0xfe41f783a90136 0x56c14c888d0ca2 0xa6403b888c8137) (w 0x7b430c409b8136 0x1dc141828e84ff 0x1d9414983ab004e 0xa64013c88d0062)) (q (w 0xa3e5a1852c80ef 0xc5417182ab05f5 0xdfc64f836d0622 0x7cc56642998c46) (w 0x90c00542ad83f2 0x93453442b583f2 0x85c005424d8482 0x174167cd61038e)))) (q (q (q (w 0x29244d1858f00c6 0x176412824d15d6 0x9360ab8825059d 0x914167c49300ed) (w 0x22c16740398072 0x21ec6b042cf8412 0x29ac12681570072 0x163c2a88575085e)) (q (w 0x20945758a491346 0x9361048c6c8073 0xe2169c24100ed 0x163c46b403980ba) (w 0x181c08d811480bb 0x232c01888c0822b 0x71c10282868237 0xecc08e847e85af))) (q (q (w 0xba61f68ba508ba 0xbe62d583b10ac9 0x292217dc45d1425 0xc661ed831186d2) (w 0xfc417c81530436 0x160c27283b105f6 0xfc40a942fb8b1e 0xcbe1b488d6865b)) (q (w 0x86c42e860316ce 0x23142c382f90b56 0xfc41f682fb065a 0x1f3a17dc4a909ca) (w 0x182c016432d806a 0x494195832906ee 0x248447c82430af6 0xcd60428076805b))))) (q (q (q (q (w 0xb8607982e105ed 0xbde0a0813b00ed 0x3762076c18d01d9 0xec4240418d8062) (w 0x81c133433789e6 0x154410e8a7a84cf 0xd561da89c68683 0x93413482ed05ad)) (q (w 0xed4198424d8412 0xe4e15588cc870b 0x1db437c89210531 0x73c30f42998eee) (w 0xe9622e8c1a8737 0x802167c243059d 0x94418582eb0436 0x6360c688a68753))) (q (q (w 0x9ba1d5c1bd0add 0x9a2129c24b04a6 0xece19583291366 0x92a1e9c219050d) (w 0x161c1d543dd838e 0x9a1efc0311152 0x22ba0a3c147027a 0x32321f4c3df0b06)) (q (w 0x22a41218209059a 0x1004458836907d2 0x163c1ef88af0906 0x22c21f7c3df115e) (w 0x22bc241840106d2 0x315c06743f187be 0x94410d828304ea 0x16f42c785510682)))) (q (q (q (w 0x22a431183f1193e 0x184c3b6892107d2 0x100445883ef10c6 0x33e1ef88af0906) (w 0xfde284836d04f9 0x28403b80b51741 0x62c0c48287013a 0x203407381b5035e)) (q (w 0x2d42798ba08143 0x1b3c0c3818b00ee 0xe5420a80a2816b 0x2ec05a81c90356) (w 0x1b0434681e10052 0x132c2f085a307d6 0x49409986cf0142 0xa8448082991322))) (q (q (w 0x1f8c678811107ee 0x141c284836106de 0x253464f8b1709f6 0x33c45383f106fe) (w 0x1ddc3b686f91242 0xfa41f788630c26 0x22ac43b864f0c46 0x120c20088b102b6)) (q (w 0x9a2050c3df115e 0x90c2ba40a38486 0x22a465788a6816b 0xf7c45785830b12) (w 0x35a05dc0a11166 0x22c13940cf8612 0x4641ef88af010a 0x6ec230835a81af)))))) (q (q (q (q (q (w 0x8f411f8b690406 0x81c407857f1152 0x47c673821b114e 0xda408c825d101a) (w 0x22bc24184011162 0x5e405088b307be 0xda408c8207101e 0x120c20088b10496)) (q (w 0x35a0d5c3df115e 0x100445881ab06d2 0x35e1ef88af0906 0x2ec06b836904a1) (w 0xf7c45784011162 0xda420540bb8906 0x284459836f0fc6 0xf7c45784011162))) (q (q (w 0x71c40682050906 0xf7c457858f0176 0x35e1218a048177 0x9ba0d5c0831809) (w 0x170456a41bb8766 0x8f469141c78702 0x8401280768393 0x13ac26d801b8036)) (q (w 0x7862898ae4804b 0x1592101c045044d 0x28042d582738436 0x1a9c4f582ae8613) (w 0x146c00d435b8b92 0x85c43d43959022 0x16dc10b855e87bf 0x2140458292842f)))) (q (q (q (w 0xecc0e582d28527 0xb4e17782928397 0xc02177c11f05fd 0x56424b4105820a) (w 0xbba0acc2150482 0x2ec44b42ef842a 0xfa663083ea8767 0xce467385dd0cc9)) (q (w 0xa0c13984390c06 0x128c3f343398a52 0x6a612881a887df 0x19c412c8ab90035) (w 0xfde058801a87e3 0x8c00c801f00ed 0x7e08f83dc8033 0x6ea011c3b30f85))) (q (q (w 0x90c0a58209059e 0x2bf21eec5510bb2 0xb5c05143f98cd2 0xc9409e83890526) (w 0x90c482820916ae 0x148c00d43898b92 0x60c09d829287f7 0x72430183ce8803)) (q (w 0x81411e8268879f 0x90c1c8832484d3 0x1b2440386868723 0x2f2416b89e48813) (w 0x172428e871b1276 0xa1a208c6710a1e 0xb6c5084415898e 0x22a40d288a6883f))))) (q (q (q (q (w 0xaa2213c5850b16 0x6a154ccaf1122 0x1724338850f1092 0xa1603d82848853) (w 0x2e24219c4df0035 0x6aa13cc99304f2 0x71400d80770132 0x6ae13c83108133)) (q (w 0x29220e2c3b50671 0x86c005433984f2 0x126c03080590017 0x79404c40598792) (w 0x6c1848d0080c3 0x340204cc7e701f6 0x2643778077038a 0xdbc2c187e7067e))) (q (q (w 0x640d5845d0672 0x2e640e489f88133 0x6ae00c85c916d2 0x2da444181b30035) (w 0x1dc13281150c16 0x1174633833f01f6 0xda457541158332 0xa1c1ef82790613)) (q (w 0x2641e785c90e36 0x8f420a43398032 0x64657855101a6 0x47c08a870c8793) (w 0x2bac1e7871b050e 0x2642e483390792 0x26600c827908ba 0x26208ac11d12bd)))) (q (q (q (w 0x26a04cc5290b1e 0x28045af409b822e 0x9e60f78984823b 0x3a219cc5d904c5) (w 0x105622e84a10232 0xd9c45880ff0fc5 0x124c149443b86d2 0xa3a126c243049a)) (q (w 0x342124c3610492 0x3460f2898507ee 0x165c2c98c9f02d1 0x344224801a851f) (w 0x25ba068c1f9130a 0x149c6cd43f7842e 0x55c22480b10102 0xfaa040c01903ca))) (q (q (w 0x13fc21f853305ce 0xa2417683d28163 0x342173c3270656 0xf4e03480d183ca) (w 0xfae6e781670f3a 0x642d4855107ed 0x59c1e987aa87ef 0x6412643d39b9e)) (q (w 0x10f42df8784849b 0x180c10b44478a0a 0x22ec2d4864b12de 0x101c00d44538032) (w 0x17d42f686030ba6 0xa8c07c8260880f 0xf4c062836506ba 0x1c1c35e89430732))))))) (q (q (q (q (q (q (w 0x1e443c781270256 0x189c4cb830d13c2 0xb740ee84b309fe 0x2354065426186fe) (w 0x14b2065c36518c2 0xe64062836506ba 0x1e443c787071286 0x182186c4ff132e)) (q (w 0x18642a81f90102 0x32a040c2a704f9 0x141421e873b0e2e 0x222c465873709ae) (w 0x15740228b408197 0x2384301849b1472 0x8142e985ef107a 0x15fc45d84530b52))) (q (q (w 0x1f7c596845d118a 0x8bc12f4455896e 0x2e141e38bd11a3e 0x12dc59687df08aa) (w 0x2e2446c845d06fe 0x97e07f87cd03ba 0x126c2e984250bdd 0x12dc0ab8b2d0fbe)) (q (w 0x22ec22985a9040a 0x1f7a212c45d0afe 0x23141218bd1096e 0xff412f886d084a) (w 0xfb4212425f8996 0xddc5bb860b10ba 0x16a41508219061a 0x232c2bf88bb08a6)))) (q (q (q (w 0x1f340ee8b8911b2 0x32da212c4b301fe 0x215403b80dd0c06 0x16bc17481531176) (w 0x23141218bd10fbe 0x12cc130886d084a 0x2e2446c825f0196 0x7740cd863b0996)) (q (w 0x32e64380ff0f9a 0x48c1d2425f8192 0x2f4c63183ab08c6 0x97c018845d093e) (w 0xcbc065c4cb0196 0x2a5c089847a8247 0x97e22e84830f9a 0x641bb82e711a9))) (q (q (w 0xb9e51889f084c3 0x149c29083fd0035 0x2b4223830d0e6e 0x21bc16e836706fe) (w 0x27a44f784fb03da 0x231c467888f0996 0x2b600c81dd0062 0x33ec14382ed064d)) (q (w 0x2b417342e98032 0x2b450489ee815b 0x2b6065812306d2 0x32e15981530fbd) (w 0x9c2c6895f1175 0x3bc07981390092 0x1dcc0398a8502ce 0x1ce03f888b0906))))) (q (q (q (q (w 0x48e3f381130f8d 0x22ea173c52708e5 0x1fb425b858d0196 0x2b41b488d7118a) (w 0x2b62c380ac861b 0x1572186c367061a 0x2e743018a390406 0x321c46342038b52)) (q (w 0x2b4186803106d2 0x80e3398202815b 0xc360568c870975 0x112c22280930fbd) (w 0x22bc24e85670e9e 0x200a049c30d015a 0x24c462851718c6 0x22bc24e845d0996))) (q (q (w 0x24e00c830d015a 0x6a193c08300ed 0x79c06386710a2a 0xc340498b3e818f) (w 0x7f40f0801a8127 0x235a071c67701c6 0x22bc28b80e30126 0x1274265830d015a)) (q (w 0x24e18680ad115e 0x2b622181db0c55 0x7865ce85a9080d 0xd0403b430d8c5e) (w 0x20621d2c45d18ce 0x5921d5c43d126e 0x96a1fec7531466 0x144c0c2425b886a)))) (q (q (q (w 0x138400d41858a1a 0x110c527440789e6 0x1b5a212c7ab1a3e 0xfa21b1c36306e2) (w 0x14ec21582a3087e 0x1d344d889970bd2 0x1af447d89210e0a 0xdfc0ee86b30d76)) (q (w 0x10fc6d386a286e3 0x14ec21587ab09fe 0x222c465820f0a6e 0x4ac0e143e98032) (w 0x17a466289b11662 0x1d0438386f91242 0xd941ae83e90e9a 0xf4c07780f901e6))) (q (q (w 0xda446b84f5096e 0x222c465809306e2 0xcba0e1c2dd03ba 0x70c46c83d38456) (w 0x12dc03041c3915e 0x24c212832f00c3 0x14c1f1442583ba 0x1d1435e89db0caa)) (q (w 0x347c10784430e9a 0x222c24180610f56 0xcbc27a8b6b10da 0x109407780f901e6) (w 0x70c43688af0126 0x2362029c7cd0192 0x14ec115843d0162 0xda4382874d11ae)))))) (q (q (q (q (q (w 0x239c0b386bb0d7a 0x222c465809300fe 0x14c45787cd03ba 0x250c1f441c38192) (w 0x57c1b2835d0e0a 0x222c465837114c6 0x10ac058415f83ba 0x1c0c3a285370a76)) (q (w 0x57c436885500e6 0x24c11584f511b2 0xcbc0ee888b1196 0x3240e180ef01e6) (w 0x14e02988af0f9a 0x27e2039c019050d 0x644c440b18032 0x70e00c8ae082bf))) (q (q (w 0xe9a107c01915b1 0x6440042878032 0xfa600c83f2874f 0x25ba1f9c0190c49) (w 0x641d144258032 0x10ae00c8cfa8747 0x3582205c0190815 0x646cb44358032)) (q (w 0x115600c8d86887b 0x1a8a22bc019155d 0x642d344638032 0x11a600c880288cf) (w 0x339a00bc019002d 0x643b144718032 0xabe00c82ae88e7 0x17c223cc0190931)))) (q (q (q (w 0x64179447b8032 0x11fe00c8b4c85e7 0x1eca172c01905c9 0x641c4448b8032) (w 0xb5e00c82d68713 0x10421adc01906b5 0x640e244118032 0x139c0c280e28033)) (q (w 0xc740294185893a 0x5c0134053865e 0x9c08b8354804f 0x56c54b82390196) (w 0x1582013c45d0906 0x1dc3048043043a 0x144c1ab81b7177a 0x45e10484a50296))) (q (q (w 0x9320e2c36f11ad 0x40c149424d8412 0x2cf2081c18102fa 0x3422e825f036e) (w 0x14c0a2815b0942 0x2941f4400d8192 0x156173805500a7 0x2961f48149036d)) (q (w 0x265454e89ab1079 0xda4463414983d6 0x1a2c27d81088303 0x494093807500ae) (w 0xdfc1b888ff02ce 0x77411a88db119e 0x280202bc36905ba 0xd543f7832100aa))))) (q (q (q (q (w 0x3bc07b831706d2 0x1c4b3849f00ae 0x7b425d80310302 0x15624f89ef138a) (w 0x27bc4e283691411 0x60202ac055093e 0x127c4e280310b0e 0x2a8c0c0405580aa)) (q (w 0x127c4e283690062 0x2f14049800d00aa 0x154405a400d801a 0xfb42228de280ab) (w 0x1954472878280af 0x117c20b81b08127 0x2d63598aa71242 0x19c1228ca31471))) (q (q (w 0x86405982bf0656 0x114c6898077071a 0x13d450b85551226 0x4d2033c86d1b7e) (w 0x19c16b8631070e 0x19e45086fd10da 0x23644c98d2d08fd 0x19e46b84f500ce)) (q (w 0x2ce03480d11a3d 0x19a084c1ad01a1 0x12c41b387ed06d2 0x3446287cd115e) (w 0x2284007832e80cf 0x367a033c067001a 0x3445088d7001e 0x1f7a033c36900ce)))) (q (q (q (w 0x36fa093cd271266 0x15c093829b05f6 0x32433b84e703ce 0x228446b800f118a) (w 0x3e1b48067001a 0x15e27480fb018d 0x10d2033c1730211 0xe8458340c78486)) (q (w 0xf0c47c874d1616 0x23d435986bd154e 0xa4c0bc410982ca 0x26c416288cc824f) (w 0x1c1c37c88dd0732 0x77c062874d0e82 0x5cc14980d10f56 0x140c1b2835d04ae))) (q (q (w 0x13d4061813306fe 0x1fb40f188d70226 0x3445088cb06ce 0x2c3a099c00f11b2) (w 0x53c055827b044e 0x44c0bc84f508c6 0x23ac06240ab83c6 0x95446280ab0f56)) (q (w 0xd9c3f681330d26 0x140c00780c3024a 0x23641bf83071142 0x2ae1b4800d11ae) (w 0x90c19482d30375 0x41c04d41338412 0x49a083c0a90137 0x8240a181e310aa))))))))) (q (q (q (q (q (q (q (q (w 0x2ac43681278226 0x4d61b387ed001e 0x1d82043c0871b71 0x13d4231414f871a) (w 0x3141648922836f 0x24403e844303be 0x78c23381b50f56 0x2ac43688d90a06)) (q (w 0x44c27a88a1026a 0x1fb4006836911ae 0x4d46cf800f06ce 0xd9c1e987ec80fb) (w 0x41c087407d80fa 0x12ac0fc808d03ea 0x20446a8409183d6 0x12ac338899d0536))) (q (q (w 0x3340e240ab83d6 0x336007807d115e 0x349c2a58d510a89 0x7c425580bf007e) (w 0xfe08985f909d2 0x34842f3803d0525 0x1f445784ab007e 0xf606687ed001e)) (q (w 0x54c5cd40bf9b3e 0x5cc22285d4819b 0x17e4089803f0a8a 0x22bc06481f10956) (w 0x2fa007c00f00fa 0xf46938511019a 0x3a01ec07d115e 0x22bc064803d09d2)))) (q (q (q (w 0x15043e0400f80fa 0xfe03788a2807b 0x1f60f184010205 0x1f205fc3d70a6d) (w 0x1f1c09184ad037a 0xeaa064c19b0062 0xda401f40cd8a0a 0x23fa081c00f001a)) (q (w 0x72c1744107825e 0x43e0fc824b029e 0x43c09ac089064d 0x174c22483d4821f) (w 0x34400d80af0106 0x7e43e9893308aa 0x1e8c27d844f09ea 0xedc24683690fc6))) (q (q (w 0x4bc00683bd06ce 0x221c01888a90d76 0x1bdc39786f90f22 0x53e00781030986) (w 0x23241b3822b0fcd 0x6d60078031118e 0x7840678735117d 0x81449983650626)) (q (w 0x13ec4be88fb11f2 0x23cc35a86b308aa 0x77463884f5020e 0x236c46988b30fe2) (w 0x6d41b383bd05ba 0x6a0ddc103025e 0xa24467863302c6 0x83c07286610b9e))))) (q (q (q (q (w 0x13ec27e85010cc6 0x23cc1bb837906fa 0x3c00381dd020e 0x1f8a072c103025e) (w 0x6ec072844f0346 0x40c0da8367077a 0x35745ce40e5801e 0x1043f884f5158e)) (q (w 0x33a2083c36711b6 0x8d434581930fd2 0xef416e81dd0466 0x58e316810306ce) (w 0x18b40b181930fc5 0x3443d6416386ce 0x33a0c9c06900f6 0x2a0c0e183130512))) (q (q (w 0x1acc63d88fb11f2 0x64c47a816509f6 0x233c1de812f01f6 0x58c22787ef03ba) (w 0x39407c80f3020e 0x6d41b382dd000e 0xda4081800f029e 0x3961868b9c819f)) (q (w 0x1154102857f10ca 0x219c1b387db09ea 0x10ca083c00f0062 0x264c40b89310b9e) (w 0x33c083886e829f 0x1d2400740cf86d2 0x33e007827f019e 0xda44378487089d)))) (q (q (q (w 0x3c08180cf0ce6 0x41e00780cf1442 0x1eb40f28855021d 0x77447980ad024a) (w 0xffa056c7ef0a06 0x113454081930966 0x223c46783bb0212 0x4263f783bd0a06)) (q (w 0xf645a289d51045 0x1bfc3a08ce90732 0x49413088dd088e 0x4b407980f90d16) (w 0x2b4084850303ba 0x223c0ee83bd06ce 0x3422788c7119e 0x19e4339866d0062))) (q (q (w 0x41c0f68103019e 0x33c5108369001e 0x2a6c00d40ad801e 0x12a414d8811072a) (w 0x6c5008638819f 0x9ec1018ddc8207 0x1f9c33984f508aa 0x3c01880ad06ce)) (q (w 0x41e00780310302 0x2bd2067c1e7019d 0x4262d4800f0ce6 0x16b404b85db0bd9) (w 0x41a087c27b05aa 0x1ca056c0ad0b0e 0x19e4067410785da 0x173c4f5815e819f)))))) (q (q (q (q (q (w 0xd9c3f3416384b2 0x3c05680310192 0x1f6089807c8193 0x37120c9c4ad0381) (w 0x13d422a820501ca 0x2b400781930f62 0x3c0c98367136e 0x25da064c0ad0192)) (q (w 0x1f3c50484ad00fa 0xda40078673015a 0xc46e4407d8192 0x326056807d001e) (w 0x2464240853d0521 0x42427a81e302f6 0xd9c09287e70246 0x19cc3bf88670186))) (q (q (w 0x12b400680ad007a 0x60400780310192 0x1f42c3800f0062 0x3c018807d1bb6) (w 0x53c1a383fa80fb 0x26dc007866d1326 0x2b403e866d0326 0x152403b40c3801e)) (q (w 0xc449787c68193 0x3c03e866d015a 0x8a03ec0c30b0e 0x3c00680ad17e6) (w 0x7540b0400d80fa 0x1f61838007001f 0xc1c00380f7001d 0x3e00686130eea)))) (q (q (q (w 0x231a056c58f0019 0x1943f740c387b6 0x3966e787a680cb 0x59a07bc5890019) (w 0xfaa03dc07b03b6 0x1af409481dd096e 0x26444d41098eee 0x6cc6e841239192)) (q (w 0x55c25b8cb70036 0x14415184128253 0x1c1c1bf89b10bd2 0x12409c414f8df2) (w 0x1dc07c80f30caa 0x18442a80e50f4e 0x13d408a814f10ce 0x22a40ee83670fce))) (q (q (w 0x340430987770d7a 0x12644d887f001a 0x2924024836707dd 0x4244314049801a) (w 0x229c27a83f680c3 0x104c0ee831b0542 0x1be44d8814f0022 0x3430987770d7a)) (q (w 0x46006861300c2 0x1be4662815d029d 0x13d40e483f680c3 0x18448487db0aa2) (w 0x1ddc2c483670022 0x46024800d0c26 0x27c072c1530035 0x27e0e4840700e6))))) (q (q (q (q (w 0xacc2a883df0fde 0x22c44378aeb001e 0x3e024800d0022 0x82c1a082b50f49) (w 0x4e406a82e100ee 0x125424d805f079a 0xf84092853909f6 0x1314034806d00ea)) (q (w 0x1a542c481dd02ce 0xc1c22e87751286 0x184c3bb86bd1b9e 0x2e4c1fb4011801a) (w 0x15c202fc8a70aa2 0xf7c08e8b93020e 0x1d61218bd10aa2 0x6c06385af0251))) (q (q (w 0x1d43a184b702ae 0xf9402f801101de 0x90c01c8bd106ce 0x1240068589001e) (w 0x1a540308958801f 0x4600686130eee 0x172c03980e10e1d 0x218402a8b93087a)) (q (w 0x30bc10583b10022 0x15442d48b0f07be 0x162400788a31132 0xb5a007c049001a) (w 0x29145b385f50c62 0x139c3f581850522 0x460b786770f52 0x127428b871d0749)))) (q (q (q (w 0x3400888a315d6 0x2c3a007c049001e 0x32a201cc8950082 0x226465388b7085a) (w 0xe404c862d0cd2 0x236c04c88a28073 0x342c480390093 0x5a201cc00d0246)) (q (w 0x1db42cb85931a22 0x3401c8613001e 0xe612186e6801f 0x172c5358063018d) (w 0x130c437805501ae 0x184c3bb86f907be 0x2bac00684830186 0x17e006800f006a))) (q (q (w 0x154402a82df10dd 0x23e446d85c915d6 0x184c3bb86f90eda 0x17c00684830186) (w 0x163c006800f006a 0x1374072400f801a 0x17e22884e9012a 0xacc2a883df013d)) (q (w 0x3e1b4800e80c3 0x18e2c98bf71155 0x22c203ac39f10ed 0x744374095806a) (w 0x342c1800e803b 0x2f3457b8718801f 0x28fa04fca3d0df6 0x8440018001026e))))))) (q (q (q (q (q (q (w 0xd8c35786c30d92 0x2c3c3e7862302aa 0x1ddc3b6820b0df2 0x1f1c3e4861312da) (w 0x343e080990fa2 0xe00787bb05ba 0x1c3a04fc1d7013d 0x10f4039807708ca)) (q (w 0x1f3c5878217043a 0x1624001833906d2 0x3470385510392 0xd9400787c70f82) (w 0xa43208b5e8007 0x2f4420184e300c2 0x14411787b101fa 0xdfc4d8800906ce))) (q (q (w 0x24843bb86f90f8e 0x1f2404c87d10eda 0x3400180ef0f82 0x4a44e44009801e) (w 0x55c5e880c70b62 0x1f1c00487bb0486 0xc077800f0f82 0x3c4db800d0c26)) (q (w 0x10844db400386ca 0x342c18003001e 0x26159819e8007 0xaa2007c4f10865) (w 0x22dc22282fd02c6 0x163c00140518ce2 0x4c44d84003801a 0x26444c40c786fe)))) (q (q (q (w 0x2643f040d5917e 0x10443f340e58fe2 0x147402b40ef8fe2 0x34126879e80af) (w 0x3ce0068d010006 0xf742178c8b0265 0x3e6001805501ae 0x22a444d811708f1)) (q (w 0xc10480f301f2 0xecc0d088a281e7 0xb040e8838e81f3 0x19ac27d854d0bd6) (w 0x6c071844b0b5e 0x7f41bf8a5f004a 0x12941b48aeb0cee 0x225407989090006))) (q (q (w 0x3804006879f0132 0x960068d01001a 0x3e2071c35b194d 0x7fa079c00306d2) (w 0x8e404d80771126 0xd041ef845d00e6 0x15440e482b3094a 0xc079843b0006)) (q (w 0x7f40a44025804a 0x12941b488c70cee 0xc01288a91136 0x3ce0a18132804b) (w 0x38e222851901c5 0x3e600183a70265 0x9400680350611 0x4f4149826e81fb))))) (q (q (q (q (w 0x90c1c481330082 0xfca020c0030412 0x3e42e581a701c2 0xd0402a80d70266) (w 0x7202ac0030956 0x44c47b40d786d2 0x2443df81fb0bf2 0xf7c02a81eb05ee)) (q (w 0x9401a80bb0c22 0x3407e83410006 0x19c4071842880ab 0x3402a83188123) (w 0x2182012c0250906 0x5fa02ac00301e6 0x2424104814b059e 0x128422e82390136))) (q (q (w 0x2ee006800300aa 0x26c00b80e919a5 0x1ae411c83dd08e6 0x154402a84a108ba) (w 0x5e00180bb0682 0x8f4076841b00e5 0x1dc1238461030e 0x277202ac5510682)) (q (w 0xa1c03980b108c2 0x32a444881c907be 0x15441a0804110e2 0x10401c80d68083) (w 0x94309876d0906 0x242400680170ace 0x49c3df4039801a 0xe4001800d006a)))) (q (q (q (w 0x11c40d54017802e 0x32a445b83df085a 0x120c1b488db0073 0xd4184800d006a) (w 0xe44524041801a 0x1041b780e500c2 0xf2c15e4061801a 0x13dc0b9823f0042)) (q (w 0x78c452805508ae 0x39407f811309ea 0xd0400182f706ce 0x1040308049042e) (w 0x352010c551001a 0x34020802101ee 0x1e8408981b68043 0x106001800d00ca))) (q (q (w 0x228a024c4a107a1 0x77c27d80490082 0xa8c15583990cae 0xa3c1ae80c70542) (w 0x24841b383651372 0x1db409287070df2 0xc3098c5b0eee 0x3416e8567004a)) (q (w 0xda4010801706fe 0x94010837f0b8a 0x5e00b800d0ace 0x8600680350622) (w 0x170a012c5830019 0x3600680170042 0x9446380ff0fcd 0x3400b800306ce)))))) (q (q (q (q (q (w 0x1e4567400386d2 0x2dc00d400d971a 0x30a4464401782e6 0x2b40014021917e) (w 0x94419d8a388007 0x292012c0030436 0x117425081190752 0x163c020c003070a)) (q (w 0xc2538373001e 0xf1c371807680ab 0x161c02040618472 0x3c1c28061118a) (w 0x2684250845d06e6 0xc25380550006 0xd42c781a880ab 0x1860018055094e))) (q (q (w 0x1aac00182f5196d 0xc08c802480cb 0x173462b8b64804b 0x13d421281e301ce) (w 0x1c1c16140798006 0xdac1af874d04fa 0x3c03585370832 0x36a2035c1d70996)) (q (w 0x134c267836b06be 0x18c435687df00e6 0x1ac32586210c5e 0xec403c87ed03ae) (w 0x15440698b0f185e 0x140c0ad8037118a 0x1a4c08d837f0b52 0x367a035c003004a)))) (q (q (q (w 0x1ac4368003034a 0x2362012c0250e22 0x94388806b96b6 0x19417940258a82) (w 0x2e3456789170446 0xecc25584e7001a 0x1840018119004a 0x3600184a700aa)) (q (w 0x28040398003083d 0x34c15981c90506 0x2924012c0030aa2 0x292202ac58f1146) (w 0xdfc4b94061834a 0x1960ee812f05b2 0x194030c0610039 0x343e788cf111e))) (q (q (w 0x1e600180550906 0xd041e484610419 0x26e00188911952 0x14bc2c180c30b1e) (w 0x154241800d0f9e 0x120c030807911b6 0x30a03cc00300aa 0xdfc241858314c2)) (q (w 0x29600687cf00aa 0x1e445880911491 0x120c03080a511b6 0x99202ac00300aa) (w 0x182c001864b08ee 0x16a41398a390c06 0x154030c0030436 0x8ec041800a80ab))))) (q (q (q (q (w 0x992005c003040a 0xc0cc833d0c1a 0x16a41e2800880f3 0x1562c780548013) (w 0x20e27a8917196d 0x246001803b0c39 0x244052c0311549 0x2b602a88d7093e)) (q (w 0xd52058c49f0121 0x18405640b78242 0x2b40048d9e80c3 0x2b4643806100aa) (w 0x186116886c8013 0x2312056c0030dfa 0xc10d80ad161e 0xc10d8d5e815b))) (q (q (w 0x1f3405688af09ce 0x235c00488a1001a 0x2d6c46b40ad80aa 0x2b602a80ad11b2) (w 0x20e00181990105 0x1af416180df02cd 0x9b4379874d0e0e 0x222c4658503025a)) (q (w 0x1fb403581dd00fe 0x14bc25885a90106 0x24450800d0f9a 0x36b4056805511ae) (w 0x8b202ac05511ae 0x1bf4562406b8006 0xec2278031118e 0xfc035886f0006)))) (q (q (q (w 0x15400687cf0012 0x2ee23a8438815b 0x494199830105d2 0x2b40528054818f) (w 0xc01d8a54814b 0x8c34989b4815b 0x1f1c3398bd90c32 0xfc00180ad0062)) (q (w 0x240528055001a 0x35c5ad87d081af 0x15206bc0a5001a 0x2a12070c0a5015a) (w 0x219c071c12f17d2 0xc6c6cc85030b0e 0xc4339839d0606 0x34070800317b2))) (q (q (w 0x154004803f01ae 0x2d6c6ed4009814a 0x1862006c031015a 0x3201fc0030076) (w 0x2602a80a50012 0x1bb2006c2630f99 0x9d400d80770972 0x1042508373070a)) (q (w 0x9417c800d04a2 0x6a43e0400d8436 0x36001800d0006 0x86c08c82510609) (w 0x5c43e640418006 0x66426a807280ab 0xdbc13e87b10542 0x14243e383df06c2)))))))) (q (q (q (q (q (q (w 0x24841b688ed0b06 0x86c3098c470eda 0x1f34001837f0012 0x367a006c00d0082) (w 0x342dd858f004e 0x29600185b4804f 0x62c4fa82790501 0x7a44ab86cf0562)) (q (w 0xc1128558815b 0x26e45498cac81af 0x11ec11885a10312 0x10dc12d83cb0bd6) (w 0x19ec18380170892 0x2b431d864f0a5e 0x7a4004864f060e 0x21c06b80770152))) (q (q (w 0x1fb40018119014a 0x250c3498bb3118a 0x1eac09286f90f02 0x166c3c8878b0f1e) (w 0xdfc47181711436 0xbca043c0090a06 0x12ac274891318ae 0x22054c0030aa2)) (q (w 0x2a4056c7ed06de 0x6c2c388c50b96 0x12ac08c88930922 0xc2c780870142) (w 0x343ad800d004e 0x9e1758194801b 0x1252043c58f0081 0x10541c281bf027e)))) (q (q (q (w 0xc01e8a9708ba 0xc1128a7a8143 0x9740ba80ea8153 0x348444681cd014a) (w 0x288c1fa86050152 0xaa445b842d0862 0x23142a88ca91122 0xc1c004863b0b0e)) (q (w 0xc24188d90232 0x21c46c80a10156 0x98a020c00d0082 0x343e880990072) (w 0x1f342c780410f9a 0x224023400d8082 0x1cc0058077076a 0xcfc26a81e5021e))) (q (q (w 0x2e001821b0332 0xe6175810d0401 0x324a020c0251151 0xdfc1b68b790492) (w 0x1ddc3838307000e 0x188c309876d1242 0x2401288c1008f 0x1062c180410b06)) (q (w 0x10444e8047112d 0x2292020c00d0012 0x160c09180250136 0x22a2020c00d0082) (w 0x1db442f858303ee 0x28aa043c0090c26 0x4c20484590b2a 0xc8c015806d051a))))) (q (q (q (q (w 0xdbc6388aab02a2 0xc1c003858303ba 0x250c3bb86bd0df2 0x1db447c83a10eea) (w 0x4e001812f0c26 0x1b600680410012 0x1b4459809b1bed 0x104241800d010e)) (q (w 0x1b630584848083 0x39417880571149 0xa8413e40878006 0x226c1ef807306c2) (w 0x24178819909aa 0x29e2044c0030436 0x160c04487e1004a 0x1e2464f836d0846))) (q (q (w 0x1db449080870c46 0x241b780090c26 0xc05b40878082 0xb8c1df83928113) (w 0x2a0c1b683150b26 0x160c1bf8c9f1976 0x1ddc37c812f0c46 0x286309876d1242)) (q (w 0xafc1dc83771481 0x1cc11e80af0af2 0x232402f85ad0bba 0x15c16b87af0042) (w 0x86c2aa819909aa 0xdbc07740218006 0x4bc35e83b70042 0x184c3bb80a10b06)))) (q (q (q (w 0x10400680870012 0x1060058d1e8043 0x17e4cb8aab1921 0xbc16286d302ed) (w 0x1a842f4836106da 0x15a464f402f8e0e 0xbc38a879107c6 0x110c03d8a150066)) (q (w 0x4ac00587ab1a3e 0x193c4658307000e 0x231431181dd019a 0x1fb40068009004a) (w 0x32005c0030042 0x193c01280210082 0x7740058164805f 0x843f6802f001a))) (q (q (w 0x1d340e3805e8017 0x33435986bd1242 0xdbc005402f8c46 0x7741bf867b005e) (w 0x232c18380070c76 0x193c01288c5001a 0x2e01088af0012 0x3ec44680590fbd)) (q (w 0x135416b833f0032 0x6fc22e87ed0332 0xc010821b05f2 0x2c46c800906de) (w 0xbc4056400b8042 0xc01088a10016 0xdf45558b468017 0x1acc35e8a830e9a)))))) (q (q (q (q (q (w 0x66419080b302ca 0x232c18380070fda 0xd840ad84830962 0x4bc0ee83bb1886) (w 0xdbc00cc003115e 0x120c04d88c5077a 0x2c004885f11b2 0x9601088af001a)) (q (w 0x2ca017c0030071 0x79c359816502e6 0x664097837f1506 0x15c46c40338006) (w 0xfc446c40338066 0x2cfa01cc37706fe 0xaec03340338066 0xd14020c0030332))) (q (q (w 0x1eac0ad803303a2 0xef454186b3076e 0x340058009025e 0x9410d82f90072) (w 0x15da01cc0030042 0xee415d888d047e 0x1eaa019c0030066 0x7440ec83450082)) (q (w 0x23142a883410066 0x86c0ad80090072 0x9400680210016 0x862c7800b8006) (w 0x1da012c5870015 0x319c24d83a3004e 0x32c05485211682 0x2314001855108ba)))) (q (q (q (w 0x9601088a1004a 0x23c02d83cb0af1 0xb1c15789ac804f 0x9ac1068a23005e) (w 0x224465482a90692 0x172c054885f11b2 0x1544183800901a6 0x6c0058587118a)) (q (w 0x14bc25883370642 0x340ad80250906 0xbe00181990042 0x1df435985bd1a21) (w 0xce1bf812f02ca 0x9c2ba89f5049d 0x5a013c50b18ae 0x1eac22880270b96))) (q (q (w 0xc1c1bf87d503ce 0x2a40cc812f02b6 0x120c02888d90aa2 0x161c462802f115e) (w 0x84005800d004a 0x74c01940278006 0x1fb403f80090c46 0x942c388c5004e)) (q (w 0x9e010800b001a 0xd241d1825d1445 0x23644488ca90552 0x120c0ad8307004e) (w 0x340128587118a 0x2e00180210016 0x105c26685830361 0x2fdc0b5853702a2))))) (q (q (q (w 0x24843b787810a06 0x188c3ba89430eda 0x86001831e801b 0x8f42e6890504c9) (w 0x135443383df00e6 0x2b5c001821b0332 0x24005863b0b06 0x163c03540258b1e)) (q (w 0x2c0304025804a 0x23142c38003004a 0x94005886d034a 0x6640cb400b8006) (w 0x14c20340258006 0xc22e8005067e 0x2c4018858715b6 0x24005849f0112))) (w 0x9e048800a800b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,1876183),(3,1491011),(4,1876092),(5,2031845),(6,933445177628180499064689279008),(7,16980353230),(8,1139534408903737384),(9,37783396411919995723120665),(10,12281348129),(11,927829494705848465),(12,41210611438604890840175241691633254425),(13,14631420108),(14,963870384137904182),(15,828757448319205416),(16,1499289),(17,123159664394264),(18,125906028175517),(19,15369699368),(21,1261025489527685125),(22,1022608294705032899583736995880),(24,2040039),(26,16979533911),(27,548888),(29,136901613223976),(30,117655797940248),(31,17181909032),(33,7969880750134456926341),(35,314474553374939047714305146905),(36,122060220342422),(37,1697904891965546503),(38,2454434025279744289544588295872534),(39,34897276695314462619773208671177413956882378620960),(42,614064203352729970266404741144),(43,17114603677),(46,138555109113897),(49,14094321348458006274135),(50,314473343895676572980377739289),(53,15369429032),(54,125906095284276),(55,139104932773974),(57,12483674284),(58,1540354226386559043),(59,9798992004),(60,139102717771933),(62,1062190941012775663368541511700),(64,4095636594410358448172),(65,139104060375197),(66,84121834545192),(69,84121834528808),(70,84122371432488),(72,16711876648),(73,436900842579345425),(74,1008874494372872279),(76,17114521721),(79,122416726315824528765763613),(81,8523224525002375233576),(82,86321730322579),(83,1863724123416187177275774809009041914606872431561952772101),(88,16711868456),(89,74961444303654261075681289),(90,382498484449121688016560358702853910691862),(92,17114800353),(93,1031443623290511412),(95,58488547095799759462919605856837566492),(96,139103523578070),(97,1035945570361876582),(98,193520556818449),(99,8449586168045465141271),(100,1026939472229482628),(103,16711950493),(104,981871040161447976),(106,1026889992394014806),(108,68177841971287),(109,1031443624028831796),(110,1040455773166035045),(111,32038969397186930246066182),(113,38386863152493740595347481),(125,17114554525),(129,125909249769678),(130,828762947018973236),(133,100615448461398),(134,10000425012),(136,86321931657268),(140,10268876852),(141,8053940326),(143,95118829191208),(144,10000310324),(154,80274080735272),(163,824242854582845560),(166,1040432129505288244),(172,968374534258720808),(175,140200551833772),(181,114860939934234693262360653),(184,4686036011202611175479),(198,136904500314208),(199,8523409190731657134287),(204,10537312308),(214,9150242665829321605160),(220,123155772317792),(226,138555109081117),(231,136901614051380),(251,124830113842996195069714457),(252,11879456808),(256,828760198978109492),(259,90718635196456),(265,101167016345652),(266,101717106917416),(269,125905154768936),(271,136901614297140),(272,824242303082111000),(276,1026915284114505769),(283,10847144907794660253702),(288,100616522227752),(289,127005875298344),(296,101715093651496),(297,69520023849405603923410984),(299,120957017759891),(302,138001058529332),(306,97867541938228),(307,824242853374230568),(308,1040432680737505320),(310,8052730667180552387098780100698137),(312,299613528476531285343993012246),(315,101167016222772),(318,4095636594410358423596),(322,163422896224259110650868023305),(327,210015244607574),(330,12617964789824907059209),(331,81922609283096),(332,13909417057456000262166),(334,138554371768461),(338,1396146124343336982),(342,8301741978034784763944),(347,113950667378609957139570713),(348,8377481994372554904779106902286358),(353,1441221702901375008),(358,12282388532),(360,136354744500320),(363,12483698728),(364,4685909891718528237593),(365,12550823988),(370,896314193388552244),(375,100616924201000),(376,123709487816756),(379,10268893316),(383,101167352021044),(384,101167351889972),(385,140754199961652),(386,101166076821556),(389,125358822285364),(391,170428262178854),(401,544953148775776264),(406,684615321202122776),(408,118210654576692),(410,689131016531509288),(415,118208037281844),(417,101167351963700),(421,8412706204989036666932),(422,8782597832631763145679386251067414),(423,1121500773102043188),(424,1860040527677186103),(425,101167016419380),(428,8412548518521824772136),(442,37480611379034499618013212),(449,1720444884026351671),(453,21103644608692608973194863281422131204),(456,9408879910273146044456),(461,1153058408301273140),(471,824250001542791220),(475,153933305790481),(480,138546787024920),(487,1148544913472086056),(499,115457101791187840623108118),(508,140204713033943),(510,983009018435182895615164170244),(514,1139536064412590180),(517,1148513574035103796),(518,139103456305349),(519,824242854582845526),(520,140203236532264),(522,118211258556468),(523,14093884498192760496175),(531,8264965570280584282153),(533,12819292332),(544,4516380041379105864276142906638129327247818784),(551,138555176222816),(557,1751949738842415122),(564,1040453574210543748),(565,16711360564),(566,136903627317300),(567,101167016386612),(574,12349235252),(580,29319661214925547374821384),(581,140754602811564),(583,1031425481684066356),(599,1139528916379344948),(602,1801492083522560018),(603,139102919516317),(607,136903694671924),(655,3468379716619109343251),(658,1040449725517127830),(664,8412152194057900466201),(666,136904500232278),(671,117655798063190),(672,117658012811350),(685,126458199195689),(694,136903559659561),(716,4685968444013389733913),(717,38388006882169101574660118),(718,38388006895679900456771609),(719,4686035996358532849689),(732,1002816059063645395572853194758),(756,1441221703438303264),(781,1540300897656692758),(834,16711606425),(836,1751958533056086060),(838,1842008532686258180),(841,4685936918815998140457),(846,3350799),(847,138553902006396),(848,3547409),(856,1261023840260243476),(861,3514649),(862,3547417),(875,1783483730447679532),(877,1819512527466643500),(882,11252991316006586122306),(892,3547447),(894,4685936918815998140441),(896,125354795573348),(899,3547457),(900,14794766178158820032578),(904,16980582553),(908,14942340130748496445506),(909,140203706269883),(911,1837518131762454546),(929,125354795540508),(937,1787965337627672585),(942,3006759),(953,3449113),(958,589329277375936477927898816520),(960,3416445),(964,1720444885033271351),(975,125358687854678),(997,8032705751221024314995692940820509),(1017,1139547060468113449),(1034,14093884495994609393686),(1038,544965794635972630),(1071,4686035998007800291353),(1077,29319919473851127208026134),(1089,1148544913740849359),(1098,139653278580857),(1142,1720444885033271358),(1144,544988885386919961),(1148,3383639),(1149,3383607),(1152,11437553349376742924335),(1154,130857387319462),(1156,125356540370998),(1158,1860056471401062422),(1159,12655038443398636167190),(1168,3383679),(1185,3514721),(1204,1585320401457225760),(1218,7563957791726800871560),(1224,66524614623264),(1227,1720444883154198590),(1246,137454121574547),(1256,17114800344),(1261,3449161),(1271,16711868600),(1279,16711950520),(1293,38388006895679899986894865),(1298,222108462727197),(1300,8052809885368284702762095335383058),(1301,14610298737421724516418),(1305,14647012062339038109700),(1310,1585320400316006429),(1312,13909236883231651323929),(1316,138553901154425),(1321,122113314174696520581120029),(1322,16980582584),(1345,15237402456538739040278),(1346,1261030437799796758),(1365,1585335794821341216),(1379,139653278580839),(1386,1720444885033402430),(1390,138553901416550),(1397,138553766936697),(1404,11843381705806361255968),(1405,1720444882952609847),(1409,968389378672681031),(1420,1396149973036507155),(1421,252559716987521837668862312452),(1430,1117015317564457080),(1432,14094708658021262041135),(1434,13023973324872827199510),(1439,136349911851128),(1442,1720444882952527919),(1450,15301812327),(1456,115465402853049207104331808),(1458,108312969494662),(1460,1148555359436914878),(1468,14093884496543492988990),(1476,17114833116),(1482,17114833069),(1483,126454307004444),(1485,136354743648297),(1495,1026939476390346884),(1504,8412697201091672653972),(1511,119688342092277903713206338),(1526,15436906723),(1535,140754603163823),(1547,1648378493358686257),(1557,17114800312),(1569,4612122917624860639254),(1585,120960776290437),(1587,1040453574143393927),(1599,3375225),(1612,93695846661227923003334678),(1615,1720444884832075831),(1628,16711950551),(1629,1396185707164614678),(1647,7969822190145161560087),(1664,15436906617),(1668,1008906931979452512),(1673,1116993323036344440),(1718,139104932864184),(1736,127001042673703),(1737,15436906537),(1740,126458870366249),(1760,126456051449897),(1763,126459139260440),(1764,126454038077464),(1773,139653412798505),(1792,125359358943328),(1795,125354527105048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2730338 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x14013856d0015 0x86c01d80da805f 0xbe001800b005e 0x96001806d0049) (w 0x122c5ff86030205 0x19b407d80250816 0xba012c0030016 0xc4002889b0b0e)) (q (w 0x36c01340058016 0xc005821b0076 0x7bc66f859a804f 0x1a4c3e387a7039e) (w 0x286c1bf80310332 0x2b72017c0030a06 0xc431d802f0d26 0x19e41cd8dc8805f))) (q (q (w 0x120c018802f0046 0x33c45440338006 0xcc2ce80310b0e 0x14004800b004e) (w 0x161c56e403386fe 0x9c018863b0066 0x8a019c00b0012 0xe624187c70d26)) (q (w 0x12a401c859d1b31 0xc40048033095a 0xdfc01380050016 0x274423587d08067) (w 0x10601980030016 0xc402084ad1b91 0x9a020c0270016 0x294c3f340518b0e)))) (q (q (q (w 0x1d3455580250e32 0x310c35d86bd0e0a 0x1fc0ee848902ca 0x2e4028811b1152) (w 0x1c30880091bb6 0xcc013800b0062 0x160028041025e 0x1400580311b81)) (q (w 0xd0c3d84005804e 0x87c342800906de 0x9600180050016 0x2a14435843f0169) (w 0x232406385031886 0x942ad805110fe 0x30ac0188009002a 0x1ac25f821f13de))) (q (q (w 0x2600180050016 0xd3c18080bb0855 0x123c4ff84bf1a12 0x14005821f059a) (w 0x94a002c0030012 0xcb2004c0770116 0xc100400b82e2 0x9e0018212804b)) (q (w 0xc12019c00304c9 0xc0cc40418006 0x14e001810c80a3 0x40202cc0030241) (w 0xc166405b8006 0x18600182da80bf 0xc02033c00305fd 0xc181406b8006))))) (q (q (q (q (w 0x1ee001833080db 0x97203fc003067d 0xc1a540878006 0x23e001830a8113) (w 0x14c204dc00306e9 0xc1a940a18006 0x2ae00183588153 0xeba056c00304ed)) (q (w 0xc20540af8006 0x2de00182f0816b 0x11ba05cc00308d9 0xc23e40bb8006) (w 0x32e0018296818f 0x12fa066c003095d 0xc1e040cf8006 0x35e001821e81a7))) (q (q (w 0x46206dc0030221 0xc01d40e18006 0x39600182508077 0x532073c00305c9) (w 0xc10340e98006 0x56001801481d7 0x47a076c0030429 0xc08240ef8006)) (q (w 0x3de00182ee81e7 0x56200fc003003d 0xc13340f98006 0x3fe001842681fb) (w 0xfa001c0030829 0x184039403f8cf2 0x40e22788d68203 0x14703858f01c9)))) (q (q (q (w 0x5140218bae820b 0x1174070807b0942 0x140828e07000a 0x51459680488087) (w 0xe02187cd0006 0xc01e80050f3d 0xa3c0238aea8007 0x284309876d1242)) (q (w 0x2d94073403d800a 0x3404482857918ce 0xe0c11784fb0b7a 0xa2c04d830f15f6) (w 0x24842f48b31051e 0x1ddc3b687070df2 0x10e002845d03ba 0x319c3058b650065))) (q (q (w 0xee427d85bd0ae6 0x1e441f180c5193e 0xeb422e87150e9a 0x10c30940498886) (w 0x18ec0cd807f019a 0xb2c03881668087 0x4ac51986df01be 0xd7c02686d70d12)) (q (w 0x17a4598828f0516 0x1c1c37c86bd1242 0x1361bf87770eda 0x184a038cb790101) (w 0xf40218743009a 0x242400281dd0142 0x2b5201ec005000e 0x1b6a021c62300e2)))))) (q (q (q (q (q (w 0x5a038caab0882 0x4943d5852503ca 0x250c03882a5058a 0x10c3c8878f0df2) (w 0x7742f483610516 0x1fb402888cb08ba 0x5e462837f06de 0x59c03b802900b5)) (q (w 0x13ec352875318ce 0x2de455587091456 0x250c58c89970f12 0x1c1447d89210ee6) (w 0x231400b86ff0e06 0xdbc3f6807f0afe 0x232c22e81dd0c46 0x5e002837f1176))) (q (q (w 0x16e40b280011465 0x2cc451282850dae 0xa2c37c86bd1632 0x61bf835f0bd2) (w 0x289429b838b0549 0x27c51e80f5033a 0x372021c94300fa 0xa400d8077081a)) (q (w 0x4940958b1b0a4a 0x1be41a68b19061e 0xb1404d86290092 0x22405981e50f56) (w 0x1fc27a84b7019a 0x232c22e819b00a2 0x15fc462828b11ae 0xa6002837f1176)))) (q (q (q (w 0x1be400080430f1d 0xff2000c1dd0bd2 0x1aec03e80f501e2 0x2cc45a286f7179e) (w 0x1e4404f8a3d144a 0xa43f680010e9a 0x5c46581dd0bd2 0x3d41fe87ca8003)) (q (w 0xa64a1807d147a 0x110c0628b0307c5 0x7940b287ab024a 0x33404480b3075a) (w 0xa43f684f5096e 0x276c3b989431632 0x1bfc381870511f6 0xdfc00b88d70002))) (q (q (w 0x117401e886d1196 0xc0ee80a1000e 0x29c3844001800a 0x12d436f869d0d1a) (w 0x774050845b0e3e 0x1d7460b4017800a 0x5c1a8854f046e 0xc3c1c18afb16c2)) (q (w 0x4ac145809b0c52 0x9c458c8901132e 0x1af435089211286 0x1db43ba804d0df2) (w 0x11c30988f10eee 0x228444c889d06fe 0x2840ee800110c2 0x60028003000e))))) (q (q (q (q (w 0x445780051c01 0x31c05680768003 0x3e4065806a8007 0x843e2858b01da) (w 0x16403b4017800a 0x3e4035802980a6 0x1400b80a101da 0x1640758024802f)) (q (w 0x1dc029806a804b 0x28407680f9004a 0x17c00b80210f9a 0x1aa00bc0050002) (w 0x904001403d81c2 0x17c07b842b0656 0x94085800381da 0x843e080a101da))) (q (q (w 0x14000805f002e 0x342000c00505a2 0x22c19a4017826a 0x2f40b2402182f2) (w 0x1bfc35985390732 0x7741bf890d166a 0x10607580408087 0x11e06380cb00ee)) (q (w 0x31c03b80590081 0x11602282288083 0x219a024c0b10001 0x1429a404d8afe) (w 0x1a7a024c0490002 0x2e5a029c0050062 0x634000405986de 0x1f142c087c680b7)))) (q (q (q (w 0xc405c80050142 0x1402d80010092 0x225c05087c080b7 0x1844024805b0a82) (w 0x34a000c0050002 0x1445d803502e2 0x39400587cc8093 0x42bf80488017)) (q (w 0x2ea024c0010dfa 0x9a400f807300c2 0x16c042804680b7 0x2c0248035118a) (w 0x34c01a87cd0002 0x40405440478002 0x1eaa00fc269003e 0x2cfc00f808d018a))) (q (q (w 0x23143c4878f1286 0x154000850302e2 0x124000800b008e 0x1c06c80648017) (w 0x10743724047860e 0x14e416589690c36 0xa2c1538b35121e 0x16641bf81dd0086)) (q (w 0x1c28188cb05b2 0x11a021c12f060e 0x4005804310be 0x10e01a80d28017) (w 0x21b407e81470005 0x402180478f9a 0x3cc03b40438016 0x22d443280e901fa))))))) (q (q (q (q (q (q (w 0x1262c4800501ca 0x160c02482210f75 0x10e0058043008e 0x11e2b380351491) (w 0x11c061802d18fd 0x140c241801d01da 0x3b41208040805b 0x9468980028083)) (q (w 0xb443680ed00be 0x32001c0010016 0x184c3b688f900ea 0x10c00081dd001b) (w 0x17c054402d8006 0xdbc3f680ed0087 0x2c001802d10da 0xec52a80528007))) (q (q (w 0x12b46e3400b8006 0xc00280310122 0xb6005800110be 0x14028806b10c9) (w 0x2a402f804c808f 0x11e01d8031008e 0x11c02c80050e01 0xb400580030062)) (q (w 0x12042d880448007 0x1427a808300f2 0x143f980008017 0x28aa016c00301a6) (w 0x7744b480bf1452 0xe041bd86d6808b 0x250c4cb8044808f 0x1c1457c89210ee6)))) (q (q (q (w 0x1b5c16186ff0e06 0x774281851f06be 0x9b41b5804706d6 0x116465888b0a06) (w 0x1fb402884b10015 0x120c02e8035008a 0xc016800102b6 0x105c1b6804e8017)) (q (w 0x250c0b5876d1242 0x1dbc3c086230eea 0x23b41cb85030c26 0x184c3b6892100c6) (w 0xb601b80010a06 0xc01680051735 0x34000402d8016 0xb400281dd1736))) (q (q (w 0x371a005c00b0006 0x2c01880d30e22 0x140c071400d800a 0x3702016c1dd0002) (w 0x14c018867300da 0x2c001800d005a 0xbc2568038801b 0x3702016c0310002)) (q (w 0x371c01884ad019e 0x2c0188003005a 0x3702016c005001a 0x161c3f3402f90be) (w 0x17c06b80a906de 0xc000802d005e 0xe006800b0062 0x1445d84051179))))) (q (q (q (q (w 0x2540c688ae8017 0x3600280030002 0x20545418c990531 0x120c011812f06fe) (w 0x1db449087770df2 0x600080030c26 0x17c07680a90371 0x218c07f8003001a)) (q (w 0x6001800d0002 0x22bc00280030319 0x2d52000c0030002 0x32e445d4003800a) (w 0x1400088990006 0x42c780108007 0xc45a80311176 0xe00288bd000a))) (q (q (w 0x35b445a85870075 0xc241800b0062 0xe0028001117a 0x1c02005cb551175) (w 0xc0008899016e 0x22c17b400d800a 0x7ac008c17d0306 0x38400084ab01ca)) (q (w 0x163c00287c50047 0x15ac171827c805b 0xc5465d85090556 0x167c5208c9f06da) (w 0x1be4311837f025e 0x184c3b689210eee 0xc006802d005f 0xe1b78002801b)))) (q (q (q (w 0x1443280ab0085 0x3400187e50b1e 0xec30f4003800a 0x433c84a90b0e) (w 0x22ec0028031116a 0x381a001c0050006 0x1634001400d800a 0xde2c48002805b)) (q (w 0x264403482c10145 0xca409280150646 0x3b4121832506ee 0x13645e0401580be) (w 0x11a40c7802918c6 0x127422e851718ce 0x1bc4504039800a 0x15fc01c88c48087))) (q (q (w 0x40c02180011972 0xdc00180010a5e 0x6c0c881ae8073 0x17bc2e685cb00e6) (w 0xab44c2829d012e 0x140f981f908a2 0x2cfc05b80008087 0x465c8039006e)) (q (w 0xde01b80030a7e 0xe600280e51c0d 0x7ac25580e10021 0x3601c800d0002) (w 0x3600680230f99 0x29042b581f70185 0x4bc1bf83e7062a 0x1ddc37c8483003a)))))) (q (q (q (q (q (w 0xda008c76d1242 0x184c0088909005e 0x3402008c005006e 0x340028011002a) (w 0x7600280c08023 0x1eac12b81ad0085 0x13a40f386b3076e 0x2b52011c00100a2)) (q (w 0x248454183151b22 0x8c59f402f91f6 0xa011c8c5005e 0xdfc09780230afe) (w 0x120c00e88d70007 0x3b44368001006e 0x40a00ec00d0022 0x120c000852f0182))) (q (q (w 0x18ec0014023800a 0xdc00680110046 0x9c02887ec8007 0xc436805f06de) (w 0xdc008801d0046 0xb4000803f005a 0xec07287cc8003 0x2e002800a8007)) (q (w 0x43e080990fa1 0x2e2bf800a801b 0x2e54245800f1711 0x294010400f8cd2) (w 0x2ba008c1e301b6 0x17c0208025081e 0x34c01a800d01da 0x42c480d4801b)))) (q (q (q (w 0x21c4de401d800a 0xf4110402180ee 0xa4010402381da 0x57c07780668043) (w 0x940108241064a 0x2252010c0ed00be 0x22012c0050002 0xbdc0a0813b01d6)) (q (w 0x42004c0e50022 0x22c04280c902da 0x3840728011803e 0x143a18009000a) (w 0x34c1b780051c0e 0x22a2004c01d006a 0x30c3f3801300ae 0x13ec15c40138132))) (q (q (w 0x4bc3b688f9056e 0x94309800b0026 0xc4a009c009003a 0x3c40258b1b052a) (w 0x1ac40b2881d0056 0x2c097801303a6 0x1ddc35e86f9000e 0x74309876d11f2)) (q (w 0x1e00289090012 0x182c2d988830035 0x3ac04e8033053e 0x1c6c03b80b505ae) (w 0x3ec03f8c67079e 0x23142e480510a52 0x228422e88d90016 0x235c59f8001000e))))) (q (q (q (q (w 0x236445085c907f2 0x40058007118a 0x38400180108013 0x1c00588c50f9a) (w 0x3c0e24003800a 0x1c00187ed11b2 0x13ec5b440038002 0x1eac30183770126)) (q (w 0x2cc00b85730efa 0x1fb400c80fb0772 0x3c46b81dd025e 0x21b400588c50b92) (w 0x12c4047800711b2 0x56c29780090906 0xdbc00080050006 0x1c46c800f11ae))) (q (q (w 0x104446240038002 0xc45788d90016 0x32001c001000e 0x8446440078046) (w 0x54002800117da 0x1e001800b000e 0x1c46c83911189 0x2c001805f01da)) (q (w 0x456340038002 0xc01888c9000a 0xec61540018002 0x163c000c0030002) (w 0x146c980008007 0x2e6c00040078062 0x18007000a 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  intro h28 h30 h32 h36 h44 h52 h58 h59 h64 h79 h100 h106 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z849 1) 21),(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z172,Z4090,Z172,Z172⟩,(R u85 Z1066 85),(R (R u106 Z2169 106) u122 122),Z3319⟩,⟨(R Z484 u42 42),(R Z1338 u122 122),Z2387,Z3615⟩,⟨Z616,(R u32 Z1562 32),(R u52 Z2651 52),Z3874⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,Z927,(R u37 Z1970 37),Z3105⟩,⟨⟨Z293,Z4130,Z293,Z293⟩,Z1129,(R u106 Z2253 106),Z3399⟩,⟨(R u106 Z505 106),Z1378,(R u79 Z2421 79),Z3670⟩,⟨Z693,(R u37 (R u1 Z1677 1) 37),Z2753,Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,Z2026,Z3187⟩,⟨⟨Z379,Z4148,Z379,Z379⟩,Z1182,(R u101 Z2316 101),Z3475⟩,⟨(R u79 Z543 79),Z1440,Z2475,Z3758⟩,⟨(R u79 Z764 79),Z1782,Z2824,Z3930⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1017,(R u121 (R u106 Z2100 106) 121),(R Z3260 u123 123)⟩,⟨(R u65 Z440 65),(R u57 Z1245 57),(R u106 Z2362 106),Z3546⟩,⟨(R (R Z588 u28 28) u44 44),(R u32 (R u30 Z1504 30) 32),(R (R Z2591 u116 116) u122 122),Z3824⟩,⟨(R Z799 u15 15),(R u52 (R u36 Z1837 36) 52),(R u120 Z2889 120),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨⟨Z179,Z4094,Z179,Z179⟩,Z1076,(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨Z491,Z1352,Z2399,Z3620⟩,⟨(R u79 Z647 79),Z1592,(R u52 (R u36 Z2661 36) 52),Z3881⟩⟩,⟨⟨⟨Z35,Z4016,Z35,Z35⟩,Z932,(R u101 Z1987 101),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z331 79),Z4134,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1140 21),(R u106 Z2261 106),Z3420⟩,⟨Z516,(R Z1391 u123 123),(R u79 Z2427 79),Z3716⟩,⟨Z706,(R u101 (R u65 Z1703 65) 101),(R u120 Z2790 120),Z3913⟩⟩,⟨⟨⟨Z88,Z4037,Z88,Z88⟩,Z980,(R u120 Z2047 120),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,(R u32 Z1199 32),Z2325,Z3501⟩,⟨Z547,(R Z1445 u96 96),Z2485,Z3762⟩,⟨(R u79 Z773 79),Z1809,(R u120 Z2837 120),Z3934⟩⟩,⟨⟨⟨Z141,Z4059,Z141,Z141⟩,Z1029,(R u106 Z2144 106),(R u120 Z3292 120)⟩,⟨(R u65 Z449 65),(R u121 Z1268 121),(R u106 Z2368 106),Z3564⟩,⟨Z594,(R u32 (R u30 Z1513 30) 32),(R u52 Z2600 52),Z3835⟩,⟨(R u79 Z808 79),(R u37 Z1882 37),(R u120 Z2900 120),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R u1 Z16 1),(R u1 Z16 1)⟩,Z906,(R u101 Z1938 101),Z3052⟩,⟨⟨Z247,Z4100,Z247,Z247⟩,(R u30 (R u21 Z1085 21) 30),Z2205,Z3333⟩,⟨Z497,(R (R Z1364 u28 28) u59 59),(R u79 Z2412 79),Z3656⟩,⟨Z654,(R u79 Z1598 79),(R u37 (R u21 Z2710 21) 37),Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4021,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z335 79),Z4139,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1157 85),(R Z2274 u100 100),Z3427⟩,⟨Z528,Z1423,Z2437,Z3724⟩,⟨(R Z721 u94 94),(R u106 Z1755 106),(R u120 Z2794 120),Z3918⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,Z985,(R u120 Z2057 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z404,Z4159,Z404,Z404⟩,(R u120 Z1218 120),Z2343,Z3515⟩,⟨Z554,(R u30 (R u21 Z1456 21) 30),(R u121 Z2516 121),Z3784⟩,⟨Z777,(R Z1813 u100 100),(R u120 Z2841 120),Z3939⟩⟩,⟨⟨⟨Z152,Z4064,Z152,Z152⟩,(R Z1040 u116 116),(R u106 Z2154 106),(R u120 Z3298 120)⟩,⟨Z460,(R u121 Z1280 121),(R u106 Z2372 106),Z3574⟩,⟨Z605,(R u30 Z1518 30),Z2639,Z3860⟩,⟨Z816,(R u101 Z1891 101),(R u120 Z2909 120),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,Z923,Z1958,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z288,Z4125,Z288,Z288⟩,(R u85 Z1108 85),(R Z2221 u123 123),Z3378⟩,⟨(R u106 Z501 106),Z1369,Z2416,Z3663⟩,⟨(R Z669 u69 69),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3900⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,Z962,Z2009,Z3155⟩,⟨⟨(R Z349 u69 69),Z4143,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),(R u101 Z2304 101),Z3436⟩,⟨(R Z538 u15 15),Z1430,(R (R Z2460 u44 44) u64 64),Z3747⟩,⟨(R u79 Z753 79),Z1765,Z2798,Z3923⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u52 Z996 52),(R u57 Z2080 57),Z3241⟩,⟨⟨(R u1 Z414 1),Z4166,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1229 u96 96),(R u106 Z2356 106),Z3522⟩,⟨Z558,(R u85 Z1493 85),Z2577,Z3817⟩,⟨(R u32 Z794 32),(R u36 Z1825 36),Z2851,Z3944⟩⟩,⟨⟨⟨Z158,Z4086,Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),(R (R u106 Z2164 106) u122 122),(R u120 Z3307 120)⟩,⟨Z473,Z1316,Z2379,Z3579⟩,⟨Z612,(R u32 Z1554 32),(R (R Z2645 u116 116) u123 123),Z3866⟩,⟨Z830,(R u101 Z1898 101),(R u57 Z2924 57),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3991,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R u65 Z862 65) 85),(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨⟨Z173,Z4091,Z173,Z173⟩,(R u85 Z1068 85),Z2170,Z3320⟩,⟨Z486,(R (R Z1339 u94 94) u122 122),Z2388,Z3616⟩,⟨Z617,Z1566,(R u52 (R u36 Z2655 36) 52),Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,Z928,(R u37 Z1972 37),(R u57 Z3106 57)⟩,⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1130 21),Z2255,Z3412⟩,⟨Z506,Z1384,(R u79 Z2424 79),Z3697⟩,⟨Z698,(R u37 (R u1 Z1678 1) 37),Z2770,Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4033,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,(R u36 Z2029 36),Z3198⟩,⟨⟨Z381,Z4149,Z381,Z381⟩,(R u32 Z1187 32),(R u101 Z2317 101),Z3491⟩,⟨(R u79 Z544 79),(R Z1441 u96 96),Z2482,Z3759⟩,⟨(R u79 Z766 79),Z1785,Z2826,Z3931⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1020,(R u121 Z2102 121),(R Z3262 u123 123)⟩,⟨(R u65 Z441 65),(R u57 Z1248 57),Z2365,Z3547⟩,⟨(R (R Z589 u28 28) u44 44),(R u30 Z1507 30),(R Z2592 u122 122),Z3825⟩,⟨(R u79 Z804 79),(R (R u36 Z1840 36) u44 44),(R u120 Z2893 120),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3999,(R u1 Z10 1),(R u1 Z10 1)⟩,Z883,(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z181,Z4097,Z181,Z181⟩,(R u30 (R u21 Z1078 21) 30),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨(R u106 Z492 106),Z1353,(R Z2408 u15 15),Z3632⟩,⟨(R u79 Z648 79),(R u79 Z1595 79),(R u52 Z2662 52),Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,Z933,(R u101 Z1988 101),Z3129⟩,⟨⟨Z332,Z4135,Z332,Z332⟩,(R u21 Z1142 21),(R u106 Z2262 106),Z3422⟩,⟨Z520,(R Z1392 u123 123),(R u79 Z2428 79),Z3719⟩,⟨(R Z718 u94 94),(R u101 (R u65 Z1704 65) 101),(R u120 Z2791 120),Z3915⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4040,(R u1 Z90 1),(R u1 Z90 1)⟩,Z981,(R u120 Z2051 120),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z401,Z4156,Z401,Z401⟩,(R Z1205 u56 56),Z2329,Z3505⟩,⟨Z548,(R Z1446 u96 96),Z2486,Z3763⟩,⟨(R u79 Z774 79),Z1810,(R u120 Z2838 120),Z3935⟩⟩,⟨⟨⟨Z149,Z4060,Z149,Z149⟩,(R Z1037 u116 116),(R u106 Z2145 106),Z3293⟩,⟨(R u65 Z450 65),(R u121 Z1271 121),Z2369,Z3569⟩,⟨Z599,(R u32 (R u30 Z1514 30) 32),Z2613,Z3854⟩,⟨(R u79 Z810 79),(R u37 (R Z1888 u5 5) 37),(R u120 (R Z2906 u116 116) 120),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z920,(R u101 Z1939 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4101,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1103 85),(R Z2217 u123 123),Z3337⟩,⟨(R u106 Z498 106),(R (R Z1365 u28 28) u59 59),Z2413,Z3658⟩,⟨(R u79 Z656 79),(R u79 Z1599 79),(R u37 (R u21 Z2716 21) 37),Z3895⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,Z954,(R u101 Z1998 101),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z343 79),Z4140,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1159 85),Z2276,Z3432⟩,⟨Z532,Z1424,Z2444,Z3737⟩,⟨(R Z722 u94 94),(R u106 Z1756 106),(R u120 Z2795 120),Z3920⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,Z988,(R Z2059 u100 100),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z405,Z4160,Z405,Z405⟩,(R u120 Z1221 120),Z2344,Z3517⟩,⟨(R u79 Z555 79),(R u85 Z1487 85),Z2537,Z3789⟩,⟨(R u32 Z789 32),(R Z1814 u100 100),(R u120 Z2842 120),Z3941⟩⟩,⟨⟨⟨Z155,Z4083,Z155,Z155⟩,(R Z1041 u116 116),(R u106 Z2156 106),(R u120 Z3301 120)⟩,⟨Z462,Z1282,(R u106 Z2373 106),Z3575⟩,⟨Z608,(R u30 Z1519 30),(R (R Z2641 u116 116) u123 123),Z3861⟩,⟨Z818,(R u101 Z1894 101),(R u120 (R Z2910 u116 116) 120),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,(R u37 Z1959 37),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z289,Z4126,Z289,Z289⟩,(R u85 Z1109 85),(R Z2222 u123 123),Z3384⟩,⟨Z502,Z1372,(R u79 Z2417 79),Z3665⟩,⟨Z671,Z1659,(R u101 (R u85 Z2742 85) 101),Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,Z967,Z2011,Z3158⟩,⟨⟨Z353,Z4145,Z353,Z353⟩,(R u85 Z1170 85),(R u101 Z2307 101),Z3437⟩,⟨(R u79 Z539 79),Z1434,(R (R Z2461 u44 44) u64 64),Z3749⟩,⟨(R u79 Z754 79),(R u36 Z1770 36),Z2804,Z3924⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u52 Z1008 52),(R Z2086 u42 42),Z3246⟩,⟨⟨(R u1 Z421 1),Z4167,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,Z2358,Z3524⟩,⟨Z565,(R Z1496 u94 94),Z2586,Z3820⟩,⟨Z795,(R u52 (R u36 Z1828 36) 52),Z2858,Z3945⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4087,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1060 85),(R (R u106 Z2166 106) u122 122),(R Z3313 u96 96)⟩,⟨Z476,Z1328,Z2382,Z3602⟩,⟨Z613,(R u32 Z1557 32),(R Z2646 u123 123),Z3868⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3992,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨⟨Z175,Z4092,Z175,Z175⟩,(R u85 Z1073 85),Z2183,Z3321⟩,⟨Z488,(R (R Z1340 u94 94) u122 122),Z2390,Z3618⟩,⟨Z618,Z1571,(R u52 Z2656 52),Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,Z929,(R u101 Z1985 101),(R u57 Z3111 57)⟩,⟨⟨(R Z298 u69 69),Z4132,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1131 21),Z2256,Z3417⟩,⟨Z512,(R Z1389 u123 123),Z2425,Z3703⟩,⟨Z699,(R u101 (R u65 Z1692 65) 101),(R Z2776 u56 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4034,(R u65 Z71 65),(R u65 Z71 65)⟩,Z972,(R u120 Z2045 120),(R Z3205 u122 122)⟩,⟨⟨Z387,Z4151,Z387,Z387⟩,(R u32 Z1190 32),(R u101 Z2320 101),Z3496⟩,⟨(R u79 Z545 79),(R Z1442 u96 96),Z2483,Z3760⟩,⟨(R u79 Z771 79),Z1791,(R Z2829 u56 56),Z3932⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,(R u121 Z2106 121),(R Z3263 u123 123)⟩,⟨(R u65 Z443 65),(R u57 Z1251 57),(R u106 Z2366 106),Z3551⟩,⟨(R (R Z590 u28 28) u44 44),(R u32 (R u30 Z1511 30) 32),(R (R Z2593 u116 116) u122 122),Z3830⟩,⟨(R u79 Z805 79),(R u37 Z1874 37),(R u120 Z2894 120),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4000,(R u1 Z11 1),(R u1 Z11 1)⟩,Z903,(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨⟨Z184,Z4098,Z184,Z184⟩,(R u21 Z1080 21),(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨(R u106 Z495 106),Z1358,Z2409,Z3644⟩,⟨Z650,(R u79 Z1596 79),(R u52 (R u36 Z2663 36) 52),Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,Z934,(R u101 Z1995 101),(R u121 Z3132 121)⟩,⟨⟨Z333,Z4136,Z333,Z333⟩,(R u21 Z1144 21),(R u106 Z2265 106),Z3424⟩,⟨Z521,(R Z1393 u123 123),Z2429,Z3721⟩,⟨Z719,Z1712,(R u120 Z2792 120),Z3916⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4041,(R u1 Z91 1),(R u1 Z91 1)⟩,Z982,Z2052,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z402,Z4157,Z402,Z402⟩,Z1214,Z2332,Z3506⟩,⟨(R u79 Z550 79),(R u30 (R u21 Z1449 21) 30),Z2487,Z3764⟩,⟨(R u79 Z775 79),Z1811,(R u120 Z2839 120),Z3937⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4062,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1038 u116 116),(R u106 Z2148 106),(R u120 Z3295 120)⟩,⟨Z455,(R u121 Z1274 121),Z2370,Z3570⟩,⟨Z600,(R u32 (R u30 Z1515 30) 32),(R Z2620 u59 59),Z3858⟩,⟨(R u79 Z812 79),(R u101 Z1889 101),(R u120 (R Z2907 u116 116) 120),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R u101 Z1940 101),Z3097⟩,⟨⟨Z284,Z4102,Z284,Z284⟩,(R u85 Z1105 85),(R Z2219 u123 123),Z3339⟩,⟨Z499,(R (R Z1366 u28 28) u59 59),Z2414,Z3660⟩,⟨(R u79 Z657 79),(R Z1601 u96 96),(R u37 (R u21 Z2719 21) 37),Z3896⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4025,(R u65 Z62 65),(R u65 Z62 65)⟩,Z956,(R u101 Z1999 101),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z344 79),Z4141,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1166 85),(R u37 Z2287 37),Z3433⟩,⟨(R Z533 u15 15),Z1428,(R (R Z2456 u44 44) u64 64),Z3742⟩,⟨(R Z723 u94 94),(R u106 Z1758 106),Z2796,Z3921⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,Z2064,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z406,Z4161,Z406,Z406⟩,(R u120 Z1224 120),Z2345,Z3519⟩,⟨(R u79 Z556 79),(R u85 Z1488 85),Z2541,Z3810⟩,⟨Z790,(R Z1815 u100 100),Z2849,Z3942⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4084,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1046 21),(R u106 Z2158 106),Z3302⟩,⟨Z470,Z1288,(R u106 Z2374 106),Z3577⟩,⟨Z610,(R u30 Z1525 30),(R (R Z2642 u116 116) u123 123),Z3863⟩,⟨Z821,(R u101 Z1895 101),(R u120 (R Z2911 u116 116) 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z925,(R u37 Z1961 37),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z290,Z4127,Z290,Z290⟩,(R u85 Z1112 85),(R u106 Z2250 106),Z3390⟩,⟨(R u106 Z503 106),Z1373,(R u79 Z2418 79),Z3666⟩,⟨(R u30 Z690 30),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),Z3902⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,(R u36 Z2016 36),(R u30 Z3168 30)⟩,⟨⟨Z372,Z4146,Z372,Z372⟩,(R u85 Z1171 85),(R u101 Z2310 101),Z3439⟩,⟨Z541,Z1435,Z2472,Z3752⟩,⟨(R u79 Z761 79),(R u36 Z1773 36),Z2806,Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4051,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1010 u28 28),(R u121 (R u106 Z2093 106) 121),(R Z3258 u123 123)⟩,⟨(R u65 Z434 65),(R u57 Z1239 57),Z2359,Z3525⟩,⟨Z566,(R u32 (R u30 Z1501 30) 32),(R (R Z2588 u116 116) u122 122),Z3821⟩,⟨(R u32 Z796 32),(R u52 (R u36 Z1830 36) 52),(R u120 Z2887 120),Z3947⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4088,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1062 85),(R (R u106 Z2167 106) u122 122),Z3317⟩,⟨(R Z481 u42 42),(R (R Z1336 u94 94) u122 122),Z2383,Z3613⟩,⟨Z614,(R u32 Z1558 32),(R u52 Z2649 52),Z3870⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R u57 Z2926 57),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3997,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨Z178,Z4093,Z178,Z178⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨(R u106 Z489 106),Z1341,Z2394,Z3619⟩,⟨(R u79 Z645 79),(R u79 Z1591 79),(R u52 (R u36 Z2657 36) 52),Z3880⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4015,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z930,(R u101 Z1986 101),(R u57 Z3117 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4133,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1133 21),Z2259,Z3418⟩,⟨Z515,(R Z1390 u123 123),(R u79 Z2426 79),Z3706⟩,⟨Z701,(R u101 (R u65 Z1698 65) 101),(R Z2777 u56 56),Z3911⟩⟩,⟨⟨⟨Z87,Z4036,Z87,Z87⟩,Z979,Z2046,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z388,Z4152,Z388,Z388⟩,(R u32 Z1193 32),(R u101 Z2322 101),Z3500⟩,⟨Z546,(R Z1443 u96 96),Z2484,Z3761⟩,⟨(R u79 Z772 79),Z1808,(R Z2830 u56 56),Z3933⟩⟩,⟨⟨⟨Z139,Z4058,Z139,Z139⟩,Z1026,(R u121 Z2109 121),Z3291⟩,⟨(R u65 Z446 65),(R u121 Z1265 121),(R u106 Z2367 106),Z3563⟩,⟨(R (R Z591 u28 28) u44 44),(R u32 (R u30 Z1512 30) 32),Z2594,Z3833⟩,⟨(R u79 Z807 79),(R u37 Z1878 37),(R u120 Z2899 120),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4001,(R u1 Z15 1),(R u1 Z15 1)⟩,Z904,(R u101 Z1937 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z191 u100 100),Z4099,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u30 (R u21 Z1081 21) 30),Z2201,Z3328⟩,⟨Z496,(R (R Z1363 u28 28) u59 59),Z2411,Z3654⟩,⟨Z651,Z1597,(R u52 (R u36 Z2667 36) 52),Z3885⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4020,(R u1 Z40 1),(R u1 Z40 1)⟩,Z936,(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z334 79),Z4138,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1156 85),Z2268,Z3425⟩,⟨Z522,Z1422,Z2435,Z3722⟩,⟨(R Z720 u94 94),(R Z1737 u42 42),(R u120 Z2793 120),Z3917⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,Z983,(R u120 Z2053 120),Z3211⟩,⟨⟨Z403,Z4158,Z403,Z403⟩,(R u120 Z1215 120),Z2333,Z3510⟩,⟨(R u79 Z551 79),(R u30 (R u21 Z1452 21) 30),(R u57 Z2490 57),Z3776⟩,⟨(R u79 Z776 79),(R Z1812 u100 100),(R u120 Z2840 120),Z3938⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4063,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1039 u116 116),(R u106 Z2152 106),Z3296⟩,⟨Z459,(R u121 Z1277 121),Z2371,Z3572⟩,⟨Z601,(R u32 (R u30 Z1516 30) 32),Z2636,Z3859⟩,⟨Z814,(R u101 Z1890 101),(R u120 (R Z2908 u116 116) 120),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4005,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R u101 Z1941 101),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z287,Z4124,Z287,Z287⟩,(R u85 Z1106 85),(R Z2220 u123 123),Z3341⟩,⟨(R u106 Z500 106),(R Z1367 u59 59),(R u79 Z2415 79),Z3661⟩,⟨(R u79 Z660 79),(R u32 (R u30 Z1609 30) 32),(R u37 (R u21 Z2720 21) 37),Z3898⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4026,(R u65 Z63 65),(R u65 Z63 65)⟩,Z959,(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z346 79),Z4142,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1167 85),Z2299,Z3434⟩,⟨(R Z534 u15 15),Z1429,(R (R Z2458 u44 44) u64 64),Z3746⟩,⟨(R u79 Z751 79),(R Z1761 u100 100),Z2797,Z3922⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4047,(R u65 Z115 65),(R u65 Z115 65)⟩,Z992,(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4165,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1227 120),(R Z2354 u42 42),Z3521⟩,⟨(R u79 Z557 79),(R u85 Z1490 85),(R Z2566 u58 58),Z3813⟩,⟨(R u32 Z793 32),(R u52 (R u36 Z1824 36) 52),Z2850,Z3943⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4085,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1057 21),(R u106 Z2161 106),(R u120 Z3304 120)⟩,⟨Z471,(R (R Z1312 u28 28) u58 58),Z2375,Z3578⟩,⟨Z611,Z1553,(R (R Z2644 u116 116) u123 123),Z3864⟩,⟨(R Z829 u96 96),(R u101 Z1896 101),(R u57 Z2923 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,(R u37 Z1969 37),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z291,Z4128,Z291,Z291⟩,(R Z1128 u94 94),(R u106 Z2252 106),Z3395⟩,⟨(R u106 Z504 106),Z1375,Z2420,Z3668⟩,⟨(R u30 Z691 30),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4031,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,(R u36 Z2022 36),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z375,Z4147,Z375,Z375⟩,Z1180,(R u101 Z2311 101),Z3458⟩,⟨Z542,Z1436,Z2474,Z3756⟩,⟨(R u79 Z763 79),(R u36 Z1774 36),Z2823,Z3927⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4052,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1016,(R u121 (R u106 Z2096 106) 121),(R Z3259 u123 123)⟩,⟨(R u65 Z437 65),(R u57 Z1242 57),(R u106 Z2361 106),Z3545⟩,⟨(R Z587 u44 44),(R u32 (R u30 Z1503 30) 32),(R (R Z2589 u116 116) u122 122),Z3823⟩,⟨(R u32 Z797 32),(R u52 (R u36 Z1834 36) 52),(R u120 Z2888 120),Z3948⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4089,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1064 85),(R (R u106 Z2168 106) u122 122),Z3318⟩,⟨(R Z483 u42 42),(R (R Z1337 u94 94) u122 122),Z2385,Z3614⟩,⟨Z615,(R u32 Z1560 32),(R u52 (R u36 Z2650 36) 52),Z3873⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1907 37),(R u57 Z2928 57),Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
