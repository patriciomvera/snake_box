import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105563317338136) (lf 57349) (lf 57349)) (lf 125905692565637) (lf 9445602263833815416992) (lf 1062975421309026468)) (node (node (lf 11611021453) (lf 123158187999296) (lf 11611021453) (lf 11611021453)) (lf 15906218125) (lf 14832738445) (lf 679987)) (node (lf 14295408773) (lf 101716973625493) (lf 9003002017000365523092) (lf 9445872510601273245884)) (node (lf 12684894357) (lf 11658630518499585720364) (lf 139103322218709) (lf 3178813))) (node (node (node (lf 4630585349) (lf 14227767331) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 1026937276495052932) (lf 1941739)) (node (node (lf 114908697059469) (lf 117661971955796) (lf 114908697059469) (lf 114908697059469)) (lf 12819226767) (lf 13893165199) (lf 1728691)) (node (lf 100615582834835) (lf 101717107859607) (lf 8191327264458147414166) (lf 17249067233)) (node (lf 855771900466610318) (lf 139100905971885) (lf 69825364451415) (lf 3342667))) (node (node (node (lf 2617319431) (lf 1867944) (lf 2617319431) (lf 2617319431)) (lf 828759099802173576) (lf 663621) (lf 1957999)) (node (node (lf 12013707411) (lf 15436873824) (lf 12013707411) (lf 12013707411)) (lf 11879686313) (lf 123709085556881) (lf 17114783927)) (node (lf 18143619768341) (lf 106115288703145) (lf 8255152219) (lf 3350935)) (node (lf 1843361) (lf 12953575611) (lf 17114587355) (lf 3178861))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 128655344124076) (lf 1794243) (lf 17248936145)) (node (node (lf 10182836929063844724740) (lf 17046683755) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12550840499) (lf 14698569875) (lf 16846119099)) (node (lf 7969822186296669536392) (lf 12819341499) (lf 68725987057755) (lf 3227941)) (node (lf 123708011454609) (lf 1581121) (lf 141302345490641) (lf 98965710602256)))) (node (node (node (node (lf 286739) (lf 123155503644696) (lf 286739) (lf 286739)) (lf 1026919682631049348) (lf 1859779) (lf 131407143297191)) (node (node (lf 13758734477) (lf 15772155968) (lf 13758734477) (lf 13758734477)) (lf 4228259887) (lf 5436465223) (lf 2007267)) (node (lf 1237015) (lf 9002857885867424759956) (lf 47834326425623) (lf 69827176415294)) (node (lf 990895282853200012) (lf 12953559227) (lf 16980386013) (lf 3244351))) (node (node (node (lf 10000343173) (lf 1884195) (lf 10000343173) (lf 10000343173)) (lf 1035927981531652230) (lf 127008023109831) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 14227955796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 8781650092566125265038) (lf 958517)) (node (lf 14429659287) (lf 7010591510958326464662) (lf 9076798001593970114710) (lf 17249050817)) (node (lf 999903581619536014) (lf 1564735) (lf 12913288357382577635406) (lf 3178845))) (node (node (node (lf 4765048839) (lf 16912810108) (lf 4765048839) (lf 4765048839)) (lf 385059) (lf 876621) (lf 16040911023)) (node (node (lf 14161207443) (lf 139653010145376) (lf 14161207443) (lf 14161207443)) (lf 106114751733905) (lf 1728595) (lf 2056315)) (node (lf 13745371906056) (lf 864792845495992488) (lf 14967087323) (lf 3326229)) (node (lf 12953329809) (lf 140200686117047) (lf 17114587343) (lf 3211631))) (node (node (node (lf 1677795333) (lf 116560447045686) (lf 1677795333) (lf 1677795333)) (lf 7315267629) (lf 6241787981) (lf 17248690353)) (node (lf 99516071190675) (lf 12550824083) (lf 51132995510293) (lf 68726792364093)) (node (lf 1269907) (lf 16845889723) (lf 68725987057741) (lf 3227943)) (node (lf 811043) (lf 35738289045536) (lf 8302034753247350751392) (lf 116557896908816)))) (node (node (node (node (lf 1597573) (lf 15771828248) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 1459212463857246212) (lf 1108012517094375590)) (node (node (lf 11745239183) (lf 14362894422) (lf 11745239183) (lf 11745239183)) (lf 4228243471) (lf 7449731143) (lf 2023651)) (node (lf 47830433718279) (lf 1499191) (lf 47834259308566) (lf 9445881521099734106302)) (node (lf 12819112091) (lf 16980091067) (lf 16980353229) (lf 3350935))) (node (node (node (lf 11074117765) (lf 17046683683) (lf 11074117765) (lf 11074117765)) (lf 101716705222823) (lf 963883583311200390) (lf 15906676909)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 6510223437) (lf 16980549861)) (node (lf 12282159251) (lf 9076653869361651826838) (lf 123709622493337) (lf 3162371)) (node (lf 53330676293657) (lf 69823350956087) (lf 123710025162959) (lf 3211615))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (lf 876603) (lf 1486246157188972620) (lf 140203773452495)) (node (node (lf 1220629) (lf 16913301628) (lf 1220629) (lf 1220629)) (lf 7084346957107568115856) (lf 6107619411) (lf 8523833435)) (node (lf 119307280507029) (lf 864792845361676440) (lf 14967070931) (lf 3326231)) (node (lf 12953329817) (lf 12819325111) (lf 53332690051105) (lf 3342703))) (node (node (node (lf 92919001325703) (lf 15436529718) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 7315628109) (lf 1153052362329948336)) (node (lf 117110136283283) (lf 33538661720085) (lf 522468140014665748) (lf 563017030879117372)) (node (lf 14698111123) (lf 1548349) (lf 12839492372788973043788) (lf 3195179)) (node (lf 99517413531813) (lf 106115691323553) (lf 9445746396616225063072) (lf 15436218384)))) (node (node (node (node (lf 106662426886276) (lf 12080021539) (lf 106662426886276) (lf 106662426886276)) (lf 127005875314855) (lf 125908377182341) (lf 893035)) (node (node (lf 13892968591) (lf 1597547) (lf 13892968591) (lf 13892968591)) (lf 16040468655) (lf 16040730831) (lf 2056403)) (node (lf 10256632912558071889926) (lf 30239925518358) (lf 119311441649815) (lf 9408965512754617893054)) (node (lf 10403111055) (lf 12953559213) (lf 69825498701915) (lf 3195211))) (node (node (node (lf 13221798021) (lf 1597608) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 4765294601) (lf 139104127590605)) (node (node (lf 3422740499) (lf 15772336214) (lf 3422740499) (lf 3422740499)) (lf 12953460911) (lf 15101206735) (lf 16443547829)) (node (lf 14429642887) (lf 101717107974297) (lf 123159866671256) (lf 3252619)) (node (lf 1297089473536073744) (lf 11732417495893935570990) (lf 15101321423) (lf 3162467))) (node (node (node (lf 11208417415) (lf 15302295604) (lf 11208417415) (lf 11208417415)) (lf 1925293) (lf 1925325) (lf 9372022478413690945710)) (node (node (lf 29138736029701) (lf 16913318012) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 14698586323) (lf 16980599003)) (node (lf 119307817394313) (lf 4094124059) (lf 16846119067) (lf 3293473)) (node (lf 15101075617) (lf 140200551833775) (lf 53332622934048) (lf 3342715))) (node (node (node (lf 92919001391241) (lf 139650191573046) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 14832738501) (lf 958515)) (node (lf 99516071190661) (lf 522446697188851732) (lf 9003002018649834406084) (lf 9445872513900345131196)) (node (lf 10403094669) (lf 35738221977645) (lf 139103053766869) (lf 3326251)) (node (lf 125906229469349) (lf 9445602264933595545776) (lf 125909316706469) (lf 10200834072))))) (node (node (node (node (node (lf 155653) (lf 13087473688) (lf 155653) (lf 155653)) (lf 125906229436549) (lf 1614019) (lf 1099004218327990436)) (node (node (lf 13758505101) (lf 15302393920) (lf 13758505101) (lf 13758505101)) (lf 8707709976289488437388) (lf 15906480269) (lf 549502932790951986)) (node (lf 14295670933) (lf 103915996881045) (lf 9003002018649834291348) (lf 2089087)) (node (lf 846764701211852940) (lf 11658900736126696767532) (lf 15101305045) (lf 3309885))) (node (node (node (lf 2483200005) (lf 14362001443) (lf 2483200005) (lf 2483200005)) (lf 127005875298439) (lf 1630279) (lf 1958123)) (node (node (lf 114908697059465) (lf 123159530176596) (lf 114908697059465) (lf 114908697059465)) (lf 16040583343) (lf 16040845519) (lf 9224480056518695862450)) (node (lf 118207768879251) (lf 135802102669479) (lf 9076798002144061571222) (lf 17249067201)) (node (lf 999887088542466190) (lf 16980091061) (lf 69825364418639) (lf 3162451))) (node (node (node (lf 4764803079) (lf 1884328) (lf 4764803079) (lf 4764803079)) (lf 828759099802157192) (lf 565257) (lf 1648378493627121710)) (node (node (lf 14161191059) (lf 15033262176) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 14027432081) (lf 16577781975)) (node (lf 13745439023113) (lf 106115288703129) (lf 6376087635) (lf 3178773)) (node (lf 10805780625) (lf 140200686117051) (lf 140202699579599) (lf 3244397))) (node (node (node (lf 13745036271623) (lf 139650057355316) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 1053962173398220994) (lf 16040730801)) (node (node (lf 10182981044251920580612) (lf 17047576702) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12148170899) (lf 8043744303020015894674) (lf 9372081034554964132026)) (node (lf 7969822190145161576584) (lf 12685107355) (lf 68725718605909) (lf 3309861)) (node (lf 303139) (lf 35738356260897) (lf 123709890961617) (lf 100065222246416)))) (node (node (node (node (lf 1161947396767268868) (lf 15302066200) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1368103) (lf 1613893) (lf 1108016365720846534)) (node (node (lf 918828891648401540) (lf 138551351017536) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 6376005711) (lf 2007251)) (node (lf 30238247673875) (lf 9002839869819446395028) (lf 52232641372183) (lf 69826371108926)) (node (lf 990895282450497676) (lf 139101174472891) (lf 139103053717709) (lf 3277119))) (node (node (node (lf 11074084997) (lf 876579) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 118211393151111) (lf 1639370194860736556)) (node (node (lf 7674566190327676371080) (lf 15772319828) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622097) (lf 1712209) (lf 8389566549)) (node (lf 100615582834823) (lf 9076653869361651925158) (lf 123709622509781) (lf 141304224555201)) (node (lf 1318945) (lf 35738356244535) (lf 123710025195735) (lf 3195229))) (node (node (node (lf 2582715319200744800263) (lf 17047027838) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 483375) (lf 745551) (lf 17114718415)) (node (node (lf 12013756563) (lf 1884388) (lf 12013756563) (lf 12013756563)) (lf 12953460905) (lf 5839167571) (lf 8523849851)) (node (lf 17593863946248) (lf 864792845495992472) (lf 14832853203) (lf 3211543)) (node (lf 15100813457) (lf 12953575599) (lf 9371954918371161194702) (lf 3244399))) (node (node (node (lf 1677860873) (lf 117659958689846) (lf 1677860873) (lf 1677860873)) (lf 4094009381) (lf 7315529805) (lf 140753462198480)) (node (lf 117108257235091) (lf 837769598330101906) (lf 522468140014780484) (lf 563017031416119388)) (node (lf 1532059) (lf 12550824091) (lf 68725718556749) (lf 3309863)) (node (lf 1351717) (lf 35738154827808) (lf 9445746397716005191840) (lf 117657408552976)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 125908377247941) (lf 1108016365720617126)) (node (node (lf 13892722831) (lf 15033983072) (lf 13892722831) (lf 13892722831)) (lf 7449600047) (lf 7449862223) (lf 2023635)) (node (lf 47832447000599) (lf 34638307680279) (lf 51682885550102) (lf 9445881521099733975230)) (node (lf 14966595739) (lf 106115557138605) (lf 9298167940976811344076) (lf 3178821))) (node (node (node (lf 13221601413) (lf 12080971828) (lf 13221601413) (lf 13221601413)) (lf 101716168335497) (lf 1035941177349128326) (lf 16980484301)) (node (node (lf 1204243) (lf 15302574166) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 5436448785) (lf 16980549845)) (node (lf 14429642899) (lf 9076653868811560468630) (lf 123159866687700) (lf 3187075)) (node (lf 53330676293649) (lf 69823350956079) (lf 140202833862871) (lf 3293535))) (node (node (node (lf 13355786375) (lf 116560312827956) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 1695949) (lf 140203773452463)) (node (node (lf 29138736029715) (lf 17047519358) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 5839151123) (lf 8523833403)) (node (lf 119307280507017) (lf 1531963) (lf 16846151899) (lf 3195163)) (node (lf 15100813465) (lf 140200551866551) (lf 53332689952801) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 12214689846) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 14027432133) (lf 140753461969072)) (node (lf 10268876933) (lf 270245118056103956) (lf 121510599237829) (lf 563013732344234044)) (node (lf 14698373275) (lf 35738222026805) (lf 123709890978005) (lf 3244331)) (node (lf 95119098552453) (lf 106115557171377) (lf 194620672466978) (lf 15771762704)))) (node (node (node (node (lf 1089541) (lf 12214255651) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 1026937276964839618) (lf 909419)) (node (node (lf 927837190414786694) (lf 1925315) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 14027448463) (lf 2056371)) (node (lf 10256777027746147745798) (lf 34088551759894) (lf 135804250415255) (lf 17249067261)) (node (lf 12819062927) (lf 139101174472877) (lf 53332690001999) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 14228455508) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 828759099802173604) (lf 663623) (lf 139104127590573)) (node (node (lf 3025491222364862709779) (lf 138552827412566) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702673) (lf 123709085573265) (lf 16443416757)) (node (lf 14429905047) (lf 106115288719529) (lf 1794139) (lf 3260675)) (node (lf 1319065) (lf 11732696719620923932718) (lf 17114603743) (lf 3228003))) (node (node (node (lf 13355901063) (lf 15436513332) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 1695939) (lf 17248936173)) (node (node (lf 46730922074117) (lf 17047535742) (lf 46730922074117) (lf 46730922074117)) (lf 3959873587) (lf 14295916691) (lf 16980598971)) (node (lf 6789122479188201341064) (lf 8254890043) (lf 9224371956933029675162) (lf 3326241)) (node (lf 106113677861009) (lf 17114325175) (lf 53332622835744) (lf 83572547584016))) (node (node (node (lf 684626317392527492) (lf 13087801408) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906218149) (lf 15906480325) (lf 1007699)) (node (lf 117108257235077) (lf 522450545680875540) (lf 8117540287063797563540) (lf 9445872513900345000124)) (node (lf 14832328853) (lf 68723839311925) (lf 14832853205) (lf 3178801)) (node (lf 125905424130181) (lf 9445602264933595545760) (lf 130307497435301) (lf 11275534360))))) (node (node (node (node (node (lf 155655) (lf 116558433779736) (lf 155655) (lf 155655)) (lf 810742502202318980) (lf 1630403) (lf 9003074083391570215076)) (node (node (lf 11610988677) (lf 15436611648) (lf 11610988677) (lf 11610988677)) (lf 1433647) (lf 8707854109071898083468) (lf 2023669)) (node (lf 117110136283269) (lf 6936804533563976614036) (lf 1761367) (lf 69827176546398)) (node (lf 990879889287708812) (lf 11658900734477227950124) (lf 139103322218701) (lf 3162431))) (node (node (node (lf 4630683653) (lf 15033172003) (lf 4630683653) (lf 4630683653)) (lf 819750800968704134) (lf 5839118407) (lf 1925347)) (node (node (lf 114910844559503) (lf 15302557780) (lf 114910844559503) (lf 114910844559503)) (lf 16040452239) (lf 14966972559) (lf 1024117)) (node (lf 10268893319) (lf 105015642742935) (lf 9076770979996205891734) (lf 141304358772929)) (node (lf 999903581619568790) (lf 16980091053) (lf 12913153249393756520526) (lf 3227987))) (node (node (node (lf 2617434119) (lf 1376363) (lf 2617434119) (lf 2617434119)) (lf 368675) (lf 663561) (lf 17114718439)) (node (node (lf 10403111059) (lf 15772418144) (lf 10403111059) (lf 10403111059)) (lf 12953460909) (lf 15101206673) (lf 16577781943)) (node (lf 18143619751945) (lf 101716973658265) (lf 6376087579) (lf 3227925)) (node (lf 12953329817) (lf 106115691372719) (lf 14967038159) (lf 3309933))) (node (node (node (lf 1677795335) (lf 105565330604086) (lf 1677795335) (lf 1677795335)) (lf 3288703013) (lf 1679437) (lf 17248919761)) (node (node (lf 10182981059645083369476) (lf 139654889193596) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12550856883) (lf 1744981) (lf 2072701)) (node (lf 7969822190145161560200) (lf 16845873339) (lf 53332555767885) (lf 3162407)) (node (lf 319523) (lf 35738289143856) (lf 141302345375905) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 15436283928) (lf 1106053) (lf 1106053)) (lf 30239724199943) (lf 5704884293) (lf 1108016365720846502)) (node (node (lf 9731956871) (lf 139650862661696) (lf 9731956871) (lf 9731956871)) (lf 4228243495) (lf 7449747535) (lf 2007219)) (node (lf 47830433718291) (lf 9002857884217955877012) (lf 51682885648454) (lf 141304358756543)) (node (lf 990895282853150860) (lf 12685107381) (lf 14832804045) (lf 3309887))) (node (node (node (lf 13221568645) (lf 1925155) (lf 13221568645) (lf 13221568645)) (lf 101716168335525) (lf 127007486173319) (lf 16980484325)) (node (node (lf 7674638256168252850316) (lf 138552693194836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 6510223439) (lf 8389566517)) (node (lf 118207768879239) (lf 9076653869361651925142) (lf 119311441764505) (lf 17248821441)) (node (lf 35736342700049) (lf 69823350956091) (lf 140202833862875) (lf 3277149))) (node (node (node (lf 9597689991) (lf 100067638165556) (lf 9597689991) (lf 9597689991)) (lf 876591) (lf 876623) (lf 17114718383)) (node (node (lf 14161240211) (lf 1867883) (lf 14161240211) (lf 14161240211)) (lf 11879653521) (lf 6107603027) (lf 8389615707)) (node (lf 17593863929864) (lf 833265998702641304) (lf 16846135515) (lf 3227927)) (node (lf 15101075617) (lf 140200686117039) (lf 1843297) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 123157516910646) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 6241755205) (lf 140753462198448)) (node (lf 12147925139) (lf 1482805) (lf 522468140014780436) (lf 563017031416119356)) (node (lf 1794203) (lf 16845856923) (lf 12839366271999406669900) (lf 3326247)) (node (lf 29140078338053) (lf 141300197744829) (lf 9445746397716005126304) (lf 123154966773776)))) (node (node (node (node (lf 1597575) (lf 139648178307096) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 117111747289221) (lf 9076870067985174806694)) (node (node (lf 11745222791) (lf 1867971) (lf 11745222791) (lf 11745222791)) (lf 11879702695) (lf 14027448519) (lf 2023603)) (node (lf 47832446984211) (lf 34088551858214) (lf 122610110881991) (lf 9445881521099197104318)) (node (lf 12819112087) (lf 12953559221) (lf 1826911) (lf 3227973))) (node (node (node (lf 11074183301) (lf 12215189558) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 1035945575395639430) (lf 16980484269)) (node (node (lf 1543675923) (lf 15436791894) (lf 1543675923) (lf 1543675923)) (lf 11879702697) (lf 53331750395921) (lf 16980549813)) (node (lf 118209782145171) (lf 106115288719541) (lf 119311374647448) (lf 3195139)) (node (lf 1297071879269580816) (lf 69823216705591) (lf 15101321431) (lf 3318163))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 1679555) (lf 131407143362735)) (node (node (lf 46730922074131) (lf 1884267) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 12470404365078758055954) (lf 114248139091603012690067514)) (node (lf 101715094446217) (lf 4228358203) (lf 14967070875) (lf 3211553)) (node (lf 12953329809) (lf 17114325179) (lf 53332555735073) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 15772074038) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 14832771277) (lf 140753327751344)) (node (lf 12147957909) (lf 522450545680990244) (lf 121510599237781) (lf 139104127525053)) (node (lf 12550627475) (lf 68723839311931) (lf 139103322218715) (lf 3260715)) (node (lf 125905692598437) (lf 141300197728441) (lf 15504023779) (lf 138548129792016)))) (node (node (node (node (lf 1409359877) (lf 12885426211) (lf 1409359877) (lf 1409359877)) (lf 100617059360903) (lf 954875284410613892) (lf 876643)) (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 14966972615) (lf 1859795)) (node (lf 10256777044238822162438) (lf 105015777091751) (lf 122609976533143) (lf 141304359002337)) (node (lf 14966546575) (lf 16980123837) (lf 69825498701911) (lf 3260747))) (node (node (node (lf 1105927) (lf 14362673238) (lf 1105927) (lf 1105927)) (lf 792726454291169416) (lf 5436399625) (lf 130307497500845)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 14027448465) (lf 17114783975)) (node (lf 118209782145159) (lf 106115288719513) (lf 6376104027) (lf 3293443)) (node (lf 1319057) (lf 11732696719070832541742) (lf 140202699612375) (lf 3309923))) (node (node (node (lf 13356032135) (lf 12080472116) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 1794255) (lf 16040960209)) (node (node (lf 46732801155093) (lf 16912449643) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 14698602707) (lf 17114816731)) (node (lf 7969714099905612644488) (lf 4228341811) (lf 1810525) (lf 3178789)) (node (lf 123705863905425) (lf 17114325167) (lf 53332488618016) (lf 9663963152))) (node (node (node (lf 9731940485) (lf 116561118134336) (lf 9731940485) (lf 9731940485)) (lf 12684992653) (lf 13758931085) (lf 1007667)) (node (lf 117110136316053) (lf 103916265447589) (lf 9003002018649834406036) (lf 9445872513899808129212)) (node (lf 12684845197) (lf 68723839311917) (lf 16980353243) (lf 3211569)) (node (lf 99517413499013) (lf 9445602264933595480224) (lf 1099008066820260036) (lf 98966247473176))))) (node (node (node (node (node (lf 286727) (lf 117657945423896) (lf 286727) (lf 286727)) (lf 1026915284316102788) (lf 1728707) (lf 1099008066820014244)) (node (node (lf 13758472325) (lf 12885778496) (lf 13758472325) (lf 13758472325)) (lf 3288719399) (lf 1695823) (lf 2056437)) (node (lf 7822230218758660702340) (lf 9002857885867424759972) (lf 52232641470487) (lf 69827176546366)) (node (lf 990895282853200020) (lf 106115557187765) (lf 15101305037) (lf 3211583))) (node (node (node (lf 4630814725) (lf 1867811) (lf 4630814725) (lf 4630814725)) (lf 1035923583082487942) (lf 5839052807) (lf 2056427)) (node (node (lf 114909770817673) (lf 15436775508) (lf 114909770817673) (lf 114909770817673)) (lf 8781505959783715618958) (lf 16040714383) (lf 958549)) (node (lf 12282175639) (lf 135801968320663) (lf 9076798002144061472918) (lf 17249050849)) (node (lf 999903581619568782) (lf 9298023808194401697964) (lf 12913288357932669026382) (lf 3277139))) (node (node (node (lf 4764917767) (lf 1925288) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 43985163288584) (lf 16040911055)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 11879686289) (lf 1008921229322190992) (lf 16577650871)) (node (lf 17593863946260) (lf 106115288604825) (lf 4501428942933745877018) (lf 3293461)) (node (lf 15100813465) (lf 12953575607) (lf 17114587351) (lf 3342701))) (node (node (node (lf 1140924421) (lf 13087719478) (lf 1140924421) (lf 1140924421)) (lf 4094042157) (lf 5436448837) (lf 15906513073)) (node (lf 10268876947) (lf 12282388627) (lf 51132995624981) (lf 68727731888189)) (node (lf 155037179789339) (lf 12819325083) (lf 68725987057749) (lf 3211559)) (node (lf 417827) (lf 35738289143840) (lf 9445746397716005191888) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 10201423896) (lf 1204357) (lf 1204357)) (lf 1324083581831888902) (lf 5704818693) (lf 1071983720075411622)) (node (node (lf 113809185431687) (lf 14228676692) (lf 113809185431687) (lf 113809185431687)) (lf 7449468967) (lf 6375989319) (lf 2056439)) (node (lf 30238247673863) (lf 9002857885867424645268) (lf 51682885648406) (lf 9445881521099734106334)) (node (lf 10805797015) (lf 139100906021045) (lf 16980353237) (lf 3326271))) (node (node (node (lf 10000375941) (lf 16912449571) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 127008023044231) (lf 15906676941)) (node (node (lf 7674638256168252850312) (lf 139652204838996) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1369121227842879504) (lf 53331750412305) (lf 7852433461)) (node (lf 118209782161559) (lf 9076626847213796245654) (lf 123709622509721) (lf 1157564759124213952)) (node (lf 53328528744465) (lf 35738356211759) (lf 15101321435) (lf 3293533))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (lf 483363) (lf 876635) (lf 16040714415)) (node (node (lf 7748434236364146507923) (lf 1925348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460881) (lf 5704933395) (lf 8389615675)) (node (lf 88520954929301) (lf 864792845495894168) (lf 14832853147) (lf 3277079)) (node (lf 10805780625) (lf 17114341567) (lf 53332690051153) (lf 3309935))) (node (node (node (lf 92918464454791) (lf 15302311990) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 7315497029) (lf 130857723101360)) (node (lf 14295408787) (lf 33538661834773) (lf 522464291522641940) (lf 563017031415988284)) (node (lf 12550627475) (lf 9224227824150620029082) (lf 12839492374438441861196) (lf 3162411)) (node (lf 1315075282931302404) (lf 141300197744825) (lf 9445746397715736690848) (lf 15302000656)))) (node (node (node (node (lf 1597587) (lf 1376291) (lf 1597587) (lf 1597587)) (lf 100616656707719) (lf 125907840311429) (lf 1925227)) (node (node (lf 13892706439) (lf 1884355) (lf 13892706439) (lf 13892706439)) (lf 12819243183) (lf 14966989007) (lf 2056419)) (node (lf 47832446984199) (lf 34088551858198) (lf 135804250415303) (lf 9445881518900173848766)) (node (lf 14966841505) (lf 139101174472885) (lf 53332690034775) (lf 3162443))) (node (node (node (lf 13221666949) (lf 12886278208) (lf 13221666949) (lf 13221666949)) (lf 101716168319113) (lf 581701) (lf 15906480301)) (node (node (lf 5570207763) (lf 14362173526) (lf 5570207763) (lf 5570207763)) (lf 106114751783057) (lf 6510223377) (lf 16443547861)) (node (lf 12282159239) (lf 101717107974313) (lf 123159866687640) (lf 3227907)) (node (lf 1297089471455625232) (lf 69823216672815) (lf 140202833862863) (lf 3342687))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 1794253) (lf 140203773255855)) (node (node (lf 46732801122323) (lf 1925350) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 14430150867) (lf 17114833147)) (node (lf 119307280490633) (lf 4094124083) (lf 14698569883) (lf 3244321)) (node (lf 15100813457) (lf 12819292335) (lf 53332622934096) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 138550679928886) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 15906513101) (lf 1007733)) (node (lf 14295441557) (lf 522450545680990228) (lf 119311307415701) (lf 9445872513900345131228)) (node (lf 14698373275) (lf 68723570860085) (lf 15101305051) (lf 3309867)) (node (lf 99517145063557) (lf 7121298999747529801888) (lf 1053968771944571074) (lf 139647641436176)))) (node (node (node (node (lf 2483101701) (lf 1597475) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 1026932878448541828) (lf 1007723)) (node (node (lf 44533509398537) (lf 17047249022) (lf 44533509398537) (lf 44533509398537)) (lf 16040452263) (lf 16040714439) (lf 1859763)) (node (lf 10268893331) (lf 105015777091735) (lf 9076798002144061571270) (lf 141304359002305)) (node (lf 14966841499) (lf 12685058221) (lf 69825498701903) (lf 3293515))) (node (node (node (lf 1543577607) (lf 15033761888) (lf 1543577607) (lf 1543577607)) (lf 828755251310133384) (lf 581641) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 15302656096) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 15101206733) (lf 17114783959)) (node (lf 1253401) (lf 101717107875993) (lf 6241869907) (lf 3326211)) (node (lf 1581217) (lf 106115691405495) (lf 14967070935) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 15772057652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925307) (lf 1925327) (lf 16040960177)) (node (node (lf 46732801122309) (lf 16913358972) (lf 46732801122309) (lf 46732801122309)) (lf 12282405043) (lf 14430134419) (lf 17114816699)) (node (lf 7969822190145161576596) (lf 4228341787) (lf 53332555817045) (lf 3195173)) (node (lf 123708011454617) (lf 9371810785588751548590) (lf 123710025179345) (lf 11275468816))) (node (node (node (lf 112709673787525) (lf 117660629778496) (lf 112709673787525) (lf 112709673787525)) (lf 15906349229) (lf 15906611405) (lf 811059)) (node (lf 12147925125) (lf 103916265447573) (lf 9002984002601856041108) (lf 9335178535360133824700)) (node (lf 14832328845) (lf 68723570810925) (lf 123709890928845) (lf 3309873)) (node (lf 125906229502117) (lf 9445602264933327044768) (lf 1099008066820260004) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcc236ac61f0da9 0xc3a194c3290d2a 0xe7c182c3050d1a 0xcb2187c0ff03fa) (w 0x7dc182433185be 0x1b2c38448e781fe 0x23ae265850e91d3 0x23b613b82790305)) (q (w 0x23be375867b09d5 0xf0e1e183cd04c1 0x22a1e6c67b0e11 0x1a1c37e48f188fa) (w 0x37417b46fd8e02 0xc22380c2d50d5e 0x181a479c3950686 0x26a300c6010d12))) (q (q (w 0x1a7c3064607854a 0x44c0a348f58d2a 0x18b401b841e91ef 0x1b6437b84f909fa) (w 0xc5a47cc4d90d66 0x16bc23148fb8cfa 0x1a0428748fd8b72 0x140c34584fa91ff)) (q (w 0x140e16a831689f7 0x240635986d70ded 0x240e17482e707bd 0x148a482c4cb09d9) (w 0x242609489078d7e 0x60a485c6cb0ddd 0x62486c16901da 0x149a487c11f024a)))) (q (q (q (w 0x8a2290c5210d26 0x2162293c29b063a 0x2292488c8610c5a 0x222a489c8ad0c5a) (w 0x20da48ac8c7039a 0x98248bc3450686 0x58a48cc3c10796 0x1c7c37d491b838a)) (q (w 0x3f427e491d8dae 0x24863eb8798923f 0x2472491c6d70df5 0x982492c3970d6a) (w 0xf6c196492787ba 0x18b42fe49298d82 0x20dc19f88649257 0xcf41a38834925b))) (q (q (w 0xcec400492d925a 0x24be49687ff0ff6 0xbe2498c6cb0e09 0x19ec382493385aa) (w 0x13c635384f0926b 0x245c3fd83411001 0x24e63658706926f 0x247a49dc6d70df1)) (q (w 0x233c130491f8d76 0x1c2249ec1f103f2 0x84c130493f8762 0x250e10d805e9283) (w 0x1d4a4a2c71d1245 0x1d2c08c47538fae 0x251e0dd81a08233 0x9824a4c1bb02b5))))) (q (q (q (q (w 0x1aa4499494b857a 0x253e1658400929b 0x68a4a8c1d102b5 0xea41f449538376) (w 0xbec33c82f292ab 0xbee31686fc85e7 0x245c42783471065 0x1ad43598852922f)) (q (w 0x2566364870892af 0x11443bb87b50f3d 0x85c197495b84a6 0x257e171830892bb) (w 0xc124b0c2cb07f1 0xea4196496383e2 0x259e1cb86fa92cb 0xf3c1ff49698d6a))) (q (q (w 0xdc437d496b838a 0x1d043bc496d8aba 0x135c27e477984a6 0x25c6360832c92df) (w 0xca24b9c3cd0a19 0x132c2774975842e 0xe8c35a86fa92ef 0x25ee36d826092f3)) (q (w 0x572484c5c71211 0xd1442a497d8376 0x1f4c3a6497f907a 0x3d407b88528e9b) (w 0x163c35984fc9303 0x20cc19f884c9307 0xd1419c8834930b 0x1d043a84985930a)))) (q (q (q (w 0x261e13882608ea3 0x2626422833f10e5 0x262e2c886330df9 0x33a4c6c3b107d1) (w 0x2646173898f82d2 0x1b14309499381de 0xe8c18449958432 0x26661088328932f)) (q (w 0x204a4cdc3d304c1 0x77c427499d8ace 0x744440499f90ae 0x1a9c4bb49a183a6) (w 0x268e2da852092ef 0x19aa4d2c6d10e11 0x1a8419749a78c5a 0x1b642ad49a98d26))) (q (q (w 0x26b6360832e9357 0x94a4d7c68109dd 0x16244bc47778eee 0x26ce0b681a29363) (w 0x156a4dac68d0ded 0x19ca4dbc4e102e2 0xb0433a49b98596 0xf3428749bb8c6a)) (q (w 0x4a4448890e937b 0x26fe363832e921f 0x265e16f86b5132d 0x21e409581210031) (w 0xe7420049c1913e 0x6ac1f549c383a2 0x271e1d88314938b 0x172a4e4c0f302c9)))))) (q (q (q (q (q (w 0x68424e85558aaa 0x1b8435145cb8352 0x273634082f69397 0x273e22889210f91) (w 0x274e1d989d18c86 0x271c4eac67d127d 0x276636b870e93af 0x9824edc7d30e6d)) (q (w 0x1e6a4eec38f0742 0x276e228800b13b6 0x1bb24efc2d505e9 0x167428649e186e2) (w 0x27960d985dc93c7 0x279e0b6857d0ab5 0xc524f4c6390bfd 0xe9413049eb85aa))) (q (q (w 0xd9c1ef49ed8722 0x1cfa4f7c1a90346 0xb8c067473f8e82 0xf4413b82608e83) (w 0xb7c198830b0612 0x27ce17286a293e3 0x17f24fac4dd0dc2 0x257a4fbc4eb0816)) (q (w 0xb94130495f81da 0x27ee07f899693f3 0x1baa4fec4cb0a19 0xec44f549ff8d96) (w 0x280e1df83fa9403 0x19b424a863708c5 0x19aa502c4050ce6 0x18fc503c67304ea)))) (q (q (q (w 0x8c41124a098cd6 0x1b7c1304a0b852a 0x283e1bd83ea941b 0x2462508c1130a25) (w 0x6fc20083ff0732 0x285625585dc9427 0x2a50bc6290dd5 0x1bba39bc7390e6e)) (q (w 0x1a0427647398d56 0xa541fe4a1985f2 0x11dc31f4a1b8536 0x69250ec66d0ce6) (w 0x13744e54a1f82d6 0x1ce61bd87389443 0x19ba511c7790fa1 0x4240a34a258c52))) (q (q (w 0x28a623786ea944f 0x28ae10f89f90659 0xc1a516c0d109e1 0x8541304a2f85be) (w 0x28ce1d487069463 0x24ca51ac16b0311 0x7fc517493381ba 0x28e625b85dc946f)) (q (w 0x37451dc67d05ed 0x20dc419873906f6 0xdec51d4a3d8d56 0x37439cc6ab0e72) (w 0x290617486a2947f 0x1dcc1294a438dbe 0x13b433d86ea8ee7 0x1e6e3cd8450948b))))) (q (q (q (q (w 0x982523c38704c1 0x1bba524c39f071a 0x27ca525c4eb0cf6 0x8c413082250db6) (w 0x29363398a07052a 0x1704527c16d0ab5 0x9dc1844a518dba 0x1abc06e82f894a7)) (q (w 0x32e06582ea94ab 0x632175c0810505 0x1ac3ef4a5780fa 0x296e31d85fe94b3) (w 0x1c2252ec40b09dd 0x15942754a5f8cfa 0x1ccc398800a94c3 0x1cce0b481a48e63))) (q (q (w 0x144a531c59d13f9 0x189c5064a658212 0x78c0f38a54941b 0x29a620584ea94cf) (w 0xfda535c10f0295 0x5b42314a6d8392 0x29c636b871094df 0x29ce1ce81bf1435)) (q (w 0xa4c32183ad1445 0xc62511c7050e12 0x157427e4a7585aa 0x1a0418c4a7781a2) (w 0x29ee20c860294f3 0x1c6253ec6810a21 0x3640a64a7f87b6 0x2a0e0df83f69503)))) (q (q (q (w 0x61a542c5950a45 0x2040564a8782d2 0x2a2e042818c9513 0x13ea546c2c70159) (w 0x3442804a8f8832 0x20f42ce884a9523 0x2a56077898e9527 0x1c624c9c4db1325)) (q (w 0x86441b4a9787aa 0x1cc0554a9990ca 0x2a76084815a9537 0x13f254fc079015d) (w 0x5b40c34aa18b1e 0x2a9626b85229547 0xdb61b6836b0d45 0x248622889210f61))) (q (q (w 0x1f454d4aa78b52 0xd8e1b183a69537 0x26a54bc6df152d 0xe4c5234aa9853a) (w 0x2a7e1668a9e948f 0x6a40d284a114dd 0x13fa537c40511fa 0x11dc3364aab89ae)) (q (w 0x2440574aad8ce6 0x2ac6040818c955f 0x1492559c65304c1 0x2ad6363813509be) (w 0x2ade1c4839904c1 0x181255cc5bb0e25 0x81c1834abb8816 0xcba12bc25705c2))))))) (q (q (q (q (q (q (w 0x183255ec05b00ba 0xac1854abf8bea 0x2ada560c0f902ca 0x2b0e1ff8401078a) (w 0xae41308ab71405 0x23f2501cac3058a 0x246247ec85110be 0x2b0e1fd8401058a)) (q (w 0x17ba562c5b50bdd 0x17aa563c4b90b62 0x1852564c5ab0aee 0x2b363208acb8846) (w 0x57a567c3a911d1 0xc12568c1630052 0xb0c48c4ad381ea 0xa9a56ac3fb0802))) (q (q (w 0x1a6c1844ad78122 0xf14162826095b3 0x2b6e1fd8401077e 0x242a56ec21f0655) (w 0x1cb43364adf8d4a 0x2b8e320870495c3 0x2b9627e855d15bd 0x2a92573c16b06dd)) (q (w 0xac1824ae98a56 0x5ac0c34aeb8052 0x1a9435388ac95db 0xc9402c822495df) (w 0x18b437c4af18536 0x261e14b898695e7 0x6a257ac0530c21 0x3f427f4af7812a)))) (q (q (q (w 0x1a2434f830695f3 0x2bf635e861095f7 0x2bfe344869f0615 0x2be635d84d715f1) (w 0x184239fc73f0015 0x291a580c5f50d86 0x1441974b038572 0x2c1e111832e960b)) (q (w 0x10041ff83c5148d 0x2c2e04881a89613 0x266a586c08d015d 0x80c185499b87b2) (w 0xa6c1974b0f8d72 0x19ca588c2df0662 0x18a43384b138972 0x2c5e3628adc962b))) (q (q (w 0xc2a58cc6c50661 0xd943514a5394a6 0x2c7626280b09637 0x1bfa58fc0310319) (w 0x2c444f84b218d92 0x2c8e506871093e3 0x2c9602880550151 0x2c9e0e6891907fd)) (q (w 0x2832594c58109f9 0xe2c1304b2b8532 0x17d43054b2d8736 0x2cc601684fe965f) (w 0x2832599c3c70651 0x2cd638b87130c9a 0x2cde16f81271251 0x191454b89271669))))) (q (q (q (q (w 0x2c0c56d49278d7a 0xb142004adb9612 0x1a5c3024b038726 0x9841ea87129613) (w 0x1a3c38b4b39941a 0x9e410347158e2a 0x129c30347178062 0x23c601988f08c0f)) (q (w 0x1b8a554c0551551 0x188c32c46e38c4e 0x10ce20284328cb3 0x10c22fbc4090bed) (w 0x100c20d4431880a 0x138e20384e28837 0x107a20ec4030839 0x100c210441f8806))) (q (q (w 0x10d620284348843 0x32a31fc6210c7d 0xce459b40cb86d6 0x2be62968af886d7) (w 0x18aa479c0f511e5 0x794107462b8c32 0x190e30d8642841f 0x7ba2f9c61d0be5)) (q (w 0x1abc49941ef83c6 0x27a635889e89267 0x2a6a52dc6b114b5 0x1adc53d4a9b839e) (w 0x28ae3628a2a94f7 0x29ba12cc2591409 0x72456a4a058382 0x23e623088f894df)))) (q (q (q (w 0x2a39ec73d0015 0x1cec00547358e6a 0x1cee3b782528017 0x94a3b7c77104a5) (w 0x1e5c22842538eea 0x1dd63cc84508ee3 0x11423cbc79d08a1 0x1e8422847998f3e)) (q (w 0x1e763d284d488a3 0x13523cfc7a709a9 0x1eec2f944d58f46 0x1e8e3df85f28f43) (w 0x17ca3d2c7bd0be5 0x1f6436a45f38f72 0x1e163ea87848dab 0x1cea3b2c7d50ec9))) (q (q (w 0x1f543b8473b8faa 0x13563ea84d48ee3 0x1d7a2f9c7d50be5 0x1f5c3d5475f8fae) (w 0x1cd63eb87348f4f 0x1dd23b7c7d70edd 0x1f4c3a247758fae 0x1d863e987608e8b)) (q (w 0x1e523b4c7d30ed1 0x1f4c3ce47958fa6 0x1e863e987a08f3b 0x94a005c7cd0015) (w 0x1f343cb42538f9a 0x1d1e3da87468f2f 0x1eba3acc7b50eb1 0x1ed43d947ab8f6a)))))) (q (q (q (q (q (w 0x1cf63da873c8f5f 0x1e3a3ccc7b50f31 0x1e443b6478f8f22 0x1d263c887488edb) (w 0x623adc7910eb5 0x116c00c47919136 0x101e203801888b7 0x62201c4030031)) (q (w 0x226400c47b3903e 0x101620280188f6b 0x62204c4090031 0x118400c445588aa) (w 0x1ee641c801888c3 0x623ddc8950031 0x21ec00c47bd911e 0x1f3644e80188f7f))) (q (q (w 0x623e9c89f0031 0x219c00c47d59122 0x1f6644b80188faf 0x62401c8030031) (w 0x214400c481f9126 0x663f380189073 0x118a00bc01708c5 0x5423140118022)) (q (w 0x118e0f487a2802b 0x17ca3d1c1e90f49 0x7a43d045f383d2 0x1e9651583288f43) (w 0x1efa3f3c45711f1 0x1812428c12b0242 0x157434e86f30c52 0x181635b84fb09fe)))) (q (q (q (w 0xc2c529802b040d 0x4ac0908402840f 0x21ee362861090cf 0x12fc335488f8432) (w 0x16dc00a48918c5e 0x9fc37d48938b5a 0x225e16a82f6912b 0x22660fc82e30615)) (q (w 0x19b244dc99b12e1 0x109c39b489d8c8a 0x227e287851309a6 0xb7c47cc1f70615) (w 0x85c2034a2b8d6a 0x1a944684ad59352 0x2cee26d8402966f 0x183431882151419))) (q (q (w 0x1af4322889d0e22 0x8643064b3d8bea 0x17d45a0c645167f 0x9cc5954b438d82) (w 0xffc1fd87130e2a 0x2cae35f85c7079e 0xcba5a2c3c507fd 0x2d1e363813d164a)) (q (w 0x1b2430a86410e0d 0xa840544b498d2e 0xd41834b4b852e 0x95e12b82e1169b) (w 0x2d3e18287170319 0x276e26784cd13b5 0x25ea4d7c9af05ed 0x25ee37e86fb04ea))))) (q (q (q (q (w 0xe125a8c6d70e25 0xc221c2c73b0f02 0x98212bc2e104ae 0x1cda161c2c3056e) (w 0xea41fb4b538216 0x26962cc89a496ab 0x1ef22a3c6d10a8d 0x1d3c08e4b5781da)) (q (w 0xb84573411d8016 0x16fc26e89e696b3 0x4cc06749e78db2 0x5a41718b5b89be) (w 0x1f43dd8b5d81da 0x2d860a0831696bf 0x42c5b1c2dd062d 0x2d9e0d58a2696cb))) (q (q (w 0x17625b4c55f09d5 0x2d425b5c55f0b32 0x2d425b6c6bf0b8e 0xf3c43c4b6f8d7e) (w 0x1a0418b4b71878e 0x2dd62e3871896e7 0x6a25bbc6db0df5 0xf3c5b74b79811a)) (q (w 0x15c25bdc71f0b8e 0x1c225bec7710f52 0x163c37f4b7f8b2a 0x2e0e08184fc9703) (w 0x1bea5c2c6b50b1e 0x5c3df4b8788fe 0x2c25c4c011002a 0x19f418a4b8b80fa)))) (q (q (q (w 0x4400a87d2971b 0x1c7c5a84b8f91c6 0x2e4e2ae84ec9723 0x2a25cac3cf07f9) (w 0x2d4a5cbc08d0102 0x159c2ee4b53821e 0x187c37688dc9733 0xf1c1ff4b9b8c32)) (q (w 0xe063c08380973b 0x6340fe847f0505 0x2d7c130801101fe 0x2440b6816b0f76) (w 0x6a40d2808d0126 0x1e2a5afcb5d119e 0x2e7e1aa83bb04a6 0x11f45d0c033083d))) (q (q (w 0x40c0c685011747 0x187c3754ba58d76 0x2ea636786ee974f 0x2e925d5c6bf0e31) (w 0x63438b830d0d42 0xa2414587068e2f 0x1c8c0df8b94975b 0xa1c5c68bac975f)) (q (w 0x1c8c5ca4b8d8512 0xb7c19a8308972b 0x1cc43a180e49763 0x2b5e1eb8ad69767) (w 0x2d425dac71b13b1 0x1c6c5b74bb787b6 0xa24143831a9773 0x2e9e30c8ba69777)))))))) (q (q (q (q (q (q (q (w 0x2ea25dec2670de5 0x7245ca4bbf86ea 0x2f0e2e3888c9783 0x19ca5e2c5c711c9) (w 0xe5c5174bc78c8a 0x15c25e4c3350d6a 0x1e5c39b87ad01aa 0x4ec1994bcb8f36)) (q (w 0x1a6c37d4bcd8d8e 0x1c125e8c30d179f 0x1c225e9c61f0c36 0x2f5e1d68bd58da6) (w 0x2f6638d87291119 0x2f64445872311c9 0x2f761ca830497b7 0x1c525e8c6b517a1))) (q (q (w 0x135c2804bdf8c8a 0x176c246870497c3 0xeb41f34be38b3e 0x2f9e2e3887897cb) (w 0xc325f4c0390805 0x12c42284beb81a2 0x5c00a87ba97db 0x9a45de4bef8022)) (q (w 0x2fc63228718977b 0x14025f9c4ad0bb5 0x1c225fac4d70206 0x22245c44bf78752) (w 0x2fe636487189713 0x1c225fdc7cb0c85 0x1b4c3834bfd8b3e 0x300632589d897ff)))) (q (q (q (w 0x1ad41d086351275 0x301623c803a9807 0x301e04984bd0159 0x12a2604c6411465) (w 0x24c25e86470852 0x1c6c49144a98b8a 0x11ac47749238d6a 0xb141fe48ef88ce)) (q (w 0x1c8c1e781bf166a 0x1e643e2862a9817 0x303e3e88642981b 0x14a2608c0110f75) (w 0x1762578c71915e2 0x1b343774c138ace 0x2f961ba8be4982b 0x183260bc3b307d1))) (q (q (w 0x300a60cc649043e 0x543ea4c1b8e36 0x307645c80170022 0x1c5a60fc1031761) (w 0x1e2c1de47178206 0x308634b8718877b 0x1c6c601899b0e25 0x1b6c37f4c238dae)) (q (w 0x27564ea8316984b 0x309e39183c31669 0xb1415c83c31645 0xe5460f4b238e46) (w 0x7241fe4c1f8d76 0xa7c1304c29859e 0x1a5c36d86110c16 0x30ae37e86fb0c6a))))) (q (q (q (q (w 0x107a616c3a90799 0x30be27e84ff08f2 0x2aa618c00f01e2 0x30ce04984bd037a) (w 0x176261ac6db0df1 0xa8c59c4c378916 0x2dbe6018b6f13b2 0x1be261cc6490c25)) (q (w 0x30ee13089dd0c6a 0x107a61ec01517d1 0x13fc23c8c3f8022 0x1a5c3054c4189fa) (w 0xf7459a4c438e1e 0x167c2cc8798988b 0x167c2cc879a988f 0x2da62668b689893))) (q (q (w 0x2e3e4718017171d 0x304646780151821 0x1c2a625c5c7115d 0x4ec4944c4d8c82) (w 0x314624f8718989f 0x982629c4b50bb9 0x176a62ac2c50572 0x300c1e14c57896e)) (q (w 0x316634d830a9807 0x184262dcc5507f1 0x21da62ec5290d3a 0x3c42024c5f8ace) (w 0x27561d889d498c3 0x1844305829f0449 0x17de31285f698c7 0x101a5a6cb4d0611)))) (q (q (q (w 0x192c5044c6589be 0x18cc2c589009413 0xaec04880ac98cf 0x19341ee871098d3) (w 0x2b761eb8adc98d7 0x31b60818a490611 0x316a637c08d0151 0xcdc437425784ae)) (q (w 0x2eec1f44c5b9082 0x7940f3831898e3 0x31d621e814a98e7 0x2a5c16082b504c1) (w 0x24f45f54c778cde 0x1a416983d5029a 0x4245a9831516be 0xebc1f48bbb050e))) (q (q (w 0x1f0c0de873b050a 0x9bc1b8862b0f82 0x1b3416686eb0dde 0x12b42ca8aa70fde) (w 0x17742ec84b1096e 0x209c4418b37177e 0x17343978703119a 0x4fc62d8311069e)) (q (w 0x2eee23d841e96bf 0x2ba5f5c6dd149d 0x2441ee82a70466 0x6f45d28a490c9a) (w 0x12ac25b87ef059a 0x191463b4ba5919e 0x11cc23d88cb18ef 0x176c55384871822)))))) (q (q (q (q (q (w 0x171c5ae8beb174a 0x233445284d717ea 0x159c2b48561119e 0x1afc3818b5f0aba) (w 0xc441a785cd0e5e 0x17725afc13f18b6 0x18411e4ba5986e 0x23403e87be986f)) (q (w 0x1efa63cc0af0162 0x220a63dc06f00ea 0x2c325afcb5f0362 0xdc447387bb00de) (w 0x1b3416681bd0dde 0x12dc5538b5d0fde 0x17742ec84ab0962 0x2cdc38188cd174a))) (q (q (w 0x11cc23d8c76966f 0x11ec2548c10974b 0x12ac25b8c770fde 0x12a62e388cf0d7e) (w 0x2a9c2438ba51821 0x2d745f584a90bb6 0x135c5fa88cb0b8e 0x158446788cd114a)) (q (w 0x2cdc2ae85670ad2 0xfaa254c6bf0e06 0x16f428f4b37855a 0x2d7c2548840974b) (w 0x90a254c5cd0e5e 0x25042304beb83ee 0x2a5c5c481f103ee 0x130c25e82410486)))) (q (q (q (w 0xb3463d8c790cc2 0x22245e187e516ba 0x6ac0d881af106e 0x1afc3818b5f0952) (w 0x1bb2254c5cd0e5e 0x127c219494186f6 0x2f4008840496bf 0x13e427f857f0ae6)) (q (w 0x14742184c1180b6 0x315a63dc05b093a 0x45c1074c7d835e 0x32061d883e698ff) (w 0x6940d182a10135 0x32163608a709907 0x321e08f81250f71 0x1bda644c7270ded))) (q (q (w 0x1b145834c8b8c5a 0x323624a8430960f 0x2c8a647c6310785 0x2bd2591c6bd0c8a) (w 0x18bc3004af580a2 0x324e09785229923 0x89a64ac21d0651 0x325e02e829f0c12)) (q (w 0x68264cc71f14e1 0x26a42924c9b8122 0x1cc3dc49a9825e 0x57c0278164993b) (w 0x328657f8602993f 0x1402651c0810161 0x7fc2ff4ca589b2 0x159c56f4ca78c62))))) (q (q (q (q (w 0x39c07987b89953 0x32b62fa85fe9957 0x32be079807302b5 0x32c609881370f71) (w 0x1ee2659c4d70a49 0xb0c5094cb581da 0x163c48e43898712 0x44439f4cb7873a)) (q (w 0x1e6c228889f021a 0x32ee3b0879a9973 0x25ba1c4c38914dd 0x160437e4cbd8a56) (w 0x28de1cf8a36997f 0x32ca660c0ff161d 0x3fc65a4cc3827a 0x15842cb85d8996b))) (q (q (w 0xdf45de83ea998b 0x14f42a184ec977b 0x7940f38314998f 0x332e08985109993) (w 0x333632083a91271 0x1a8a667c341129d 0xdc27e4cd18bea 0xb8c5f44cd389f2)) (q (w 0x51a66ac3050612 0x33542804cd78362 0x3366255844699ab 0x1c5266dc2d50d05) (w 0xe7437d4cdd8c9a 0x338626285ec99bf 0x7e41824ce38e4e 0x19143874ce5868a)))) (q (q (q (w 0x14b44844ce78d7a 0x1af463b490989ae 0x33a6115860c98ef 0x33ae32585b70e29) (w 0x2262676c49b0351 0x1b0c29248998d72 0x33c61ce86fc99df 0x25aa679c2cb1385)) (q (w 0x7140af4cf58596 0x247267cc34719ef 0xd041824cfb8d0a 0x17ec2804cfd83f2) (w 0x192c2e4871499ff 0x2e063598b809a03 0x31aa681c6c90d05 0x12742924d058dae))) (q (q (w 0x6c42ec4d078a46 0x70c03c815a9a13 0x13f423c84fe9a17 0x343e1608aac9a1b) (w 0x24fa688c2c307f9 0x7642f64d138d96 0x345e2bf84fa9a2b 0x346628f805b0a45)) (q (w 0x4e468dc42b0a41 0x347e1bd87009a3b 0x17fa690c1390a51 0x7042f54d238c5a) (w 0x18b4319841e9a4b 0x34a6035814a9a4f 0xbda695c59d1a25 0x1812696c2d50d5a))))))) (q (q (q (q (q (q (w 0xbd417b81eb01a2 0x1c41a382408c0b 0x34c6105831a9a5f 0x2a82699c42b0a51) (w 0x135c29686b301ee 0x34d648c83f69543 0x3462645c6b11915 0xff269bc68f0d32)) (q (w 0xb2c33a4d398cc6 0xb8c26f80ce9a77 0x13f269ec12301d2 0x1b6c62a4d3f89b6) (w 0x30d63168c349a83 0x346a6a1c2970ce1 0x17d43014d1b825a 0x26ae2d589aa9a8b))) (q (q (w 0x2bca4b3c72b12cd 0xec41f24af38d62 0x32de3598cb69a8f 0x35262d686dd0ab5) (w 0x352e24b84990e29 0x1bda6a6cd190809 0x11cc23b84f90d32 0x77c2f74d4f8d66)) (q (w 0x354e1d883169aa3 0x137468c4d5585aa 0x35661bd82f49aaf 0x130c6adc0830161) (w 0x341638d8d049abb 0x18025b7c71b16dd 0x193c3364d5f83d6 0x358e32586729ac3)))) (q (q (q (w 0x18326b2c4330a3d 0x159c2754d67844a 0x35ae08483189ad3 0x25be07e852d12dd) (w 0x148a6b6c4dd0a45 0xcba6b7c4dd0b7e 0x86411f4d7185ce 0x35d60e9815e9ae7)) (q (w 0xcca6bbc9550e31 0x1ac44954d7987b6 0x35ee39382fa9257 0x1bda6bec6c70665) (w 0x1ac436b862d0e36 0x29fe3608a7e9aff 0x36062c086b309f1 0x360e2c0871d1201))) (q (q (w 0xc2a6c2c219065d 0x5826c3c0fd0d76 0x26a26c4c02d006e 0x26a6363805100a6) (w 0x17a2552c6c71549 0x157437f4d8b8b2a 0xb7c35c830a9b1b 0x7e4074830a9b1f)) (q (w 0x74c0ad4d918d72 0x30062db8c009b27 0x35e26cac2790409 0xcdc1844d798d82) (w 0xcdc0fc8d8e9b2f 0x366e27b86029b33 0x28226cec37b07cd 0x282639084530972))))) (q (q (q (q (w 0x1ef26cfc8ff0631 0x22ac00a8011002e 0x2d661ea8b589b43 0xaec1308a0d1492) (w 0x10bc6324da3858e 0x319636185210a46 0x250e217808d1285 0x369607380f30f79)) (q (w 0x369e0fc82e1060d 0x19b24a5c2b11295 0x1bf44f68649056a 0x85415a82409b53) (w 0x36b6362832a9b57 0x182a6d7c4cb0a21 0x1b0c2184db18d7a 0x11426d9c60d0c1e))) (q (q (w 0x27ca6dac4710a7a 0x1af430949f38d8a 0xedc4ad4db78c8a 0xe41024db9876a) (w 0x36f62fa888e9b77 0x2cae39281cd1655 0x36fe1ce87290df9 0x309613089ed1849)) (q (w 0x370606b80df0e7d 0x200a6e1c5671495 0x20440088015002e 0x15d426e89aa9b8b) (w 0x32164cd8c849357 0x371e08988ff062d 0x9fc6e4c36104c1 0x36d26e5c6fb0dee)))) (q (q (q (w 0xbdc37680230e7e 0xca26e6c2f50dde 0x13745d24dcf824e 0x4944be4ba58d7e) (w 0x37461bf86ee92fb 0x26c21484a50a51 0x3756299815e9ba7 0x1dcc6ebc76103dd)) (q (w 0xbd413686f29bb3 0x1242884ddb86fe 0x26f26eec1170632 0x35626efc3b10b3a) (w 0x1eca6f0c1e303ce 0x378e0af8ad101ce 0x20646f0c6ad1bc1 0x379e07f87b29bcb))) (q (q (w 0x23e635d810511f1 0x2b724aec13d12b9 0x1a2c0674add8d8a 0x85c0768de69bd3) (w 0x37ae19b82df065e 0x37b60fb8029047d 0x37b66f681370f65 0x37be05e8337064a)) (q (w 0x37bc19580591bcd 0xcdc16f8deb017a 0x2f41938dec9bcf 0x2922193cde7066e) (w 0x379c3428307105a 0x8ea6f5c33705be 0x37ac1088329052e 0xca26f5c327066e)))))) (q (q (q (q (q (w 0x37be1088ded87ae 0xdbc10b80bf0f65 0x37bc13083d10652 0x37ac01a830303e2) (w 0x20b46f3868f064e 0x209a193c33705be 0x2afa193c3271b32 0x36342754abf843e)) (q (w 0xc9e19388169bcf 0x2ba6f5c6a71209 0x143a0eec4c503ba 0x7944e34935926a) (w 0xc9c40d8df183ce 0x5400b87b29be7 0x44c18c4df58022 0x37e60e68cce9bef))) (q (q (w 0xfea6fdc1ff14b5 0x44c6394dfd838a 0x20741a0881698e7 0x3324193881b0762) (w 0x2db26ffc3271036 0x37fc4188cc90752 0x37dc193881b1046 0x206c0f381e50ff2)) (q (w 0x1af45384b6d864e 0xd1440b4dff8c8a 0x95a5b6cb6d1c03 0xe5c1fc8af30596) (w 0x95e5b686b5105a 0x37fc701c3a91991 0xc9c40d88311052 0x95c6a083f89c0b)))) (q (q (q (w 0x380c1cb8b6d105a 0x207212bc3271036 0x206c70282571be2 0x1bc4a14257864e) (w 0x2db663987f89287 0xfa26a0c7970f3d 0x381e1548e058356 0x95a6f9cdf31061)) (q (w 0x1c6c6f94e098e52 0x95e12b8e09103a 0x14a26f9c47b0839 0x37d2704c7190d32) (w 0x382e41685bf0b8a 0x1a0a706c1df07fd 0x7a40f386ab0996 0x1b2c2ce87049c1f))) (q (q (w 0x384e2b389049c23 0x385606880fd1042 0x208426d81690e81 0x1dc03885670f66) (w 0x6cc25b89490bba 0x4241a28d0b0fba 0x206c12b882f0632 0x205c0f381e5064e)) (q (w 0xc9c40d8c730ff2 0x1a9463987f91c2a 0xc9c40d8257105e 0x1dc03887b29c2b) (w 0x1c4a70bc34502b6 0x5a470b4e198d7a 0x16ec0e381a5102e 0x332441881090752))))) (q (q (q (q (w 0x79c0f28df10632 0x385441283271036 0xc9c40d8b6d01ea 0x20a43908bde96db) (w 0x38565b688230b8e 0x8542ff86311419 0x205c34b868703f2 0x1a1c34b84a90c1a)) (q (w 0xf8432287190e2a 0x171c35f8257105e 0x38544128b6d1046 0x37c44188cc90752) (w 0x20a43fc83271036 0x16cc68988308953 0x206c12b882f0b2a 0x38565b68823064e))) (q (q (w 0x17642ee848b0b51 0x1a0c37784cd07c6 0x1edc2b38bf10d92 0x24242e387511042) (w 0x332441883a90236 0x7944128df10632 0x7a4004800703ce 0x206c12b882f0d4a)) (q (w 0x1b0c254813f064e 0x1e5b688231052 0x4a46328e0115a1 0x208c2978829038e) (w 0x1c70a84a916da 0x291c6d38260800f 0x8ec2ff82150c62 0x1ae42fa834103f2)))) (q (q (q (w 0x20b441388170596 0x30e2003c007103a 0x12546d94257842a 0x191450e43278c1e) (w 0x71469a44a98e46 0x1ae41c38da68b53 0x1c41443878682 0x2db624f8430800f)) (q (w 0x1c40ad4c398c1a 0xb9c3d94d358256 0x34d40ad832f00ee 0x49c6f8c6c50432) (w 0x34d428284351c03 0x38561658240886b 0xfdc70bc2cb102d 0x20740e88cc90752))) (q (q (w 0x386c1a388169c37 0x37c440b4e1b903a 0xcf40e88829024e 0xdc470d881b103a) (w 0x78c07b8de105ea 0x1c40c86ad1042 0x1c6f24de183ce 0x16342bd8df49bcb)) (q (w 0x2bd42184e1b905a 0xb2c30682410c8e 0x205c2fa82191b7a 0x223a70ec829104e) (w 0x387e57a8c399872 0x379440e85051c39 0x387436288289c3b 0x387419d88169c3b))))))))) (q (q (q (q (q (q (q (q (w 0x227270ecde5103a 0x206a59ecb3d191e 0x37843fc8e1d1bee 0x2cf2647c1e703ca) (w 0x209c40e8b230e46 0x20b46f28829102e 0x20c470b8bae967b 0xbd4365881d06e2)) (q (w 0x78c0f38e0f1bca 0x323c00388190d5a 0x1c5338818991f 0x29a62ae8a689bc3) (w 0x16243938c8b104d 0x1a0c3648c8f105e 0x206435781e903ce 0x209a6fbc4cb000e))) (q (q (w 0x10d621a88291b7a 0x206c18c81091ba9 0x14140f381e5086a 0x20a221ac81709ca) (w 0xea4418871b1bfe 0x206c40e8cc91402 0x10d440b833f068e 0x1fe4647882f03ca)) (q (w 0x1c40c8df71bc2 0x78c0f382f8886b 0x383e00388191bef 0x1fe40dd843501a2) (w 0x1c40c86af1bc2 0xdc42c786fa886b 0x387634c85009c2f 0x37f2710c37105e9)))) (q (q (q (w 0x1acc70b4dfd868e 0x20c436b82f51c2f 0x323c41781e31402 0x206435484351042) (w 0x388e0f381e5000e 0xbd41b88dfd102d 0x1c40c86a903c6 0x388c40e8cc90752)) (q (w 0x1ca44174e2383ce 0xacc5574e25991e 0x20c2713c079155f 0x389440e8a010e36) (w 0x323c41781e51c46 0x388e3fc80071032 0xdc42c782fb104d 0x323c41784351042))) (q (q (w 0x1aa40f181e705ea 0x17c2712c0071032 0x1c9c4174e29892e 0x1fe2712ce25191e) (w 0x38044144e2b8376 0x1aa470780d11c56 0x1fe419f80071032 0x1a0a700ce231036)) (q (w 0x79c2688e238da2 0x1c40c86a903d2 0x15c623485709c57 0x3422700ce01102d) (w 0x38944124d098b3a 0x38b67008d091c4b 0xf1c2808d1111e1 0x5ac40d86990502))))) (q (q (q (q (w 0x61c63986fb0dfa 0x383c068839d031a 0x206435486b3105a 0x16043958e01000e) (w 0x323c41784351042 0xee41e64d11839a 0x5043c0850f0f0a 0x31cc17a85d90706)) (q (w 0x3444412859d1c1e 0x78c0f38e2d103a 0x323c1278249048a 0x380400388190d52) (w 0x5041dc89bc9a23 0x1e143d585710bb6 0x9141c187810f06 0x10d4647824f0492))) (q (q (w 0x19ec4f142458b3a 0x1dc4124cbe30912 0x176c2b884690f52 0x31cc17a82450362) (w 0x79c2ce8e0f1c56 0x10d4647882b03c6 0x380400388190d52 0x1b1455f42459a22)) (q (w 0x9161228e24849f 0x176a3c1c2e515cd 0x1c6c37d49bd8956 0x1b5c17a83710b1e) (w 0x78c0f382451062 0x20bc21a88210d66 0x1c40c86a9191e 0x144c5668934848b)))) (q (q (q (w 0xca419581090d3e 0xfaa21ac59d0d8a 0x8642194abf8362 0x1ac44134c73893a) (w 0x34464168df4991f 0x37d612281291045 0x205c679c34719e5 0x20643548df69c03)) (q (w 0xcfc40b4df7800e 0x1aa470780d102be 0x206c0dd80071032 0x24ea715ccc91c4b) (w 0x16f468886331c42 0x208c0f181e70b86 0x1c40c86a9048a 0x79c71086f89c5b))) (q (q (w 0x1c40c86a903c6 0x9cc1684e218c66 0x11d426182950dfa 0x17464b8a4d155a) (w 0x14941968333067e 0x388434b86990d36 0x206c70586c70c66 0x20b471688310762)) (q (w 0xea464782451046 0x2936700881d1c56 0x2ee441883b11c49 0x38ac700881d0752) (w 0x37d41228823149a 0x2ee601c841c949b 0x1bf42ff85fd0b22 0xdc457986970d62)))))) (q (q (q (q (q (w 0x14b4413862d05ea 0x208c0f181e7149a 0x1c40c86a9048a 0x163c5338820949b) (w 0x3442647c0071032 0x19b433a864f08e6 0x17f401c8205056a 0x1b641d289ed0bfe)) (q (w 0x18b464582fb0d2e 0x323c3588007105a 0x20b64138a4d0ff2 0x293631984bf0ce9) (w 0x135c359852b1651 0x20b6416882e9653 0x20b2700c39d1315 0x1adc5d1482d9bca))) (q (q (w 0x2e8e27e818d09f6 0xea419d8cc91035 0x207416583fd0802 0x207440b81bf105a) (w 0x78c17a8371105a 0x79c00388190d52 0x2cf438d882e905b 0x10a46de4b3d905a)) (q (w 0x1b64209881b1a22 0x207437f8be1138e 0x7943948c8f0c5a 0x20b4122882303ce) (w 0xac3d94c8f8d6e 0xcbc120823b05ce 0x36f410c842f0a32 0x91441186c30676)))) (q (q (q (w 0x5b437186a29a23 0x32e1b680cb0dc7 0x60c0c384811c15 0x4240df80cb034a) (w 0x206c66483190752 0x323c39782cb1a22 0x17d435b8b3d1062 0x79441488270d86)) (q (w 0x135c06882f506e2 0x208c53388210a56 0x20b440b82f9048a 0x20640f181e70d52) (w 0x1e7462440cb800e 0x91441580090b32 0x139c68186fe8013 0x1aa40f481e70aba))) (q (q (w 0x205a273c0071032 0x177425b87dd1a16 0x205c19f8df10356 0x206c1b884e71052) (w 0x18b435889c705ea 0x207470780d1104e 0x79438d87291062 0x206435481e303ce)) (q (w 0x20844168df5000e 0x1fe429788250a5a 0x139e12288230196 0xb2c40d8e0307ed) (w 0x20a440b83471be2 0x383c06882f506e2 0x78c0f387030e5e 0x37d400388190d52))))) (q (q (q (q (w 0x2072415c82d0ff2 0x20bc533cde50e46 0x6ac4158831105a 0x20ac5338830991f) (w 0x177425b87dd039e 0x20942b387f9191e 0x2084273882d105e 0x32c3fc852d0a5e)) (q (w 0x378a065c2451046 0x32c0e281631352 0xcec1228823025e 0x13f42148e1a89cf) (w 0x32c41386b71b7a 0x20a4122882309ae 0x37dc06880dd1042 0x1c40c84e70ff2))) (q (q (w 0x1f76396882c89cf 0x139c40d81e31299 0x22413c0071032 0x15742ec85dd0962) (w 0x1a0c17a83711746 0x135c41781bf0d96 0x37840a088210e52 0xc640848cf90ff2)) (q (w 0x7a40f181e703ca 0x20b435482451046 0x2064273881b0196 0x3443ee8825000e) (w 0x31cc1974009904e 0x137c55a82e70a46 0x5844d480770f66 0x271c40d86c7067e)))) (q (q (q (w 0x208c0f381e51bea 0x2440e80cb048a 0x37944c1882e83cb 0x1fe46f0882109ae) (w 0x91441180d103ca 0xbe4004881d0196 0x206435481e303ce 0x2cf44184007800e)) (q (w 0x37fa003c817000e 0x1aec4b740098e36 0x78e3948e008197 0x2fd20f2c3371455) (w 0xb3c5e041e78d76 0x91635e8b4083d3 0x353a273c6b9146d 0x1ac461a47b388ea))) (q (q (w 0x1fe63638cc28fbb 0x257240bc6b512cd 0x4e44a148198d8e 0x207630c8db49037) (w 0x3642410c6b91b4d 0xcfc69a4823868a 0x1f9e2bc87e6904b 0x2822413c6bb1861)) (q (w 0xcd456d482988be 0x20b635789ae9057 0x308a417c6ab1495 0x1aec63648318d82) (w 0x25763918c029287 0x374a4b3c6bb19a9 0x1a3c5a4496f8d86 0x282635a8c3a935f))))))) (q (q (q (q (q (q (w 0x2bc2477c6ab11dd 0x6f463c4a2b8d7e 0x292e35e8bf0946f 0x183e30786910c25) (w 0x209a309c2e31045 0x1aa444b482389b6 0x225e2b588ee904f 0x2f22477c6bf16dd)) (q (w 0x15942284a6783e2 0x1a6467f4ab58abe 0x163c37d86fd17a2 0x30f256dc1030746) (w 0xe45dd4af1802e 0x2f4437e86990a02 0x163c08183a312f2 0x4ec4324b3d8d66))) (q (q (w 0x2d2635482f69683 0xc4c39f84630d05 0x143c4748427022a 0x1aac20780070a1a) (w 0x132c35584eb0996 0x2dbe38e89d88627 0x19d25e0c72119c1 0x1bf25e4c635058e)) (q (w 0x11e45dc4bd188f6 0x134c086851097e3 0x300e29a85ea97eb 0xc525dbc6c1176d) (w 0x522611c35506ae 0x1c7c70c4c318226 0x233c5f74c358dae 0x1b5c36086a297df)))) (q (q (q (w 0x18d41d086fc9877 0x31b6086850e987b 0x31ce0388217047d 0x169e3ba87b10b4d) (w 0x4146304c7991c2 0x323e0dd81a898c3 0x330e08a82dd0631 0x33262b58a2909d5)) (q (w 0x1c398874301c1 0x33861a28dd499ab 0x33e609180e902bd 0x2f7267fc1131b3d) (w 0x2f761a180fd03ee 0x340e29881df02c9 0x56a685c6530e31 0x7446674d11824a))) (q (q (w 0x16745fb83f69a6b 0x238c0e88d4f8d96 0x34d4394872311be 0x14b41ca83431172) (w 0x7c416585a90596 0xd0c07e8395060a 0x7c44a585a89a6b 0x1aec184830505c2)) (q (w 0x34d4462834301fa 0x47c40f4d35872a 0x71464f4d91824a 0x1a8417184ff0806) (w 0xd0c07e86bb0612 0x2f761ca8d3517ba 0x1af430a86231565 0x1a1419f8d849567))))) (q (q (q (q (w 0x5c00c4d358d1a 0x369e3f980150022 0x33526dace290bd5 0x374e0898115022e) (w 0x17b26f0c5890dfd 0xca26f1c4bf0b0e 0x175a6f2c3c70676 0x360229fc53f0a86)) (q (w 0x150c3cf4df18a56 0x365e16f8d968f3f 0x2cda6fac37d0ddd 0x9f46e44df7835a) (w 0x254c0c281870542 0x11408d4dc9834a 0x208a6ffc317062a 0x1482700c0f11132))) (q (q (w 0x3192701c04f00a6 0x382e00785b50266 0x383e36885a10e09 0x4247dc8fb0e0d) (w 0x2eda260c4c10976 0x11a42ec4e198e3a 0x1c51144698bb6 0x1cc600387309447)) (q (w 0x1cd2005c0070015 0x1c4ed4735800e 0x1cfe003873e93b7 0x1cf239bc0070e6d) (w 0x1c3bb473d800e 0x1de600387788eef 0x1cea3b9c0070ee5 0x1c3b7473b800e)))) (q (q (q (w 0x94e00382528edf 0x47244fc007113d 0x1c4ad411d800e 0xe16003838492b7) (w 0x2eca5e5c0071795 0x1c5cf4bb3800e 0x2d4e0038b52973f 0x36e265cc0071971)) (q (w 0x1c6e64db9800e 0x37060038dc09b9b 0x256a003c0071bb1 0x85c1204dd9895a) (w 0x1dac1074e1b80e2 0xcfc43b476b8e7a 0x1e5c3d64e219026 0x1cf43bb45718ae2))) (q (q (w 0x190c39b87ca8f2f 0x1eb64f18491084e 0x2cfa3e5c8f5065d 0x12dc3fa4e258bea) (w 0xcbc10882609c53 0x38ae347869b0db6 0x38b60f7873d0ec5 0x207a717c59d0e15)) (q (w 0x231400b8011002a 0x38ce39f84509c63 0x38d62c8857d1b89 0x137c36381350a45) (w 0x62c0c9818c9c6f 0x2f4623c8bd08327 0x38e6120802b0475 0x17c24dac69b1369)))))) (q (q (q (q (q (w 0x63271dc1df0a5e 0x183a71ec28104fe 0xce45884e3f9462 0x4b4701815c9c83) (w 0x2a960978aa49c07 0x390e3b887a90ad9 0x391663284330a41 0xbd417b80231c59)) (q (w 0x9fc13a83fc9c8f 0x168c212850c9c93 0x46639a81189c97 0x28ba1dec2530779) (w 0x10bc3084e4d866e 0x3352727c6c30436 0x165c3cd4cd5816a 0xa2c3214e518b36))) (q (q (w 0x226c10889f89ca7 0xce458749f98652 0x10347194e5581f2 0x36163628d849c67) (w 0xc5a72bc33711f1 0x185272cc2d50226 0xb2c4234e5b8432 0x17f45dc85fe9cbb)) (q (w 0x397e312862108b2 0x13b2712c6c51c49 0x16744744e618ace 0x399602984309cc7) (w 0x2cfa733c0f702bd 0x108c3074b3f8d8a 0x18943118ce89cd3 0x183402e860a99d3)))) (q (q (q (w 0x39b631286231cd7 0x1e6a737c0f51021 0x10bc6904e718f42 0x39ce21886149a43) (w 0xc4a73ac12f065d 0x52273bc6cb0b3a 0x3ec6814e7981ba 0x135c36386a29a07)) (q (w 0x1c4273dc6250c4e 0x167467f4e7d8d7a 0x182c10586c31172 0x39fe31286230c1e) (w 0x2992740c1cd0351 0x1854532c3330846 0x2e0446f4e838d8a 0x3a1e01b841c9d0b))) (q (q (w 0x3a2618c86811995 0x3a2e2ff8dbb0bf9 0x143a746c0f302b5 0x1af464c4e8f822a) (w 0x3a4609584309933 0x3a4e02d8057191d 0x3a5609180eb02c1 0x27ba74bc1ab13dd)) (q (w 0x13aa74cc05b00ae 0x6f474c4e9b93b6 0x44c4ea4e9d84ba 0x3a746d94e9f8b3a) (w 0x359e2178d669d3b 0x10c2750c5830bd9 0x1af46bb4ea39cda 0x8644c688749aef))))) (q (q (q (q (w 0x167445c86c30c1a 0x189431188470552 0x238a752ce5d1112 0xaa43138ea51aee) (w 0x35de72e88890c46 0x35dc0d982cd0fe5 0x23144238e5d1112 0x3a961b88b809aef)) (q (w 0x974467893d0bfd 0x3a9e312862104be 0x2cfe3128623167d 0x1fcc22f8e9d0c1d) (w 0x21d41d883e90366 0x189431188e3167e 0x397444488c50552 0x297c18a4e9d908e))) (q (q (w 0xec474e820b14bf 0x2cfc43a8d7711c6 0x35de72e8889108e 0x6c442f8e6f0609) (w 0xf941f489eb06e2 0x18341d4820b0462 0x35dc35e871919d2 0x189c4628b3f10ea)) (q (w 0x222415486250c46 0x1e42674c8471cba 0xdc418280ff01da 0x1af438c83a907ca) (w 0x222415486230c4e 0x8ac118821b1cba 0x3fc2024d77908e 0x1a140d2860b017e)))) (q (q (q (w 0x6ac0848305060e 0xfa418d837105a6 0xf7c1d88d47138e 0x8c41158d7711c6) (w 0x974311820b0436 0x211c154862504be 0x2fe72e88890622 0x97e0898b731995)) (q (w 0xfa40d58e991b65 0x183c35e88e30762 0x97431180bf0c1a 0xc44154862508be) (w 0x378205fce5d1112 0x82c46f860d0d0a 0xf944f5837106f6 0x189431086230c4e))) (q (q (w 0xf7e72e88890552 0xec447186bd0e31 0x2dce31186270752 0x33a405f83df10bd) (w 0x2fe72e888916e6 0x334a1efc4d71be1 0x33a62c086b309ae 0x2fc6bbcb3f10e9)) (q (w 0xec44b940bf908e 0x183443a86bd11c6 0x17421788b9167e 0x397444486250c46) (w 0x108c05f8595108e 0x1d9c135876e9bc3 0x39be2e380be9be3 0x39bc4ebc9d711c5)))))))) (q (q (q (q (q (q (q (w 0x2fc2ca8e5d1112 0x188c312860d0416 0x37842188d770d86 0x396a6bbc84708be) (w 0x378631286230d8a 0x275a72dc6230c1d 0x21d472d820b1b62 0x222431286231bc2)) (q (w 0x2fc2ca88471cba 0x373a05fc8d71aee 0xdec74249d7867e 0x35de310862706e2) (w 0x17f4534ca690dfd 0x237c45586b10996 0x189c1b8837b1aee 0x238a6f0c6250c42))) (q (q (w 0xcaa5bac3b116ea 0x1ae47534e5b85be 0x13442864e5d919e 0x189c1d48b749cdf) (w 0x397442f4b758c46 0xec435f88e29d0b 0x168c6e64b7596ea 0x1dc0fb823e9d3b)) (q (w 0x3aa6346832a9d4f 0xfa2755c1690345 0x39c3c84ead8362 0x3ac63b087729d5f) (w 0x3ace36685630dd5 0xc1a702ce051d31 0x46274cc6850d2a 0x1de43e84eb581ae)))) (q (q (q (w 0x3ae602e84329d6f 0x28fa75dc1eb05e9 0x1b2c3764a3f8ace 0x21d41058a009d7b) (w 0x18943118b3f0c1a 0xec42ce87089d7f 0x3b0e0f582f29d83 0x20b2762c59d0bad)) (q (w 0xea46e74ec781ba 0x4a45688c649d93 0x15c2194ecb838e 0x189c1e78e7c9d9b) (w 0x189e46b86230e46 0x19b2767cb530ee5 0x3b4605f86210c46 0x22aa508c59d1421))) (q (q (w 0x180435b81eb1266 0x3b4e31286210bfa 0x253417b826b0ee5 0x185c034814316a6) (w 0x3b4c467414385aa 0xed40a184470816 0x82c4f58319076e 0x217c16a8e4f1b66)) (q (w 0x189422f86231cba 0x1b0c6b384230956 0x39fc2118a111172 0x2fc337862504ba) (w 0x238c18886210c46 0x42c0a341438c4e 0x1a940a188d68c4f 0x359e72e88468287))))) (q (q (q (q (w 0x39fe46b8b3f108d 0x1cb4462814310ea 0x50e444872911be 0x13b273dc6b71cf5) (w 0x3b4e206840f13b6 0x3b4276ac2d705e9 0x3a120a1c8110286 0x10c41058b7513d6)) (q (w 0x36c4736860d10ea 0x189422f8623167e 0x1cbc46b88470d7a 0x50c37283e10b9a) (w 0x393c04d89ee9cdb 0x2cfc43a81131172 0x6b40a5810911ae 0x179426287f300d6))) (q (q (w 0x974311866f0bc2 0x2fc312862108be 0x17a212ec72107c2 0x17862c185b50a56) (w 0x1f0212ec25d1189 0x97442345e58e76 0x9760a188111cda 0x136c17381311529)) (q (w 0x188c12e866c8fe7 0x21d212ec0bf0c42 0x22e41d882d31cf6 0x35dc2ce83e705ea) (w 0x217c0f585db0d52 0x397472f85ff0956 0x188c46786b10cde 0x6c405f86250c42)))) (q (q (q (w 0x1c6c39388e3118a 0x974423866d11be 0x2fc31086230286 0x44c47541439022) (w 0x434088873e84bb 0x1b3c1bb86ec821b 0x2a5619b83309023 0x25da6bbc05b0861)) (q (w 0x6c46ce4e5d8816 0x2e7619d8b9c9b3b 0x68a72fc5650bb9 0x3a220bfc0a902fe) (w 0x39b608980430082 0x1d9a73dc5371305 0x4ec5744e858ede 0x3b5e742820e9da3))) (q (q (w 0x1dda768c6c71da1 0x6a276cc3b3075a 0x132c6644edb9552 0x16246784edd8d4a) (w 0x4045474edf8e56 0x3b862c184fa951f 0x23a402281151d39 0x1b2c1bd8a01062e)) (q (w 0xec4336872711be 0x2fc31086170c46 0x21d416a86a9118a 0x217c42388d7167e) (w 0x188c57048df9ace 0x2b8646280bf0c42 0x237c45c86c31d7d 0x359c42f884711ae)))))) (q (q (q (q (q (w 0x27aa46fcae11112 0x217c46285bb16e6 0x21d457088891ace 0x18341058847167e) (w 0x189446f88e30d7a 0x3382462c62311ae 0x7b417a48df81ea 0x1d9c3b7873506f2)) (q (w 0x45c385828f041e 0x275450083b1022a 0x2f5c354861705aa 0xe0a30bc8c50b3a) (w 0x38a1c1c73b0f02 0x182a3c0c7730e8a 0x1dc7464ae19d46 0x37662b08dd896e7))) (q (q (w 0x3a362b484b10bb9 0x1cda629c56918a5 0xeac3b94e9d822e 0x188c35e8ae09d47) (w 0xfda570c62508be 0x2c3a74ebf83a2 0x2dd4281400b9bfe 0x1d3e084812f10ea)) (q (w 0x3aba733c1d11ccd 0x27aa757c14301e6 0x233a771c3a90416 0x217c16a82f71bc2) (w 0x1a9c0a180d101ea 0x3b966d888d69bc3 0x189422f86230862 0x338442f861711c6)))) (q (q (q (w 0x50c27281bb1bc2 0x21d446288b90b9a 0x25f2670c8471cfe 0x378467080710a66) (w 0x211c27285cd0286 0x231473f88751172 0x338606f873692fb 0x82c46b8e4f1b65)) (q (w 0x2dd46b3885f13d6 0x211c73f887512fa 0x25f6312845f0c46 0x21d45bac1eb1299) (w 0x3abc0388e1b0486 0x50c1a380bf01a2 0x1e4263866e9bc3 0x359c42f8de102b6))) (q (q (w 0x117c22c862303a2 0x23142e680bf0c42 0x22240a18847068e 0x3b94471497d92fa) (w 0x36bc211850f0b3a 0x25f408486250c46 0x2faa6f0c8c50996 0x1e4403b80bf068a)) (q (w 0x211c4be812d0246 0x2fae0a18de11172 0x50c6f0874f1171 0x1d3e5f5885f12fa) (w 0xd1c12181fb119d 0x1e4403b874f1112 0x22e40968123108e 0x50c05f897d1bc2))))) (q (q (q (q (w 0x2b8430b88e28e9f 0x2cfc43a8d6710be 0x185e45c88d7108e 0x82c0ad81091b3d) (w 0x25342ce824101a2 0x238c0f581db00f2 0x19bc57085ff098e 0x2f7442f88cf0d6e)) (q (w 0x22e430b8889068e 0x188422f84590c46 0x17340a180bf0c4a 0x211c59f8875118a) (w 0x2fe3a788ab11ae 0x2fa4116822f1d29 0x233c35b85fd0bfe 0x2fc727852d1b66))) (q (q (w 0x1d3c45588d7108e 0x117c31086250286 0x11c66a40bf8c46 0x11662dd8e188287) (w 0x6a402a829d044d 0x16ec0e08d7907b6 0x117e2488930844f 0x2f0230bc5a30a1a)) (q (w 0xf6c00446218b76 0x1a9c2b18c148c47 0x219422c888c8c4b 0x162460144599102) (w 0x30d23a7c1d90e56 0x1b243824791879e 0x1b3c37648478dfe 0x13ac23385dc90bf)))) (q (q (q (w 0xec43834875956a 0x144421c81489113 0x22e60b581a09157 0x22ae26588ab09dd) (w 0x236a43ac87508a1 0x231619786c50d82 0x233e60583991669 0x1a3c4bd8a1b0665)) (q (w 0x1ac439586fb07fa 0xf7453848d7817e 0x2d3a471c6bd0ca6 0x25f61a180f5072a) (w 0x286e07a8339132d 0x26b2538cc4d0c1d 0xdd442f49ad8672 0x2bf62fa8afc95c3))) (q (q (w 0x18424bec1d112f9 0x2fdc1964b3f8446 0x9825a7c68f0d92 0x2fc19683bf078a) (w 0x204c19c887697d7 0x26b616f89ac9817 0x1a0a310c1d70c41 0x46260ac61f0c3a)) (q (w 0x940a14c35808e 0x313606f8eb48287 0x124466ac6d108a1 0x2f3a6b3c70b0e12) (w 0x2f5246bc8d70d62 0x23402f4bcf876a 0x1b4c1aa870897ab 0x19142fa8db08da7))))))) (q (q (q (q (q (q (w 0x37861ce88649b67 0x1e6a70cc33d02bd 0x22fa73fc56b0ac6 0xddc76a4e958b12) (w 0x46605a81189d5f 0x15062a0835b0da9 0xc1275ac67d0dd5 0x2240c64ed58686)) (q (w 0x1c9c39488809dcb 0x36fe3168dbe9dcf 0x2e426cac0311b29 0x2ea774c6c10792) (w 0x191473e40bb822a 0x17d4322860c9dd7 0x1c9c42b4eed8d7a 0x3bc609587cc9ddf))) (q (q (w 0x21b2779c6970bf9 0x194c5b74ef58e4e 0x4545b14b6f8d7a 0x3bde2fa85fc96c7) (w 0x216442d89110d62 0xf0e05f83c29df3 0x2462130c0bf04c1 0x2fc3d24919817e)) (q (w 0x27c605f89f08f4b 0x2872509c0bf1425 0x2fc4f64a1d817e 0x292605f8a4893db) (w 0x2ada523c0bf148d 0x2fc5024ab7817e 0x2b0e05f8ac2940b 0x20aa493c0bf124d)))) (q (q (q (w 0x2fc4c3482b817e 0x266e05f899a930f 0x2c9a537c0bf14dd 0x2fc5964b27817e) (w 0x277605f89dc965b 0x226a59cc0bf1671 0x2fc008489b817e 0x25ee05f897a8023)) (q (w 0x52161c0bf0585 0x2fc00b4015817e 0x224e05f8892802f 0x23ba418c0bf1061) (w 0x2fc61548ef817e 0x282605f8a089857 0x309a620c0bf1881 0x2fc61f4c27817e))) (q (q (w 0x250e05f8942987f 0x315263bc0bf18ed 0x2fc6084c55817e 0x257605f895c9823) (w 0x280a591c0bf1645 0x2fc1c44a03817e 0x372e05f8dca8713 0x252a642c0bf1909)) (q (w 0x2fc6d4494b817e 0x368e05f8da29b53 0x1302612c0bf1849 0x2fc6e444c1817e) (w 0x16a605f85a89b93 0x12a2578c0bf15e1 0x2fc71f44a9817e 0x28c605f8a309c7f))))) (q (q (q (q (w 0x38aa4fcc0bf13f1 0x1e4442d40bf817e 0x23723c8c84f10c6 0x109c2884e2b974e) (w 0xd0c4a84efb822e 0x3bf608f87cc92a3 0x202277fc6b911e5 0x2b0a780c1c5039a)) (q (w 0x37aa781c72d072a 0x4441c4deb8ace 0x3c1e09b83289e0b 0x36c2784c3af0eed) (w 0x1cec1c04f0b8c8a 0x169e6dc85a68703 0x1f5a786c67d0dd9 0x2b5a787c011002e))) (q (q (w 0x87c15d8ad78c92 0x3c4e00b87cc9e23 0x4400b80150fb1 0x2e761658b9c9e2b) (w 0x37726fcc3951bf1 0x3c666e08f1785aa 0x32860fc86b91941 0x1c545d7864d156d)) (q (w 0x3c6e1e787230596 0x3c7600b80151e09 0x7d478fc6310bfd 0x7d431886009e43) (w 0x252c1e583fe9e47 0x3c961c38cfd148e 0x90a793c3db13f1 0xfda794c41d00ee)))) (q (q (q (w 0x2582795c9191296 0x5c3dc495d92ba 0x1c7c4ae49618022 0xe5c667495d872e) (w 0xfec1df894a9e5b 0x252c5a24f2f8802 0x2d16797838b165a 0x2774797c3dd19b9)) (q (w 0x3cce1ee82609e63 0x1a540f88d051671 0x3cd635a8309060a 0x984172818f06dd) (w 0x132c78c418f93f2 0x3c6603e803a93f3 0xbd279bc37b0de5 0x1de42314f398cfa))) (q (q (w 0x4400a8f129e77 0x391c13283e49e27 0xde43bb4f3d85ea 0x37442b4f3f86e6) (w 0x3ce43774f419012 0x3d1631686009e87 0x17b24cbc0d1132d 0x3744054f478382)) (q (w 0x1af41ee8d0a9e93 0x98404287d69a17 0x6340c3816b02d2 0x3d361bc895a9e97) (w 0x248a7a7c1bb1ba9 0x2bda491c71b1e62 0xf9a798c26107ba 0x7e46a24f5186ea)))))) (q (q (q (q (q (w 0xf0c1ff4d458d72 0x3d5615980a89ea7 0x6140c6819913da 0x2440544f5780fa) (w 0x18e031814a9eb3 0x9824bac12b12e9 0x22aa7adc2b50582 0x3d2a7aec6a70226)) (q (w 0x5ac1304f4b93da 0x6340c380811ebf 0x1d740f74f6193da 0x1ae40fc8e4c9ec7) (w 0xf5c1e882609ecb 0x3d9e6de88da87a3 0x3da619d81d91689 0xfe415882bd031d))) (q (q (w 0x1a34573418f8792 0x3db62be8b889ed7 0x2e2246fc1bb11bd 0x19c27b7c5c10b92) (w 0xe3c4ee8f5b0c9a 0x18cc37b86f908ea 0x17a7b8c6b50dae 0x27aa02fc213012a)) (q (w 0x5a46e44f738752 0x3b407f88029eeb 0x255615489549eef 0x1dc03881691071) (w 0x21da7bcc15b1b92 0x3746264ef19de2 0x3dee1738d84989b 0x19b27bece7f09d5)))) (q (q (q (w 0x25827bfc6450582 0x547874961802a 0xefe1df82609e1f 0x9827c0c2df1b09) (w 0x223a7c1c9ed15da 0x83a7c2cd850d3e 0x330c5b18f87851a 0x43424484509f13)) (q (w 0x36c2ed8b6b08d2 0x3caa7c5c59d0282 0x1a7c1954f2b82d6 0x3e3e79581869f1b) (w 0xfdc24082c90115 0x3cac48c8f8f0306 0x3cae0e6886c8903 0x1cac7964f9191ee))) (q (q (w 0xe5c56c89689e5b 0x1cac7b44ad98d6a 0x37e63968df89ed3 0x34427c9ca310c19) (w 0x47c7ba4d1180e2 0x100415e89189eeb 0x252c5934dfd9bfa 0x1cac6fe839b0716)) (q (w 0xefe1e283be9bfb 0x19b21e2c10911bd 0x1b1472048df9222 0x38ce2078e329f2b) (w 0x3e5e0988137103d 0x3e6606a80db0e7d 0x13ba7cdc26507d5 0xf444eb4f9d9c66))))) (q (q (q (q (w 0xa5c11c4f9f8422 0x118c7114fa193ba 0x85410d8f4a9c47 0x3e8e32e860e9e97) (w 0x25226fec1c71bf9 0x9b417a4fa581a2 0x1c1c72983e49f4f 0x3eae25c85ec9f53)) (q (w 0x1cb45014fad8e4e 0xf4450f82609f5f 0x1cb4393888a9f63 0x3ed679182609f67) (w 0x284a7dbcbad07c9 0x3bca7dcc72d0596 0x3eee645862d0d62 0x3ef63b787870771))) (q (q (w 0x388a7dfc26b03dd 0x388e2078e330e7e 0x35e27e0cc5507f9 0x49c6ba4fc38212) (w 0x23ac7c5850c9aeb 0x9bc1c04f8b8996 0xc0e1818fa09f8b 0x20927d0c3bf1331)) (q (w 0x39941204fc78376 0x3f2e0fa8a5a9f93 0xe5447389630901 0x3f36324860c92c7) (w 0x2d661308a0d16b1 0x6c46658c750bb9 0x6cc51c4c758226 0x5a46f483089473)))) (q (q (q (w 0x17c26f4c2e301da 0x3eb27e7c727098a 0x193c3384fd18b72 0x1bd64ee86f5056a) (w 0x2e5a7e9c59d11d5 0x1c9c6454b9780de 0x2b4e1d18ad29fab 0x6a27ebc63b04c1)) (q (w 0x296c1304fd9852e 0x3f6e23c841c94b7 0x27744108afb14b5 0x208611f8243052a) (w 0x39da52dc11f0fad 0x1c43e94e778ace 0x1dc03887cc9fbb 0x3f866f985fe9fbf))) (q (q (w 0x29241824fe38c06 0x19043064fe581ea 0x7e44104fe78e0e 0x17fc01b8df29043) (w 0x1a541858df38c06 0xa141304fe98d22 0xc14170893c9fd7 0x3fb6524893d8612)) (q (w 0x39825cbc2bf172d 0x108c6654fef8d56 0x3fce08f88389fe3 0x73459382770801) (w 0x3fde00682089feb 0x3fe62bb8587002d 0x1c627fdc6ab09d5 0x7ec20e46578cae)))))))))) (q (q (q (q (q (q (w 0x3ffe0d68d289ffb 0x1bd2622cc451671 0x1c420446f58972 0x184c4108d2300ee) (w 0x17d4691482183f2 0x90414d8714a003 0xe3c4ee8f5b0c9a 0x37ca79ac3451e6a)) (q (w 0x2872801ccfd15f6 0x401655b83990c9a 0x401e0a5806b0fc1 0x40261308a311f99) (w 0x237a805c6970db6 0xe444f68f5b0c9a 0x161478e43918dca 0x3d6c7e448df8aea))) (q (q (w 0x3e1417288f5093e 0x3eda7c2c2191b0a 0x1940a44fb78766 0x3bf60928efc9f93) (w 0x1eea806c6410c1d 0x180a807c7370036 0x296a808c6850d22 0x47c3e94a5b824a)) (q (w 0x2af42025013824a 0x405e14a8228a02b 0xc6280cc243047e 0x4dc3e6501b8416) (w 0xdc45aa501d8262 0x40861468b9ea03f 0x287a2f2c5e50c55 0x127c7324a1f87aa)))) (q (q (q (w 0x40961eb8332a047 0x17c2813c4b91cc9 0xdc43805029897e 0x3743578904a057) (w 0x40b60308fa4920b 0x3942817c16d0309 0xdfc5cf50318ed2 0x4036211900c973f)) (q (w 0xbdc17c837903dd 0xafc1598260a067 0xcfc0938fa4857f 0x3c261d58f08a06b) (w 0x1ac47ea86971a45 0x40dc0fa80bea06f 0x40e6358862d1912 0x98281dc2b112f5))) (q (q (w 0xccc34f82e51f9a 0x63a81ec6c507a2 0x63e19d8b450dae 0x1e452d80f31ead) (w 0x47c09287bea07f 0x95c4f68c2aa083 0x17042e48f0e9857 0x41164f686faa087)) (q (w 0x2ce24b6c96d05ed 0x1be471a86350b92 0x1b5c63589ed0df6 0x3db62c88f6c9673) (w 0x83a4a7c1bf129d 0xa5c4bd4df19be2 0x40b6084902ca08f 0x412624e84950bd9))))) (q (q (q (q (w 0x2d42825c0570861 0x413636b87110946 0x336a827c91907f9 0x18d41e14cdb8d5e) (w 0x414e31a8918a0a3 0x2f4282ac6f907f2 0xe46dd841d0736 0x1ac431685fd0bfe)) (q (w 0x41443364dbb8bea 0x414659186450012 0x107282bc0590c21 0x41661018bd197a2) (w 0x82282dc6b11a45 0x194c64c505d8c5a 0x417e329860c9933 0x400267ac34719e9))) (q (q (w 0x4162800c6b903f2 0x36ec2ff85fd072e 0x210435885f50c5a 0x2f442fe4dbb9086) (w 0x17d4691862d03f6 0x33cc4054bd18d62 0x234a82cc4e517a2 0x131a830d05117a2)) (q (w 0x77c0ed84750932 0xbec20086750cda 0x232c16583470c5a 0x13946dd9059101a) (w 0x202c697843083b7 0x19b471f862d092a 0xb2c59686490ce6 0xe2e1c5839b1462)))) (q (q (q (w 0x33cc4064d2f8a0a 0x13946dd81db1a5e 0x61c0b6896083b7 0x76e39481da9a5f) (w 0x27da52ec0d114b9 0xbec579855d0d2e 0x36b24fbc6b10c5a 0xb7c10c8a67077e)) (q (w 0xf0c64c50598682 0xefa1e1cb2d0736 0x2d9c4cc4a6794ce 0x24647e04999968a) (w 0x253e19d894e96cf 0x25a264cd03b07f9 0x6ac2ec855d12b2 0xd041fc83a9199e))) (q (q (w 0x44c79549598596 0xcec0df8b4492d3 0x24cc7df87009e57 0x3f0666d885c9f7f) (w 0x34467e8e9515b1 0x3747ae4ad98682 0x157467d871299fb 0x1b5c72c89050752)) (q (w 0x102c5c98fba920b 0x33ee35384cb12ee 0x266619d83bf1331 0x40ee33686491659) (w 0x24441658bd197a2 0x418e372885910b6 0x21bc438862d17a1 0x33ec4654bd18596)))))) (q (q (q (q (q (w 0x6ac0a381091f0a 0x13945e8833b168a 0x33f42728dbb0a0a 0x13946dd906301ba) (w 0x315267dc72903b6 0x7e48014cfd8fba 0x16744ac50038682 0x2b6447b4959872e)) (q (w 0x41640d5886f12b2 0x36ec80188cb199e 0x1ca41cb86b509ca 0x236a4acc1db19f6) (w 0x9742ca9061120a 0x25645ed8dbb20c6 0x24160ed84e50dca 0x41845e8818f11b5))) (q (q (w 0x25645ed8dbb120a 0x2f42482c4e50dca 0xe6c59687011332 0x418c06e890506e2) (w 0x25645ed8dbb03b6 0x234a0edc4e50dca 0xe5c1a0900312ba 0x2f6c6dd81db0d6a)) (q (w 0x76e37284e512b2 0x417a482c6351efd 0x256635e82611462 0x18324aec6330ce9) (w 0x2e241308a310caa 0x266634786d90db6 0x309432482b50cdd 0x7ec20e847908e6)))) (q (q (q (w 0x17d47e58d230bfa 0x13943168837110a 0x76e0ed88830d62 0x2b663228647171d) (w 0x1bf45e8c63504c1 0x1bec34b86db1832 0x18d4139866c999f 0x40f409b843099f7)) (q (w 0x70410f8fd10c1e 0x1b143e54d2393da 0x5ce0b9855a8f97 0x19b26ddc68b0d0e) (w 0x1e0c1304f7f852a 0xe943268c848f07 0xa7c7bf505993da 0x24ec63589ec853f))) (q (q (w 0x3dfe31686b10dae 0x417e74582710bfd 0x3cca830c20b2019 0x16244a24f3387aa) (w 0x418e60c8260928b 0x348a832c6970db6 0x348e4f683a50c92 0x6a2833cf7f10f1)) (q (w 0xa040c1506987a2 0x41b61e887a4a0d7 0x2eda837c12702c5 0x1b6c7eb50718b2a) (w 0x18ec1e887829faf 0x164437b47838dfe 0x17044b050738c72 0x1bdc34b8e8aa0eb))))) (q (q (q (q (w 0x41e62e08f14a0ef 0x1bf283dc2d712b5 0x3f5e4f686fb1fae 0x3f5a812c21f2049) (w 0x3cc52b4fd78b12 0x4096362902494af 0xdbc066855709c5 0x20b21b7c2e513e6)) (q (w 0xa9473945578816 0x3692152c099012a 0xb7c72b4da581ee 0x2a962968aa49caf) (w 0x33a272ac2df1ca9 0x1b9c2a04ce98a56 0x1b9e19f89748a83 0x296a4bac3371f01))) (q (q (w 0xcfc6394a5b824e 0x300638e8c0098e7 0x293256dc6b915b5 0xcfc70d4a4d8e4e) (w 0x3a9e1a28ea69c37 0x17824ffc6a513fd 0x1b1460c45e18382 0x3e0635890729833)) (q (w 0x3742477c5c711dd 0x1b0c62e4dd18d5a 0x3be63728ef898bb 0x2d6205dc2dd0175) (w 0x7647d74b599492 0x250635689409f5f 0x3dc279bc6ad1e6d 0xcec5a24f718e36)))) (q (q (q (w 0x20861a28820968b 0x4162828c72320a1 0x1ac47eb50598e36 0x370e3558dc29faf) (w 0x33226edc6ad1bb5 0x1abc50c4cc98d56 0x3b2e2da8eca9433 0x3fa24b1c34112c5)) (q (w 0x1ae48014fe98d0a 0x3dfe38d8f7ea007 0xc4a152c29d0549 0x6ec6e443138d96) (w 0x41ce35286ee9b93 0x233a5a7c69b169d 0xbfc18148cf879e 0xc0e1a08f2485ff))) (q (w 0x63a792c0051f11 0x1c6c1c8418f8e3e 0x1bd639386f48723 0x266238fc71b1671) (w 0x8647a549998d2e 0x3d2e0df8f8e9673 0x4012240c1bf0901 0xf898e46)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3910970977696532963332),(4,140204712976574),(5,212944427136656475319624056836),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(47,7305698876042572267655),(49,144128933447737351),(93,3210102794233221120019),(95,76473819184913245789298838),(101,990910129817165977),(134,1842020078028251140),(140,1992356458997481521156),(142,3173083187703512612868),(161,2619748435429958017045),(185,9224371956933029675195),(191,549712177088217122676359151752),(199,9408978994413086105769),(201,1004423675800354956),(237,139094060081216),(238,8301827550826086908040),(241,16980222145),(242,9334876759545986842757),(243,990910129817288885),(244,140200686092433),(247,160531650748420),(259,604183654732200676539210301577),(263,161631296610310),(275,77077507516117049700319382),(290,1148544913740587177),(292,4685909891720273322016),(295,1071983720276615343),(297,1806001728584532012),(299,1108012515215138985),(300,9445804942310728138925),(302,423386199433338905),(303,391851654649405465),(304,12483674284),(335,140753327480999),(338,9076838540038198648975),(351,102266461036689),(353,106115355779217),(373,8707709976289488437393),(377,32988905898004),(381,1153060608197492924),(383,626455393059973521956687487112),(385,77379701933416271383363732),(386,846777897163456660),(391,101167217877125),(393,38388006882171852031696951),(403,8781690634858510205062),(404,855785096552431766),(408,9076653869361651949718),(433,9298023808193998979227),(437,140200014946457),(438,9076897086833086128283),(439,41543324348218522390642658449754120375),(448,32038895677780574549164076),(449,37480611406061045989883948),(450,37480611392548597437677612),(451,1031430430090764457),(452,140750441873553),(453,633901773195564964533278941208),(456,9408978992213525864500),(478,38085074311363111413989420),(479,106115691372716),(481,1148557008704118973),(482,67707742059745419619147799),(486,69825297276990),(488,12819292332),(495,1139534415213011140),(513,108311694327940),(514,109411205955716),(515,116008275722372),(516,124804368744580),(525,125358554316997),(526,116561924366468),(527,125358017388676),(528,125358554259588),(536,117661570228358),(537,126457663250566),(538,571985728915503451014106456151),(552,1837526928123871308),(554,112709740839044),(556,9334917261701163778102),(557,113809252466820),(559,572025878461669447),(560,120406322233476),(561,3342435),(564,53332622811168),(576,58337607600934473249751172),(596,77078319199902630703136940),(608,1013429776952729733),(618,14351972260597132320786),(625,981902380739747986),(627,1031425482020004013),(632,50583239688212),(637,990910679573102740),(641,34088551882774),(656,999917878962077846),(659,1035932930072174726),(671,53332421533776),(672,1837537925454864445),(675,4685896383670841393178),(682,9371954918370892693659),(683,887255859863134228),(696,307041169708493863709477290060),(723,2150173131189928839054456491794476),(724,7121289990348714901657),(741,628941247698974383220416757902),(752,123709488275664),(754,4021867631414518071340),(761,3186787),(763,15436906723),(768,129757741613220),(770,4645206653715735392532303786188850),(771,131401304367238),(775,130857387475110),(777,1031423831812808851),(779,572025877991931983),(784,140202833838225),(785,140204712976567),(786,68725584339004),(787,247715573369307155),(789,200118431744044),(799,1135037413527748780),(801,201218077605934),(811,77078245480477032680243375),(812,1144045712428351662),(873,69825297096763),(874,15053110685878018850874),(881,5152356035465265054677792481231003),(883,855784545856987271),(890,76472860120867794385805481),(894,1153060608667254972),(896,382838957366747161),(906,1153061708313116862),(907,604183656060510370532804591776),(911,9408979023553902084120),(920,213856219611140),(921,999903581619536019),(922,216055242866692),(923,218254266122244),(924,4612100396326712680468),(925,1751958533056086060),(926,222652312633348),(927,224851335888900),(928,7748447747163028619411),(930,3252501),(931,3318037),(932,3350805),(934,3252503),(935,76472860125375243847475352),(936,3350807),(937,3219739),(940,3318049),(941,3350817),(943,3219749),(944,3252517),(946,3186983),(948,3252519),(949,207187024543793156),(950,3350823),(951,1769972931565568044),(952,1751958535203831884),(953,1783483730447679532),(954,1769972933713313868),(955,1819512527466643500),(956,1842030525603495980),(960,2150143409444798691863075154444292),(961,626473226745170886666202046638),(962,3187007),(967,3350847),(968,9335052399378812108852),(970,3252549),(971,32038674249289996760563716),(972,1824016129241759820),(973,1783483732595425356),(974,14647120165776485146642),(975,14757823148216879308818),(976,3252323),(977,3309667),(978,8523251547150365327510),(979,3219805),(981,3318109),(982,314470321249041104334273789956),(983,3318111),(985,9445872495206566863053),(986,80273342496875),(988,92368775725188),(989,125354124558468),(990,954843394345042004),(991,864771401797632064),(997,8781690611767021191318),(998,1134987379439861884),(1001,1143994578694602878),(1002,963850593599782998),(1003,819735405523927094),(1004,126453636186244),(1006,1153060608197230779),(1011,1153060607526371541),(1017,14295687315),(1020,7969961830873688367239),(1025,684627416702812184),(1032,563013732343963701),(1035,9335178524913699397813),(1036,7932928714643804070023),(1037,1040449722765156487),(1038,1837528577726980174),(1039,1008886589873487968),(1040,9335151505512340988057),(1041,1026939476591943827),(1042,6752269527285920596103),(1043,32989040254996),(1044,1148556458747240655),(1045,1153027619761332384),(1046,382843355748802580),(1047,563000536661000252),(1048,1148557008100057269),(1052,810728206269186100),(1059,626471413061253009550160543838),(1064,7084373967159050666048),(1071,563013732343971899),(1075,887309742174822532),(1082,8275510352419109034702929115332640),(1085,1040455772025577638),(1092,572024230267854903),(1095,1040455772025577641),(1096,1153052361860325581),(1097,1148541615004549255),(1098,77380587633871627382128813),(1099,68725181653069),(1100,8449437547607555735699),(1101,9408668240540568223894),(1102,1153061708178972848),(1103,1787980734951243780),(1109,4280036484999119290388),(1116,855786744276238478),(1122,6789226075724599967870),(1127,1153061708849987777),(1131,348491185207636623302928506920389236228246),(1135,9335065932723052249140),(1137,1153061709319823535),(1139,846777897163497605),(1140,69827377741886),(1141,51682885672982),(1142,779213455983067284),(1143,140204712845493),(1144,108313439240333),(1145,1098984424098644121),(1146,130857387319462),(1147,391843406298685460),(1148,7859141737249454235781),(1149,572017629976780822),(1150,1013432525396541492),(1151,51682885394454),(1152,9445881522748330311893),(1153,9371810785588281720979),(1154,9445881522747994382505),(1155,9408839395470833500310),(1156,140202162692249),(1157,572025879938170940),(1158,846776246486589580),(1159,84122774044758),(1160,130304208502836),(1161,130306355986516),(1162,1134995625105686592),(1163,101715093749812),(1164,12953575596),(1165,7969862735735947444360),(1166,9408979022452780179644),(1167,8117540287063797440665),(1168,1580821749363753036),(1169,1148557008100360373),(1170,1148557007965921461),(1171,1153061707843354796),(1172,1148519072331612310),(1173,139103590695108),(1174,101715093749814),(1175,101709120978968),(1176,69827377872990),(1177,382836208453320729),(1178,572017632124526614),(1179,101716972797976),(1180,69827377872958),(1181,9445881522748867313852),(1182,73751411801025943365296276),(1183,572024229194113079),(1184,563017030878896181),(1185,959367887847833774),(1186,1148557009576796348),(1187,855768601864618126),(1188,828746454143238280),(1189,106115355779241),(1190,30240126828564),(1191,1153027620096893097),(1192,7121258448107148050568),(1193,999883789940473998),(1194,105015239254048),(1195,139104663273524),(1196,9408879933363091505321),(1197,32039854985043497118449708),(1198,1153060606788083888),(1199,1098981675520925843),(1200,119860593524904),(1201,869294245227528340),(1202,9076626847213796114495),(1203,544758000333941088814342766726),(1204,58337386136381010359820311),(1205,9445881489759491457177),(1206,5192923331761572290440576589250580),(1207,571993285661066193087746924678),(1208,9408695262688423854230),(1209,572008835561603134),(1210,1040432131384615062),(1211,47834460618772),(1212,1153060609606779061),(1213,77380587606836832189685934),(1214,8412706195644597207193),(1215,963872035351216180),(1216,84122639433780),(1217,1139529467276443796),(1218,101715093667892),(1219,105015844151461),(1220,101715094102070),(1221,140754468577468),(1222,571992890495336480),(1223,945853788350218387),(1224,945856537129287827),(1225,117110270509203),(1226,1071983718196240553),(1227,1139511873076895765),(1228,626473528496897839022126473280),(1229,140200551833772),(1230,9297843613625530097688),(1231,6641553030194527731764),(1232,88520954478656),(1233,1013428677844189334),(1234,69825498669118),(1235,1153060608801546448),(1236,65289927187904617560219783),(1237,1139534415481462938),(1238,9408663735840623763606),(1239,9261305965378909757502),(1240,1153060609606820021),(1241,999919524538138766),(1242,1153060608667254963),(1243,1126021967399051411),(1244,1153052360450777257),(1245,1153060606787821737),(1246,114905475432480),(1247,7932928714643804045462),(1248,9371635123209427206198),(1249,9445872482560236716185),(1250,88515048603696),(1251,571992890495352870),(1252,7969822190145161461893),(1253,74357940935341590908985522),(1254,522463190534496276),(1255,1652879343401680972),(1256,4095654615407280095278),(1257,314470321581096006262918225983),(1258,572008834085085206),(1259,855784545857093785),(1260,9445881522749001547998),(1261,32039670540121858879045636),(1262,139100905971886),(1263,522450545815232548),(1264,851249057237991532),(1265,572010484829143110),(1266,436899746759057425),(1267,16980336855),(1268,1139536614974398628),(1269,34088551882790),(1270,16980091054),(1271,628940642424331266672850813070),(1272,74357940746170613403664532),(1273,75566866777478066511241399),(1274,74357940935341591244529847),(1275,77380587539265240760492114),(1276,15089828512194930057237),(1277,1139511873076895877),(1278,51682885673030),(1279,69827377856604),(1280,571992890495377446),(1281,1153027619828457632),(1282,1013422079700615318),(1283,140753461969069),(1284,9445872513896452366510),(1285,833265998501306502),(1286,140204578291884),(1287,562985691106377760),(1288,4685909891719534927897),(1289,140750441873584),(1290,114905475416096),(1291,1067421839351775324),(1292,414377898519330836),(1293,139100503318681),(1294,9445868003702573760684),(1295,1148539963320828054),(1296,74357940935341591244529842),(1297,38387896255751704210317356),(1298,130855843790957),(1299,83015275585556),(1300,4612235521359776161861),(1301,5172633490890096238072543470485671),(1302,81919790981188),(1303,9002857885867559002276),(1304,1040433780048076967),(1305,105011884277870),(1306,990895284665188492),(1307,62871226962398830050476096),(1308,53332488495121),(1309,554006529867948052),(1310,58035080926042198874169369),(1311,4612122914324849532953),(1312,75566940623001156505264275),(1313,77078097897519442973646995),(1314,4612208495363965493268),(1315,106115557138606),(1316,12685058222),(1317,1148555359436914878),(1318,139103322087600),(1319,1126021967399051474),(1320,140202498285778),(1321,9002839869819446468756),(1322,382835108740366361),(1323,8117414157133347430533),(1324,92368640614409),(1325,84122774044726),(1326,887291047993581650),(1327,572008833883758630),(1328,4280081520999218651204),(1329,572010484829167686),(1330,609126650398519927660924878935),(1331,9334921801040758481065),(1332,5132068673496698054403763173236818),(1333,247715573369208839),(1334,7121298999747529801873),(1335,1153027620096901265),(1336,8523287566048020906046),(1337,1153060605781205159),(1338,30240126844950),(1339,9002984002601855197205),(1340,45633423851542),(1341,1031448573777313925),(1342,47833453846550),(1343,1148555359906676919),(1344,238708374114467845),(1345,869299194305118384),(1346,9076770979996205498463),(1347,990895282853150867),(1348,7674638263316085088398),(1349,8117414164280642797701),(1350,7674624745369370738828),(1351,1031445275444158597),(1352,9003002017000365522965),(1353,1144031964371361887),(1354,9076653868811761819798),(1355,1148553160883421371),(1356,1040437078246555702),(1357,936832844864536709),(1358,6789122479188067024919),(1359,7674606730971398152334),(1360,139102651064473),(1361,990912327162527892),(1362,999917329071923353),(1363,38085074455495893823635532),(1364,113260906021007),(1365,9002984003701568995476),(1366,140753461944496),(1367,7674633757517434462344),(1368,8117414164280642797713),(1369,77077544414117043620905126),(1370,15053020599040051159118),(1371,12953559214),(1372,9445881521099733999806),(1373,9003074083391569952837),(1374,9076694401758298259591),(1375,436884902009765913),(1376,604180027954741832651149353093),(1377,1153027620096901280),(1378,9445746394417134698656),(1379,9445746394417134690464),(1380,9445746396066469306528),(1381,9076870067985174544455),(1382,9076838540034976899143),(1383,105011884302430),(1384,7969822190145161576581),(1385,1139511872942538905),(1386,63777626210742464689619076),(1387,8523220017554390302865),(1388,1076487319165960318),(1389,1153060608197435573),(1390,1040432681274720431),(1391,69827377725500),(1392,563013732344012859),(1393,131400163344478),(1394,604180029024783576820607852604),(1395,1126004373065261234),(1396,9076811516241478590614),(1397,846777897163235461),(1398,990895284665188500),(1399,16913170549),(1400,981897982156251301),(1401,1153060609606852796),(1402,1108012517093875847),(1403,8191210148874247389319),(1404,968391031027835033),(1405,1022420481855627428),(1406,1148544913942036646),(1407,1022418282630906004),(1408,1040457422433992870),(1409,9445602261634590810272),(1410,74355727132375417770549383),(1411,8523224525002509566087),(1412,9261364533069014925476),(1413,8191210148874247389329),(1414,7674638256168252801159),(1415,8449437547608159715461),(1416,9076626847213997645974),(1417,1153052361591742640),(1418,1153052360450637933),(1419,8523251547150365376687),(1420,8523251547150365401238),(1421,74357940935336641697374386),(1422,8301827554674377588872),(1423,8117414159882596286597),(1424,9335151509363249086587),(1425,140203236270257),(1426,6494006103054195196039),(1427,9445746381770670342316),(1428,1139534415213011092),(1429,1148541614467588280),(1430,139101174472878),(1431,1108016365720871110),(1432,73752444949314401467441285),(1433,869295895434543254),(1434,9445881518899099844780),(1435,292766964148076561),(1436,626467483461813756522984013878),(1437,959382732328190084),(1438,1153060608130326709),(1439,9076838540037124972679),(1440,968379483134885942),(1441,1148544913941913769),(1442,9445872482560169549984),(1443,4361173682034490242070852326752391),(1444,32988906012692),(1445,7047444454062500708488),(1446,9002857885867424759941),(1447,9261094287949012394078),(1448,9445881522749001416894),(1449,1787959290313760772),(1450,7121289990348714803263),(1451,7822234720708013883476),(1452,140199880671404),(1453,968371786755506323),(1454,14429888659),(1455,131407076188294),(1456,2287643990609495269397),(1457,47832917008403),(1458,34088551653395),(1459,9445602263833949601952),(1460,522470889196527684),(1461,572010485097603104),(1462,131406002446470),(1463,9408979015306290380975),(1464,106115690905654),(1465,6789163015433339715717),(1466,90713400713236),(1467,9445872510600199241915),(1468,8191210140627239051399),(1469,140204712845505),(1470,37480611536681379847323724),(1471,122604070322238),(1472,1139548160517644476),(1473,9003002018649834406069),(1474,1139529467276443829),(1475,77380587633871627382005948),(1476,981897982156210240),(1477,7674638256168252801157),(1478,69822679752751),(1479,1144034165945630846),(1480,9408979023552426025150),(1481,995359295028215828),(1482,1148524020469465248),(1483,779215655006249095),(1484,563003285440167968),(1485,138546250604604),(1486,1153027619761234080),(1487,311998672742776795077575876654),(1488,125358017388685),(1489,66498890031626629103747220),(1490,1148538315999994054),(1491,68727262240860),(1492,563013731270230075),(1493,9408965508355497582782),(1494,69827176046639),(1495,140200686092464),(1496,9002880406064719110292),(1497,3099287203109908037636),(1498,1148557009711120606),(1499,1153061709319749815),(1500,116561924366501),(1501,130307430326404),(1502,4612208486566060204064),(1503,563013731270271035),(1504,9408852909568585629841),(1505,1004420927289540672),(1506,1135029716073300092),(1507,1153061707843240112),(1508,1153060606787821713),(1509,20605184100368234123130370946324545540),(1510,968378385771675814),(1511,69825297080375),(1512,139104127238318),(1513,8523702366),(1514,7305658333200229924999),(1515,69825297129531),(1516,141304223744064),(1517,141295700901952),(1518,8265100717857529208985),(1519,1153061707843354814),(1520,9003002018100078477460),(1521,572024229395554336),(1522,572025876515348512),(1523,1004420926618452022),(1524,108312969494662),(1525,74356059178275094828253334),(1526,15053020599039849799758),(1527,125358956986572),(1528,121510263562405),(1529,53332622827552),(1530,47833453633555),(1531,105011884277854),(1532,9408947493956987895931),(1533,217710752022574),(1534,572024229395554366),(1535,69826370846779),(1536,1148557009711014095),(1537,633893310382813301946463813784),(1538,66800715437450194964250757),(1539,932341890627543180),(1540,131404458352762),(1541,9297992278594801811480),(1542,4021867639112441888812),(1543,224307821789230),(1544,4949465081598539522601394424545431),(1545,563003286044188704),(1546,63778855731250),(1547,571992890025566240),(1548,127008761110703),(1549,140204712566957),(1550,981902380337037398),(1551,117110941868213),(1552,9408947493957323702462),(1553,33539064520742),(1554,9335151509363248971948),(1555,1148553159809441964),(1556,1153027620231151761),(1557,633901773749102415626188144809),(1558,105011884048467),(1559,73752887684684622807072900),(1560,391843405828882440),(1561,113809185407112),(1562,2619680866042317520900),(1563,792726454291169289),(1564,609136323133382032338839715974),(1565,77078356151936474907336882),(1566,1153060607593193645),(1567,1026940575633998021),(1568,604183655986736918782690312340),(1569,77380661402830224773333190),(1570,1153061708849987756),(1571,14942434715138039472204),(1572,14610393321811267543116),(1573,1004420928631717972),(1574,3136189716049103593478),(1575,1148536114828992690),(1576,77078245480477032680317118),(1577,563003284902903825),(1578,12953534641),(1579,53332622442513),(1580,9261364504478491115668),(1581,125356742189110),(1582,8523395679381877997718),(1583,9297978721614351212598),(1584,959376134184804486),(1585,74357461319984127709347974),(1586,8523395679932774531204),(1587,1153061709319676109),(1588,936844940499099788),(1589,1153061709118619823),(1590,423386199231766547),(1591,6493974569610130817159),(1592,2398355982998862823446),(1593,824251651548455047),(1594,29319845718422571964620825),(1595,9408902454112423641257),(1596,76771438557433324471173196),(1597,14966907031),(1598,53332622385169),(1599,10847077358748454674455),(1600,571992890830938144),(1601,67102983767830900373586054),(1602,9445881522748464226476),(1603,92369245626500),(1604,9335178535360133865692),(1605,1153060609606852828),(1606,117661771554950),(1607,999903581149773966),(1608,125907840303268),(1609,74357129233564152391721113),(1610,7010591510958125006983),(1611,131404995559591),(1612,5192923329947298464133601450860704),(1613,7010550965915685666961),(1614,6198795139783477764230),(1615,7969822190145161560199),(1616,8449491592453157101716),(1617,7674638263316085088392),(1618,9003002020299101733012),(1619,1099004218327867565),(1620,572025878663045180),(1621,92369245610118),(1622,1099008066954502308),(1623,6789122479188201316485),(1624,100616589467780),(1625,9076770979996407218326),(1626,99517077823622),(1627,140204712829121),(1628,262471701406067351385574416388),(1629,1319612970976264268),(1630,9003024538847128756372),(1631,9445872506202488479932),(1632,1031425481885761669),(1633,47832447107091),(1634,563003285842878496),(1635,522469789684899860),(1636,563017029335531597),(1637,391858252256043033),(1638,131404458352765),(1639,633901773749102415626188062903),(1640,75566940623003906559590578),(1641,9003002018649834406021),(1642,15053115188926749458508),(1643,436884899660742676),(1644,114903663280136),(1645,4501446953483360460853),(1646,1153061707239112879),(1647,9445872513900345000129),(1648,14647097629632178044934),(1649,9335065933273747423377),(1650,8449455562006065258644),(1651,1153061709118496990),(1652,1139534415213011077),(1653,1153061707440578750),(1654,8191295734861366821014),(1655,8523368657784919343254),(1656,1153060608667254977),(1657,1153060605781155993),(1658,1153061705292783769),(1659,7969862735735947444372),(1660,65289927187903518518485139),(1661,1153060608801218733),(1662,9445872502352050094257),(1663,423386197419933721),(1664,140754602811582),(1665,68009936535594184767242373),(1666,140204713099439),(1667,9076770979996205965462),(1668,4685909894469454929945),(1669,1148555359436914863),(1670,9002984002601856114836),(1671,1153052360249286825),(1672,6789163015433339699335),(1673,572025878461554743),(1674,9445746397716005126337),(1675,8302007727800557535380),(1676,9076798002144061571207),(1677,8191327264457945718919),(1678,999917878962151559),(1679,4612068860133533720601),(1680,9076838537839242788999),(1681,76473081499818225913274551),(1682,1153045214564942040),(1683,139104127328388),(1684,17593863946257),(1685,4686035998007800373303),(1686,562982942461566996),(1687,66498521056200662296297620),(1688,91813382119446),(1689,74357129229057803783684231),(1690,9039945028248259469462),(1691,1130525566757953671),(1692,77380070940361938091606176),(1693,1153051260939149481),(1694,968373436022988947),(1695,9003002018649833898131),(1696,262470492332660276116754890770),(1697,9445804952206936891567),(1698,1040457421158785193),(1699,571992890830938160),(1700,9408852908469007302810),(1701,1153061706366836926),(1702,609133602681357536394053042308),(1703,3914970574576625371637837124608087),(1704,77379554490087314971697305),(1705,571992890495352854),(1706,571992890495377430),(1707,9076798003793396162695),(1708,4612208471721847963684),(1709,7674768869354546274440),(1710,923334691372802184),(1711,129757741613093),(1712,1153051260871901359),(1713,1153061706299728048),(1714,609136020754362200886062203014),(1715,123315119551120140694773822),(1716,4612208489316181753924),(1717,83016819294246),(1718,9076798003793396162710),(1719,1108005919353659542),(1720,9076626847212990808211),(1721,8523224525001905701000),(1722,8302007711856162185364),(1723,117661570228375),(1724,1148518522240155798),(1725,1139536614907412668),(1726,7932955736241568268438),(1727,140204712960220),(1728,9335065929974743187652),(1729,1148557009039925461),(1730,8523224525002509721750),(1731,7859141737249454194841),(1732,7969880750134456926341),(1733,8302025743848535490655),(1734,9335178535360133562461),(1735,8449437548707872800916),(1736,1008890439305035872),(1737,8301863579623441465480),(1738,98967322140813),(1739,9002857885317668872340),(1740,1031424932129874068),(1741,73752924623210965724594325),(1742,4612122903329531928601),(1743,423386197419933718),(1744,981901280825409620),(1745,140199880695953),(1746,84122639843412),(1747,981897982155816976),(1748,9445872506202891190441),(1749,1040432680737775752),(1750,8523251547150365376678),(1751,47834460635158),(1752,1148548762367180998),(1753,140203236565190),(1754,9445746396616225054880),(1755,140203236311206),(1756,314468809833471633321831620652),(1757,1103503969262198971),(1758,1040457421293019305),(1759,139103590645953),(1760,1842018980395655174),(1761,563003285440069692),(1762,981897982155882520),(1763,423386197889835033),(1764,8191345245317726650516),(1765,77380587633871626241040558),(1766,170161456540426937725537534737772789776390),(1767,855785096552431769),(1768,563017029805056045),(1769,3209981195393813356548),(1770,554661822953447983371139596436),(1771,218256011206660),(1772,2535563673064669888497507639869484),(1773,563000534513369133),(1774,391858251249369095),(1775,4685909891719199383574),(1776,1139514621787897910),(1777,1153045214564819104),(1778,869295344739205270),(1779,5132068673496698013831782027903044),(1780,846777897163341971),(1781,563003285574426644),(1782,828762948495523990),(1783,828762948495548566),(1784,32038784983798735467487238),(1785,9003042556543971393685),(1786,4612235521359776063533),(1787,292766964148019217),(1788,123708011618473),(1789,1139536614974202029),(1790,9335065917328412975257),(1791,84023517582450822507331602),(1792,7969952807730374058131),(1793,67103352950413652806238343),(1794,42207492053861260425851385450760486960),(1795,97317584117822),(1796,631423777755100336306609701014),(1797,1040455223477985427),(1798,77379554359468630516039833),(1799,69826371084375),(1800,572025879535558743),(1801,4612208489316315996180),(1802,869295894495019144),(1803,1153060609606721597),(1804,65289115526649130328965268),(1805,824255500174696583),(1806,9261364524271848161428),(1807,609136323133382032338839715977),(1808,9297992271997732044824),(1809,21103847455068544103901890907484602374),(1810,1071983720276615337),(1811,7674633757517434527889),(1812,1134986279256858705),(1813,138546250604636),(1814,198178725777424388),(1815,572017632325853246),(1816,1008926177124515936),(1817,32039855016569794759639046),(1818,1139532215585275928),(1819,999917878961954963),(1820,828759099802173573),(1821,77379554481079565961142425),(1822,1067474069577007252),(1823,8781690619463803961513),(1824,9076622342514455814294),(1825,32040076413534074370113612),(1826,67103352950438941372235908),(1827,35061062616831362206941190),(1828,9445800424966601416864),(1829,69824827506767),(1830,9002857885317668872356),(1831,1040455773166313607),(1832,14610298741271156154444),(1833,201218077605937),(1834,1031424932129742981),(1835,959367338091946117),(1836,391847256133115929),(1837,9076653869361651949734),(1838,108307734503444),(1839,436895898468458528),(1840,4612208489316181753876),(1841,572025878663061566),(1842,117661570228361),(1843,7969952812678377578646),(1844,130857387212871),(1845,1108016365720846471),(1846,391843405828792327),(1847,51683154124870),(1848,477435992367284300),(1849,609138438938087858917432672390),(1850,74356870835014338048475289),(1851,4686035998007800537143),(1852,382835107062530056),(1853,76472823195857749519040660),(1854,9445881521099197178046),(1855,14610384314611744284750),(1856,8302034738402198470798),(1857,4827785482278566801817606686490711),(1858,1328620168083259436),(1859,116561924366485),(1860,3210048751038498021398),(1861,73753182891143742128226472),(1862,68725986926624),(1863,423386199232012307),(1864,7896134314484615553175),(1865,999908531435151495),(1866,139103523545184),(1867,628940642424331266672179658785),(1868,1112492474403037348),(1869,2353021985120352418747718345736196),(1870,14647106637931078631428),(1871,4685909891719199383577),(1872,9445746397715535364256),(1873,119687567144360528807575596),(1874,1139548160517644349),(1875,815244452427931781),(1876,9076901570639759335590),(1877,999887088274006158),(1878,436884902143983641),(1879,563013729055580196),(1880,1319612968828518444),(1881,563013732344225877),(1882,563013732344234035),(1883,1652879341253935148),(1884,126457663250599),(1885,743157714217508914),(1886,572025879938302012),(1887,7121298999747529801881),(1888,4686022487208918261815),(1889,90713736257556),(1890,572010485164728400),(1891,382843355748802585),(1892,828762947891437631),(1893,8523409190731656921241),(1894,126457663250575),(1895,262460819782234068283491016708),(1896,1013431976379195575),(1897,287234129043011769866194681862),(1898,7121289988698641997972),(1899,3910970977696532979718),(1900,14905541226988472623148),(1901,67102983902946036691419280),(1902,563017029469773901),(1903,139104060448961),(1904,1013428677709955220),(1905,105014568083509),(1906,8117490733721517818004),(1907,141304223498304),(1908,1148557008100139191),(1909,1153061709118496958),(1910,140203236565158),(1911,1157564204535513140),(1912,76167972019532010070442038),(1913,1130537662728151236),(1914,1157564204669730870),(1915,1099008066954502340),(1916,139101375725620),(1917,47834259185671),(1918,1134991228871409788),(1919,1031430429688086681),(1920,106113677393944),(1921,1013416031379955872),(1922,65894058146388948185825332),(1923,855785096552431751),(1924,14905446628856175190060),(1925,140203236540614),(1926,563013732343971891),(1927,981897982156128310),(1928,127005875363985),(1929,1135026966690889852),(1930,126458468614348),(1931,391858251249393671),(1932,7231862348606625349765),(1933,140202632290473),(1934,981897982156111924),(1935,1099004218327802020),(1936,1099004218327802025),(1937,125907236135081),(1938,161634048204819),(1939,9408668240540165546134),(1940,524948239142647506786504179865),(1941,1153060605781270697),(1942,9335065917328211648672),(1943,140754602934447),(1944,77077212192565436357984391),(1945,17114325164),(1946,5192928284427612432709168779133064),(1947,563009333223759925),(1948,554006529867948068),(1949,477435990219538476),(1950,287221736446443471758726152198),(1951,14905446628856040955950),(1952,8264952076524132671509),(1953,4612208486565724725284),(1954,139103590449316),(1955,1153045214564942032),(1956,1026904283628871701),(1957,66498041368794953055281300),(1958,2150158270771006113739878013771822),(1959,67707742059747067812823188),(1960,562985691710447648),(1961,77380661164109754017349792),(1962,52896740328292604724740232),(1963,5131994374424177701526197203173509),(1964,6494042131851214160008),(1965,12483698857),(1966,391859900516605972),(1967,11678351515),(1968,9335043388883304874129),(1969,213308208881668),(1970,1031427681043259561),(1971,9371977422623053521022),(1972,1139534413736370345),(1973,1126034609769251003),(1974,1139532215585603648),(1975,1148540514217754688),(1976,1148557006959190185),(1977,105007051874342),(1978,8191345248616261517459),(1979,815235105438089240),(1980,36890539468760561195196670770716770356),(1981,8523224525001905586323),(1982,980486294326006188277680947268),(1983,140204713099493),(1984,1153060609606852813),(1985,9335043388884110278804),(1986,8523359633541422194838),(1987,161632437460998),(1988,9408974510055247814832),(1989,314468810091798113996593373205),(1990,9076820505846466666662),(1992,477899867229233236868117766164),(1993,74357719596934551211180201),(1994,8523220020303169265814),(1995,1008906931979452512),(1996,1842018978516606982),(1997,292766964148117536),(1998,2353021984515889526955898558365702),(1999,824254950620340377),(2000,58337460022479933414908054),(2001,1067480119307190438),(2002,828746454143139861),(2003,4280135550448905371693),(2004,110621398517215331566993468),(2005,9445746397716005118112),(2006,9335065933273747808416),(2007,123708011643063),(2008,8191178623127905370262),(2009,141302344679488),(2010,1031432079291039913),(2011,572024227247915055),(2012,123708011643049),(2013,1153060608197492932),(2014,32038895686787773938122796),(2015,10773281375254831374340),(2016,54406163370151339895701559),(2017,1148518522240155671),(2018,32947139582506186584784942),(2019,824251650810216583),(2020,13745371906055),(2021,1139536614974136489),(2022,1108012517094187174),(2023,9335065932173967360145),(2024,1139534415548506272),(2025,572010484829167638),(2026,1139548160047980764),(2027,1153060608197533870),(2028,8191151602079091572878),(2029,121510263562372),(2030,76773025234156882953797758),(2031,9297920205609078169724),(2032,73752924623208215871783044),(2033,9003042556543971393668),(2034,828761848916770969),(2035,74357461319966531831939134),(2036,9113723013287768400036),(2037,12483657775),(2038,9002839869819178000532),(2039,563003285440184340),(2040,896264160105914393),(2041,6641517000300547833908),(2042,9445746381770670342309),(2043,1026919682631049351),(2044,123709890871443),(2045,563000536661114948),(2046,8449563661043385049253),(2047,35735805804561),(2048,1139537714687156393),(2049,8449563654995467215017),(2051,6641476413471229943830),(2052,9076838540036319576233),(2053,9335183040058936885417),(2054,127004733988935),(2055,14647741695513766019078),(2056,135805055565988),(2057,1143998428126150782),(2058,74356280539203979342659716),(2059,1035927981732978822),(2060,69520023849408354581545094),(2061,91812912316438),(2062,1135007721545826428),(2063,7121271971551084273725),(2064,38085074315869460290175015),(2065,131406002446473),(2066,1040432131183337622),(2067,1013427577929916553),(2068,9445746396616225038496),(2069,851227062508625945),(2070,828746445619372041),(2071,990912325283381388),(2072,10884056438381826728012),(2073,88255864769256146562351108),(2074,824251650810118165),(2075,1139536614907412644),(2076,626466879183601082873880584342),(2077,77380587570814082820317360),(2078,1040432130780610710),(2079,5131994378353518697202214621028406),(2080,864775251229179968),(2081,1148540514217672758),(2082,9445872513900345000110),(2083,77380587606836832391102641),(2084,9445746396615621009568),(2085,117661570228367),(2086,9445881522749001294014),(2087,9445602263833278513312),(2088,140204712976577),(2089,139104127295679),(2090,633901773896676347322996031664),(2091,9076838540037124710535),(2092,140204712632503),(2093,139103590695076),(2094,9335119953376310501508),(2095,73753182891143742128267432),(2096,127001042673703),(2097,9076838540036319666348),(2098,9335183040058936975532),(2099,77380587615848978843680822),(2100,8191178622027588354190),(2101,8744603462786767601812),(2102,1040432681274671254),(2103,7969822202790015082632),(2104,1153061709319430239),(2105,68727664771132),(2106,1148540514352070824),(2107,5192923329947888922090038879420584),(2108,1148544363783635148),(2109,262470492037476325645896499244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0a7c7c1bd207d 0x2f4c51147838d62 0x3de60dd8f789447 0x257a6e6c6ad1b99) (w 0x2eea802c6b50746 0x14042fd8967001a 0xc2434d86ff0d42 0x40c18286b50b1e)) (q (w 0x2b6c59e45fb8746 0x2ee26980ba92cf 0x208256dc1bd172d 0x14bc76548218d62) (w 0x2e5e1a38dfc967b 0x258a6fec0e71ee9 0x1c8c4674963837e 0xe461d18390919f))) (q (q (w 0x3e226b3cbd31acd 0x49c7c74ecb873a 0x1e0e4f687829eeb 0x372a7abc1bd1ead) (w 0x25e25a8cb5116de 0xf5450449798aba 0x3e2624a860a96df 0x1bec37e86db17a1)) (q (w 0x9827c7c9ed17a3 0x1e0c34b86db1f96 0x40fe20e86008f07 0x416a83ec3b11cb1) (w 0x1ac0a6507f83f2 0xcca841c1ad2103 0x35da842c68f0d36 0x38946de8f85093e)))) (q (q (q (w 0x102c77986fea10f 0x2c2c7d84ef38aba 0x2dbc0044b0b87a2 0x2dbe38d86d711c6) (w 0x6925c3cb871275 0x96c612508982da 0x42360898fd2a117 0x195e2e483dd0cad)) (q (w 0x17b2847c29b1dd9 0x3f644f744bb8976 0x224c00b8f0493df 0x24f2449c5b70b5a) (w 0x1dac5004f0593ba 0x25dc77984ec9fb3 0x29a2779c6a70996 0x37ec2fe82fd20ca))) (q (q (w 0x1ad436285f5195a 0x132c42188410c5a 0xf841a783510d4e 0xf8c51d434f83b6) (w 0x297c830870a9477 0x288a52fc59d13c6 0x16744f188470922 0x1bfc36481db0996)) (q (w 0x15740dd818c908f 0x9e44bb80d109d6 0x132c19c8e8b04ee 0x102c656834f0d4e) (w 0x18b435885f50bfa 0x1a9c6f3434f9082 0x1072511c62d0d62 0x282c3378a6988e6))))) (q (q (q (q (w 0x9843248fcd0442 0xbf4511868f0db6 0xe41a783491bf6 0x17d465685fd0816) (w 0x76c1f084cb09ca 0xd3e420862d0d62 0x1b5c38d905915e5 0xd3e1a788429bcf)) (q (w 0x42462ba85af0bd5 0x212a849c3b114bd 0x18b4358905f113a 0x288a84ac8410bea) (w 0x102c6fd89dd20ca 0x1b1431686b10bfa 0x425284bc5f51832 0x3f3284ac84b0e36))) (q (q (w 0x157414f8c8b0d1e 0x102c4fb84eb13ba 0x18b435885f50bfa 0xa7c38d884a853f) (w 0x210435384cb212a 0x211c41f50959086 0x1574656826304ee 0x17d42fe840b09d6)) (q (w 0x132c420862d0d62 0x20d2423c6a7212a 0x76c42090972126 0x211c745883f0996) (w 0x210431686b10bea 0x1a7c1964847a12a 0x211c42150958d22 0x102c1d18a22908f)))) (q (q (q (w 0x32b413b8e8aa12f 0x1ac442190998bea 0xa7c421509b8c5a 0x211c39389f72136) (w 0xa7e35384cb1082 0x1c6c00489051335 0x3d6c12c8958908f 0xf546d885c1120b)) (q (w 0x1c6c004864519ce 0xa7c469909b8dae 0x98431a889ca13b 0x2468283d51eb6) (w 0x1a4414f88d30e36 0x108c6d74d05a13a 0x86481e888f0212 0x427e68288caa13b))) (q (q (w 0x190419983a90e15 0x424308860f0d3e 0x1b144f1850f0846 0x86445f90a18b3a) (w 0x424c42b50a38996 0x424c43750a5909a 0xa7c85184cb117e 0x3f3a851c1db213e)) (q (w 0x13b43f7855d0396 0x4fc06e85352106 0xcfc7c24fcf89ca 0x3f3c4058127214f) (w 0xa7c35384cb0a0a 0x3f3e0ed88592146 0x5b427780d11b91 0x2fbc7258e230b5e)))))) (q (q (q (q (q (w 0x3a540e3898b1fa2 0x3cf4084880b06e2 0xb5478b8e5916c6 0x3f3c43783b11aaa) (w 0x1a9c26588cd10b2 0x1c9c2e681db213e 0x336a7e7c8cb2146 0x13ac17a84630a82)) (q (w 0x427443c82d513f2 0x150635384cb12ee 0x424c4f18c350a1d 0xa147ec4c358b3a) (w 0x30d44368c251e2e 0x37c06e84eb0aba 0x15044bb909d01ae 0x3f2c0ed86a70996))) (q (q (w 0x17f42058cad03d6 0x17d484d86b10c5a 0x42748524541853e 0x132c84d854110c6) (w 0xa7c2fa8fcb03b6 0x8ac44e45419f9e 0x1ac4656871b1dda 0xcfc843489d8c5a)) (q (w 0x18b42c48da8986b 0xa7c2a08fd98e4e 0x3e7c3c145419f9e 0x3742ae8d7f102a) (w 0x17f4205897709d6 0x18b435884cb1f96 0x5327cfc6a7053e 0x6c484ec9770886)))) (q (q (q (w 0x425284fc1db01ba 0x205284ac127067e 0x102c5114f7f9efe 0xf441eb8f2313da) (w 0x1a5c84f8f7f212a 0xa7c2658f9f0d22 0x1c6c82c893a9447 0x18b43588a231192)) (q (w 0x35fc46d4a239f9e 0x3f3c26584eb0aba 0x419a7bfc6a70a82 0x1c6c49d837113be) (w 0x17f40f5869111b6 0x1a9c7bf840b1e8a 0x15047e7862d0d62 0x3aee75d905a9eff))) (q (q (w 0x19d2511ca231efd 0x3dfe1f582a9142a 0x218c38d83911275 0x3f3c31686b11446) (w 0x10dc2774391853e 0x278c2878047189a 0x288e35384cb0b3a 0x102c17981eb1e89)) (q (w 0x132c77984ef06e2 0x313631686b10d4e 0x2804385828f0ed5 0x288c4ea80470762) (w 0x76c265859d13c6 0x313406b80df1182 0xe461c885411f9e 0xe461c8854110b5))))) (q (q (q (q (w 0x15d42c28c011e29 0x275646d8d7f0d82 0x3f3a779c1370fa5 0x27561c8854113aa) (w 0x3aec78a86911801 0xb542ba858506e2 0x236c4388d7f1276 0x2754393862d0d62)) (q (w 0x1a9c7e785410722 0x20940908be89277 0xcfc81b90391f76 0x1c9c406858903a6) (w 0x3c5c79e49d581a2 0x21c475dc3b105aa 0x3744fb837113aa 0x132c49d8c4d01ae))) (q (q (w 0x3f3c14f81db0d4e 0x216c1c887270a82 0x211c46943918a82 0x128c2a88f148a83) (w 0x1c6c4188f71190a 0x17dc4698c3b1836 0x128e35a82df0a82 0x3c122a0c0f51fd9)) (q (w 0x1b5c4bc45f78d6a 0x132c63a48318e36 0x1fbc03c8f349277 0x17742eb81b30b2a) (w 0xad432686730956 0x24ec40583450bee 0x21bc41884ed01a2 0x3414469871b1182)))) (q (q (q (w 0x76c35384cb0946 0x4282251c391053e 0x278a418c2190996 0x6c44bb814d0872) (w 0x286c40544398996 0x265c46081db0872 0x128c1c8829f066e 0xf1440541dba146)) (q (w 0x76c437908d1fa6 0x141425190a31182 0x76e1c8829f09ca 0x416c7a28697212d) (w 0xa7c26581db03f2 0x2ddc13041db8722 0x26c21e2c6b513ba 0x1840a48109017e))) (q (q (w 0xf1410882b50482 0x15743938c3d066e 0x202c4cb86a709da 0xe4419b81db0996) (w 0x25d446540bf853e 0xe4414f80bf024e 0x38fc7f8886e817f 0x30f41e2825b0c92)) (q (w 0xa7c39384cb0b12 0x202c1c881db017e 0x1a9c5c940bf9196 0x36ac7328e3e8947) (w 0x19ca4bcc25b0c92 0x19246d58e3f204e 0xf144cbc25b056a 0x132c28284a3187a))))))) (q (q (q (q (q (q (w 0xe441a281db0e4e 0x265a251c29f017e 0x128c06885f704aa 0x141405f83451196) (w 0x76c3938391053e 0x5c0088408817f 0x2bcc37a84a3802a 0x416c2ba85850d2e)) (q (w 0x1c9c05f81f9206e 0x2fe14f839103b6 0x76e34b86890df5 0xa7e12383731c8d) (w 0x274a1c8c1251fe5 0x17de1e6870517c6 0x3e3a37acd23199d 0x265e3f6858f1e22))) (q (q (w 0x263a4e9c2d905f1 0x44428749d589b6 0x18b484c8d7a93ef 0x3bc26d898296ef) (w 0x16542ce87909727 0x16547748a928f23 0x30ee2c78cf09837 0x19ca48ec3c31239)) (q (w 0xadc4bd4c4d8c92 0x188c4574c7587fa 0x2d3e2ce8b4e990b 0x34242ec90711095) (w 0x1b5c44a890099e3 0x9fc37b48958d66 0x22544258b4f0df6 0x4248368cf10aba)))) (q (q (q (w 0x20ec41a86b3028e 0x225605f83e106a2 0x10f465c84d113c5 0x212c480c069095a) (w 0x11a42ed855d123a 0x1acc60d814d0bb2 0x1414422883b106e 0x29ba44ac895017e)) (q (w 0x20d260dc7e31bc2 0xe7463a4895912a 0x3e3c15c83fc99e3 0x163c6784d05873a) (w 0x20dc3ef86b3078e 0x6c40d580bf1076 0xd3460d4d23835e 0x6c40d78d2310ca))) (q (q (w 0x18d437f4895912a 0x20ea60dd06d13da 0x306a691c0bf0b1e 0x36ae83682550d36) (w 0x24a44258b4f1835 0x2fc41d86b31b56 0x424691906d04aa 0x22543948351028e)) (q (w 0xb4c1994b4f906a 0x348e2ca81a49837 0x6c444a8729106d 0x87c60d4895969e) (w 0xe6c59682f7077e 0x37125a7c6c506e2 0x1fea6d5c5790b16 0x18d465f4895912a))))) (q (q (q (q (w 0xf9c4da89649dd3 0x1604774837104fe 0x20ec41b883f20da 0x1b141a88109017e) (w 0x1c9c38d88c892cb 0x2594393883e936b 0x25960a38835112a 0x1bfc13a8af50151)) (q (w 0x63213ac69b0d3e 0xcba57ac07d0202 0x1ee4111808d04ea 0xe94040818d0202) (w 0x1acc362906d1326 0x130405542758b02 0x1840c2816d0332 0x32c40a4807d0202))) (q (q (w 0x16043ef82750212 0x20ec41b883f035a 0x6ac1a880bf112a 0x6a20ccc83512ca) (w 0x16146d042758126 0x2fc41d49658aea 0x6a424b80ae9327 0x87c8424ee98126)) (q (w 0x25ee1fe86fb12f6 0x25ea782c895107d 0x25ee08483c7169e 0x16043598c7514b1) (w 0x5241e3839d0e56 0x1acc41986a912f6 0x3c140e6872b0b02 0x37824bdc1991326)))) (q (q (q (w 0x411c200499387c2 0x6ac7c84f0587f6 0x160439589931e0a 0x21a41a6886d0d66) (w 0x225405f819912f6 0x9ec10441998ff6 0x98244ac23b1c72 0x190449a497b852e)) (q (w 0x8643628c389327 0x5ac0428fea9873 0x1cf40c3818d1e7e 0x8ea788c01b0202) (w 0xfc41df86f904f6 0xcec6c283290d36 0x3d321f8cb450432 0xf3417b8be30766))) (q (q (w 0x11a4340867b09a2 0x1aa42ce90a117ae 0xb4c4b685d88df3 0x1b5c5db8d790b2a) (w 0x51c08486f9115e 0x228c43e86a90362 0x25b605f88a910a6 0x25b4362858f199d)) (q (w 0xaa461b4bb78432 0x265a61bc3eb029a 0x7ac61b81b1035a 0x40f24cbc21905e6) (w 0x176c25589bb144e 0x215c43181b10b3a 0x265e4238219132e 0x223435489cd2141)))))) (q (q (q (q (q (w 0xdc44cb884f1102 0x8644b68847176e 0x32140d886f892db 0x265e05f88a91146) (w 0x40f412a878311a5 0x2f4c37c49bb8432 0x163c4dd46f98b3a 0x1be40a38109132e)) (q (w 0x30da4ddc2190362 0x302430649cd9d86 0x1bfc34b86c9210a 0x289e362903d0c6a) (w 0x6b40308f570fd9 0x3e5c0a381490202 0x265c2c78a270212 0x26ec4da89bb0432))) (q (q (w 0xb3456b49978e36 0x6c40d687ed13da 0xdc417981eb186e 0x17da4cbc219132e) (w 0x11a4850867b09a2 0x215c43181b10b3a 0x86438d899710ba 0x17d40fd8a7a8bef)) (q (w 0x6642fb896c932f 0x183c47a8a648bef 0xf3438283a90c82 0x1b142ce90a10cf6) (w 0x220410c8bd91377 0x17de0cc896d0bee 0x1be40a38fc3115d 0x255c451887d0362)))) (q (q (q (w 0x2fc2fb868d0d66 0x36822fbc1990432 0x262c37d8fd10db2 0x333a37cc5890382) (w 0x1be636286f90b02 0x2fc4e683710e4e 0x2fc37c496d8432 0x36842d78c028df3)) (q (w 0x299634b8dca939b 0xf94154823d1c3e 0x1b1419990250752 0x198c3074ad78432) (w 0x1654211823d0bda 0x52447f851100c2 0x42456b46638d02 0xbcc16981eb0cc6))) (q (q (w 0x141437c837105ee 0x223a37cc2190b12 0x35ca56bc409080a 0x2b5c18f83d103e6) (w 0x1be218fc1370262 0x1aa44b681ab0e4e 0x1b1439386f48df3 0x1be442985050b02)) (q (w 0x302467d46f9817e 0x25b6362903d0666 0x4240a381ab0cc5 0xb4c33e81eb12da) (w 0x333c1b882f705e6 0x116410c86c50e4e 0x2fc43e85810b9a 0x66437c884f0d52))))) (q (q (q (q (w 0x18cc4e644598bee 0x7044b287271b52 0x1834447849f0cc7 0x17dc22c86890d66) (w 0x86436280bf0a0a 0x2eec37f44598332 0x168426885468bef 0x2d3c34683f08a8f)) (q (w 0x1aa40a381091b0a 0x1ca45a281ab0676 0x63e1e1818e87e3 0xfc442b89bb10c5) (w 0x11640c78f690432 0x162c821418f8332 0x1af448e8b910787 0x2d421f8c87916e2))) (q (q (w 0x1b5c35e871d0b76 0x1be67ec886e88b3 0x24062ed84691201 0x6c40a688730b3a) (w 0x339c1e18a6492cb 0x1c6c84d800918d6 0x259443c86d70d7a 0x1acc43286f910da)) (q (w 0x6640c780bf10d2 0x16544c986728787 0x1f8c1658ce3098a 0x51c0a481ab00d6) (w 0x160448e88790e56 0x1be605f88690d66 0x3c3c36c8de10df5 0x25a41658fd1149a)))) (q (q (q (w 0x173439585810df2 0xf8405f88690d66 0xfc635983f08df3 0x163c61d90531a09) (w 0x21a435981ab0e52 0x24040a64965817e 0x21b41f8859d12ca 0x21cc43483c30df2)) (q (w 0x63e0cc80bf031e 0x143c2a2875302cd 0x7ac81b880a82cf 0x2fc402858105e6) (w 0x1b143938ccf06e2 0x20142c086b30ffe 0xf0e0c787fd017e 0xbda1f8c2191375))) (q (q (w 0x211c40a454585ae 0xf0c40487ff07e2 0x36b20c7c18f0332 0x19041d486150d3e) (w 0x144c49a83cd0846 0x37c20ccc6c50a1e 0xedc1da88871cda 0xc646aa8c31104e)) (q (w 0x44c16a894d062e 0x1904734825e8787 0x44c698811311f6 0x213c3a9c3b10df3) (w 0x3a121e1c3c31203 0x9ac1f1820f110e 0x209c1aa828d00ca 0xc5c18c8c31028e)))))))) (q (q (q (q (q (q (q (w 0x259608982d5129a 0x335c42b858908b1 0x218c05f89570226 0x63c1e18965109e) (w 0x2ec0b387668787 0xd543b5820f09a6 0x209c146806500d2 0xb5472c83191862)) (q (w 0x1cac67841678226 0x134c3b544598b02 0x1e446cf850f12cb 0xea41db845910ae) (w 0x1ac0d587e10df2 0x30c40a3806500d2 0x214c1e183e10226 0x2fc0c7816712ae))) (q (q (w 0x116465b886288b3 0x63c05f816710a6 0x418449a43c38786 0x25a65088d9f08b3) (w 0x2a1a4b6c0ef1071 0xedc4b2499381de 0x44c6e38d9f0a1e 0xde47cd82f292cb)) (q (w 0x16740898968939b 0xa9c7af81a692d3 0x256a532c499092e 0x168c1478dc508ca) (w 0x24fc383842d0b42 0x203c36486d9135e 0x1bea4d7c20b0762 0x3c4440189af0e4e)))) (q (q (q (w 0x35545008117022a 0x25140e088151326 0xdcc1b886b3101e 0x2fc402858f06f2) (w 0x1b5c7608814928b 0xf3484949af8d92 0x2052543c3b10b3a 0x26bc37d8a870e36)) (q (w 0xdc4400858f1012 0x251405f88050d66 0x1ff40c78801104e 0x18ec40549458786) (w 0x1bf41a68c991232 0x209c78083711e0a 0x2fc40286b30622 0x173439585810ffa))) (q (q (w 0xf0c0c780bf100a 0x3f2c7c949af928a 0x13e43828bbb0c82 0x1a6436486db19a6) (w 0x1bec37e81db0d1e 0x191c4dc41db8d66 0x162c2eb8dc50956 0x14dc0ed855d0af2)) (q (w 0x167405f88050a0a 0x157478241db9012 0x12dc2ed85d70356 0x76c1a68a6f0fb6) (w 0x201435983110b3a 0x209c1b88945017e 0xf0c3fe89af1012 0x41346d5418f831e))))) (q (q (q (q (w 0x205435e83cf123a 0x2fc40286b3031e 0x297a0c7c3c3128a 0x144a0edc59d079a) (w 0x45c18c83c38092 0x2514394818e923b 0x17c43d98dc4831f 0x173478090911b6a)) (q (w 0x31fc50047b38b02 0x163c82249459aaa 0x8547c749af8d66 0x1a5c3648fe69373) (w 0x39943074a5f8d1e 0x3eb4333865d047a 0x3d6c5264a6f8bda 0x18342808647187e))) (q (q (w 0x1a5c34c86db0db2 0x2d3e2c086b30d1e 0x3eb45378ff70861 0x10c25a8c5ed1f46) (w 0x1844306849f002a 0x1b642808a310826 0x1acc34786990db6 0x1b1437a4b918bea)) (q (w 0x4dc64646f590de 0xad4324903d0ce6 0x333c6158f8f074a 0x163c10c86c50d66) (w 0x3a0a5ecc86d176f 0x1a5c34d86c915c6 0x3c3a571c6c917ee 0x3f445a885af176e)))) (q (q (q (w 0x18cc37d83a50382 0x1acc2c08b4f0dee 0x16044dc8fd90a0a 0x2f64359818f01a2) (w 0x72c6714bd98a0a 0x1b6461f850097ef 0x1bd2604c6b30d32 0x1acc5bb85810d66)) (q (w 0x100a37ac5050b02 0x10642098015002e 0x30ae203850096ef 0x540088c3f002e) (w 0x31fe10f8f8e986f 0x3f4434f81371ce5 0x1b140e08add20da 0x3236324821f04aa))) (q (q (w 0x1bd65ec86f5107d 0x7042828fd10cc5 0x228c2c4883b017e 0x2252331c0bf0dea) (w 0x26e431686f5856a 0xd2c2c78da91f1e 0x225633183f10d66 0x1bec08483a520d9)) (q (w 0xf9a5eccae30332 0x31fc5ec4c998362 0x163c41a8bd98b3a 0x198c44a83510d66) (w 0x9841e88ae6912b 0x2b744f686fd0c6a 0xd445ec86870d1a 0x6c42ec855d07e2)))))) (q (q (q (q (q (w 0x167444a886910fa 0x2fea331c0bf0cc6 0x144c49a889f0922 0x27b409b8a26912b) (w 0x260c34e8fcd1872 0x163c35986c50a6e 0xe9481e4bd98432 0x2f62513c219144e)) (q (w 0x20fc05f88a30a0a 0x63c06887271dea 0x196c37f4bd98cc6 0x1a747e6860d13da) (w 0x6f459c4bfb8d32 0x31f43498bfb0fc6 0x1acc2e685371306 0x34428283f10b1e))) (q (q (w 0xfc44344ccf8b3a 0x1eb2667c0bf199e 0x134470789a50766 0x359a3d6c4ad1972) (w 0x43419684690752 0x278c28781090282 0x14dc4c186a10992 0x173406c80d10a0a)) (q (w 0x333c41a86c50b3a 0x11a42ce87ac9973 0x22a443e81b10bb6 0x167466783511972) (w 0x36405f866317b2 0x3c123d6c18f01a6 0xd342c78bd983b2 0x2d3a65cc86d1bc2)))) (q (q (q (w 0x26e67ec86fb1372 0x3cac4368de10b1e 0x3eb25a7c6b307c2 0x260c2ca85370382) (w 0x1bec604869915c6 0x163c63f81e305f6 0x1eb43598505073a 0x2d3c65c818f01a2)) (q (w 0x1eb41f0818f01a2 0x1a6473d41e38d66 0x14141ce858f0df6 0x78c2e686b301a2) (w 0x20ea0f1c18f0f5a 0x78c434839d129e 0x31d20f1c7ad017e 0x63471e88f1077e))) (q (q (w 0x1ca40f1494f873a 0xd4464641e38f5a 0x20ca3d6cf8f176e 0x198c7778b4f87e2) (w 0x3872331c1e3109a 0x76476f86fb129e 0x253e2c7839d0e56 0x24d428782930799)) (q (w 0x3444a74895912a 0x2fc4ab8853126b 0x1bec63f8ae298eb 0x215c3c8839d0b1e) (w 0x198c1f0872918ea 0x78c4298957109a 0x293a0f1c18f017e 0x198e2c786d909b2))))) (q (q (q (q (w 0x36a42ca825516a1 0x144c7ec81c11f1e 0x25a402488811dce 0x82c08985050ed6) (w 0x2fc43e858f0d66 0x262c7e88c088f23 0xedc3c8883695c7 0x44c72c8d550632)) (q (w 0x85437a479185aa 0x1c9c7ec8f8f1b52 0x36406987908deb 0x1e460f1818f1202) (w 0x1acc280840b088d 0x16242f684ab0e9e 0x39ec451474f8e56 0x144c0d585950e9e))) (q (q (w 0x124264814b1422 0x14143b58f170082 0xb540898319017e 0x3640688e59076e) (w 0x1cac5ec474f81a6 0x1d3c3c84901873a 0x25925ecc18f03c6 0xf0e0898d9f0786)) (q (w 0x1604394839d1371 0x3444b4885712cb 0x20cc05f895710a6 0x63c0f1879117b2) (w 0x1e461a6890083c7 0x238e36b88e3135d 0x1eb6359858f0f59 0x1eb41a586f51095)))) (q (q (q (w 0x1bd6359858f0a0a 0x1bd44a789650f21 0x163c35989b501a2 0x30da37ac1e3031e) (w 0x30046bf86330b5a 0x1b5c35e8d8319ce 0x1acc4da80d10dea 0x1bd60f1818f0b1e)) (q (w 0x26d437a88e31191 0x41644c546f583c6 0x16b46e38da110d2 0x339c60083a90b2a) (w 0x228c36b86bd0012 0x2fc4da86f5115e 0xf7415346f583c6 0x194c10a82b30122))) (q (q (w 0x1daa329c1bd1ec2 0x132473d4791851a 0x259616a901a929f 0x8645db8bfb1cf5) (w 0x212c2c786c50d66 0x63c06886f50b9a 0x188e0f186230a0a 0x1734282894f1e2d)) (q (w 0x396418c828d0ed6 0x34443c811305aa 0x63c06980d903c6 0x238a311c6230dea) (w 0x188e31186f58e36 0x16546e38c8510d1 0x1c6c0048ce70752 0x2fc31188af0dae))))))) (q (q (q (q (q (q (w 0x162c78e462383c6 0x31ac6e585c10b92 0x1b5c38d800919ce 0x2fc4ab88530d7a) (w 0x78e31181e310c6 0x1684471c4d10a1d 0x1dcc3b48944929f 0x201428287ac928b)) (q (w 0xf8439381e3017e 0x1cc43a180e28f5b 0x7046bd8ae292af 0x8c17a83711c2e) (w 0x355408b811512ae 0x3443d687ff05aa 0x2fc4028581031e 0x1c9c0f187fd0d52))) (q (q (w 0x1acc49a818e8f5b 0x24d605f81e3100a 0xe41a68a3114dd 0x199c5dd891907fe) (w 0x3f5428081770736 0x13642ad86fb0dee 0x17b425f8dc50db2 0x7347e887270d66)) (q (w 0x192433846678b02 0x32fc36d8b2d18aa 0x177c6e286331912 0x3f4449a86670b5e) (w 0x1eb440081cd0f66 0x1acc0c780d10a0a 0x78c05f88050b02 0x78c40488150e4e)))) (q (q (q (w 0x255c01182f48bbf 0x1eb62698e8e8ccf 0x1fea3d9c1bd1ec1 0x2e0249ac1e307e2) (w 0x1a6417a83711a4e 0x260c00d802309f6 0x201406889570b1e 0x173405f85050a6e)) (q (w 0x1674354891d0f5a 0x177c49a87ff05aa 0x78c3fe8815031e 0x464269850e831f) (w 0x40344f1411992ae 0x271c1e6870b0416 0x194a27dc3b10b3a 0x1acc38f45df8b1e))) (q (q (w 0x1af405f81e3100a 0x2b34286418f831e 0xcfc0908f7a8e3f 0xf3438f870a926b) (w 0x260e04680aa8e3f 0x36024dac3471a21 0x4400b84070806 0x36d43f384bf002a)) (q (w 0x1c9c29885810be2 0x20fa3f3c18f038e 0x14140c78127214e 0x29be3bc8c0e9373) (w 0x41724ebc21913ad 0x297c11e8b8104f2 0x207c41f8f5b00e2 0x264c0c68f1102d6))))) (q (q (q (q (w 0x230c1b8858f030e 0xec45b1818f01ee 0x28041058d55022e 0x209a566c9b910da) (w 0xb5435486678cce 0x2b8c0dd8acc95c7 0xec46aa8b63022e 0x21b40c7813f017e)) (q (w 0x18d45b349b99372 0x2b3637d86fd0db6 0x3b9c4408cf3107d 0x1f9c464818f1372) (w 0x26e43f388569373 0x107e20f8d809373 0x141409390a71075 0x2d9e05f89b9031e))) (q (q (w 0x2d425dbc75b036d 0x20ec6d086350b5e 0xbec7e886fd1316 0x2b8c1b885890e4e) (w 0x28045b181170416 0x2d9c43483b11aaa 0x214c0c7813f0a0a 0x2fc4dc88af1146)) (q (w 0x2aee3148aba9317 0x20ea5a8c6b11959 0x63c4c5887d172e 0x71c05f89b91146) (w 0x2fc4dc88a3031e 0x3dbc79789ae9317 0x10c24d7c6d718ce 0x18b484c4b67893a)))) (q (q (q (w 0x163c0df8acc972f 0x1a841954bbb8d66 0xe745dd4bd98d26 0x6842aa81a89777) (w 0xfe22aac0911dd2 0xc1a1fcc2cb0682 0x246434d834103e2 0xb2c1a083f920aa)) (q (w 0x259c4314bfb872e 0xf546804c09996e 0x303e5048b8907ab 0x31ae359858f19bd) (w 0x322c7dd86d916ed 0x31fe80d861098eb 0x339a642c4bf12c1 0x16546e34c898b5a))) (q (q (w 0x2cb45e84c8d8752 0x32e61e78d0097a3 0x3f2c7ad8d6104c1 0x333e31686970db6) (w 0x16043598cd3083d 0x337e6678c74883f 0x1bec3198699083d 0x1604359839d197e)) (q (w 0x3e0400a8406883f 0x36045c98a8f0d32 0x17ba547c58116ee 0xf125c9c4b90b72) (w 0xae45964c3d987a 0x33ee1da877699e3 0x41e2680c9671065 0xf5478a4d058b92)))))) (q (q (q (q (q (w 0x248c79785791412 0x319c36b885b1a0a 0x24947b7892287ab 0x3cbc607492398ce) (w 0x1b5c49185791ede 0x41da491ccb718ce 0x18b417d839b072e 0xbb45cb8842924b)) (q (w 0x163c68082fb0d66 0xaec1304a099082 0x34063d68956981f 0x36b2599c1271665) (w 0x3f42804d058446 0xce409389f09a63 0x12f40574d6181fa 0x1ee4041806d002a))) (q (q (w 0x295c0c6899302da 0x176a6b3c0f7030e 0x2f4c47042498492 0x36062ce82489ae7) (w 0x360e38282930c85 0x1f3c6d4c67b079a 0x1ca45044dab8f32 0x1a645c04de1906e)) (q (w 0x27c25c2c3a3170a 0x10ec7374df18672 0x17642ed84690ae2 0x2fc37285719b02) (w 0x359a70bc84b108a 0x24415d8e8b0746 0x6cc3ef87b304aa 0x1c6c6f081bb1c2e)))) (q (q (q (w 0x3dc42185f51412 0x2104359862d0b1e 0x14dc5c2818e8577 0x173431685051086) (w 0x2a4a15dc2bb1082 0x282428282bb0e36 0x19cc3248bd08577 0x199e16a86669413)) (q (w 0x1764255855d1411 0x3022504c7290bb6 0x1ca46794b858e52 0x3dc7138f609813) (w 0x2df4368893f0fca 0x157405f86e50376 0x25125bec2bb096e 0xec41bc870b051e))) (q (q (w 0x2f4c5eb8ae31402 0x2b8e2688daa928b 0x34ea5ebc0f70f65 0x2a1c4314d3b8e52) (w 0x21e485388da9acf 0x37867b388789b57 0x183c15982a30aa9 0x177c03c87b31eea)) (q (w 0x3dc43887e31672 0x2ce62c78d7e8bbf 0x1e0e0938def0f05 0x26ba70bcbdd1105) (w 0x45474e49af8e36 0xebc1d58ed69c3f 0x17ea713c5030632 0xdc47bf4e3d868a))))) (q (q (q (q (w 0x35fc38d8af30aba 0x1f8a734c62d0dae 0x10453c4bd797ae 0x142c63f4a799df6) (w 0x1a5c30a450b8846 0x275e1ed89d698ff 0x39be06c80d30e7d 0x2eea5fdc72917f5)) (q (w 0x40c4b14bbb8e52 0xfe2739c88d10c6 0xfe61cb8a670e52 0x2032533c1311de5) (w 0xaec6048e7b831e 0x9244438b7c9d07 0x176c25584690bb2 0x21944d7888d0b3a))) (q (q (w 0x236a124ce7b1d06 0x21c442d81670e9e 0x92409f81e3196e 0x92409f81e3110a) (w 0x92473488ca8493 0xaa44de86728e9f 0x339c1d4859507d2 0x1c6c3a786450012)) (q (w 0x17f23a7c6d70492 0x3e0a23bc47708e6 0x26be07b81bb0b1e 0x21bc16a84fb11a5) (w 0x26f6124874f1196 0xec42ed843b12e5 0x25ce43888db0b3a 0xdc42c78b911701)))) (q (q (q (w 0xb544a682f501a2 0x17d47e586a90a0a 0x2b8c2864b7d8576 0x36042ed84690876) (w 0x2df443988790b3a 0x18b44b98cad03d6 0x1d3c12486b3137a 0x218c543885a8877)) (q (w 0x1d3c124843b109a 0x10ee348904c8493 0x202a3a7c71b1245 0xe5c57d49239c2e) (w 0x20840fc907f1002 0x2822491c9371246 0x248a4dec2cb0b3a 0x92415d89238b9a))) (q (q (w 0x2b8e5fd88849413 0x2b8c4b48b851119 0x2b8e17682bb0d66 0x219443c89bd10e1) (w 0x1acc3a78a0915c6 0xf524dec2490576 0xbb45b783d58e36 0x400454388d29413)) (q (w 0x92415d8a0912e6 0x20844374973937a 0x92415d89730ffe 0xf5617683d492e7) (w 0x44c1ea8ddf11b5 0x246468ce687ab 0x234a504c6d70e36 0xf5450489692002))))))))) (q (q (q (q (q (q (q (q (w 0x400443743d58576 0x26f44b983d510e2 0x30ea124c2490576 0x232c31688850e52) (w 0x220c60482ba87ab 0x10024b9c3d5031e 0xb2c39483470716 0xb5475282f48717)) (q (w 0xe2c42789990d52 0x3f2c2fe81eb0826 0x25cc31685f5195a 0x63c0d586b30a0a) (w 0xf5415d82491246 0xe2c60488648717 0xf5415d8923031e 0x25a45fd88648717))) (q (q (w 0x78c176874f1ce6 0x1acc1ea838b027e 0x1eb44a241e38576 0x35fc46d859d123a) (w 0x2fc42d858f05aa 0x78c12481b11196 0xe2c410880c8717 0x6c415d88cb10e2)) (q (w 0x234a1c5c24903c6 0x216416a84fb0dea 0x7ac5be8d6689f7 0x13ec44e862d195a) (w 0x278a27dc2bb0d66 0x16741d48423079a 0x2f5c6d585550bbe 0x3dd403c82cd0ca6)))) (q (q (q (w 0x13ec3f1858f01ee 0xaec2e68505031e 0x9240f181b30356 0x2a1c3ff44fb8716) (w 0x13ec71e8b6f102a 0xaec0f181b10716 0xb2c44141e38492 0x3e140958ad71c72)) (q (w 0x92619f89350432 0x63c1fc83f11119 0xf5442385050492 0x63a124c2bb03c6) (w 0x9241c5d001186a 0x78c15d850507aa 0xf562ce85708493 0x232c19f858f0f05))) (q (q (w 0xf521fcc2bb03c6 0x20321eac59d17a6 0x236c1ea84fb8362 0x2fc37283f91672) (w 0x234a124c8cb0492 0x78c124884707e2 0x1414124838b0576 0x259a0f1c1e30576)) (q (w 0x73441b42498e4e 0xe2e0e585ec8577 0xcca1eac4d914a1 0x3ac7ee43f1826e) (w 0x15562698c6c87f3 0x1c9c2c08cdf1fa9 0xa7e16b829e8ae3 0x210c46085711195))))) (q (q (q (q (w 0x17421845df83c6 0x22fa329c60b0c1a 0x1f9c2ef46f583c6 0x1bd23c1c6f50e9f) (w 0x367a124c7830492 0x11ec37f46f58416 0xfc611183f088f7 0x86419b86c51cb5)) (q (w 0x1f9e05a89568f07 0x26ba410c1e3107d 0x63c4dc895904b6 0x9242fa8fcb03c6) (w 0x92441090010bbe 0xe8c3a741e38bbe 0x78c2c08d7b03c6 0x1cec3bd41e38492))) (q (q (w 0x6cc62b4249855e 0x212c1d888348bbf 0x20862a785928e9f 0x6340c184750bc6) (w 0x96413045e38162 0x1b7436f8c190c16 0x19145918e7d0d2e 0x21121e4c3c90e46)) (q (w 0x238446a88cd1686 0x3ae4194484790e6 0x248e2b39072913b 0x251626b852b0a3d) (w 0x259e42e8941110d 0x4bc19482191089 0x3ae42508c8e92e7 0xca42ca852912e6)))) (q (q (q (w 0x4bc363832d0d42 0x187c51987031ae6 0x25ce43989890c36 0x22a24c4c59517a5) (w 0x266606880dd1652 0x17d421486470c29 0x211446a88cd0432 0x191c59746158d8e)) (q (w 0x26e63968d14935f 0x18564398615116d 0x26f61d48a951089 0x16941dc878f0f6d) (w 0x113c1268251089a 0x187c30c8941049b 0x217409d89bc8f6f 0x186c49c89310f6e))) (q (q (w 0x211c43988b70d8e 0x14a23dbc5cd11ba 0x4d426f89750866 0xcdc16f88190d8e) (w 0x84417f832a9413 0x2d340f289dd0052 0xcdc40c8a090f6a 0x211435a82df0d8e)) (q (w 0x103c01f811c83cb 0xf8c2788147029a 0x1a0c17b84cf0ade 0x1b9430e844905a6) (w 0x16943d887a7049a 0x113c30d861f0e0e 0x2ba44548d73089a 0x1aa436389990276)))))) (q (q (q (q (q (w 0x18543db81e510ba 0x211c4b98703101e 0x7962e68873116e 0xccc126c21911a9) (w 0x1c1c1d4884503ca 0x1b1c30d861f0276 0x262443988b7108e 0x400446a41e5908e)) (q (w 0x24e217fc8cd108a 0xbfc46e813b137a 0xbfe45b86c70c36 0x23742c78a2711a9) (w 0x221c29189410a72 0x35f46f2868d0d42 0xea43638619049a 0x165430d861f0e0e))) (q (q (w 0x21143818d730276 0x25cc0f282ff10ba 0x7964398847116e 0x255a126c6291281) (w 0x17a217fc7371cfe 0x17a21f1c5af0ae6 0x1a224c5b919da 0x1cb45ce444d8046)) (q (w 0x1294026809a889f 0x1360a981a5128e 0x8922b7c6871ed5 0x1856306860b00ba) (w 0x1e9e347869515cd 0x21fa3d8c5751a49 0x300a3dbc87d03c6 0x211e2ba81c113ce)))) (q (q (q (w 0x211a4b9cc8b1149 0x14c44b946638cc6 0x1ec42ba86d90cc6 0x49c1eb90888cc7) (w 0x6943458dca908f 0x211c0b686d90ab6 0x211e2ba81c7024e 0x27b437d868b149d)) (q (w 0xd424b9c5750db2 0xcb4108829d1d02 0x14d24c4c3d70666 0x26c24ccc4e50276) (w 0x1a8452749b18db2 0x25cc4cc89b11312 0x15d43d88663108e 0x1a4c52746638db2))) (q (q (w 0x198e2ba86d90cc6 0x1bf2423c05d0665 0x198a4b9c6350736 0x2152331c72b0b56) (w 0x3aa24c4c853017e 0x2fc45949998d0a 0x15d41ce86fb0d62 0x229439586630db2)) (q (w 0xe7463586fb0d62 0x198e39586d90aea 0x2d144d8c1e31075 0x78c45349bd8e56) (w 0x26f60e689bc9413 0x20f4395852b083d 0x353220fc9bd1076 0x2a3c2d889451c6e))))) (q (q (q (q (w 0x1b1c26b852b19d2 0x20ec3958663107a 0x107e7b489bd083e 0x107c05f8f691079) (w 0x198e7b48840883f 0x107c1df813b11ad 0xe7476f863b03b2 0xbc04543bf8e56)) (q (w 0x198a017c189030e 0x36821dfc589077e 0x10ca20fcc1d017e 0x17aa331c495002a) (w 0x14bc0ef85890b6a 0x16ac3d848d78e56 0x1a9c35488528f63 0x19e633c8eb4937b))) (q (q (w 0x19de37886770de5 0x1bc638c86610e25 0x36c21eac57b07a9 0x1432513c6510852) (w 0x51a519c931201a 0x1dca571c14b003a 0x246259ccbbd177e 0x174776439b8736)) (q (w 0xcf47d74b459b66 0x1b245bf8522969b 0x4625bec68f0d32 0x18a433b41199a02) (w 0x2e162b0845096ff 0x13b401f802113b5 0x276e0a3814d09e2 0x2e4635d81031979)))) (q (q (q (w 0x137c1738135019d 0xb6c020879697af 0xc5c18d8ae30296 0x147a3cbcb6518e2) (w 0x390a5fdc405080e 0x2fc4344c038b46 0x26041844c0990d6 0x1f2a61ac2ed06e2)) (q (w 0x95410f87a50546 0x76455b83fa8f4b 0x113e0e6844e9877 0x7ac33e824d0c01) (w 0x9361bd82f305ee 0x8fc639807715ad 0x315e49a833f0432 0x31ae05f81e31145))) (q (q (w 0x3c72636c6a51ab1 0x2622646c5c30b7a 0x2d424c4c85503c6 0x14f42864b518c5a) (w 0x11c47214cbd89a2 0x248649085a499bf 0x2bca47dc3b111f5 0x32a2676c6d70e36)) (q (w 0x37c0054ca986f6 0x3822005c2d501ae 0x6a435f84a1094e 0x338606b8ce09a03) (w 0x68a68ac4cf09d9 0x14862908c830942 0x2ffa692c4250a25 0x1a945224bff876a))))))) (q (q (q (q (q (q (w 0x16cc5744a458ace 0x356623a85ea9a9b 0x35e26b3c5730bd5 0x160c5c84d798276) (w 0x13442d089f69723 0x374069856d0e7a 0x10c23d5c7ab01b2 0xdc483949f7a092)) (q (w 0x2c2e09d8b0a9b57 0x268e29781291345 0x14a2704c5c70a51 0x15748394e17921e) (w 0x101c2028e169c73 0x36c39e4e178a0a 0x1adc27f4e3d81aa 0x24455b4e5b8a56))) (q (q (w 0x3a0e29584f89cfb 0x15a42b0859b12b5 0x2d2433e90729d0b 0x3a2e2988ee09693) (w 0x3462698c6bb1a61 0x24146d84e8f8b56 0x191434b86dd0dbe 0x1442482c72119ce)) (q (w 0x1aec6524db18cf6 0x17d48088610994b 0x1a5c23c847a9d3b 0x3d46c9447b8d12) (w 0x1c403b87d49b27 0x3aa606987349d4b 0x176c14483ab1d09 0x3a161f583e70bba)))) (q (q (q (w 0x3ad679290310f59 0x26ba75cc56711c9 0x18bc2fe49af8852 0x58c1fc815e9d83) (w 0xac0b243f9a026 0xfe60e383f901f6 0x144a761c57b171d 0xb546364ee18b36)) (q (w 0x982774c8791dcf 0xbca5f5cbeb05ca 0x29de1bd8f4314ee 0x236c2fa8e4f1095) (w 0x212c0fd87d29ddf 0x40c4574eef9dde 0x2e3c21587f89de7 0x3bc2c6857b0fa6))) (q (q (w 0x154c5c744f589ea 0x17e4209842b0d46 0x135c27c8d190ff2 0x35f277ac6c70d6e) (w 0x4f402e8f0596e2 0x2c94782405d90f2 0xd4102827104f2 0x7ac4a68879027a)) (q (w 0x2062102c86301a2 0x1fdc0ea82050676 0x174294859518fa 0x3bd429588c900bb) (w 0x223407787d3027a 0x1b1c01a84d706f6 0x3440f5894d10f2 0x1b1c02e420590c6))))) (q (q (q (q (w 0x7ac4a68879027a 0x309202ec86301a2 0x1cdc3b982850c5a 0x534425806903ea) (w 0x17444681b1139a 0xf477a852b1192 0x1adc26b88e10fa6 0x81447282d705b2)) (q (w 0xd44a6887909ea 0xbcc35482f905a6 0x20540f580d110c6 0x3dc4578ef301de) (w 0x12745bb405d915e 0x135c63285250a92 0x26bc5bb42058d86 0x81406386a30a9a))) (q (q (w 0x135c46d8eef0d86 0x13f42fc80390d6e 0x1adc02e84d709fe 0xba45104279915e) (w 0x2c043058a3115b2 0x1a6c06744f58d86 0x2bc40b8c9b702e2 0x7d427a85150852)) (q (w 0x13cc46d8eef1096 0x1adc26b85f90826 0x1496457827900ba 0x18bc27a84291d85) (w 0x17d477b884b04f6 0x9ee35b88db1dde 0x13d603280450295 0x17435b827b17c1)))) (q (q (q (w 0x184202ec8af0a4a 0x7e46f0886312ca 0x17428c851b0212 0x9ee46d85f504f2) (w 0x17d4292d05718c5 0x146446d827b0276 0x17613c805d0a36 0x9e62c6857b0021)) (q (w 0x40a202ec05d11a5 0x9a41f5427b8afe 0x194535451b84de 0x23942c7818c8bf3) (w 0x8241b8837f0062 0x39cc4b181bf13be 0x4084131888d03d6 0x21ea4dbc3170632))) (q (q (w 0x7ec4254a6b8bea 0x60a56cc8d314ce 0xfda062c0bd018a 0xc4416581bf16e2) (w 0x3e8455b4af18676 0x212c19d8af104ee 0xac449e4ad995b2 0x51c0d583f70206)) (q (w 0x2a0a578c3410d76 0x2bc4068893d0562 0x21e402e88bd0226 0x22bc1a086bb15b2) (w 0x24f61ca81f11232 0x2e7a541c3270ce5 0x396418c89df051a 0x238449e886305aa)))))) (q (q (q (q (q (w 0x78c47286a503d6 0x22f408983e1115e 0x212c56c887900ba 0x14f42128c78927b) (w 0x7e446945118a22 0x24f44468ee710c6 0x22f445781e311ca 0x2b6642581eb00ba)) (q (w 0x39b46188f2501c9 0x1d1c3b38f870002 0xeac18c8f090ede 0x3960898317075e) (w 0x1df40888063055d 0xa243bb876f0e7a 0x23fa031c3eb07ce 0x1a040d881410a22))) (q (q (w 0xf9c14483bc8a23 0x11c4288851b07d6 0xdec16b82f31e86 0x234c42581f910c6) (w 0x239435281eb11c2 0x17445e88af03c6 0x144656c893d111a 0x1aec0818d971095)) (q (w 0x1bb44a0837110c6 0x2394352867d0a22 0x17445e88af03c6 0x2b6443c893d111a) (w 0x250c5338dee8a23 0xb7c425833703ee 0x7ac2888c6d10c6 0x223445781e311ca)))) (q (q (q (w 0x21e402e88bd127a 0x14c41fc451195b2 0x122c286493d9192 0x1e44254a678912) (w 0x21e41d4899895b3 0xdec7738a7707ce 0x1a9426d8e0110c6 0x15742ca8dfc94ef)) (q (w 0x232425b85dd0bb6 0x1f4c53b853102b2 0x212c11b822f00e2 0x7ac0158ad90fee) (w 0x56645e81e311ca 0x165453bc1bb1bf9 0x12dc2ee85db0aba 0x218c77389c095b3))) (q (q (w 0x160c0e9891f02ba 0x239456c88c90a62 0x136c07b88bd03c6 0x218a48fc15903d6) (w 0x3f1c68883451dd2 0x7ac48f87d30376 0x3dc45e81e311ca 0xaac3c082f2923f)) (q (w 0xfac16b82d9055a 0x7dc431837b18da 0x7ac470891f0036 0x78c288881511ca) (w 0xab6457805d117a 0x56a3c0c1fb11a5 0x247e43c89c1067e 0x218c1a2901302b5))))) (q (q (q (q (w 0x247c0f188e51dce 0x1fdc0e78781123f 0x3dc45e81eb055a 0x174288881502b2) (w 0x247a0acc84b115e 0xab607b81ab03d6 0xd8e0c283630319 0xab401881f703e6)) (q (w 0x3dc0d583e103c6 0x1fdc0188c32855b 0x23245c781b3123e 0xab42c1858d0af6) (w 0xc607b81ab03d6 0x1e43fb81b31279 0x5644258031046e 0x205402e88bd115e))) (q (q (w 0xd1c1fc40318a22 0xc444688af0a62 0x277a0acc511102a 0x49c43c82d5136e) (w 0x2384084901303f6 0x218c07b86a503d6 0x22f40f188e517ba 0xdc424042ad911a)) (q (w 0x5a443c88ed13be 0x1c43e981eb1bca 0xab45b9815b045e 0x2f7443180f703a2) (w 0x2394352834702b2 0x22bc02e88bd03c6 0xc44468511102a 0xb8462a40319096)))) (q (q (q (w 0xd0c1ca88f307ee 0x2d447fe8ef680bb 0x16ac6b641598d62 0x102c12688d2845f) (w 0xab606e86af12ee 0xfe61a082cb0475 0x3a2a240c57b09f9 0x16d4722451181ee)) (q (w 0x13f40168b3a8f03 0x160c2888c9f02ca 0x1c845e3491f83a6 0x159c44b85dc927b) (w 0x26de3178674912f 0x152424b84751e39 0x15744c084fc892f 0x104c68b49c189ca))) (q (q (w 0x2bc6079815c95b3 0x2c9609681231071 0x3c7259dc2a304c1 0x12f478e4b718afa) (w 0x31a25cfc673155a 0x3c74619c0830986 0x193e5cf81bd0c9e 0x257232ccc070cb1)) (q (w 0x4cc5fd495d8986 0x3c725cfcc650272 0x1ec456388df2052 0x12e425f8f1c91bf) (w 0x19cc13f8b3a98c7 0x3b3259dc3610cea 0x10bc3fc4c658942 0x31e655b83fc8ff3)))))))) (q (q (q (q (q (q (w 0x345e1da83b70701 0x108423e802d0161 0x192450e441b8836 0x69a210cab70732) (w 0x2adc327809102da 0x193e16781c91852 0x193e32781af0fc1 0x2ada6cbc4c31e39)) (q (w 0x6fc6f0cac30572 0xdb43714de59426 0xae45968cfc8dc7 0x33f617480ce965b) (w 0x30429185530d45 0x31c35140c1817a 0x13f427f854d040a 0x1b0c35b84d70182))) (q (q (w 0x1b0c4d740c18bea 0x8163178ef6818f 0x31c78e855396ee 0x393c4cb88390182) (w 0x1adc42d85f51066 0x16fc0b840c190b2 0x135c27b84f316ee 0x1574077850082e3)) (q (w 0x18a435286cb0dd6 0x1adc77c85fd10c2 0x4cc06384d702e2 0x20cc72789971072) (w 0x30442c885b0bea 0x5c652189588183 0x3c840b880c110c5 0x20cc72789971072)))) (q (q (q (w 0x216436185f50d6e 0x241a060c4d710b6 0x355c2194171991a 0x1b1c2944433974a) (w 0x19439b49078276 0xe4475549af80d2 0x1cc053806d1072 0x2cba053c4970146)) (q (w 0x125442d88590d86 0x324a521c9890932 0x5644194b2f8d8e 0x2e9642d88590c5a) (w 0x2dc250ac55d1429 0x692521c4751486 0x35b25b8c13b037e 0x285442b4c8d8a72))) (q (q (w 0xfdc73e81a6942b 0xb241e3833b1927 0x1b0c0fd8b9e9bfb 0x14e442d88590506) (w 0x218c2ce866510aa 0x24641e783ed0102 0xb2442b83891926 0x18a4320866c8713)) (q (w 0xfbc43189ff1272 0x406a1f7c3a9079e 0xd4276823d0d02 0x3140c1810701a2) (w 0x28c0488109156e 0xfbc0d381a50142 0xb246fe884d0712 0x1f840d8884f0bae))))) (q (q (q (q (w 0x28540d587fd035e 0x125c23a85930a9e 0x157425588530d4a 0x20cc42b8a4310c2) (w 0x21645a188328147 0x191453f40c590b6 0x14340a188ea8713 0x2dcc49a8ad68287)) (q (w 0x10bc0e78833130a 0x4bc29484c710b6 0x218c76288550d8e 0x15742558311018a) (w 0x31623a8857092e 0x39c06782e904c1 0xfbe20e88391e46 0xfbc0798dab0bc5))) (q (q (w 0x23436188331ada 0x216405380a1014a 0xa8436584c710b6 0x125c2a781a50346) (w 0x6ec76288550252 0x215c2ae88610956 0x11d42c9845d0a96 0x178a050ca430146)) (q (w 0x41cc079807d06e2 0x42433e817107de 0x82c10a831b062a 0x2d141d488330cd2) (w 0x1bc40e78ce71dda 0x131c42d8859014e 0x218424b855d0d7e 0x28c062884d0a9e)))) (q (q (q (w 0x164c22e854d0a96 0x2844318a4308ea 0x36cc5a284308147 0x29e42d8859014b) (w 0x117405088630146 0x28652184750b26 0x284051c57718c5 0x6fc1e081a68143)) (q (w 0x279441c884f02d2 0x183c71f87e10436 0x126424a849b097a 0x125c2ae84ab1e3a) (w 0x3c84051885708ea 0x20cc4cb85f50d6e 0x31642c885b0142 0x11740538ec510c5))) (q (q (w 0x215c2ae84ab018a 0x28406088550146 0xc5c3b38f868143 0x1c8c67340a38632) (w 0x31604681a2814f 0x1bea0b8c3b11a2d 0xfa2150c6ff0cb6 0x4cc41c43ef8366)) (q (w 0x15363948b2c892f 0x3c722f1cb7b10c5 0x1afc5da46658126 0x1bc632585c30cd3) (w 0x1c2250ac40d14c1 0x1b44c14a439b06 0x2c2e0de8b0a94c3 0x2cb62cf84ad0bad)))))) (q (q (q (q (q (w 0x216a5a1c0751715 0x17d47274b8b8436 0x1c45c58e14976b 0x2842f54b8b868e) (w 0x36c74d4d178bde 0x150c05b8d409adb 0x350635f8c268a87 0x171c09c83cf16f1)) (q (w 0x2de60d581af0fc2 0x3202677c42f19dd 0x20448c4c818362 0xcba6c1c0a90352) (w 0x36ae36382e7026a 0x345a598c0fb1661 0x148a6fec5b30e4a 0x4044b64e158d86))) (q (q (w 0x38fe2bf8f1c92db 0x2d6a24bc139092d 0xdf41dc417582ea 0x24c414986d312b6) (w 0x1e643c686cb0e12 0x1e36396827a8da7 0x3c72527c57b149d 0x68a5adc5ab0b62)) (q (w 0x23456d805f1ebe 0x40ba02fc1bd0272 0x6bc6944e458af6 0x64c6348ab69a53) (w 0x25b60e4896d0106 0x20c4b6808d0159 0x25b62ae82cf0392 0x28d2727c6a51d79)))) (q (q (q (w 0x28d615b82c3156e 0x39b635b841917c1 0x2f7a739c9af0295 0x99c3cb4bdf8e46) (w 0x319e38d8c669cfb 0x1c4c6e582a313b1 0x1acc38d8dcb8dae 0x34ce09c8d329d17)) (q (w 0x1c6271fc5731c7d 0x3f2a28ac5150a2e 0x11f420e45178bea 0x36475440338066) (w 0xd84139897a88fb 0x36400f894c92f7 0xf0445c4e9b9502 0xcca161c1bd0586))) (q (q (w 0x86447a860f18f6 0x2aa40d043c18d8a 0x22e6172816b0666 0x3146218849d18a1) (w 0x1fe20a807f0909 0x1d02242c4e11395 0xc8616f83090642 0x1ae42fa81ff1fc5)) (q (w 0x93c151833289c3 0x21ea151c6c5043e 0x137c00985f516da 0xd8418e83088e83) (w 0xbf47f149cb85be 0x1ae42fa836f1632 0x137c26d8699001e 0x1d04306400f8192))))) (q (q (q (q (w 0x1b14061800f1396 0x10c2007c6b90bea 0x1834199849f026a 0x1a8c1b4801310f6) (w 0x1b142fa82df001e 0xc046f940138d72 0xc8407880bd1632 0xdb41b283690026)) (q (w 0x17d4362800f0d46 0xc32007c6b905be 0x7fc2ff827f01da 0xb7c2fa821f04c2) (w 0x3c7a009c00f0d72 0xa8c19782610602 0x3c35c82df017a 0x4e36285f50026))) (q (q (w 0x7fc2ff827f0619 0x4c415140c38d72 0x3c00980c304c2 0x2c3a007c2df0bea) (w 0x4e35c82031be6 0xc3413084e31635 0x10c46f9863108ba 0x1ae400682030bfe)) (q (w 0xa847ed85fc8193 0xa8c4ee862d20ca 0x88c43d860d00b6 0x37ec35c82df0d8a) (w 0xd3c3ea42a18bea 0xcdc00782a10f7a 0x207c0848fd28543 0x4c3de87d50fa6)))) (q (w 0xf1c19a8d051632 0xbf600782df0bea 0x1f543e98e11103d 0x4c80a86110446) (w 0x3c16f85f50d8a 0x603 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,3910970977696532963332),(4,140204712976574),(5,212951378718396210410770571270),(7,1040457420286369939),(8,119860593524869),(9,69219342056123125189722245),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(23,66498447197157976790220944),(24,139649050722388),(25,14228693133),(38,537323407446474332455985873033),(46,9002880407164096348313),(47,67103315980369258987192455),(49,17614035674735994145716470661859393540),(63,71334740884036637108084869),(80,121510062096436),(81,1765441293854621702),(82,1148544913942167758),(83,1148555359436914881),(93,391843405895991315),(95,16979255381),(96,118211795648564),(97,8449626698792509481108),(98,8191075029339883053191),(99,127008962699471),(100,334875902785937264107325202725779488784517),(101,990910129817165977),(114,2150150844943753257469606157975577),(134,1842020078028251140),(140,28412966872728175315566596),(142,3173083187703512612868),(161,232759024658543935502294384661),(172,76473265994285508441243817),(179,391843407707971604),(184,38387305766268418042265644),(185,9224371956933029675195),(186,968376736168444051),(191,549712177088217122676359151752),(199,1139537711398584407),(201,1004423675800354956),(204,571983915489803958286568579094),(237,8522967772538641825847),(238,8301827550826086908040),(241,16980287575),(242,7181353014),(243,990910129817288885),(244,140200686092433),(247,160531650748420),(258,1099005318041018564),(259,604183654732200676539210301577),(263,161631296610310),(275,77077507516117049700319382),(279,9076811514592278274198),(290,1148544913740587177),(292,3910970979345934680080),(294,69218234859628143854395412),(295,1071983720276615343),(297,1806001728584532012),(299,1108012515215138985),(300,9445804942310728138925),(302,423386199433338905),(303,391851654649405465),(304,12483674284),(314,8191286718314249896081),(316,121510330744965),(317,9445746394417000456352),(335,4279937391515544993798),(336,5132021627240921797211564021293188),(337,8523427186985741443222),(338,9076838540038198648975),(342,628911625732368918796334178329),(349,123706333732928),(351,102266461036689),(353,869292044929081486),(373,8707709976289488437393),(377,32988905898004),(381,1153060608197492924),(382,5152304036844942411539028796432565),(383,2535563671855190409825249164050436),(384,345765270895278229383804673659480044445806),(385,77379701933416271383363732),(386,846777897163456660),(391,101167217877125),(393,38388006882171852031696951),(399,8523256050199297187976),(403,8781690634858510205062),(404,855785096552431766),(408,9076653869361651949718),(433,623988277804270929959900577932),(437,140200014946457),(439,41543324348218522390642658449754120375),(448,32038895677780574549164076),(449,37480611406061045989883948),(450,37480611392548597437677612),(451,1031430430090764457),(452,1148555359436914871),(453,9445746397716005126289),(456,810732055700734004),(461,139101174489277),(478,38085074311363111413989420),(479,139103321989303),(480,8781690633207967834281),(481,4685896380919645937668),(482,9445872497403442348204),(484,1148553160413421751),(486,69825297276990),(488,12819292332),(490,17114554581),(495,1139534415213011140),(497,8302021240249244057760),(503,436884902143983633),(504,9076838520244908998791),(508,869294245227577508),(513,108311694327940),(514,109411205955716),(515,116008275722372),(516,124804368744580),(525,68916594074378152009007249),(526,116561924366468),(527,9335034403677772824780),(528,77380550654806287996919984),(536,117661570228358),(537,631423777459952433327488295118),(538,571985728915503451014106456151),(540,38386973832974677137629204),(541,9445881522747726225598),(548,68010194893606654997430422),(550,3910970977696532963349),(551,123708011634857),(552,1837526928123871308),(554,112709740839044),(556,69820151979125755559075862),(557,113809252466820),(559,572025878461669447),(560,120406322233476),(561,3342435),(564,53332622811168),(571,1099004218328096973),(573,1139535514053419196),(574,1769943792292634630),(576,9002997515050207035540),(578,74357940935341589365407891),(587,968372886065676340),(593,124809201172684),(596,77078319199902630703136940),(605,77379554490089513927573649),(608,1013429776952729733),(618,14351972260597132320786),(624,8523427202928861356164),(625,981902380739747986),(627,1031425482020004013),(632,50583239688212),(634,21442624430087),(637,1035911483689017377),(641,34088551882774),(645,609136323132846051200046915634),(648,123709353918617),(650,77078245444445487419154622),(651,1139537714687090857),(653,59927746158624),(656,549710667369788644338594611334),(658,74357461319984127709347991),(659,1035932930072174726),(671,53332421533776),(672,9002839869819178000537),(673,262472003489934794403223273493),(674,522450546083667988),(675,572007736318550042),(678,139103590424753),(681,73752998423698609201070285),(682,51682885181459),(683,887255859863134228),(695,134702926627003),(696,1139536614907355305),(723,2150173131189928839054456491794476),(724,7121289990348714901657),(741,628941247698974383220416757902),(751,53332622712849),(752,123709488275664),(753,9335020881331870482484),(754,4021867631414518071340),(761,3186787),(763,626473226745166383067178696836),(764,30238717452295),(765,139102516609205),(768,129757741613220),(770,4645206653715735392532303786188850),(771,131401304367238),(775,130857387475110),(777,1031423831812808851),(778,74357719596934550942761128),(779,572025877991931983),(784,140202833838225),(785,76473081297118850762317849),(786,68725584339004),(787,247715573369307155),(789,200118431744044),(799,1135037413527748780),(801,201218077605934),(807,5192846562249951707227681580130329),(809,9076870067985174937806),(811,1148555360443424943),(812,628945781760990156851004973196),(817,1035947775090065607),(818,8043699249427126542388),(819,287227478770277146952586117126),(820,1148557009174118615),(827,68726725247036),(828,68726725247027),(873,2576175536713586101950408737398838),(874,15053110685878018850874),(881,628949711360505988119847649435),(883,855784545856987271),(888,140204712845519),(890,752152820656300054),(892,8522967767039405907993),(894,1153060608667254972),(896,382838957366747161),(906,1153061708313116862),(907,604183656060510370532804591776),(911,609136323133165828765366542398),(920,213856219611140),(921,999903581619536019),(922,216055242866692),(923,218254266122244),(924,4612100396326712680468),(925,1751958533056086060),(926,222652312633348),(927,224851335888900),(930,3252501),(931,3318037),(932,3350805),(934,3252503),(935,1144014372185055295),(936,3350807),(937,8522967767039607234585),(940,3318049),(941,3350817),(943,3219749),(944,3252517),(946,3186983),(948,3252519),(949,207187024543793156),(950,3350823),(951,1769972931565568044),(952,1751958535203831884),(953,1783483730447679532),(954,1769972933713313868),(955,1819512527466643500),(956,1842030525603495980),(960,68010047315149913253265540),(961,1040435979809628329),(962,3187007),(966,8302007727800557510816),(967,3350847),(968,283748218209091588),(970,3252549),(971,262462935660713343313596588054),(972,1824016129241759820),(973,1783483732595425356),(974,14647120165776485146642),(975,14757823148216879308818),(976,3252323),(977,3309667),(978,1040432681274695830),(979,135802438254779),(981,8214690355266556165292223898001429),(982,51682885427219),(983,3318111),(984,9445872500154771898583),(985,1139531663681945745),(986,80273342496875),(987,1139528366354497600),(988,92368775725188),(989,125354124558468),(990,954843394345042004),(991,864771401797632064),(997,8781690611767021191318),(998,1134987379439861884),(1001,1143994578694602878),(1002,963850593599782998),(1003,819735405523927094),(1004,126453636186244),(1006,1153060608197230779),(1011,3099161103420054618116),(1017,14295687315),(1020,8523368657785120546951),(1025,684627416702812184),(1032,563013732343963701),(1035,9335178524913699397813),(1036,7932928714643804070023),(1037,1040449722765156487),(1038,1837528577726980174),(1039,1008886589873487968),(1040,9298167940976408625307),(1041,1026939476591943827),(1042,6752269527285920596103),(1043,32989040254996),(1044,1148556458747240655),(1045,1153027619761332384),(1046,382843355748802580),(1047,563000536661000252),(1048,69822218352253975059423317),(1052,810728206269186100),(1059,74356280566225577106915463),(1064,7084373967159050666048),(1071,563013732343971899),(1075,887309742174822532),(1082,8275510352419109034702929115332640),(1085,1040455772025577638),(1092,572024230267854903),(1095,1040455772025577641),(1096,1153052361860325581),(1097,9408852910117267865652),(1098,572008835561209860),(1099,563003285440143392),(1100,8449437547607555735699),(1101,9408668240540568223894),(1102,69520835582720337681768598),(1103,1787980734951243780),(1109,4280036484999119290388),(1116,609128766018722270408866971792),(1122,6789226075724599967870),(1127,140204243140801),(1131,1139534415212847257),(1135,633901772974213054942042914868),(1137,51683154124822),(1139,846777897163497605),(1140,69827377741886),(1141,51682885672982),(1142,779213455983067284),(1143,140204712845493),(1144,108313439240333),(1145,1098984424098644121),(1146,130857387319462),(1147,391843406298685460),(1148,7859141737249454235781),(1149,572017630178107414),(1150,1013432525396541492),(1151,51682885394454),(1152,9335151503315935174840),(1153,9371810785588281720979),(1154,1148544913673797801),(1155,999917328870719671),(1156,140202162692249),(1157,572025879938170940),(1158,846776246486589580),(1159,84122774044758),(1160,130304208502836),(1161,130306355986516),(1162,1134995625105686592),(1163,101715093749812),(1164,12953575596),(1165,7969862735735947444360),(1166,423386197420032007),(1167,73752777004220178804973716),(1168,32040076422541273759072332),(1169,563017030140862524),(1170,77380587606841782139625640),(1171,1153061707843354796),(1172,1148519072331612310),(1173,139103590695108),(1174,101715093749814),(1175,101709120978968),(1176,69827377872990),(1177,382836208453320729),(1178,1040432130579177619),(1179,101716972797976),(1180,69827377872958),(1181,29319845718424221232062489),(1182,1148544913673683120),(1183,572024229194113079),(1184,563017030878896181),(1185,959367887847833774),(1186,9076811516241478590662),(1187,855768601864618126),(1188,828746454143238280),(1189,106115355779241),(1190,30240126828564),(1191,69825095983126),(1192,7121258448107148050568),(1193,999883789940473998),(1194,105015239254048),(1195,3099161102320341663748),(1196,9408879933363091505321),(1197,32039854985043497118449708),(1198,1153060606586519697),(1199,1098981675520925843),(1200,119860593524904),(1201,106115020169364),(1202,91812912341014),(1203,7084360440965059412075),(1204,8522967772538641768473),(1205,9445881489759491457177),(1206,4523504766942764730861975925137460),(1207,571993285661066193087746924678),(1208,9408695262688423854230),(1209,1153060607593291949),(1210,1040432131384615062),(1211,47834460618772),(1212,69823362217051072580911273),(1213,12819341489),(1214,8412706195644597207193),(1215,963872035351216180),(1216,84122639433780),(1217,7674566190327542120583),(1218,101715093667892),(1219,105015844151461),(1220,139102583685172),(1221,9372085527155850346583),(1222,571992890495336480),(1223,945853788350218387),(1224,945856537129287827),(1225,990909028627644563),(1226,1071983718196240553),(1227,1040457422299537541),(1228,1103486374659940518),(1229,140200551833772),(1230,9297843613625530097688),(1231,6641553030194527731764),(1232,88520954478656),(1233,123709488152729),(1234,69825498669118),(1235,1153060608801546448),(1236,65289927187904617560219783),(1237,1139534415481462938),(1238,9408663735840623763606),(1239,218254735982601),(1240,139099495915604),(1241,999919524538138766),(1242,7121204408760111628423),(1243,1153047412648550576),(1244,1013431976714698945),(1245,8523220012053610373207),(1246,14228553845),(1247,7932928714643804045462),(1248,73752444949314401802625076),(1249,9445872482560236716185),(1250,88515048603696),(1251,571992890495352870),(1252,7969822190145161461893),(1254,292763115857379348),(1255,1652879343401680972),(1256,4095654615407280095278),(1257,522446696249196563),(1258,959364587232329875),(1259,1148544910854791321),(1260,9445881522749001547998),(1261,2353021985120352418747715929972756),(1262,139100905971886),(1263,522450545815232548),(1264,851249057237991532),(1265,572010484829143110),(1266,436899746759057425),(1267,16980336855),(1268,1139536614974398628),(1269,34088551882790),(1270,16980091054),(1271,628940642424331268322118254734),(1272,74357940746170613403664532),(1273,75566866777478066511241399),(1274,74357940935341591244529847),(1275,77379554481079015601078406),(1276,15089828512194930057237),(1277,1139511873076895877),(1278,51682885673030),(1279,69827377856604),(1280,571992890495377446),(1281,1153027619828457632),(1282,1013422079700615318),(1283,140753461969069),(1284,139103656665172),(1285,833265998501306502),(1286,140204578291884),(1287,562985691106377760),(1288,4685909891719534927897),(1289,140750441873584),(1290,522470888793849933),(1291,1067421839351775324),(1292,414377898519330836),(1293,139100503318681),(1294,9445868003702573760684),(1295,1148539963320828054),(1296,74357940935341591244529842),(1297,4685909891720541552693),(1298,130855843790957),(1299,1148544913740849359),(1300,4612235521359776161861),(1301,5172633490890096238072543470485671),(1302,81919790981188),(1303,9002857885867559002276),(1304,1040433780048076967),(1305,69821590973803184872153170),(1306,8117436684477802881164),(1307,62871226962398830050476096),(1308,53332488495121),(1309,37178748890543561690587156),(1310,58035080926042198874169369),(1311,4612122914324849532953),(1312,75566940623001156505264275),(1313,1648387290794016846),(1314,563009333559468052),(1315,106115557138606),(1316,12685058222),(1317,1148555359436914878),(1318,139103322087600),(1319,1126021967331893458),(1320,140202498285778),(1321,9002839869819446468756),(1322,382835108740366361),(1323,8117414157133347430533),(1324,92368640614409),(1325,84122774044726),(1326,887291047993581650),(1327,1130530511204114494),(1328,7674566194725924208775),(1329,572010484829167686),(1330,517521505343009488080813162638),(1331,47834259398735),(1332,116562259910788),(1333,1040457421293019302),(1334,7121298999747529801873),(1335,4095654608808867905580),(1336,8523287566048020906046),(1337,1153060605781205159),(1338,30240126844950),(1339,122060555886739),(1340,391843405627465735),(1341,1031448573777313925),(1342,47833453846550),(1343,1148555359906676919),(1344,238708374114467845),(1345,77380034145971123476807814),(1346,9076770979996205498463),(1347,8522967772538641850423),(1348,7674638263316085088398),(1349,8117414164280642797701),(1350,7674624745369370738828),(1351,633901773121827541580049457358),(1352,9003002017000365522965),(1353,1144031964371361887),(1354,9076653868811761819798),(1355,1148553160883421371),(1356,1040437078246555702),(1357,936832844864536709),(1358,6789122479188067024919),(1359,7674606730971398152334),(1360,139102651064473),(1361,990912327162527892),(1362,999917329071923353),(1363,38085074455495893823635532),(1364,113260906021007),(1365,9002984003701568995476),(1366,140753461944496),(1367,7674633757517434462344),(1368,8117414164280642797713),(1369,77077544414117043620905126),(1370,15053020599040051159118),(1371,12953559214),(1372,9445881521099733999806),(1373,9003042556540749717573),(1374,9076694401758298259591),(1375,436884902009765913),(1376,604180027954741832651149353093),(1377,1153027620096901280),(1378,9445746394417134698656),(1379,9445746394417134690464),(1380,9445746396066469306528),(1381,9076870067985174544455),(1382,77380587606836832525320352),(1383,105011884302430),(1384,7969822190145161576581),(1385,1139511872942538905),(1386,63777626210742464689619076),(1387,8523220013704153186436),(1388,8449622214436684669076),(1389,95119098388615),(1390,1040432681274720431),(1391,69827377725500),(1392,563013732344012859),(1393,17593863946245),(1394,604180029024783576820607852604),(1395,1126004373065261234),(1396,9076811516241478590614),(1397,846777897163235461),(1398,990895284665188500),(1399,16913170549),(1400,7969714099905612546181),(1401,1153060609606852796),(1402,8117526762517664243845),(1403,8191210148874247389319),(1404,968391031027835033),(1405,1022420481855627428),(1406,1148544913942036646),(1407,1022418282630906004),(1408,1040457422433992870),(1409,9445602261634590810272),(1410,74355727132375417770549383),(1411,8523224525002509566087),(1412,9261364533069014925476),(1413,999917327058567313),(1414,7674638256168252801159),(1415,8449437547608159715461),(1416,9076626847213997645974),(1417,1153052361591742640),(1418,1153052360450637933),(1419,8523251547150365376687),(1422,8301827554674377588872),(1423,8117414159882596286597),(1424,9335151509363249086587),(1425,140203236270257),(1426,7932910683750807928884),(1427,9445746381770670342316),(1428,1139534415213011092),(1429,1148541614467588280),(1430,69825498677327),(1431,8191327264458147291289),(1432,73752444949314401802985605),(1433,869295895434543257),(1434,9445881518899099844780),(1435,292766964148076561),(1436,980486294326006192124830531616),(1437,1153035866635477168),(1438,1040455223410622617),(1439,9076838540037124972679),(1440,968379483134885942),(1441,7674638261117061832837),(1442,140203236565127),(1443,4361173682034490242070852326752391),(1444,563000534983155732),(1445,7047444454062500708488),(1446,123708011634841),(1447,69822218401793570960498740),(1448,139103724937380),(1449,1787959290313760772),(1450,7121289990348714803263),(1451,7822234720708013883476),(1452,140199880671404),(1453,8302039254097393516596),(1454,14429888659),(1455,131407076188294),(1456,2287643990609495269397),(1457,47832917008403),(1458,34088551653395),(1459,122609909424262),(1460,522470889196527684),(1461,572010485097603104),(1463,140204712976565),(1464,8191322748762549837978),(1465,6789163015433339715717),(1466,90713400713236),(1467,1031444175731146949),(1468,5172546821485380903936428318400537),(1469,140204712845505),(1470,9261238420729274294334),(1471,130300517253180),(1472,1139548160517644476),(1473,9003002018649834406069),(1474,123315045764145496264917068),(1475,77380661434362020106969276),(1476,981897982156210240),(1477,7121253953303814922292),(1478,69822679752751),(1479,1144034165945630846),(1480,123709488275637),(1481,1153045214162182304),(1482,1148524020469465248),(1483,76473561142190686250369192),(1484,563003285440167968),(1485,138546250604604),(1486,1153027619761234080),(1487,9076838537839309938820),(1488,125358017388685),(1489,66498890031626629103747220),(1490,1139527267648962612),(1491,68727262240860),(1492,563013731270230075),(1493,9408965508355497582782),(1494,69827176046639),(1495,140200686092464),(1496,9002880406064719110292),(1497,3099287203109908037636),(1498,1040457422433755271),(1499,1842025026367455248),(1500,116561924366501),(1501,16980287681),(1502,4612208486566060204064),(1503,563013731270271035),(1504,9408852909568585629841),(1505,1004420927289540672),(1506,1135029716073300092),(1507,1153061707843240112),(1508,1153060606787821713),(1509,20605184100368234123130370946324545540),(1510,968378385771675814),(1511,69825297080375),(1512,9445872510600199282862),(1513,8523702366),(1514,7305658333200229924999),(1515,968374535534575763),(1516,950363987329343654),(1517,141295700901952),(1518,8265100717857529208985),(1519,1148544913472233662),(1520,9003002018100078477460),(1521,572024229395554336),(1522,572025876515348512),(1523,1004420926618452022),(1524,108312969494662),(1525,74356059178275094559817878),(1526,15053020599039849799758),(1527,125358956986572),(1528,121510263562405),(1529,53332622827552),(1530,47833453633555),(1531,1139534415682830481),(1532,9408947493956987895931),(1533,74357129233564148096352388),(1534,572024229395554366),(1535,69826370822199),(1536,1148557009711014095),(1537,2576128491969815615468933743280204),(1538,66800715437450194964250757),(1539,932341890627543180),(1540,1139528367697477686),(1541,9297992278594801811480),(1542,4021867639112441888812),(1543,102266461061265),(1544,4949465081598539522601394424545431),(1545,563003286044188704),(1546,63778855731250),(1547,571992890025566240),(1548,127008761110703),(1549,9076653868810755031091),(1550,981902380337037398),(1551,117110941868213),(1552,9408947493957323702462),(1553,33539064520742),(1554,9335151509363248971948),(1555,1148553159809441964),(1556,1153027620231151761),(1557,604181237950540141056274514052),(1558,105011884048467),(1559,73752887684684622807072900),(1560,391843405828882440),(1561,112711687209105),(1562,73751264213560904129347645),(1563,604183656060532902276514807956),(1564,8523413693229625057414),(1565,9445746381771073061038),(1566,1153060607593193646),(1567,1026940575633998021),(1568,604183655986736918782690312340),(1569,77380661402830224773333190),(1570,1153061708849987756),(1571,14942434715138039472204),(1572,14610393321811267543116),(1573,1004420928631717972),(1574,1153048512159940783),(1575,1148536114828992690),(1576,77078245480472634096861318),(1577,563003284902903825),(1578,12953534641),(1579,1040432130579267737),(1580,9261364504478491115668),(1581,125356742189110),(1582,8523395679381877997718),(1583,9297978721614351212598),(1584,959376134184804486),(1585,1013429776953016372),(1586,15436669071),(1587,140204712829133),(1588,936844940499099788),(1589,139103254085719),(1590,562985691106394148),(1591,6493974569610130817159),(1592,2398355982998862823446),(1593,824251651548455047),(1594,9445872502353862238414),(1595,9408902454112423641257),(1596,9445602264932790157472),(1598,53332622385169),(1599,9261373541367915528358),(1600,4685909879624235933721),(1601,67102983767830900373586054),(1602,1013429776953229480),(1603,92369245626500),(1604,9445881521098727366875),(1605,1153060609606852828),(1606,609134207365646289741316030614),(1607,999903581149773966),(1608,125907840303268),(1609,549703715124096755021718438033),(1610,7010591510958125006983),(1611,131404995559591),(1612,436884902144081945),(1613,7010550965915685666961),(1614,6198795139783477764230),(1615,7969822190145161560199),(1616,8449491592453157101716),(1617,7674638263316085088392),(1618,8117553797861740028052),(1619,1099004218327867565),(1620,4686035998007666155573),(1621,92369245610118),(1622,1099008066954502308),(1623,6789122479188201316485),(1624,100616589467780),(1625,9076770979996407218326),(1626,99517077823622),(1627,140204712829121),(1628,140754602811585),(1629,1319612970976264268),(1630,51133398310982),(1631,9445872506202488479932),(1632,1031425481885761669),(1633,47832447107091),(1634,563003285842878496),(1635,522469789684899860),(1636,563017029335531597),(1637,391858252256043033),(1638,131404458352765),(1639,9445872514449094074537),(1640,75566940623003906559590578),(1641,9003002018649834406021),(1642,15053115188926749458508),(1643,436884899660742676),(1644,114903663280136),(1645,4501446953483360460853),(1646,1153061707239112879),(1647,32947139726638968994431054),(1648,1787975784867209222),(1649,9335065933273747423377),(1650,8449455562006065258644),(1651,1153061709118496990),(1652,1139534415213011077),(1653,1153061707440578750),(1654,140204712960188),(1655,8523368657784918950023),(1656,139101174472881),(1657,1153060605781155993),(1658,1153061705292783769),(1659,7969862735735947444372),(1660,65289927187903518518485139),(1661,122106193731488467680346156),(1662,7748474768760792842387),(1663,423386197419933721),(1664,77077212323189069018562710),(1665,68009936535594184767242373),(1667,9076770979996205965462),(1668,4685909894469454929945),(1669,1148555359436914863),(1670,9002984002601856114836),(1671,1153052360249286825),(1672,6789163015433339699335),(1673,572025878461554743),(1674,522468140014272531),(1675,77379554490087313092378676),(1676,9076798002144061571207),(1677,8191327264457945718919),(1678,999917878962151559),(1679,4612068860133533720601),(1680,9076838537839242788999),(1681,855771900466610271),(1682,51682885623830),(1683,139104127328388),(1684,53327991848977),(1685,4686035998007800373303),(1686,562982942461566996),(1687,66498521056200662296297620),(1688,8117526774614708363417),(1689,9076798001593970188423),(1690,9039945028248259469462),(1691,1130525566757953671),(1692,77380070940361938091606176),(1693,1139540462057037993),(1694,968373436022988947),(1695,9003002018649833898131),(1696,1148539965200146604),(1697,9445804952206936891567),(1698,1040457421158785193),(1699,571992890830938160),(1700,9408852908469007302810),(1701,1153061706366836926),(1702,9408947486809692741782),(1703,3914970574576625371637837124608087),(1704,77379554490087314971697305),(1705,571992890495352854),(1706,571992890495377430),(1707,9076798003793396162695),(1708,77379554490087315038904480),(1709,7674768869354546274440),(1710,923334691372802184),(1711,129757741613093),(1712,9076897079684448559257),(1713,1153061706299728048),(1714,609136020754362200886062203014),(1715,77379554490088964776173728),(1716,4612208489316181753924),(1717,83016819294246),(1718,19275956102105927014381308689546125318),(1719,1108005919353659542),(1720,9076626847212990808211),(1721,17046528094),(1722,8302007711856162185364),(1723,117661570228375),(1724,1148536114761842854),(1725,1139536614907412668),(1726,7932955736241568268438),(1727,140204712960220),(1728,572010484829118496),(1729,549703714607479820272136208520),(1730,8523224525002509721750),(1731,7859141737249454194841),(1732,7969880750134456926341),(1733,8302025743848535490655),(1734,9335178535360133562461),(1735,8449437548707872800916),(1736,1008890439305035872),(1737,8301863595016805597320),(1738,98967322140813),(1739,8043721781721263382580),(1740,1031424932129874068),(1741,73752924623210965724594325),(1742,4612122903329531928601),(1743,423386197419933718),(1744,981901280825409620),(1745,140199880695953),(1746,84122639843412),(1747,981897982155816976),(1748,1648387288914878542),(1749,968375087236694163),(1750,8523251547150365376678),(1751,47834460635158),(1752,67625804152854),(1753,140203236565190),(1754,9445746396616225054880),(1755,140203236311206),(1756,314468809833471633321831620652),(1757,1103503969262198971),(1758,1040457421293019305),(1759,139103590645953),(1760,1842018980395655174),(1761,563003285440069692),(1762,981897982155882520),(1763,423386197889835033),(1764,8191345245317726650516),(1765,77380661434359821083853020),(1766,20771662150582959212592493219796893702),(1767,855785096552431769),(1768,563017029805056045),(1769,3209981195393813356548),(1770,554661822953447983371139596436),(1771,218256011206660),(1772,2535563673064669888497507639869484),(1773,563000534513369133),(1774,391858251249369095),(1775,4685909891719199383574),(1776,1153027619828408480),(1777,1153045214564819104),(1778,17181450424),(1779,140204712960183),(1780,846777897163341971),(1781,563003285574426644),(1782,828762948495523990),(1783,828762948495548566),(1784,74357940741665912385618068),(1785,9003042556543971393685),(1786,4612235521359776063533),(1787,292766964148019217),(1788,123708011618473),(1789,1139536614974202029),(1790,631417430082859082966994518068),(1791,84023517582450822507331602),(1792,7969952807730374058131),(1793,67103352950413652806238343),(1794,42207492053861260425851385450760486960),(1795,97317584117822),(1796,9408947481311798935702),(1797,1040455223477985427),(1798,77379554359468630516039833),(1799,69826371084375),(1800,572025879535558743),(1801,4612208489316315996180),(1802,8523395679932775022742),(1803,74357129229026463608520836),(1804,65289115526649130328965268),(1805,824255500174696583),(1806,9261364524271848161428),(1807,1787976884513071108),(1808,9297992271997732044824),(1809,21103847455068544103901890907484602374),(1810,1071983720276615337),(1811,262462935402449922381748289542),(1812,1134986279256858705),(1813,138546250604636),(1814,198178725777424388),(1815,572017632325853246),(1816,1008926177124515936),(1817,32039855016569794759639046),(1818,1139532215585275928),(1819,999917878961954963),(1820,121504424476732),(1821,77379554481079565961142425),(1822,1824004580007124998),(1823,8302030245798761365556),(1824,9076622342514455814294),(1825,32040076413534074370113612),(1826,986405427121127564),(1827,35061062616831362206941190),(1828,9445800424966601416864),(1829,69824827506767),(1830,9002857885317668872356),(1831,69827377856572),(1832,14610298741271156154444),(1833,201218077605937),(1834,1031424932129742981),(1835,959367338091946117),(1836,391847256133115929),(1837,69219305176161721517637780),(1838,108307734503444),(1839,436895898468458528),(1840,4612208489316181753876),(1841,572025878663061566),(1842,117661570228361),(1843,7969952812678377578646),(1844,9408979014198187532320),(1845,1108016365720846471),(1846,8449599695888791535749),(1847,1842001386330562566),(1848,477435992367284300),(1849,1787946645930033170),(1850,74356870835014338048475289),(1851,4686035998007800537143),(1852,382835107062530056),(1853,1139509671972495384),(1854,2150096368932785118902809983655958),(1855,14610384314611744284750),(1856,8302034738402198470798),(1857,73752777022235678772707524),(1858,20771337609743962300899133998844182560),(1859,116561924366485),(1860,3210048751038498021398),(1861,9408979023552426246357),(1862,68725986926624),(1863,74357239927539943622721671),(1864,7896134314484615553175),(1865,999908531435151495),(1866,139103523545184),(1867,628940642424331266672179658785),(1868,1112492474403037348),(1869,247727118711201797),(1870,8523427195233286537380),(1871,4685909891719199383577),(1872,9445746397715535364256),(1873,119687567144360528807575596),(1874,7895967656007152246870),(1875,815244452427931781),(1878,436884902143983641),(1879,563013729055580196),(1880,1319612968828518444),(1881,563013732344225877),(1882,3911146640624136413203),(1883,1652879341253935148),(1884,9372080965826292457557),(1885,2576153248050038487478315245805586),(1887,7121298999747529801881),(1888,1099004218328064196),(1890,572010485164728400),(1891,382843355748802585),(1892,828762947891437631),(1893,1148543262258602160),(1895,262460819782234068283491016708),(1896,1013431976379195575),(1897,287234129043011769866194681862),(1898,7121289988698641997972),(1899,3910970977696532979718),(1900,14905541226988472623148),(1901,67102983902946036691419280),(1902,563017029469773901),(1903,139104060448961),(1904,436896997912920086),(1905,105014568083509),(1906,8117490733721517818004),(1907,562985691240636452),(1909,1153061709118496958),(1910,140203236565158),(1912,76167972019532010070442038),(1915,1099008066954502340),(1916,139101375725620),(1917,47834259185671),(1918,1134991228871409788),(1919,1031430429688086681),(1920,106113677393944),(1921,1013416031379955872),(1923,855785096552431751),(1924,14905446628856175190060),(1925,140203236540614),(1926,563013732343971891),(1927,981897982156128310),(1929,1135026966690889852),(1930,126458468614348),(1931,391858251249393671),(1932,7231862348606625349765),(1933,140202632290473),(1934,981897982156111924),(1936,1099004218327802025),(1937,125907236135081),(1938,161634048204819),(1939,9408668240540165546134),(1940,524948239142647506786504179865),(1942,9335065917328211648672),(1943,140754602934447),(1944,77077212192565436357984391),(1945,17114325164),(1947,563009333223759925),(1948,554006529867948068),(1949,477435990219538476),(1950,287221736446443471758726152198),(1952,8264952076524132671509),(1953,4612208486565724725284),(1955,1153045214564942032),(1956,1026904283628871701),(1957,66498041368794953055281300),(1959,67707742059747067812823188),(1960,562985691710447648),(1961,77380661164109754017349792),(1962,52896740328292604724740232),(1964,6494042131851214160008),(1965,12483698857),(1966,391859900516605972),(1967,11678351515),(1969,213308208881668),(1970,1031427681043259561),(1974,1139532215585603648),(1977,105007051874342),(1979,815235105438089240),(1980,4503239681245185692769182607900724),(1982,980486294326006188277680947268),(1984,1153060609606852813),(1986,8523359633541422194838),(1987,161632437460998),(1988,9076870067985174896847),(1989,314468810091798113996593373205),(1990,9076820505846466666662),(1994,8523220020303169265814),(1995,1008906931979452512),(1996,1842018978516606982),(1998,2353021984515889526955898558365702),(2002,828746454143139861),(2003,4280135550448905371693),(2004,110621398517215331566993468),(2005,9445746397716005118112),(2006,9335065933273747808416),(2007,123708011643063),(2008,8191178623127905370262),(2009,141302344679488),(2010,1031432079291039913),(2011,572024227247915055),(2012,123708011643049),(2014,32038895686787773938122796),(2015,10773281375254831374340),(2016,54406163370151339895701559),(2017,1148518522240155671),(2018,32947139582506186584784942),(2019,824251650810216583),(2020,13745371906055),(2022,1108012517094187174),(2024,1139534415548506272),(2026,1139548160047980764),(2027,1153060608197533870),(2031,9297920205609078169724),(2032,73752924623208215871783044),(2034,828761848916770969),(2036,9113723013287768400036),(2037,12483657775),(2038,9002839869819178000532),(2039,563003285440184340),(2042,9445746381770670342309),(2044,123709890871443),(2045,563000536661114948),(2047,35735805804561),(2049,8449563654995467215017),(2050,139100570427539),(2051,6641476413471229943830),(2052,9076838540036319576233),(2053,9335183040058936885417),(2055,14647741695513766019078),(2057,1143998428126150782),(2058,74356280539203979342659716),(2059,1035927981732978822),(2060,69520023849408354581545094),(2061,91812912316438),(2062,1135007721545826428),(2063,7121271971551084273725),(2065,131406002446473),(2069,851227062508625945),(2070,828746445619372041),(2071,990912325283381388),(2073,88255864769256146562351108),(2074,824251650810118165),(2077,77380587570814082820317360),(2078,1040432130780610710),(2079,8707894643667500302468),(2080,864775251229179968),(2085,117661570228367),(2087,9445602263833278513312),(2088,140204712976577),(2089,139104127295679),(2093,139103590695076),(2095,73753182891143742128267432),(2097,9076838540036319666348),(2098,9335183040058936975532),(2100,8191178622027588354190),(2101,8744603462786767601812),(2102,1040432681274671254),(2103,7969822202790015082632),(2105,68727664771132),(2106,1148540514352070824),(2109,262470492037476325645896499244),(2110,4685864843627626668057),(2112,17593863929873),(2113,35735805788177),(2114,1130507972356915350),(2115,8523427204028574392489),(2116,999919526551486614),(2117,9335151509363249078444),(2118,4685909891720541560857),(2119,1148544913941979311),(2126,391859898973102100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8619b8e11107d 0x167c1be889712b5 0xeb41d990730b32 0x6c449c85671826) (w 0x22dc450887f1162 0xbf43658321100e 0xc0419b884b0672 0x984832836e8603)) (q (w 0xb7c3628add13ba 0x17d46fd83d10d72 0x1954218887a8643 0xc344ee821f049e) (w 0xa8400682031be6 0x1ae416f85f50642 0x302c7c584388543 0x41b2190c59d11ba))) (q (q (w 0x4c27087cd026e 0x22ec44588c70642 0xc0415088e5115a 0xb7c2fa831105fa) (w 0x3242024013801e 0x1834305824f0446 0x3c16f85f50d8a 0x30a150c6450193)) (q (w 0xb7c2fa81ff1be6 0x19742f342fd8d72 0x115c20e85fd0cb6 0x1a8c27185510a96) (w 0xccc29a801306d2 0x21ec55e805b0672 0xb7c2fa86c50446 0x324320800f0d72)))) (q (q (q (w 0xc0456b87b88603 0xbf41508261001e 0x15442a585e68603 0x196c32e86a30022) (w 0x4c29a83650c8e 0x17fc6f98417061a 0xc0472a82030c06 0x17d436282610542)) (q (w 0x32432086b905be 0x35dc43d401385fa 0x4c10f86550546 0x4e06482df0bea) (w 0x52064c6b9194d 0x1a8c26c8b771d82 0x10c402d833306d2 0x98435c82df0c12))) (q (q (w 0x4c2fa8c190192 0x1ee2150c6470d8a 0xc0611182a38406 0xc863018a7b0805) (w 0x88c1908dbd0601 0x1ae400782a10c22 0xa8636280130bea 0x88c20282030641)) (q (w 0x1ae42fa860d0c16 0xa843628013001e 0xc840fc82a28027 0x88e35c85f5001e) (w 0xa86362842f167d 0x100c20b86470021 0xc0415186028603 0x87c17e82611442))))) (q (q (q (q (w 0x1b143088dbd0c16 0x88c00786b905be 0x87e2fa80130542 0x105c0088a2120c5) (w 0xbf420282030c06 0x3c35c82df0d8a 0x10a42fa82a10446 0x36b2007c013043e)) (q (w 0x1b141f84013878e 0x88e09e8b06843f 0xa8e40280bf100d 0xbf641d80bf1079) (w 0xc0635b8b770bf9 0x146a190c1bf07f9 0xcd64ad8451176e 0xccc19482df06a1))) (q (q (w 0x124c29e89d0869f 0xf9438487070516 0x250423886e51736 0x1a941bd890b0d96) (w 0x15cc2bf89608517 0xdbe172898686db 0x256a1f8c6bb1ac1 0xf9c379828908d6)) (q (w 0x13865de8bbf07d6 0x1bbc271c3551f89 0x143c146867b0dd6 0x152e0898dc719fe) (w 0x1e241dd835f0175 0x17743b481b1028a 0x2d8c146843d1f0e 0x2ee3d6859d1986)))) (q (q (q (w 0x5160e2834307ed 0x18b477b8bf116a1 0x183410a8a4886bf 0x7e46f98fe919ca) (w 0x10f61a285f50d72 0x1bb47d48471139d 0x14f436586a515be 0x124c35286cb0dde)) (q (w 0x25622a8c93911d2 0xe2a304c6970dbe 0x75c5e0438b898a 0x1bce35b8cd08cbb) (w 0x176a384c6bf1a99 0x1d0623485d91bb2 0x21ee18b8f870631 0x20e24accd6d09e1))) (q (q (w 0x10a44d1498789be 0x130611784c09397 0x273e7298b8d1d6d 0xdf41f282690dd9) (w 0x2b761498930957b 0x1c8c65c4b0791d2 0x2c6e2da8ed09633 0x295a0bac2e902e9)) (q (w 0x7144da4a57839e 0x2cfe2c48bf6936b 0x3a3a408c6ad1021 0x135c72d4b6d89ba) (w 0x293e26c8a4e976f 0x2e5a5e0c6ab1d65 0x1ca45e84b978d62 0x24062c4890097a3)))))) (q (q (q (q (q (w 0x34021e4c6c10791 0x1a3c8054bf18b92 0x2e7e3618b9e97ef 0x2dc259dc97b1675) (w 0x18642714b71878e 0x29be30d8a6e89c7 0x2492605c68f20c9 0x18b40ac49258e52)) (q (w 0x31ee2128ee082b3 0x28d2653c6ad1e85 0x9544bc41d583aa 0x274e06989d292f3) (w 0x385a51ac3af18e1 0x126c5324c718b2a 0x2ce65d38b3894cb 0x1b4a65cc6a91d75))) (q (q (w 0x2e9c27046d397a6 0x21ac6a3887e89c3 0x4ac4ba4cd1917a 0x24d442c8ea70f76) (w 0x1f6249acdbd0432 0x184c72a81f918e6 0x24d649a885b1196 0x3fa443882571fc9)) (q (w 0x24d4426886f03f2 0x7d47948f22926b 0x18747e088729a03 0x3d7443b4d058c3e) (w 0x21826a6c0bf1026 0x9326b0c81301ba 0x357a6b6c6a71cba 0x13a479b8ca70c52)))) (q (q (q (w 0x632274c37b0816 0x35de6ca836304ee 0xfe26ecc8f106c5 0x3240fc83871462) (w 0x306c34143878bea 0x24e46d783a90212 0xfe626586a70d96 0x102c0848f232079)) (q (w 0x108c10c89771b5e 0x18747384c1b9b7a 0x383c36583f91dba 0x1876265850d0b46) (w 0x3d1a4b3c61912cd 0x36ca70bc5770b5e 0x5c00a8011080a 0xa5430a4b8f971e))) (q (q (w 0x3222729c66f0c1a 0xc0a644c7210dba 0x35844458fb3122a 0x1cdc7be430381a2) (w 0x366452e8600922b 0x18a47274a5d83f2 0x29767b28a5d06e2 0x36660688d991ac1)) (q (w 0x392272ac37d1bed 0x16ec4824e49837e 0x1a2419b8fec9cb7 0x95e362888f04ae) (w 0x1a5c50682950c19 0x2e3c5f7488f8d7a 0x322450384b9097e 0x2e3e39087030c8a))))) (q (q (q (q (w 0x8a429383230e25 0x1b742d6823d0486 0x10740068011005a 0x7d433a84b9097e) (w 0x232c16086311e46 0x1c8412a8b8f1086 0x21048478a0c8453 0x19144828ce70e2a)) (q (w 0x31b440043238e42 0x3740c681d31026 0x3ccc38a452781a2 0x139411485bb0e42) (w 0x13941148f32971f 0x5dc2bb8d489cbb 0x192c78a864d04c2 0x2cd43498323171e))) (q (q (w 0x16ec27282291cba 0x71c29a43238e42 0x12fc28285ed0bce 0x13942dd83230e42) (w 0x26ca191c3230b0e 0x179e218801500ae 0x26ce60a8e710d05 0x1ae46a281f91fc1)) (q (w 0x19041fc4b358bea 0x36f471286c50846 0x38cc6e0897687f3 0x16841fc8d0508a2) (w 0x132c5198edd0c2e 0x19fe16c867f0cfa 0xcfc5c7cd991835 0x141433f8877210e)))) (q (q (q (w 0x2cd410d803d017e 0x205233fc4e5001a 0xcec19f888d055a 0x14144728879210e) (w 0x18745c742ad817e 0x1b142118641067e 0x14146de8e25210e 0x16843cc461d817e)) (q (w 0x1a0c3d18e4b1466 0x21cc3658edd171f 0xab433f861d10ee 0x86c26586a7017e) (w 0x3b746828b8e855b 0x187626586a70d96 0x27e47928e2312ed 0x1a9c72582d50eda))) (q (q (w 0x1314586467f8996 0x1c41b1808b059a 0x35842ae81c7136a 0x25dc2758f2301a2) (w 0x1144232840d083a 0x19fc2318cdb0da2 0x132c35384e51c96 0x2fc46e803d001a)) (q (w 0x3459a821b0c3a 0xab418882d509ca 0x1c411e461d8646 0x22340f588150596) (w 0x23946b6894d02ce 0x5ac69146d1817e 0x8f42128f5b0a1a 0x3cf40f582ff0752))))))) (q (q (q (q (q (q (w 0xdec77384e9105e 0x4247d28347111a 0x1cd4038876710f6 0x37c06b88150382) (w 0x239447086d101ba 0x2fc15682d50c3a 0xf419184cb0d4e 0x10b42f342ad8436)) (q (w 0x3d6c337860f0c5e 0x5b40b5864118c6 0x4944278dc91112 0x15740e087fd1716) (w 0x25dc27580d11f32 0xfe442682dd1c66 0x1e644d984510f46 0x28cc72585950b42))) (q (q (w 0x218c43086cb1dba 0x86c59a82ad10ba 0x1a9c05f84e50a0a 0xf400683230996) (w 0x183c1428e04855b 0x190430d8a6f139e 0xc441d88889157a 0x16844d982db0d96)) (q (w 0x28cc30b8edd0b2a 0x20dc35384cb0d96 0x24da1fcc0bf1092 0xaec2288f031f32) (w 0xfe41f088451066 0x28cc2d089b305aa 0x1b2c76e803d0646 0x212435384cb0c2e)))) (q (q (q (w 0x1fea1fcc0bf055a 0xb547cc883312a2 0x211406889b308a2 0x158c2d08312885b) (w 0xf436584cb085a 0x132c30b86cb1dba 0x10b605f88490d4e 0xb6c4e78e9707d1)) (q (w 0x2af44e385950c36 0x20dc1d88d131112 0x16402a8221085a 0xc8c1fc820b00a2) (w 0xc4426586170d96 0x2fc15688490d4e 0xfe64228e3280b3 0x13b42b189b305ba))) (q (q (w 0xf4353805912ee 0x212430b86cb1dba 0x16626580bf055a 0x10b641a800f1065) (w 0x158c4d982d907f1 0xf4353897709da 0x212430b86cb1dba 0xb6621684cb017e)) (q (w 0x16841778b9b08a1 0x1f442318a430d06 0x16421682d91b82 0x1a9c3658edd0c2e) (w 0xab4424803d0996 0xc8c156884b017e 0xea4145885880b3 0x4dc10f888312ea))))) (q (q (q (q (w 0x3442156c841089e 0x34440581c1068a 0x38cc39b897701b6 0x21bc33f82dd10b2) (w 0x11444d982d3055a 0xf435388cd0f36 0x168430b86cb1dba 0x2fc46884cb1466)) (q (w 0xc8c46988410436 0x157453b405980b2 0x1eec16cc4eb055b 0x2d42d08b731c66) (w 0x1a9c6d7850d0212 0x403a2f3c8cd0996 0x157473f8b6314ee 0x10dc49a84eb0762))) (q (q (w 0xd1444185e70846 0x1a9c27288591bf2 0xc8c46986171082 0x233426580bf11a2) (w 0x27fc6e8862a8bcf 0x35c6e082ff0f8e 0x21ba17fc6cb01be 0x21045198d130432)) (q (w 0x6ec2ca85e68c3b 0x21646fc88830c3a 0x3b74420805905fe 0xc8c46986170d96) (w 0x233426580bf11a2 0x2e471945e79016 0x10dc2b18daf1366 0x132c353897709da)))) (q (q (q (w 0x168452140b99dba 0x179a30ec7d108a2 0x233430e80b91f32 0x1b2c76e84cb0c2e) (w 0xc8c46980bf11a2 0x3e1419f880a8bcf 0x36bc43781090222 0x21042f384271df6)) (q (w 0x19ba2f3c4cb0a0a 0x274303816b1eb6 0x6dc0d481a50956 0x18ac28d83a9088e) (w 0xa2c6b684e90c52 0x42449689851282 0x1d6c3ff85951b5e 0x21cc3b887c10c3a))) (q (q (w 0x14342d086cb1dba 0x29da303c4cb0c2e 0x2cd442682ef1c72 0x3440ad80770fae) (w 0x29dc3eb46d189ca 0x1b44276855d16e6 0x30e43ff81c70c0e 0x17d402c85050b9a)) (q (w 0x26cc2ca8daf0212 0x3b7430b850d0b42 0x1a9c26585e70d96 0x20dc31589408c0f) (w 0x1f047d88b4d04c6 0x20d40e387711832 0x181c3fd8845085a 0x1b2c30b85a11dba)))))) (q (q (q (q (q (w 0x36bc08485e70bea 0x181e265850d0b2a 0x181c4258c3910f1 0x109c77d8daf007e) (w 0x16419184cb0a0a 0x36ba303c5e70bea 0x181e3038111084e 0x1b464228c3910e5)) (q (w 0x132c30b86cb0171 0x2e47cc861c8173 0x185c2fa85050da2 0x1d6e3658edd0996) (w 0x17ac228872d110d 0x13ac0d58f990aba 0x16542d0814b0292 0x1d4c12e843f086e))) (q (q (w 0x3b743ad8ccb0226 0x16426586cb0c2e 0x4fc29a86070bce 0x1d6e353850509ca) (w 0x10dc06d80d51229 0x21e46658f5d084a 0x1d6c470884b1872 0xc8c26586a70a0a)) (q (w 0x181c2f385f500b2 0x1f461a38fb88eb7 0x245616a837b1e79 0x17fc016865f0485) (w 0x35140fc8b35087a 0x111a21ec5f50d72 0x1094533887b205a 0x1cdc39a8e7f0ece)))) (q (q (q (w 0x13a406f80d709d6 0x10f443182d51ada 0x238435384cb09ca 0x3a72496c88d1096) (w 0xd8c01981a91552 0x2742ca84310376 0x21ec0db850d0212 0xea41f58487084a)) (q (w 0x15743ab8e7f0ece 0x1cd448a826304ca 0x7ac72384eb0e6e 0x13a406880df01ae) (w 0xb546b68ee706f6 0x2234496834510c6 0x212c61c88790fa2 0x132c2e688e1102a))) (q (q (w 0x1d6c30385f500b2 0x139405f83230bce 0x20e23abc6a70a0a 0x6c012859505b2) (w 0x245c79280e11a26 0x187417f876d0e92 0x185c1a28d050172 0x1a9c3658edd0996)) (q (w 0x15747bc42d98622 0x942ca839109d6 0x3c940708d130036 0xbfc3b68749109e) (w 0x341405c861d01a2 0x185c27282d9087a 0x1a9c3658edd0996 0x6c59a43918622))))) (q (q (q (q (w 0xa2c5b187fd0e7e 0x200440783b10c3a 0x132c30b84e50722 0x1ee21c8c6cb1dba) (w 0xfe400d84eb055a 0x2d8c2ca85a101c2 0xec468982ff0e92 0x211441b80b90c3a)) (q (w 0x132c30b83910ff6 0x38635386cb1dba 0x1ffc42689850879 0x2e417f842d1872) (w 0x139428280e10da2 0x3b7426586170bea 0xe1c42640e18d96 0x2e417f842d1872))) (q (q (w 0x185c2fa85050da2 0x3843658edd0996 0x1ff416c8fb8855b 0xe1c68280b905fe) (w 0x1b2c76e84cb0c2e 0x1d6c156831101c2 0x1d5c02c85e70c0e 0x20cc48b8f02855b)) (q (w 0x1fec42280b905fe 0x3841f08f01055a 0x1d5c36586171dba 0x181c02c84cb0b9a) (w 0x10f2070c5e70eb6 0x335430e42ad868a 0xcc0b58fb485b3 0xbc41428527030e)))) (q (q (q (w 0x280465c820f06e2 0x34416a81c71116 0x1cd43b384eb0aba 0x10344bb80d701be) (w 0x21dc77d867f05b2 0x1642fa85051872 0x132c3538e4b11ba 0x2124156886111ca)) (q (w 0x38427283230bce 0x38442487d1017e 0x1d4c18142ff817e 0x173417f88131a9a) (w 0x30e443b832311ca 0x179c2fa85051092 0x16605f80e100b2 0x184c0e98d110fb1))) (q (q (w 0x216c00d880d068a 0x19fc39f80d11f32 0x210c77d8f250172 0x3b7416c876d1196) (w 0x132c30b88d50d96 0x16446d80bf11b2 0x5a43ec40e18646 0x35d404e8077009a)) (q (w 0x40d40938def1f8e 0xea41d983ad066a 0xa2c4a080d10c4a 0x2d344428d6d06f6) (w 0x173440681c1067e 0x235430b86cb1dba 0x3844388a5d10b6 0x1a9c26588cb1086)))))))) (q (q (q (q (q (q (q (w 0xc8c46d80bf11b2 0x44405c404d80b2 0x216c02680dd1156 0x2354070887114ba) (w 0x232c42184cb0d4e 0x16446d80bf11b2 0x9b44ef404d8646 0x166352837f1c9e)) (q (w 0x1bba05cc2cb1081 0x2292070c6cd0a7a 0x43c7cc42ff817e 0x397a181c14d0296) (w 0x2f2c66b43238962 0xc0c034806516a6 0x159c0d8879b08a2 0x189a19ac5650abe))) (q (q (w 0x1a4032873f1f32 0x9dc01d43878606 0x11d42398363031a 0x21f4026887e8723) (w 0x48c096881e87f3 0xd5c1aa8316885b 0x2adc040818886af 0x346221ec3cb1232)) (q (w 0x32fa293c6bf0b66 0x12e42f4453d8e4e 0x181e0778d3e8bcf 0x80c0fc8a691ca5) (w 0x3bdc65685f50d86 0x3564562461d8d72 0x14c3c046258b6a 0x14bc0e38ad102c6)))) (q (q (q (w 0x2822313c1291346 0x1b1c438467f817e 0x1b4666389208d9b 0x3c5233fc67f1169) (w 0x279c2c484bf1f5a 0x37484147498cfe 0x16243a485ec8eaf 0x19fc0e085b50e4e)) (q (w 0x117e247845e8e93 0x1236246848b1261 0x1a7c1728f2104c1 0x1d6e4f68b80891f) (w 0x31d42c585791e29 0x34ec394866d0932 0x210c16588cb0c5a 0x23c415b83f68b17))) (q (q (w 0x7fc28083cf04c2 0x3b5435082e1031a 0x23cc0e88bdd12fa 0x1aec08183950686) (w 0x1db64d88848856f 0x17043c0c1bb2111 0x38a42ae89e49157 0x95404883630fea)) (q (w 0xafc20d49159116 0x10541c884170136 0x7cc01d800d08a6 0x19ba006c261010a) (w 0x126c4688f5b0c62 0x6a40068f13094e 0x56c1a283470f02 0x5ac13081691fbe))))) (q (q (q (q (w 0x2454463400d834a 0x3c4c04383630b0e 0x6a400682550132 0x56c1a283470f02) (w 0x360d281691fbe 0x14bc456804d1175 0xc04299403b8a62 0x23442fa8b010c6e)) (q (w 0x54130803b11b2 0x3a4c04b809500aa 0x6a40ae800d0f9a 0x5a47ef816b0f02) (w 0x2dd411e400d834a 0x1540688fdf1eb6 0x1b9c43b816b0352 0x6940b480f30f9a))) (q (q (w 0x3600680f510c2 0x156a02ac5af1acd 0x1e5a042c16d0aee 0x21e12882470756) (w 0xee01d81c702c9 0x98478981fd1809 0x6343e6816b02da 0x7ce524890d0306)) (q (w 0x66e0cd819d0019 0x351c0d28bc50a65 0x163405882a912f6 0xdc40c2815d08ea) (w 0x1daa0cec1c30306 0x140c4f58287008a 0x3406b83a907ca 0x3c4c7228549115a)))) (q (q (q (w 0x209c4ef8023033a 0x66c0c1818506e2 0x7cc43083490d52 0x24c04881c302b6) (w 0x66e18883e1011a 0x17340cd80791091 0x167446e8f8a8337 0x2f2a0cec04d118e)) (q (w 0x176402384890abe 0x143423485db11d6 0x13446384cb11ba 0x10fc6d7404781b6) (w 0x165c43a810d0296 0x427406d80470b36 0x13446384cb11ba 0x170478940478d4e))) (q (q (w 0x2adc3268f2f155a 0xf3c61482cf1632 0x6c444581af0fea 0x1c8c02688c7008e) (w 0x231c02381b11116 0x10dc5314047809a 0x67402688c712ee 0x231a023c04711ca)) (q (w 0x2394424804d1062 0x2a1c46c419d91b2 0x231c472819d10ee 0xd1c1ff419d809a) (w 0x71442481f38596 0x11c40981db0752 0x21dc46c804d118e 0xcf40e88a0284a3)))))) (q (q (q (q (q (w 0x204c0ce888b04a2 0x23620cec8e5008e 0x3f7c3e682410436 0x4245b98dd501ce) (w 0xb2c1a381d111d6 0x16740ce872f1092 0x231c272850511ca 0x6760238813009a)) (q (w 0x3f7c4308b750485 0x204c06880e701ea 0x3ac2128c877008e 0xfac1d7903306f2) (w 0x25dc0d983ef004e 0x222c3fa8353129a 0xb5416582cd1eb6 0x1a9c02688c711ba))) (q (q (w 0x3d443043918552 0x204c43b82510722 0x3c9a128c0d1008e 0x3bc46398e1b04e2) (w 0x23621c8c3110f9a 0x39c1c8803518ae 0x674023881304a2 0x1cc472887ac806b)) (q (w 0x13b43ae87610aca 0xb5478b80272066 0x222c430894d12ee 0xd41a38e21068a) (w 0x231c26588dd01a2 0x11c40986a7009a 0x94621b8976806b 0x66c1b184750155)))) (q (q (q (w 0x3c4c3fa808300f2 0x341f585c90366 0xea413182651156 0xb544458f3d03de) (w 0x1cc43ae81bb10c2 0x2bf2006c86105e2 0x3c244f588d90416 0x234400689df06f2)) (q (w 0x42412880df0e7a 0x143447587ad0846 0x3c5c01a819d11ba 0x1a9c02688c70996) (w 0xd1443083471116 0x360238e211026 0x1cf436a87a319b5 0x35c06f8dc106e6))) (q (q (w 0x1142055c94d13be 0x165c46e873f142a 0x218478b800d0b36 0x11c7108813068a) (w 0x132c02688c70d4e 0x37c01389768337 0x132c50a8eb484a3 0x165c05582510336)) (q (w 0x222c4308f17001a 0x23741a38e21068a 0x1a9c02688c70996 0x67438180471026) (w 0x14140848f4e801b 0xd4023881309ca 0x3d3a055c04d001a 0x11c40984e50a0a))))) (q (q (q (q (w 0xd6026800d006a 0x1dc0fd8db32031 0x108c01a8efd024a 0xc4446880ab1b5e) (w 0x340ce80471026 0x21dc4eb88d8801b 0x6740238813001a 0x9c45ac400d9092)) (q (w 0x11e0408260806b 0x8843078057054d 0x2cc43508ac08157 0x184c468419b9dfa) (w 0x29e20cec8491fbe 0x1c8c5e34221807e 0x14a4483852484a3 0x9c626e86c30b7e))) (q (q (w 0xb42178c3451091 0x66c0af4297852e 0x1aec07e81c70076 0xee17888c70a62) (w 0xd140b28e011fbd 0x66e0dd884901fa 0xbc407e819d02b5 0x1a84698419d8376)) (q (w 0x672168c8f9082a 0x163442482d11dfa 0x195c78942d185e2 0x239434a869b07aa) (w 0x42477e8ddf11f2 0x14b445d803b033a 0x21247f682d10336 0x67617886bb01fa)))) (q (q (q (w 0xf3c32b80350289 0xadc2c6857b1e26 0x1aec479869b0d2a 0x222c07e83951daa) (w 0xd601d85cd033a 0x19044f18acb11b1 0xc5471783cd0416 0x239402e859d0752)) (q (w 0x1a54169869f006a 0x67444588f303a2 0x14b445d803b0d76 0xfc443b40358336) (w 0x1b1446c403b806a 0xd601a88770076 0xd446882ad11b1 0xee3438c58806b))) (q (q (w 0x26fa02eced309e1 0xd4424414585be 0x66e2c781e6806b 0x11446dc87511bfd) (w 0x67634084cd099e 0x18fa0f3cc970a29 0x2c1a140c2810906 0x1afc46742b78b3a)) (q (w 0x9ec4498d1685a3 0x171c38742f18e42 0xe460d88b9886c7 0x303a1f7ca7d062d) (w 0x6c460943f1858e 0x114c22e85928837 0x11443158bc08907 0x146c727449b8f8e))))))) (q (q (q (q (q (q (w 0x27fc27186ee894f 0x32b2271c6cb0d4a 0x2d3c43145158d6e 0x156e47a83328a4b) (w 0x144c08488330432 0x24c422f83a90c82 0x63c43086c511d2 0x3c722afc5a3027e)) (q (w 0x3b643cc8465149e 0x98c2ca844f109e 0x9844988e0f0e0e 0x23d47e686410c8e) (w 0x217434d869f05ca 0x8642af86cb0d8a 0x63c430804d10a6 0x87c61c444f827e))) (q (q (w 0x183432087070752 0x17d410c85050d8a 0x63c43086cb10b2 0x2a3210fc44f027e) (w 0x337c727444f8102 0x215c10f88328abf 0x218210fc8630a4a 0xda449c86a30d62)) (q (w 0x4d417383330752 0x7d441c826109be 0x1a34247433383f6 0x218449c83a9179a) (w 0x3f34320833316a2 0x21642fa8e25176a 0x87c42a86c50432 0x10d210fc83310c6)))) (q (q (q (w 0x1f2a199c59d159e 0xca41d487070c82 0x1b2c1998855025e 0x87c3fe8311130a) (w 0xcce43188330432 0x34d442c87a5091d 0x26144c4812f1b0a 0x20cc10f87fd0622)) (q (w 0x2cf2199c33310c2 0xccc42b8311130a 0x3e12199c21f0ffa 0x87c3fe8311130a) (w 0x1ff409383331066 0x3bb442c421f843e 0x2f5a10fc21f0432 0x87c419433382d2))) (q (q (w 0xda60198282843f 0x123e3188f2303ea 0x177210fc21f10b5 0x11ac375452589c2) (w 0x79a235c5690bae 0x30442941e78d36 0x13c40b88b608caf 0x225c664846f0d02)) (q (w 0x159c10f884d10ba 0x36ba36ac26f0d96 0xebc39d46e79ba6 0x1e5e58c80a48ea3) (w 0x87c42689690ff9 0xec41db84e28f47 0x1e9610f884d0ace 0x1cbc3f082cd0cd9))))) (q (q (q (q (w 0x1c0c41983e11472 0x27fc31486e510ae 0x217460647c78c82 0x41cc4ff826f165a) (w 0x34047a547f58d96 0x1ff4068891708ca 0x103436a885909e2 0xb2c33780a10fea)) (q (w 0x214c41987c7109e 0x41cc4ff862906e2 0x190442b80c10d96 0x1b5642b89a51272) (w 0x214c275840b1df1 0x27423e3c861137a 0xa3c42e8ba508ca 0x1a0433d83150e0e))) (q (q (w 0x3044d28b2d0f8e 0x218410f884d10ae 0x165432746d58daa 0x34ec25585dd0bae) (w 0x33cc3fe88571222 0x213c41988610e52 0x1b541d483b10f4a 0x214c42b821f109a)) (q (w 0x422c804464f8182 0x1ac436185f50a2e 0x218442c885b1222 0x1e9625e8d968dab) (w 0x193c2ae85670da9 0x215c41980c110a6 0x19bc2b08a168c9f 0xedc708864113a2)))) (q (q (q (w 0x12b447486cb0d4a 0x167442e84ab0962 0x2184695884f0596 0x213432788551312) (w 0x1b564198857043e 0x21544c48e6310c1 0x2ada3e3c8570c9e 0xb2c48b85a912f2)) (q (w 0x15844e884870f46 0xedc762846b1c22 0x17d479086d50f8e 0x213c42c885b0d6e) (w 0x1b2c73b8d2b10a6 0x26242ce88610d4a 0x213442e864f10aa 0x193e4198857043e))) (q (q (w 0x175a0f9c72303e5 0x1c8c67a44898912 0x20cc32788630dab 0x1e43d28d5a8f47) (w 0x176c0d987e1059a 0x214c1ea84ad1e3a 0x193c431883310ae 0x12223e3c1bb090e)) (q (w 0x213c3e389fd0ace 0x14144c488610f46 0x3492244c8570b36 0x166c24487fd0226) (w 0x122642b821f109a 0x2b8c39f80bb17e9 0x2ee089814b0442 0x2fb23e3cf1b109d)))))) (q (q (q (q (q (w 0x3314244885d0176 0x87c42688570ffa 0x2ee282898910c2 0x2ec2e981b10a95) (w 0x215c3fe86a510ba 0x2624430821f109a 0x6c43e340bb8a0a 0x2ec2eb85dd0b2a)) (q (w 0x1ff432788631066 0x25b478e40bb90ae 0x1f8458c8f1b0f4a 0x215c0d881af109e) (w 0x218c1ea87fd1066 0x3ad45d9454b8c9e 0x52c0a38ae30442 0x159c2b488530a96))) (q (q (w 0x21743fe81130176 0x2624430821f109a 0x1cfa05dc8570a0a 0x2d1442c454b9d6a) (w 0x20e4327886310b6 0x15a4228854b0036 0x2184244856110ba 0x87c42685051312)) (q (w 0x104422345d390ae 0x104600084270442 0x16542e78a770ba6 0x157405d821f109a) (w 0x15a43b887930ace 0x218442b856110ba 0x122624485051312 0x2c405780830cc9)))) (q (q (q (w 0x174e0dd82cd00f2 0x215c25584b70fc2 0xf5424485db1066 0x214c05d864f10c6) (w 0x262443088570ace 0x1e942e944898a0a 0x1f84332c3d50ba7 0x122436a884f0366)) (q (w 0x20cc42b856710a6 0x2624430864f10c6 0x20ca244c0bb0a0a 0x1f8432788630cca) (w 0x122405d88571472 0x2ee3d180ba8ccb 0x3c8c2e48a972011 0x2942fa86450d7a))) (q (q (w 0x13ac42c885b0816 0x213c33288530996 0x193c43188330176 0x14144c488610d4a) (w 0x1ccc41c40bb8912 0x20cc4f385d28913 0x215442b85df0fc2 0x2abc02346658176)) (q (w 0x159c2eb84ab0162 0x287c15f866510c2 0x193c43185c70252 0x1f840e7883300f2) (w 0x215406088530bbe 0x7ca023c8570176 0x1b5442741f3879e 0x193c4318833008e))))) (q (q (q (q (w 0x215432785e2808f 0x125c24445e38176 0x1f841e782c91686 0x6ac0d78b790956) (w 0x159c60985c70bae 0x30442985e310c2 0x193c431883310ae 0x11c3fe80bb10aa)) (q (w 0x176c25683348593 0x87c426885d0bb2 0xb2442786570362 0x215442b80470ffa) (w 0x30442a40478176 0x216a164c8530176 0x2a9c5e0862918ee 0x225c1c884ab0916))) (q (q (w 0x193c431883310ba 0x6c402385950176 0x215c42782c90ffa 0x218c73488588593) (w 0x218419ac8570c9e 0x215c42781b10592 0xb4442a42c98ffa 0x165432788630176)) (q (w 0xb261648489808e 0x128404789870a51 0x165432788630d7e 0x2ec42a8b25008e) (w 0x14ec553408f8592 0x2c4041808f1e3a 0x73c1668a9f1686 0x122c25b87e100f2)))) (q (q (q (w 0x159c44b85dd0956 0x1224427833510c2 0x193c419885710ba 0xb240608853008e) (w 0x942023c0bb10aa 0x284651408f8596 0x13744558a511e66 0x1e416685d30252)) (q (w 0x122442781b30fc2 0x215416480470356 0x20cc32788630176 0x14c4178404790ae) (w 0x14bc68b40bb808e 0x214c02688550b66 0x71c02387210176 0x71c02340bb808e))) (q (q (w 0x1c9c29788de8593 0x572178c0471312 0x5a40bd883900ee 0x346c09485d30a42) (w 0x161c5ad85771e3a 0x2df4042417b808e 0x17a463184dd0252 0x21341d880470b6a)) (q (w 0x5ec05d8863043e 0x391413e8ba282f7 0x13146318dd909b2 0x144447485950bd2) (w 0x13442989810b06 0xec4023817b10aa 0x2ec431821f109a 0x213c16482f110c2))))))))) (q (q (q (q (q (q (q (q (w 0x214c02688548177 0x5ee02385310a5e 0x2ee0bd80bb1065 0x2152164cb9705f5) (w 0x21342ca85b31b8e 0x1f82178c047043e 0xaa4166898d035a 0x2ec3fe821f109a)) (q (w 0x2e9219ac84f1066 0x26240608335149a 0x331c7ce4335808e 0xc6c0a08681021e) (w 0x273c147898d138e 0x124c1d88b6514de 0x15ac2b189d08913 0x124c244824b177e))) (q (q (w 0x214c49c8abd11d2 0x1b2c37c88550182 0xec419a88610d4a 0x87c427884d10ba) (w 0x2ee42d80bb0ffa 0x216c05d8e5b10c5 0x37f205dc0471066 0x218c023852b03b2)) (q (w 0x2ec58c8e3e8183 0x784803424b808e 0x12e42db85ed0356 0x78602380bb0e5a) (w 0x11c42d89051065 0x1eb43c88d9e866b 0x88419a859505e2 0x2154089814b15c6)))) (q (q (q (w 0x213443180bb0182 0xd347a942f1843e 0x3c74338808f0c6e 0x2c8c644864518c6) (w 0x1cb417881ab10b6 0x92c0f0813f008e 0x2ec06088550226 0x23e431821f109a)) (q (w 0x2ec060c2291a81 0x214c02688550b66 0x23e431808f008e 0x23f40f0c4bf136d) (w 0x1cb442c88330596 0x92e02382298176 0x1ac61880d1205d 0x131463187e10116))) (q (q (w 0x265c79081cd0bda 0x215402688530d6e 0x17d4125821f109a 0x20cc16581e110b6) (w 0x11c05d872d10b2 0x1b84790900885e3 0x21219ac5f50d0e 0x3c7419a84dd0496)) (q (w 0x1cb416581e1018e 0xbc436180470176 0x92e42d88591066 0x174178c10f1f91) (w 0x92c2c48046866b 0x19c466683fc8913 0x27fc1a686290596 0x1b2c83983711586))))) (q (q (q (q (w 0x1cb40e6848910c2 0x87c09f80470176 0x92c050855d011e 0x5ec1148d16811f) (w 0x2ec1f0899f0e5a 0x23c3fe80470b9a 0xd2403b8af0808f 0x23e59e8129173e)) (q (w 0x19c2050c727134d 0x192c25c871512f6 0x15d42c28c1d0b6e 0x1b5c7ea862d15e6) (w 0x5ee2db8faa8177 0x36cc5a28b6717bd 0x19142fa8614843f 0x291c02342298d7a))) (q (q (w 0x15d436c8fd48497 0xff482986fc8913 0x125e41e839d0596 0x107c4598ccf15e5) (w 0xe7424b85750b0a 0xf2c5e8441f907a 0xff420f86b30b02 0x107e1ce883d0596)) (q (w 0x28a21cbc397008d 0x16dc60e446d88da 0x17d406444978b5a 0x2bec6cd83048a43) (w 0x1a4c6f845ad8d76 0x1e41a445d38d16 0x3a8a2f1c15d02be 0x1d1c0718b63075e)))) (q (q (q (w 0x8c0f787630ec2 0x195e48e81188c9f 0x3d6217fc1e305fd 0x2a8a332cab703aa) (w 0x326c55b46d58af6 0x30320bec1bd02fa 0x1cce47487070926 0x2e223a3c3cb156d)) (q (w 0x33ba3c9c6b70aa6 0x378450947a3825a 0x22ec00688ac8f4b 0x1abc06e8e128f5b) (w 0xfce1f984208f8f 0x212210c65f20bd 0x8c08c40858b5e 0x197e63f87188233))) (q (q (w 0x12960d284a50341 0x286223fc47f0c7d 0x134457463f81ba 0x102c6af47e1917a) (w 0x1346d047f58c52 0x20ac02347fd983a 0x14402783289057 0x22d402688a69063)) (q (w 0x1e9e3d388b89067 0xfda41cc45f14dd 0xf1c093906d058a 0x307c023484d867a) (w 0x214e13682f2909f 0x2bb242ac37f1c9e 0x6fc15c8c55156e 0x215e01a88128573)))))) (q (q (q (q (q (w 0x22ca42ccc6b1161 0x9fc83542ff85fe 0x322a42dc8ed0bfe 0x145e28b8bf706be) (w 0x391a242c485002d 0x422242ec2f701a6 0x105c00848618b82 0x19f633e894090c7)) (q (w 0x21d613982770475 0x1de2449c13919dd 0x19f417b437d86fa 0x4ec26085e89173) (w 0xf1c78344c18b6a 0x161c2bb801091bf 0x191c214860e91d7 0x23e608189f091db))) (q (q (w 0x69a47ec0ff16ad 0x37ac00641a78382 0x20840c14905817e 0x208610a8fcc8307) (w 0x3c617180f10619 0x62a471c59711c5 0x1634044818d0322 0x62e1d58f508113)) (q (w 0x64608b84270a25 0x2e7a488cf2501c5 0x11400549158b8e 0x355450082f90017) (w 0xbe635782d50762 0xb5418b800b0629 0x4241058c5c8017 0x120218bcd551402)))) (q (q (q (w 0x70c530448189b2 0x24b61b88dc2922f 0x24d64758ff90809 0x21fa4a8c011080d) (w 0x2eca4b6c87d017e 0x25de34082dd1df6 0x1bca4a8c01512a1 0x2802379c4d90db2)) (q (w 0xba424249799dae 0x12161bd8d2c85d3 0x1bb24bec20b1b6d 0x2606356837f1f4e) (w 0x9324c3c5b51165 0x160c303424d8816 0x4cc09c87be8c0f 0x267e2658d689313))) (q (q (w 0x25823a8c3ab0ea1 0x16ac4b049a78972 0x13742df81729363 0x26d61ca804682e7) (w 0x1543c68b9312c1 0x33da3c6c3e10576 0x2dec17e49b78252 0x1b2450b49bd996e)) (q (w 0xb424dfc70f0ce2 0x1c0402349cf8b8e 0x212a4ebc371072a 0x31545ca49cf939e) (w 0x1a3c34a8ab715ce 0x165439188cf1e5e 0x1a3e42581bf079e 0x2adc33b864d1629))))) (q (q (q (q (w 0x1c8c0f482cf06e2 0x175c25584b70fbe 0x212c4de88490d1e 0xbd409f81188d1f) (w 0x11c1a682d5104e 0x4661888371072a 0xae463e80f70ff5 0x4640f48b950fbe)) (q (w 0x6fc35287230f4a 0x26f442481911076 0x159c2ae89cf107a 0x212c4de88490d1e) (w 0x52c110854a8233 0x10420f4c11315c6 0x3b944b043958f2a 0x25404b8ab704c2))) (q (q (w 0x1ee464381a9143e 0x29dc1ca854b0036 0x11440f487fb01ee 0x166c2e785d11ca2) (w 0x20ec1ea81190b2a 0x15742b085670ad2 0x20f41e781bf0d1e 0x21144de8849139e)) (q (w 0xf2442140959096 0x41d208cc835012f 0x172413a43958b92 0x212c04a811884eb) (w 0x1a406c8148812b 0x8a414d821e8233 0x210c42080971dda 0x87e3438e1c812f)))) (q (q (q (w 0x25441f852b012d 0x20fc392878d1096 0xb4204bc84b012a 0x20ec026883d0b66) (w 0x212c04a883f012e 0xffc67883fa812b 0x8a649b8046812f 0xb46137846d1819)) (q (w 0xb4616880dd09e1 0xfee4748db90da5 0x1b5472283990115 0x1ee2045c457037e) (w 0x1ec44b044118fe6 0x32340808e4488af 0x130c04689610f72 0xb1c60380b10152))) (q (q (w 0x20d43638b0b0102 0x4245a980b3037a 0x18403489af14b2 0x4fc2e6814d028e) (w 0x31243818a930b2a 0x31c420468f908a 0x1f2452147959086 0x173e25685cf0eea)) (q (w 0x1e9657a89930f71 0x30da253c4a71db1 0x2f8473684151c8a 0x9e60de827900fa) (w 0x11a270c0e109c1 0x40c02349379722 0x26f660389608207 0x273e3268d430e21))))))) (q (q (q (q (q (q (w 0x2fca4f2c5c71889 0x3d402349f98b36 0x11742de843281eb 0x280e2e289608867) (w 0xbda171c2e3008d 0xfac14489cd20f6 0x15842ec49cd87ce 0x1fc04687b89413)) (q (w 0xe9c139827f1512 0x1ecc0b4816b156e 0x1fe0418185031a 0x5ac0c4897b0341) (w 0x260c056804f07e2 0x40407787b9011a 0x1fe0418c6900fe 0x160c4758ff9020d))) (q (q (w 0x41e3438b08815b 0x4222139c6b70aa5 0x76408483c70b5e 0x26e46f189a684ff) (w 0x22522a9c1d90e5a 0x160c04a85530b2a 0x25ca475c04d1076 0xd0c02349738e52)) (q (w 0x269e00f814c8687 0xbb409f8623114d 0x25041328f389373 0xde4354851b07d6) (w 0x33ac6f18da08a37 0x16ec26287211c2e 0x6ac0d888a31e66 0x37dc3f482630a36)))) (q (q (q (w 0x22b250bc8af06f2 0x11a4dcca171372 0x7f4023439f873e 0x7c60f8804683fb) (w 0x11a479c8f3008d 0xc2c0234307860e 0xc3e18780468617 0x11a198c331008d)) (q (w 0xe4c02343098612 0x3f607e80468727 0x11a186c30d008d 0x24340234305860a) (w 0x239e4738046921b 0x11a07fc0ff008d 0x3a402340ed81da 0x3e607c804681d3))) (q (q (w 0x11a082c105008d 0x1aec02346b58d6a 0x1ae635c80468d77 0x11a1a0c341008d) (w 0x7dc0234345868a 0xcde19b804683ef 0x11a19cc339008d 0xb8402342df85be)) (q (w 0xe361c6804685c3 0x11a1c7c38f008d 0x7fc02341f983f2 0x80e101804683ff) (w 0xd321a8c2ed06a1 0xbb41a5434d85da 0xd2617683488697 0xe9a104c2ed0411))))) (q (q (q (q (w 0xe8c02343a785da 0xe861d080468747 0x28f250bca2f008d 0x27c40234a1985da) (w 0x27ee4fd804693e3 0x11a514ca49008d 0x2bac0234a2f9606 0xdae1b580469467)) (q (w 0x11a51ecaf9008d 0x27740234a4794a6 0x2926588804693bb 0x11a528cac1008d) (w 0x2bec0234a53961e 0x298657f804694bb 0x11a531cb5d008d 0x81c02348999132))) (q (q (w 0x23be4778046840f 0x11a533cbb1008d 0x250c02348239046 0x29e662d80469287) (w 0x11a53eccb5008d 0x339402344e789ce 0x205e40b8046951b 0x11a54fcd3d008d)) (q (w 0x361c0234aa39982 0x2b2e6c780469583 0x11a065c0cb008d 0x368c02346138c26) (w 0x2b4667c8046959f 0x11a573cc61008d 0x39340234aeb9cae 0x2bce74c804695e3)))) (q (q (q (w 0x11a57cce41008d 0x286c0234a95952a 0x26b64d680469437 0x11a57dc2ed1e81) (w 0x3ddc0234afd9dfe 0x25d64ba804695ff 0x11a581cf95008d 0x2d640234b099942)) (q (w 0x2c366f480469617 0x11a587cf65008d 0x37e40234b119e5a 0x258e4b18046962b) (w 0x11a592cfe5008d 0x257c0234ad395a6 0x17ee2fd804692bf 0x11a598cdfb008d))) (q (q (w 0x40140234b43a006 0x2d3e5b78046969b 0x2e5a311c2ed0c45 0xf140234b5785da) (w 0x262e176898a878b 0x39ea3c1c783008d 0x1c5c0234b5985da 0x2d6e61e80468e2f)) (q (w 0x11a5aecc35008d 0xbb40c74b679e06 0x2dbe76a8046831f 0x11a5bacd93008d) (w 0xbb46ca4b799a62 0x2df6652804696f7 0x259a5c4c2ed1aed 0x95c023496785da)))))) (q (q (q (q (q (w 0x2e2e1768dd884af 0x11a5c7c2ed1a09 0x2cd402340c38186 0xab61568046966b) (w 0x11a064c0c9008d 0xbb4164400f801e 0x187630e80468593 0x11a0a2c145008d)) (q (w 0xec0234035806a 0x66e0cd80468077 0x23a42bc857008d 0x23e4023408f85da) (w 0x15062a0804691f3 0x178a2e9c5d3008d 0x16b402345e385da 0x3c607880468b5b))) (q (q (w 0x108247ec8fd008d 0x1484023442185da 0x11e5c180468a43 0x2b203fc2ed00fd) (w 0x1a0452a40ad85da 0x8400f82ed89de 0x2e0e26180b08043 0xff448c848f1165)) (q (w 0xdc40e6872d0596 0x21ac3e888070e02 0x124c490448f9142 0x2e46365870711d2) (w 0x734247834116cd 0x2e7441e448f907a 0x123e24781cd0e5a 0x2d9e09b81310fa9)))) (q (q (q (w 0x20f4459833b210d 0x1ebc2d24b93916a 0xddc60e87770a76 0x378c7508dcd0972) (w 0x23a414785950926 0x22ec13186cb1272 0x22f4087841f1232 0xf3c5b28503062a)) (q (w 0x123c45b85cd0752 0x3ee41a082d50e5a 0x2e4c43587d1100e 0x1cb42dd8cdc883f) (w 0x22d428a83f28a77 0x14ec45e8e4f0c52 0x277c45d81eb156e 0x107c1fe8371073a))) (q (q (w 0x1aa4165872d091e 0x21ac41e8fb90682 0x180220fc1cd1726 0x14ee317867508e6) (w 0x1a5c34e8a2b0c1d 0x170c5138651132a 0x2ab425145a58852 0xb8435144a38c1a)) (q (w 0x2ac458546df8dbe 0x5a422a47af9452 0xb841c6830c8fa3 0x2ac653086029457) (w 0xdf248fc531123d 0x1ab445c437d86ea 0xec458a887c9173 0x2e4e0e08de2962b))))) (q (q (q (q (w 0x16542ce8f1b115d 0x31ec454879b08d2 0x1da479289ae972f 0x238c41d814b172e) (w 0x2e5e43e88a10226 0x188e09f8623169d 0xdec06989b900c5 0x10fc5fa49b99152)) (q (w 0x188c45689b91766 0x8844578087114e 0x23dc0a58ae31bbe 0x8864508113172e) (w 0x193404886f5054d 0x3c6c1e78ab70b2a 0x229a21fc2cb172a 0x1fa421f88af12d2))) (q (q (w 0x6ac0d881af10fa 0x20ec45081130442 0x367c22c85128443 0x11b42138cd8887f) (w 0x169c76b85ef135e 0x1cb40e683190ee6 0xb540b3805901a6 0x16542d185a110fa)) (q (w 0x1d4c58a83b7076a 0x14d445386f9087e 0x44c11088a31076 0x1a94450813f1152) (w 0x21d451942218d96 0x4dc1e8831f15ae 0xcdc4ba87830262 0x145c41d431f8432)))) (q (q (q (w 0x1cac45388a50d62 0x14d66dc893888b3 0x1afc36e85bd0e1d 0x22941458b348bdf) (w 0x4022311c8a70762 0x7e407f8a2b0a42 0x17d411086c30c46 0xec414586b9114e)) (q (w 0xf7a311c83b114a 0x14f629e8ce91a4e 0x50439b84690f35 0x2fc00646f581b2) (w 0x21d62958b9e801b 0x21d643a89971105 0x20da3c9c7931105 0x21243ac5b510ea))) (q (q (w 0x16d404748f789ba 0x1a54185408f8a5e 0xb2c0f049698d0a 0x3cc073845483c3) (w 0x13c4237819c92eb 0xde476b419d89da 0x18aa237c29f1e7a 0x1ab4377894108e2)) (q (w 0x2f8c4ad499786f6 0x25c1cd8ac2935f 0xb4c18540978e52 0x26e626d8c2e8737) (w 0x277c56bc7511ec5 0x370a58ac0df0016 0x159c39c837b09d2 0xa3c14989ea89d3)))))))) (q (q (q (q (q (q (w 0x7ce0f988bc966b 0x1e2e129878b0775 0x27520f9c1f31079 0x106458449d585c6) (w 0x2c2448789489613 0x3f441e86131d4a 0x2d3e07a81649613 0xdc441e80f51519)) (q (w 0x3a941548242951b 0x8e25cac1f90c26 0x1c6215fc2bf2036 0x8e42a085bb0532) (w 0x6cc1d4820b1162 0xfac1f28cd10632 0xafc3f5886b07c2 0x184c7528a8d0212))) (q (q (w 0x2b2c43589690076 0x3d418582e105a6 0xee5ca81f90d72 0x2e5401d89c502b5) (w 0x184c7528a8d01ea 0x14cc64f403b907a 0xb8c5b782030faa 0x1ae407a88f3136a)) (q (w 0xec43f8b09091e 0xee01d887f038a 0x1c8c1e781bf18f1 0xafe326887f0596) (w 0x2ab46a585c11839 0xafc1e787150ce6 0x20f443f87230596 0xdec2c188c6857f)))) (q (q (q (w 0x15064a6887687cb 0x184e26d84d912a1 0x1802423c05b108d 0xf0a4a8c63103fe) (w 0x271606c83c38b3a 0x1802546c6911841 0x1a943754b0996fe 0x2e564cd871096ff)) (q (w 0x25c25cbc00f1085 0xdec28d885d05a6 0x1c0c04a883706a2 0x210242ec6a50ff6) (w 0x343b64971972e 0x3c3a988348edb 0x2e5c35d8716972f 0x210c3b6837106f6))) (q (q (w 0x129e25383e69733 0x194a3c6c72d0f19 0x2e7642086c50bea 0x21043ca827312c1) (w 0x2f45fd4ba59086 0x2db42d58cd309fa 0x1b0c35b836d045e 0x210c4208795174a)) (q (w 0x33aa05ec52b09ae 0x7042f3436d8e42 0x21022f3c5830b72 0x179c4b0884304e6) (w 0x3dc84187fa8bcf 0x131424087df01a2 0x136404283e30d0e 0x1e3441b81c10bce))))) (q (q (q (q (w 0x3bdc27b8b8887c7 0x2e5c31481c10a2a 0x14c43fd81e31c9e 0x20dc05e883d0eda) (w 0x210435b88430b06 0x281c14b44d987c6 0x12541b6865d127a 0x36cc0528645093a)) (q (w 0x210426c884b0e42 0xa5e2c180bd1086 0x1c840bd80a51085 0xdc42c181c10e2e) (w 0x20dc14b837b0d76 0xdb605e883d0eda 0xa5c1b68b991095 0x1fec41b81c10b06))) (q (q (w 0x2f441e83e30a62 0xae4290904e852f 0x7342c181030e2e 0x2b0c1a686bb0e5a) (w 0xa5c42181cd0e5a 0xae61b883e30a62 0x6921b6c11911d5 0x1b540b681011962)) (q (w 0x1e9c62a44d98b5e 0x154c61483fd0b72 0x13641b681090e5a 0x2f441e8583109e) (w 0x7341f185310ff6 0xdc415c8297078e 0x143c08983b88573 0x274416c84d10f1e)))) (q (q (q (w 0x2541f0893105b3 0xdb621288450eda 0xdb426cc0e11c85 0x393c36586ef08e2) (w 0x1fec35280950572 0x13942e6876d0a62 0xf8c2128297108a 0x13621b6c0bd107a)) (q (w 0x1bbc23885cd108a 0xbda27bc0950d96 0x1cb441587cf0f56 0x13dc04a85cd1486) (w 0xaec1da835d106a 0x393c36586ef08e2 0x1fec35280950572 0xf84272876d0a62))) (q (q (w 0x2f441e8425052e 0x1364583435d87c6 0x11c4212835d06da 0xae472786cb0dde) (w 0x20f43b686a5012a 0x211427285cd017a 0x2114601435d852e 0xdb604a85cd09ca)) (q (w 0x15b41dc87850f51 0xdb458385130226 0x14c43fd8e4f08e2 0x32f41f084e50b9a) (w 0x1b2c15c86ef06ba 0x1a941f18297012a 0xf8e05e883d0eda 0x9fc2438c850ce1)))))) (q (q (q (q (w 0x190441a8e4318aa 0x24c45e7851306a6 0x32f4396836d07c6 0x1bbc238862906ba) (w 0x25415c8e4f0d96 0x2f441e876d0d4a 0xa5c42284e50b9a 0x23a4070836c84ff)) (q (w 0x393c377847104fe 0xa5c04a86cb0572 0x2f441e876d0d4a 0x138c1bb9072817b) (w 0xf844e8856105b2 0x23a415b8e11108a 0x167435286cb08d6 0x2f441f876d08be))) (q (q (w 0x34242b089d084ff 0x211422f827f106e 0x167423582b71c22 0x1a9436580bd107e) (w 0x36044e8427f8eda 0xadc70888450362 0x1a94365859d08d6 0x1bd417b42978eda)) (q (w 0x2e7442142b98da6 0x20dc42782b9090e 0x1a042688111052e 0x28444f18513106a) (w 0x19042aa846b04fe 0x211470886cb0b3a 0x20fc3b686a50a0a 0x6c44fc427f817a)))) (q (q (q (w 0x20fc13f8095106e 0x7fc5854297817a 0x40c15cca29061a 0x210410e86bb05be) (w 0x1fcc3dc834f10ba 0x20d400d86c107b6 0x4240888113021a 0x10c39f421d827e)) (q (w 0x8742898ae30296 0x1764234856108a2 0x212c3b688450aaa 0x9fc04a88370362) (w 0x10e14b80bd107e 0x7f61cf81fd0619 0xef459c881d10bd 0x34c14487370e7e))) (q (q (w 0x36741bd851b141e 0x1a94422883512e2 0x51c02182970eda 0x6c40a5806515c6) (w 0x20fc13f8095106e 0x146c76b435d817a 0x21e51a808714ea 0x2ef42b481e908a1)) (q (w 0x21c5d982dd01ca 0x2b8c0a5806506ba 0x1a942728845028e 0x25441b81b10eda) (w 0x10c2cb829704fe 0x43c0bd107e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,3910970977696532963332),(4,140204712976574),(5,25995041347460474903658517),(6,8322211925),(7,127008962437172),(8,119860593524869),(9,8523265057949247488166),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(16,35061984954021302178488325),(23,66498447197157976790220944),(24,139649050722388),(25,14228693133),(26,138548733771828),(29,8449572657244570042420),(33,959359085915594777),(35,9003002018649834405940),(38,15100207189),(42,9445746396066469290144),(44,572025875844210733),(46,35062759892945772688343046),(47,67103315980369258987192455),(49,17614035674735994145716470661859393540),(63,544758000260230664915667525685),(66,137454054760658),(67,959359085445324822),(68,7859236318339858276500),(69,8080633277118218895492),(71,571996308160163752784331743285),(74,12953387134),(75,139101174431904),(80,1139541562978214096),(81,1765441293854621702),(82,1148544913942167758),(83,1148555359436914881),(85,8781690615065086386311),(86,8302030241946846535733),(92,15302402225),(93,77380661434350473959882838),(94,15101239464),(95,16979255381),(96,9408852909568250511553),(97,8449626697142906290228),(98,8191075029339883053191),(99,127008962699471),(100,125909249400884),(101,990910129816936500),(112,563013731471810620),(116,84122639949876),(118,10000425012),(120,9002970478055991173172),(122,10268876852),(124,84122639835188),(126,117108257234996),(127,10000310324),(129,14295408692),(130,117107988668468),(131,1130533264211607716),(134,1842020078028251140),(140,29138736037893),(142,3173083187703512612868),(161,232759024658543935502294384661),(162,7932928714642998607924),(172,9335092958719265833129),(179,391843407707971604),(184,38387305766268418042265644),(185,1126020867820282043),(186,118210050556051),(189,9445881507354093674656),(190,7121299000295003660429),(191,549712177088217122676359151752),(193,5111721884058794669231065699352716),(197,562985691509088288),(199,1139537709519003701),(200,51682885427207),(201,1004423675800354956),(204,571983915489803958286568579094),(205,1139528917520515124),(206,1416255229237827490728993231439817550812348436),(211,1013431974700990606),(234,990898032773046412),(237,8522967772538641825847),(238,8301827550826086908040),(240,9445764413762775294121),(241,16980287575),(242,7181353014),(243,631415012194254306317853589671),(247,160531650748420),(248,95119098552372),(249,7896075746246969507926),(251,92919806599220),(252,125905424130100),(254,9002812843821622140980),(255,125905692565556),(257,125905155432500),(258,1099005318041018564),(259,604183654732187160241427783732),(260,1026915284114505781),(263,161631296610310),(270,67961953826373246551747748364057518103),(271,1130524467044843668),(272,64685353340895791487049753),(273,8523364137141049639047),(275,77077507516117049700319382),(276,101709120962584),(279,9076811514592278274198),(290,1148544913740587177),(292,3910970979345934680080),(293,106115557081140),(294,69215615381411441928478740),(295,1071983720276615343),(296,1148544912532709552),(297,1806001728584532012),(299,8523287575396688756788),(300,9445804942310728138925),(302,423386199433338905),(303,391851654649405465),(304,12483674284),(312,8523413695980551848104),(313,8523427206229543993549),(314,9408771827179080302737),(316,73752408055824055025148037),(317,9445746394417000456352),(319,959359088130187289),(320,138554371768461),(325,572025876515373109),(331,959359085445767193),(335,4279937391515544993798),(336,1040455773166428295),(337,1139528367697231896),(338,9076838540038198648975),(342,8523427202928055885876),(347,572025878663061551),(348,77078024042962763029577780),(349,123706333732928),(351,140202094542912),(353,869292044929081486),(356,77380587548294986983604277),(360,1393962651979238348315327651178898792192057369),(364,1416248423091785172243318114966182570918002713),(367,12282388532),(368,12550823988),(369,12013690932),(372,74357940935334443680751763),(373,8707709976289488437393),(374,35061985021590690825707540),(376,30238247649287),(377,32988905898004),(380,314462765019847561098163421208),(381,1153060608197492924),(382,139102583947432),(383,16980410582),(384,8707894651365021622478),(385,15089819488501457166344),(386,846777896022474804),(387,9002857885867223318580),(388,9002857885867223187508),(389,9002839868169239298100),(390,9002857882567748780084),(391,101166680678452),(393,38388006882171852031696951),(395,571995401465826033167269027893),(399,127005875314740),(400,1153027620231151792),(401,53332018831392),(403,8781690634858510205062),(404,855785096552431766),(408,9076653869361651695668),(409,118209782120595),(410,287234129043011769865255198740),(411,101717107875892),(412,101717107744820),(416,106115288604724),(417,106115288473652),(418,101716168220724),(420,864792845495894069),(421,864792845495762997),(422,833265997897203765),(423,609124534778335596562311479446),(424,864792844556238901),(427,33539064520726),(431,9335151506615074267348),(433,9445881521099734106327),(436,71334445664062866655125668),(437,140200014716980),(439,860288146155643045),(446,15089999660526313381934),(448,32038895677780574549164076),(449,37480611406061045989883948),(450,37480611392548597437677612),(451,1842018980529963033),(452,1148555359436914871),(453,1153045214564941969),(454,12685107252),(455,139100906020916),(456,4612122914325856264217),(457,106115557072948),(458,140202699489448),(459,139101174472756),(461,9002839860471583375411),(463,12684992564),(464,139100905906228),(465,16980090932),(467,9298023808194401632309),(478,38085074311363111413989420),(479,139103321989303),(480,8781690633207967834281),(481,4685909891718528049156),(482,9445872497402972569652),(484,140203236270263),(486,69825297276990),(488,12819292332),(490,17114554581),(495,1139534415213011140),(498,76170481055921719178928181),(503,391851654649405462),(504,12483698833),(505,77380550654806287996919993),(508,1013427578131185728),(509,2576175536713586101950408737398828),(513,108311694327940),(514,109411205955716),(515,116008275722372),(516,124804368744580),(520,959367337219244164),(525,4612122919273994133529),(526,116561924366468),(527,123709421002838),(528,73753293571608184184176693),(534,8265109703064537825376),(536,117661570228358),(537,9408947489558740271319),(538,571985728915503451014106456151),(540,38386973832974677137629204),(541,9445881522747726225598),(542,8117436692174384349329),(543,8522967770889374326806),(548,68010194893606654997430422),(550,3910970977696532963349),(551,936843840987472014),(552,1837526928123871308),(554,112709740839044),(555,633901772974213054943788105896),(556,1139534415011520596),(557,113809252466820),(559,69827377619015),(560,120406322233476),(561,3342435),(565,4612235521360111845453),(566,563017031415865413),(567,19275956035250212647053680357761236998),(571,1099004218328096973),(573,1139535514053419196),(574,1769943792292634630),(575,1135037413527888044),(576,1098998720098902164),(577,1135030266232471759),(578,562985691240636436),(580,139103590686939),(582,69827377635407),(583,1013427578131193942),(587,9408852910117939150934),(589,123315045764138898188501036),(593,633899657833711630902858481830),(594,932349587209011350),(595,122106193817080500771586080),(596,77078319199902630703136940),(605,77379554490089513927573649),(608,4990029902014879386033711494602885),(618,14351972260597132320786),(624,2535588431260955792808643597402144),(627,1031425482019938356),(628,8449171789044414685237),(632,50583239688212),(634,21442624430087),(637,1035911483689017377),(641,34088551882774),(645,609136323132846051200046915634),(648,123709353918617),(650,1062976521022120100),(651,77380587606842882255388841),(653,562985691106353184),(656,127008962355252),(658,2535588431865418743148354831089696),(659,9408852906269715611783),(666,2576175537922954643422806941294636),(669,1153047412446986404),(670,1139534415213011132),(671,53332421533776),(672,9297978736455073431572),(673,262472003489934794403223273493),(674,522450546083667988),(675,572007736318550042),(677,1012666992248721057792980467716),(678,139103590424753),(680,4686036002954126278716),(681,8302034753247484846248),(683,887255859863134228),(685,74357719596914759800504470),(687,2576175536713659902444100064493628),(695,134702926627003),(696,1139536614907355305),(709,139103657697473),(722,1148544913002586295),(723,2150173131189928839054456491794476),(724,7121289990348714901657),(726,69219010019235597269631028),(741,628941247698974383220416757902),(743,314473646127131479937817124940),(745,7785350241959946649652),(751,53332622712849),(752,123709488275664),(753,4381475898375874837300598340198453),(754,4021867631414518071340),(759,1153061708313092311),(761,3186787),(763,626473226745166383067178696836),(764,30238717452295),(765,139102516609076),(768,129757741613220),(770,4645206653715735392532303786188850),(771,1099002018633785491),(772,1148555909192319145),(775,130857387475110),(777,117112150016204),(778,74357719596934550942761128),(779,572025877991931983),(782,589330793846625478553500041268),(784,140202833838225),(785,64077754475566205757743129),(786,9445746394417134674080),(787,1013428127484280985),(789,200118431744044),(799,414377898519330841),(801,201218077605934),(807,2150150844943753257465207238885397),(809,9076870067985174937806),(811,232759024621528839717696741380),(812,628945781760990156851004973196),(815,631423777755140872551546732710),(817,1035947775090065607),(818,66498041373285356730941576),(819,287227478770277146952586117126),(820,1148557009174118615),(827,68726725247036),(828,68726725247027),(830,563009331411722291),(831,16980426966),(839,415986240173756770890245414932),(858,16980549684),(860,16443547700),(861,16443416628),(870,135805122830390),(872,2353021986329647209277567204425748),(874,986405429000274068),(879,77078097897519442973646900),(881,628949711360505988119847649435),(883,26297272838392929149165572),(888,140204712845519),(889,76473634929166983102111922),(892,8522967767039405907993),(894,1153060608667254972),(896,382838957366747161),(900,1148541614467752086),(906,1153061708313116862),(911,609136323133165828765366542398),(920,213856219611140),(921,2576175541549842854795327830474796),(922,216055242866692),(923,218254266122244),(924,4612100396326712680468),(925,1751958533056086060),(926,222652312633348),(927,224851335888900),(928,309517049934656576951461183520),(930,3252501),(931,12953575613),(932,16980426977),(934,3252503),(935,1144014372185055295),(936,14352044306644888641580),(937,8522967767039607234585),(939,382841706011369489),(940,3318049),(941,1139548160517644462),(943,3219749),(944,3252517),(946,3186983),(948,3252519),(949,207187024543793156),(950,11275305047),(951,1769972931565568044),(952,1751958535203831884),(953,1783483730447679532),(954,1769972933713313868),(955,1819512527466643500),(956,1842030525603495980),(960,999919526551429270),(961,1040435979809529908),(965,38085074315869460088864812),(968,283748218209091588),(969,8523377663884393971776),(971,1148544913942167745),(972,1824016129241759820),(973,1783483732595425356),(974,14647120165776485146642),(975,14757823148216879308818),(976,3252323),(977,8523368657784918974599),(978,66498779238549104538820742),(981,8214690355266556165292223898001429),(982,138552828133500),(983,77077138351539348116217908),(984,9445872500154771898583),(985,1139531663681945745),(986,80273342496875),(987,1139528366354497600),(988,92368775725188),(989,125354124558468),(990,954843394345042004),(991,864771401797632064),(995,4612122915425703338009),(997,8781690611767021191318),(998,1134987379439861884),(1000,112710344818820),(1001,1143994578694602878),(1002,963850593599782998),(1003,819735405523927094),(1004,126453636186244),(1006,1153060608197230779),(1008,1144038014773264510),(1011,3099161103420054618116),(1017,14295687315),(1018,125901396811813),(1020,8523368657785120546951),(1022,8302016735550037934284),(1025,684627416702812184),(1032,68726724976693),(1035,9335178524913699397684),(1036,7932928714643804070023),(1037,1040449722765156487),(1039,1008886589873487968),(1040,1108012517094187177),(1041,1026939476591665204),(1042,6752269527285920596103),(1043,32989040254996),(1044,1148556458747240655),(1046,382843355748802580),(1047,563000536661000252),(1048,855785096552194183),(1049,126458938441940),(1052,38388006958721498878427180),(1059,9076694405056833142919),(1062,8523265060148270596249),(1064,7084373967159050666048),(1065,490925348289355796),(1066,572025875709927444),(1067,138546787024920),(1068,139103255052384),(1069,73752924623186772911931540),(1071,563013732343971899),(1072,1148538314254712982),(1073,1031444175261311109),(1075,887309742174822532),(1082,8523409190181766955072),(1085,1324088530372313094),(1092,572024230267854903),(1095,9408970011955728621740),(1096,1153052361860325581),(1097,1040450275608510599),(1098,572008835561209860),(1099,563003285440143392),(1100,8449437541009076674612),(1101,9408668240540568223894),(1102,69520835582720337681768598),(1103,1787980734951243780),(1109,1148538314254655638),(1116,4612172442925298786324),(1122,6789226075724599967870),(1127,140204243140801),(1131,1139534415212847257),(1135,869295895434543239),(1137,53332421566486),(1139,846777896357896244),(1140,69827377741886),(1142,127008023109798),(1143,140204712845364),(1144,108313439240333),(1145,1098984423897112628),(1146,130857387319462),(1147,137454054760663),(1148,74357940876775552487440436),(1149,572017630178107414),(1150,954845043612090420),(1151,51682885394454),(1152,1139544861244399800),(1153,9371810785588281720979),(1154,53332153114644),(1155,999917328870719671),(1156,140202162692249),(1157,572025879938170940),(1158,846764700742025268),(1159,84122774044758),(1160,727992162191468812486081421316),(1161,130306355986516),(1162,1148544913069760644),(1163,936832844864520327),(1164,12953575596),(1165,7969862735735947444360),(1166,423386197420032007),(1167,9003024534996757192852),(1168,32040076422541273759072332),(1169,563017030140862524),(1170,9335151505514958430376),(1171,1153061707843354796),(1172,1148519072331612310),(1173,139103590695108),(1174,851249055560015940),(1175,101709120978968),(1176,69827377872990),(1177,382836208453320729),(1178,1013431426019287174),(1179,123709488275508),(1180,69827377872958),(1181,29319845718424221232062489),(1182,1148544913673683120),(1183,572024229194113079),(1184,563017030878896181),(1185,959367887646474292),(1186,9076811516241478590662),(1187,855768601864618126),(1188,828746454143238280),(1189,106115355779241),(1190,30240126828564),(1191,69825095983126),(1192,125907236134964),(1193,999883789940473998),(1194,105015239254048),(1195,3099161102320341663748),(1196,2353021985120352418747718345891846),(1197,32039854985043497118449708),(1198,1153060606586519697),(1199,1098981675520647220),(1200,119860593524904),(1201,106114214690868),(1202,91812912341014),(1203,864759856120029237),(1204,1112490274037334068),(1205,9445881489759491457177),(1206,1139528367697559616),(1207,571993285661066193087746924678),(1209,139102986444973),(1210,112710210723974),(1211,26297235877349137984954372),(1212,2576128482599275283236973575503878),(1213,12819341489),(1214,140203236311079),(1215,963872035351216180),(1216,563017027187785773),(1217,7674566190327542120583),(1218,101715093667892),(1219,125359426887766),(1220,968379483135443008),(1221,9372085527150213128245),(1222,571992890495336480),(1223,945853788350218387),(1224,945856537129287827),(1225,990909028627644563),(1226,1071983718196240553),(1227,13429792702688546693164),(1228,1103486374659940518),(1229,140200551833772),(1230,9297843613625530097688),(1231,4612208489316315996228),(1232,88520954478656),(1233,123709488152729),(1234,69825498669118),(1235,166650780076638213),(1236,65289927187904617560219783),(1237,1139534415481462938),(1238,9408663727593414115380),(1239,21103969149529793086522170411032346656),(1240,8302039254097527931048),(1241,36876517548240342119710770),(1242,12953559092),(1243,7969961819877632319636),(1244,73752887684684618646315140),(1245,8523220012053610373207),(1246,65893984233305267651092620),(1247,42540468488704677714845312379259879516),(1248,73752444949314401802625076),(1249,9445872482560236716185),(1250,38386973832958183657906197),(1251,571992890495352870),(1252,7969822190145161461893),(1253,1040455223410811033),(1254,19275956097152051163218941701987237908),(1255,77380661420849021664755887),(1256,4095654615407280095278),(1257,522446696249237523),(1258,959349193935314996),(1259,869298637636034585),(1260,9445881522749001547998),(1261,2353021985120352418747715929972756),(1262,139100905914420),(1263,522450545815232548),(1264,851249057237991532),(1266,1153061708849930412),(1267,16980336855),(1268,1139536614974398628),(1269,34088551882790),(1270,16980091054),(1271,628940642424331268322118254734),(1272,74357940746170611323273268),(1273,75566866777478066511241399),(1274,74357940935341591244529847),(1275,77379554481079015601078406),(1276,53332153065504),(1277,1139511873076502580),(1278,51682885673030),(1279,69827377856604),(1280,571992890495377446),(1281,1004422578101125288),(1282,1013422079700615318),(1283,140753461969069),(1284,563003286044237856),(1285,833265998501306502),(1286,140204578291884),(1287,562985691106377760),(1288,4685909891719534927897),(1289,140750441873584),(1290,522470888793849933),(1291,9002857885867558862900),(1292,58034638010511503456116761),(1293,139100503089204),(1294,9445868003702573760684),(1295,1148539963320828054),(1296,74357940935341591244529842),(1297,4685909891720541552693),(1298,130855843790957),(1299,1148544913740849359),(1300,12685000756),(1301,1098981124422664244),(1302,81919790981188),(1303,9445602261634053832756),(1304,1040433780048076967),(1305,846777894210412596),(1306,292764215503224854),(1307,62871226962398830050476096),(1308,53332488495121),(1309,37178748890543561690587156),(1310,968391031027605556),(1311,4612122914324849532953),(1312,75566940623001156505264275),(1313,1648387290794016846),(1314,563009333559468052),(1315,9002839868169843277876),(1316,9076626847213594787892),(1317,1148555359436914878),(1318,139103322087600),(1319,137453853434069),(1320,604180027954728311956192665652),(1321,8449437545956878884916),(1322,382835108740366361),(1323,990895282383364229),(1324,92368640614409),(1325,84122774044726),(1326,1022420481855488052),(1327,1130530511204114494),(1328,1022418281489924148),(1329,14429610036),(1330,63174011882691587900489888),(1331,9002880406064718839860),(1332,116562259910788),(1333,1040457421293019302),(1334,7121298999747529801873),(1335,499942443484299308),(1336,8523287566048020906046),(1337,1153060605781205159),(1338,30240126844950),(1339,122060555886739),(1340,125356741148724),(1341,1031448573777313925),(1342,92368977051700),(1343,1148555359906676919),(1344,238708374114467845),(1345,77380034145971123476807814),(1346,9076770979996205498463),(1347,8522967772538641850423),(1348,7674638263316085088398),(1349,8117414164280642797701),(1350,1148548762098712766),(1351,633901773121827541580049457358),(1352,9003002017000365522965),(1353,1144031964371361887),(1354,9076653868810956357684),(1355,1148553160883421371),(1356,1040437078246555702),(1357,936832844864536709),(1358,6789122479188067024919),(1359,968358592548855860),(1360,139102651064473),(1361,1031425481684066356),(1362,999917329071923353),(1363,38085074455495893823635532),(1364,113260906021007),(1365,9002984003701568995476),(1366,140753461944496),(1367,7674633757517434462344),(1368,73752924488084831673155636),(1369,77077544414117043620905126),(1370,15053020599040051159118),(1371,12953559214),(1372,9445881521099733999806),(1373,9003042556540749717573),(1374,4612235521357964099629),(1375,436884902009765913),(1376,7859141735599247138868),(1378,9445746394417134698656),(1379,9445746394417134690464),(1380,9445746396066469306528),(1381,8449437548706731819060),(1382,77380587606836832525320352),(1383,140199611998260),(1384,65289927187891973176582196),(1385,1139511871801598004),(1386,63777626210742464689619076),(1387,32038932580274271418621956),(1388,8449622214436684669076),(1389,95119098388615),(1390,572025878461538351),(1391,69827377725500),(1392,563013732344012859),(1393,17593863946245),(1394,604180029024783576820607852604),(1395,959376132037197876),(1396,9076811516241478590614),(1397,959367337286344756),(1398,990895284665188500),(1399,16913170549),(1400,9002857885316863524916),(1401,1112492474402897972),(1402,8117526762517664243845),(1403,8191210148874247389319),(1404,9076622339214444511284),(1405,8264825944947502260245),(1406,1031430429486555188),(1407,684629065969598488),(1408,1040457422433992870),(1409,8523220017003157962804),(1410,74355727132375417770549383),(1411,69827377741871),(1412,8449491581454282096700),(1413,140199410892852),(1414,846777895082942516),(1415,1031427681043161140),(1416,9335065917327406268468),(1417,1153052361591742640),(1418,157908632266757292550302390151774378065941),(1419,8523251547150365376687),(1420,17114456257),(1421,123709488275639),(1422,8301827554674377588872),(1423,8117414159882596286597),(1424,9335151509363249086587),(1425,140203236270257),(1426,828757999954894900),(1427,9445746381770670342316),(1428,1139534415213011092),(1429,1148541614467588280),(1430,69825498677327),(1431,8191327264458147291289),(1432,1139536614974136372),(1433,869295895434543257),(1434,61026586763311),(1435,292766964148076561),(1437,140751448563901),(1438,1040455223410622617),(1439,139103322226833),(1440,968379483134885942),(1441,8449563654995467116596),(1442,140203236565127),(1443,4361173682034490242070852326752391),(1444,563000534983155732),(1445,7047444454062500708488),(1446,139100570148916),(1447,7969822190145161461812),(1448,139103724937380),(1449,1787959290313760772),(1450,7121289990348714803263),(1451,9335092958717722034229),(1452,1139494274447351832),(1453,1153060607593136180),(1454,73751264200036356721188916),(1455,131407076188294),(1456,2287643990609495269397),(1457,47832917008403),(1458,34088551653395),(1459,963870935705747542),(1460,522470889196527684),(1461,572010485097603104),(1463,7121289979352054923316),(1464,999917327729746074),(1465,6789163015433339715717),(1466,8301863579623441367092),(1467,1031444175731146949),(1468,8117526774614708133940),(1469,92370050850869),(1470,8117553797861739757620),(1471,68727664902236),(1472,1139548160517644476),(1473,7563957791725995524232),(1474,123315045764145496264917068),(1475,77380661434362020106969276),(1476,623988277804216882916081434677),(1477,5111711973284187454607561032073269),(1478,69822679752751),(1479,819713961758441525),(1480,314474552821491685660534865982),(1481,140752589668557),(1482,77380661420849021798768812),(1485,138546250604604),(1487,1040453574210543748),(1488,125358017388685),(1489,66498890031626629103747220),(1490,119861197578408),(1491,68727262240860),(1492,563013731270230075),(1493,9408965508355497582782),(1494,69827176046639),(1495,140200686092464),(1497,3099287203109908037636),(1499,8449622213886928781460),(1500,116561924366501),(1501,16980287681),(1502,4612208486566060204064),(1503,563013731270271035),(1504,68726725238869),(1505,1004420927289540672),(1506,1135029716073300092),(1508,1153060606787821713),(1510,968378385771675814),(1511,69825297080375),(1512,1139544860908855470),(1513,8523702366),(1514,7305658333200229924999),(1516,950363987329343654),(1517,141295700901952),(1520,9003002018100078477460),(1521,572024229395554336),(1522,572025876515348512),(1523,1004420926618452022),(1524,108312969494662),(1525,74356059178275094559817878),(1527,125358956986572),(1528,9408807865323961450646),(1532,9408947493956987895931),(1534,572024229395554366),(1535,69826370822199),(1536,1148557009711014095),(1539,932341890627543180),(1540,1139528367697477686),(1541,1139548709937668268),(1542,4021867639112441888812),(1544,4949465081598539522601394424545431),(1545,563003286044188704),(1546,63778855731250),(1547,571992890025566240),(1548,127008761110703),(1550,981902380337037398),(1553,33539064520742),(1554,9335151509363248971948),(1555,1148553159809441964),(1556,1153027620231151761),(1557,604181237950540141056274514052),(1558,105011884048467),(1559,73752887684684622807072900),(1560,391843405828882440),(1561,112711687209105),(1565,9445746381771073061038),(1567,1026940575633998021),(1568,604183655986736918782690312340),(1569,77380661402830224773333190),(1571,14942434715138039472204),(1572,14610393321811267543116),(1573,1004420928631717972),(1574,1153048512159940783),(1575,1148536114828992690),(1576,77078245480472634096861318),(1577,563003284902903825),(1578,12953534641),(1582,8523395679381877997718),(1583,9297978721614351212598),(1586,15436669071),(1587,140204712829133),(1588,936844940499099788),(1590,562985691106394148),(1591,6493974569610130817159),(1592,74356870695382405681807455),(1596,9445602264932790157472),(1598,53332622385169),(1600,4685909879624235933721),(1601,67102983767830900373586054),(1603,92369245626500),(1604,140203236532443),(1605,1153060609606852828),(1607,999903581149773966),(1608,125907840303268),(1609,549703715124096755021718438033),(1610,7010591510958125006983),(1611,131404995559591),(1612,436884902144081945),(1614,6198795139783477764230),(1615,7969822190145161560199),(1619,563000534983155748),(1620,4686035998007666155573),(1621,92369245610118),(1622,1099008066954502308),(1623,6789122479188201316485),(1625,9076770979996407218326),(1629,1319612970976264268),(1633,47832447107091),(1634,563003285842878496),(1636,563017029335531597),(1638,131404458352765),(1641,9003002018649834406021),(1643,436884899660742676),(1645,4501446953483360460853),(1647,32947139726638968994431054),(1648,1787975784867209222),(1649,9335065933273747423377),(1651,1153061709118496990),(1654,140204712960188),(1661,122106193731488467680346156),(1662,7748474768760792842387),(1663,423386197419933721),(1665,68009936535594184767242373),(1667,9076770979996205965462),(1669,1148555359436914863),(1670,9002984002601856114836),(1671,1153052360249286825),(1673,572025878461554743),(1674,522468140014272531),(1677,8191327264457945718919),(1678,999917878962151559),(1679,4612068860133533720601),(1680,9076838537839242788999),(1684,53327991848977),(1685,4686035998007800373303),(1686,562982942461566996),(1687,66498521056200662296297620),(1689,9076798001593970188423),(1691,1130525566757953671),(1692,77380070940361938091606176),(1699,571992890830938160),(1701,1153061706366836926),(1703,3914970574576625371637837124608087),(1704,77379554490087314971697305),(1705,571992890495352854),(1706,571992890495377430),(1707,9076798003793396162695),(1710,923334691372802184),(1713,1153061706299728048),(1714,609136020754362200886062203014),(1717,83016819294246),(1719,1108005919353659542),(1720,9076626847212990808211),(1721,17046528094),(1722,8302007711856162185364),(1724,1148536114761842854),(1725,1139536614907412668),(1726,7932955736241568268438),(1727,140204712960220),(1729,549703714607479820272136208520),(1732,7969880750134456926341),(1733,8302025743848535490655),(1734,9335178535360133562461),(1736,1008890439305035872),(1742,4612122903329531928601),(1743,423386197419933718),(1746,84122639843412),(1747,981897982155816976),(1748,1648387288914878542),(1749,968375087236694163),(1750,8523251547150365376678),(1751,47834460635158),(1752,67625804152854),(1753,140203236565190),(1754,9445746396616225054880),(1755,140203236311206),(1756,314468809833471633321831620652),(1757,1103503969262198971),(1759,139103590645953),(1761,563003285440069692),(1762,981897982155882520),(1765,77380661434359821083853020),(1766,20771662150582959212592493219796893702),(1767,855785096552431769),(1768,563017029805056045),(1769,3209981195393813356548),(1770,554661822953447983371139596436),(1771,218256011206660),(1773,563000534513369133),(1774,391858251249369095),(1775,4685909891719199383574),(1777,1153045214564819104),(1778,17181450424),(1779,140204712960183),(1782,828762948495523990),(1785,9003042556543971393685),(1786,4612235521359776063533),(1791,84023517582450822507331602),(1793,67103352950413652806238343),(1795,97317584117822),(1796,9408947481311798935702),(1797,1040455223477985427),(1798,77379554359468630516039833),(1800,572025879535558743),(1802,8523395679932775022742),(1803,140752589643984),(1804,65289115526649130328965268),(1807,1787976884513071108),(1811,262462935402449922381748289542),(1813,138546250604636),(1814,198178725777424388),(1816,1008926177124515936),(1817,32039855016569794759639046),(1818,1139532215585275928),(1819,999917878961954963),(1821,77379554481079565961142425),(1822,1824004580007124998),(1826,986405427121127564),(1827,35061062616831362206941190),(1828,1153051809688305837),(1829,69824827506767),(1831,69827377856572),(1832,14610298741271156154444),(1833,609138439122577824249869156520),(1834,562985690569318417),(1836,391847256133115929),(1840,4612208489316181753876),(1841,572025878663061566),(1842,117661570228361),(1843,7969952812678377578646),(1845,1108016365720846471),(1846,8449599695888791535749),(1847,1842001386330562566),(1849,1787946645930033170),(1850,74356870835014338048475289),(1851,4686035998007800537143),(1852,382835107062530056),(1854,2150096368932785118902809983655958),(1855,14610384314611744284750),(1856,8302034738402198470798),(1857,73752777022235678772707524),(1858,20771337609743962300899133998844182560),(1859,116561924366485),(1860,3210048751038498021398),(1861,9408979023552426246357),(1862,68725986926624),(1864,7896134314484615553175),(1866,139103523545184),(1869,247727118711201797),(1871,4685909891719199383577),(1874,7895967656007152246870),(1878,436884902143983641),(1879,563013729055580196),(1884,9372080965826292457557),(1887,7121298999747529801881),(1890,572010485164728400),(1891,382843355748802585),(1892,828762947891437631),(1893,1148543262258602160),(1895,262460819782234068283491016708),(1899,3910970977696532979718),(1900,14905541226988472623148),(1901,67102983902946036691419280),(1902,563017029469773901),(1903,139104060448961),(1905,105014568083509),(1907,562985691240636452),(1909,1153061709118496958),(1910,140203236565158),(1915,1099008066954502340),(1917,47834259185671),(1923,855785096552431751),(1924,14905446628856175190060),(1925,140203236540614),(1926,563013732343971891),(1927,981897982156128310),(1929,1135026966690889852),(1930,126458468614348),(1931,391858251249393671),(1932,7231862348606625349765),(1936,1099004218327802025),(1938,161634048204819),(1943,140754602934447),(1944,77077212192565436357984391),(1945,17114325164),(1949,477435990219538476),(1950,287221736446443471758726152198),(1956,1026904283628871701),(1962,52896740328292604724740232),(1964,6494042131851214160008),(1965,12483698857),(1967,11678351515),(1974,1139532215585603648),(1977,105007051874342),(1984,1153060609606852813),(1988,9076870067985174896847),(1989,314468810091798113996593373205),(1990,9076820505846466666662),(1995,1008906931979452512),(2006,9335065933273747808416),(2007,123708011643063),(2008,8191178623127905370262),(2009,141302344679488),(2011,572024227247915055),(2014,32038895686787773938122796),(2015,10773281375254831374340),(2017,1148518522240155671),(2022,1108012517094187174),(2024,1139534415548506272),(2026,1139548160047980764),(2027,1153060608197533870),(2037,12483657775),(2039,563003285440184340),(2042,9445746381770670342309),(2045,563000536661114948),(2047,35735805804561),(2052,9076838540036319576233),(2057,1143998428126150782),(2058,74356280539203979342659716),(2059,1035927981732978822),(2062,1135007721545826428),(2063,7121271971551084273725),(2065,131406002446473),(2069,851227062508625945),(2077,77380587570814082820317360),(2078,1040432130780610710),(2079,8707894643667500302468),(2080,864775251229179968),(2085,117661570228367),(2088,140204712976577),(2093,139103590695076),(2100,8191178622027588354190),(2103,7969822202790015082632),(2105,68727664771132),(2110,4685864843627626668057),(2112,17593863929873),(2113,35735805788177),(2114,1130507972356915350),(2118,4685909891720541560857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c10e8e8d08a1 0x6c414b80430b2e 0x9fc4258095106e 0x2f441f876d108a) (w 0x250c58b88428087 0x3f435d8a4707a2 0x10c3fd898505be 0x31541fb4087906a)) (q (w 0x71447989b505c2 0x2542ce88e90752 0x20fc3b688370452 0x1aec02187fb017a) (w 0x2042c689bc81cb 0x2c2c1ea8acf0f5e 0x20fc2ef80e483d3 0x30cc4b0421d817a))) (q (q (w 0x82c6cf810904ea 0xf743268091054e 0x1f7c1ea8acf03d2 0x1fec07e81bb043a) (w 0x1db4695884b0086 0x2f441f808701ca 0x2de42648efa843b 0x119400d84150a96)) (q (w 0x1ee46438af684ff 0x16342288a7704fe 0x166c2ca884508ca 0x1f4603427f8b2e) (w 0x2cda16ecacf052f 0x62c228877906fa 0xb743ef81b318a6 0x258404c81a9190e)))) (q (q (q (w 0x211414283dd04fe 0x165c2cd859507aa 0xfa4155837c8133 0x1e642288f0907ce) (w 0x98c3ef81b318a6 0x165c04c8b0b03d2 0x212c0dd821d0b36 0x3f404380e51a56)) (q (w 0x2f441f876d108a 0x238a043c0430ff6 0x12bc3b987991c3e 0x3a141d58f090046) (w 0xa246298ee71a5a 0xdec0d983e7141e 0x15844fc8c0c8133 0x2641de8bbf10be))) (q (q (w 0x146c50783e70512 0x1a9442281b318a6 0x20dc1bd80bd107e 0x1db40438703012a) (w 0x1634261807e8133 0x3ccc1f88a8880ff 0x2a6c6438275143e 0x25841ca8093097a)) (q (w 0x21c04c87df00fe 0xf5402187fb0376 0x2ddc20c808a8133 0x132442086b70a02) (w 0x15844e884871c96 0x20dc25b8ec50aba 0x3dc422809d0bbe 0xadc70880430ff6))))) (q (q (q (q (w 0x2a4c42586cb08d6 0x1a9405e883f0a0a 0x4240be40e58eda 0x258428986d51c8a) (w 0x6ec07b8487084a 0x29ba0c5c0430ff6 0x151c6e886ef06b2 0x1fc0c589d10ac2)) (q (w 0x1fec0dd8087108a 0x11ac15b8e110086 0x23a41d486a50d96 0x20dc3b680bd107e) (w 0x20fc2828a931096 0x39607287df017a 0x2e2442185151081 0x242c4a0855d0c52))) (q (q (w 0x1b2c07283e106f6 0x78c0dd80991096 0x3dc043876d0d4a 0x20f2021c0430ff6) (w 0x3ffa043c0431212 0xef474d82af16a6 0x1cec3bd87730362 0xdec1f588450512)) (q (w 0x20fc0d8851b1b3a 0xd3a04cc095106e 0x313c483852303ce 0xeac41a85c70276) (w 0x2641d488370d7e 0x21c3fd83511b3a 0x20fc4258095106e 0x10c41e84d7017a)))) (q (q (q (w 0x9a45f289ae810f 0x3edc1f585690ac2 0xdec48589410362 0x25ba04cc6a50d96) (w 0x63402b8c650102 0x14a47d880d10352 0x4ec2ca868f037e 0xa4c41a89310d8e)) (q (w 0x157442283a91b72 0xa1455b85610ad2 0x11443bc873300af 0x15843658be30ad2) (w 0xf420840e5908a 0x34c420873f1cda 0x215441a80d101b2 0x158422880e500b2))) (q (q (w 0x393c839855d0ad2 0x20dc021883d09ae 0x1b2c5f188450132 0x39604380bd107e) (w 0x1a3c2a182ef1365 0x20f4422805711d2 0xdfc35286cb17c6 0x15c31589fe80af)) (q (w 0x21143b8895b0f82 0x10c41e84d709ca 0x2f441f86cb17c6 0x1664504405786fe) (w 0x62c74680568317 0x21c04c883701ca 0x15e42280bd107e 0x15ec0b68b7b0311)))))) (q (q (q (q (q (w 0x20f44218ba50a2a 0x27fc31488410086 0x20fc0d580870ad2 0x2b744d240e5817a) (w 0x1f14606873b188e 0x1ba43158b2d0f82 0x6a42df896083cf 0x4e404683a9090e)) (q (w 0x17443d288e907f6 0x20fc422855d0ac2 0x6ac021883d017a 0x2cd438341e986e2) (w 0x79c0f489fe843b 0xdc41bf80e500fe 0x1f7c0d58845010e 0x2f441f8057035e))) (q (q (w 0x7a62df8a0281cb 0x9a60218ba51079 0x2dc413ac34d1925 0xb3c0f4826902da) (w 0x174447483a900fe 0x6bc3ef80e520e6 0x10c41e80570356 0x26441b813f0d96)) (q (w 0x211405e883f010e 0x2dc421e827480af 0x5b45d240e5837e 0x20f403f81e901ca) (w 0xd4c62a813f0086 0x20fc63e87df037e 0x375c624407f817a 0x15742b480d900fe)))) (q (q (q (w 0xb5c757907305ee 0x20dc02b824706ee 0x2f441f88450132 0x15e35280870d96) (w 0x157427e86b71081 0x1fec29680f709ae 0x1fe021883d00ae 0x7445d1857b1749)) (q (w 0x1bbc1b8837b106e 0x1fec29680f700fe 0x10c41e84d700ae 0x15e04386cb0d4a) (w 0x1b1c19c812f11f1 0x298c5f4407f8d76 0xc3449f85951c06 0x212c365890b06e2))) (q (q (w 0x20f2043c6950d7e 0x21a072c0430252 0x20d40728d070376 0x1a94240896100fe) (w 0x14b468689c1147a 0x10c41e84d701fa 0x1fe41b80570d76 0x3f403f8343136d)) (q (w 0x15c021883d0a5a 0x210c211827080ff 0x1f7c52c84b7088e 0x2f441f8043107a) (w 0x1ee409c80c4810f 0x1a5c04381bd04f2 0x5b45be8a4f0816 0x9a422e857b0b7e))))) (q (q (q (q (w 0x1aec021883d14c6 0x15c081807f0ff6 0x21244f3826880af 0x10e021883d00ae) (w 0x1fec37d902b1069 0x235c39583bf102e 0x26c202bc0431076 0x38ec2f58ac7097e)) (q (w 0x1fe39681df0a5e 0x79a043cdbf106d 0x27fc235835504de 0x1b2c47489230ace) (w 0x327405840bd8d4e 0x3cc43dc40b1922e 0xfc4058807d0102 0x171c0948a77143e))) (q (q (w 0x31631c89608163 0x1c7435f85b31b95 0x39602182fd0d62 0x1aac06e824d1d8d) (w 0x1b7447b41e986f6 0x1f407f818c848f 0x9a639385ec849b 0x173c138c9ed1641)) (q (w 0x1f7c2ec85db18d2 0x20fc63e81b116d2 0x20ec353884b108a 0xa645ad42758086) (w 0x1c9c52680a10592 0x28635885f508ee 0x31f43ef81bd04e9 0x119423b80a1107e)))) (q (q (q (w 0x102c0198039083a 0x2d444928ef7106e 0x17d43588d7f0c5a 0x9d642187fb0086) (w 0x9fe021841b1075 0x9fc41b80bd0129 0xa4e021883b108a 0x20ec02685b51079)) (q (w 0x146476d42998086 0xea4320860b0c1a 0x17b426288e91262 0x17d404a872d0bd6) (w 0x20f406382990d86 0x1fec149883f009a 0x10c41d82751092 0x3c3a742ab9086))) (q (q (w 0x20ec38181e911d2 0x22444b042c98086 0x31c3228c890e42 0x10c41d804d107a) (w 0x20dc0ec82aa859f 0x20fc167884b0592 0x1fec13a88490526 0x130404d42759086)) (q (w 0xa840e38b9f0352 0xea43a78c19025e 0x1c0c2fa88e90532 0x20dc29780c70d86) (w 0x20ec026883d00fe 0x1fe13a88430086 0x212439380a108ad 0x20f4063852f00fe))))))) (q (q (q (q (q (q (w 0x210c021883b009a 0x32ac3d9407f84ea 0x107423b891718d2 0x1f7c0dd80330072) (w 0x18b45a885df1dee 0x2f442486b1010e 0x17d4422807f107e 0x210c13a80431076)) (q (w 0x20f425580b080ff 0x17640d589fd0bae 0x1f7c021883b0ace 0x2124211883f0bbe) (w 0x35fc6d982cf106e 0x210c03f884b012a 0x9944ef407f84ea 0x267c0a18e60810f))) (q (q (w 0x13441f827f09d2 0x1a9c41e800d0996 0x26e41b80431076 0x2ef41c3848b0935) (w 0x6c41c880a18646 0x1d3c49c40b18ace 0x212432281439096 0x13a400742758c82)) (q (w 0x10c41d827504ff 0x9fc42442759092 0x9fe41b80431076 0x27fc3758bf91095) (w 0xa4e021883b0d4e 0x13a414986290c39 0x183413f86150536 0x1fc2ca883704ea)))) (q (q (q (w 0x21242b386c30bea 0x6a213fc0431076 0x28540d586811ad6 0x20d4611895b112e) (w 0xa1412783cb053a 0x1b2c491826f108a 0x1a9c04a856713fe 0xa4e10580431076)) (q (w 0xb440df884d0ff5 0x27fc3538845001e 0x1b2c49183710ace 0xa66021883b012a) (w 0x17d430682930c29 0x34469742938532 0x10340d584f1018e 0x24e46dc8465112e))) (q (q (w 0xa6441a82930c82 0x27fc491837104de 0x25436585990b3e 0x2114424856704fe) (w 0x20ec361807f0b2a 0x29dc5f4427f8086 0xa4e03f8595007a 0x23ec27780b50235)) (q (w 0xa8429488350992 0xa4c53b87b9085e 0x36fc41b86c30a0a 0x1dd43a5813f0816) (w 0x14e4094841d08ca 0x2d4401c85cd173e 0x21142cc862d0bfa 0x17d4021883b0d4e))))) (q (q (q (q (w 0x16542cf827f0d62 0x212a149c64100fe 0xa4e14982998c8a 0x2fa45cf8a770a71) (w 0x16542fe85ff0072 0x1fc2fa8e6b0d62 0x1b0c2e6827f0526 0x9fe13f862d0086)) (q (w 0x17d412789f504c1 0x1a6c04242938d86 0x1a8c2ac81a68557 0x89414d829d0556) (w 0x18bc4b084dd0526 0x20fc03f85950c62 0x182c2148e6b04fe 0x69e36185f50c1a))) (q (q (w 0x14bc3fd80dd05d9 0x29a4729800f1c6e 0x102c0f5803917d2 0x16540d385fd0bfe) (w 0x10c41d86a700fe 0x17d4735827f107e 0x14bc59741a78d86 0xff46dd8c548527)) (q (w 0x3ebc448831d12c2 0x20dc39681d9156e 0x93c14987fb03d2 0x9fc41f807f0b2a) (w 0x17d430584290c1a 0x1ac4424868b0d86 0x10c41d81a70d72 0x20dc0848e80849f)))) (q (q (q (w 0x1c644258a0114ea 0x20d4112829b053a 0x69c34386b9049e 0x1654735860d0416) (w 0x20fc36185f500fe 0x2142a941a784fe 0x1fc2ca8143106e 0x1a2c343827f107e)) (q (w 0x21240d386410e06 0x325c5e640858d62 0x24e41d48085120e 0x69c320807f0b2a) (w 0x1ac4424868d0d16 0x69a042c1a70532 0x19842f542258532 0x93e29781d30bd2))) (q (q (w 0x1924396842118f1 0x1fec0f488370576 0x89449c83a9049e 0x20ec2fa807f0b2a) (w 0x190413f883f0086 0x35ea112c085034e 0x7ac176424f96ae 0x3742fe85ff0816)) (q (w 0x89412788488527 0x3f52112c27f107e 0x39442588890d92 0x195406240e5906a) (w 0x15c1e286fd0db2 0x39441b83970e56 0x9fc41f85f51662 0x3c04281a70c82)))))) (q (q (q (q (q (w 0x34e42f64057844a 0xaec324872d0496 0x24e40a183a9106e 0x20fc03f85950e06) (w 0x3c0d3864104fe 0xa6402b8849044a 0x4b40ad4057834e 0x2aec278408580da)) (q (w 0x39606e800a818b 0x210a0a1c00b1069 0x142c6d7405780ae 0x20d43148dd30cf2) (w 0x17d435e800f0bfa 0x102c01286b91086 0x20dc4cf890509d2 0x16745498567012a))) (q (q (w 0x1aac03f804d107e 0x20ec02b883d001a 0x31c41e40578086 0x2584021883b009a) (w 0x1fe02b85870aee 0x34453e803d00b9 0x69e021883b108a 0x32ea03fc07f1085)) (q (w 0x9c0f784cd081a 0x37431f84ed09e2 0xc6c1068380844b 0x140a106c10f06ae) (w 0x50a022c9eb008a 0x13c43c083a9078e 0x119420681290b26 0x79c2ca859d1526)))) (q (q (q (w 0x27fc1378377017a 0x211404a870315be 0x10c02b883b0aba 0x1fec03f883f0dca) (w 0xb546ed8b148287 0x93e1bd87390d56 0x20ec0a184e9106d 0x50e03f883f0086)) (q (w 0x19dc20586290bf9 0x157441d86b91b86 0x10c03f8057107e 0x1ee213fc1430bea) (w 0x194c735854f153e 0x180c13a85930406 0x1b94241883f040a 0x1fec03f804300ae))) (q (q (w 0x80e2fa81430d72 0x60e01984790305 0x1b0c35e8a930135 0x9fc1b881830406) (w 0x1f7c0e783e101ea 0x20fc2ae81431472 0x10c03f80570dca 0x16a204dc8430ff6)) (q (w 0x2dbc17081ff18aa 0x20dc11489b515fa 0x1fec0a180f50136 0x1a045b088968137) (w 0x269471984eb12b2 0xcd40b880d5041a 0x211441b8a67106a 0x2b7c13783710d56))))) (q (q (q (q (w 0x10c41d8b2d13fe 0xdd444b81e681ab 0x1ae40d380d50362 0x27fc1378b2d044a) (w 0x1aac2ae884515be 0x20fc02180571076 0xae206ac09b00fe 0x1de441a828505be)) (q (w 0x2efc609849b0162 0x12b42588bbd034e 0x28640d886b90bba 0x3544258095106e) (w 0x157442286ab0136 0x20ec03f883f00ae 0x338402e407f8086 0x31c42140958d5e))) (q (q (w 0x15c2be859112c2 0x1fc006883d1092 0x276a021c0431076 0x138202bc4f108ce) (w 0xc3203fc48b06f6 0x10c420409b945a 0x139405f848e8087 0x16040e68db48163)) (q (w 0x16e425d40d58e56 0x14ac0f1841e8287 0xd1c02140d581aa 0x69e058845882e3) (w 0x20320f3c0d511ae 0x79c151880b018e 0x252c53241e781aa 0x96c1e58a73069a)))) (q (q (q (w 0x3f5c48085ed0c76 0x16e40ffc5891dbe 0xc4445286b1039a 0x79c09f80d50e56) (w 0x1ac439581fe81ab 0x16c40f3813f0622 0x2c60e680d50162 0x232c05c86471625)) (q (w 0x209a058c72b0162 0x2e452640d586e2 0x1cac06a86fa8173 0x29345f786d90aea) (w 0x35605880430596 0x35434481772011 0x2fbc2ba89ab12e6 0x37405886c302b2))) (q (q (w 0x35602182cb149a 0x35446584891e29 0x10c05882cb149a 0x202c0f0815881ab) (w 0x5620bbc72b101a 0xb2c45288a7149a 0x10c46b817701aa 0x15c417f40d5834e)) (q (w 0x2a3c05c8c3e82b3 0x5641ef852b0f62 0x2c4395804301aa 0x10c5a188a48163) (w 0x35624c8f888173 0x2c40e68b110085 0x5de0228ed682b3 0xb5400280b51c4d)))))))) (q (q (q (q (q (q (q (w 0x19fc3938516800b 0xbfc02181e30d62 0x69e1db821c816b 0x9e20f0ce770019) (w 0xc7c3fd41e78202 0xa455541ff901a 0x2034145800e8053 0xf1c40083a91016)) (q (w 0x83658780428407 0x2efc5a4844d194d 0xf6c40a421d86f6 0x15744df42038406) (w 0x96e1d8828a844b 0x9d6085810f0e61 0x29d473c804110f5 0x3efc3ae876504ea))) (q (q (w 0xedc02c8cfa8083 0x9e662f886884eb 0x376c4f583af0439 0x22f210ec2d50d5a) (w 0x63213fc8af017e 0x19ec5bf42998306 0x134435429d9ff6 0x3242151c86d10d2)) (q (w 0x102155c01110c6 0x2aa44a3404185aa 0x3d5215cc1bb094a 0x224460e42bb8122) (w 0x1b6438286411fa2 0x2ec45e8c8b0d92 0x12fc13485950e4e 0x322c36c8fd1183a)))) (q (q (q (w 0x2ee0e087270b12 0x2eb460b42699166 0x1e6422884a706fa 0x1b2c0d98c530316) (w 0x90e12180428317 0xb260218899117d 0x10a167c9b50609 0xb8c18541f983f2)) (q (w 0x2d2c13042d181d2 0xbb61b885a885bb 0xbbe02180f512c5 0x21ba17ec99f0019) (w 0xc7645f88d303c2 0xab646082ad117d 0x38ea038c0710085 0x247a18fc587097e))) (q (q (w 0x8fc021433581ee 0x289c34b80a6847f 0x352c71843438b86 0x1b745918aad04a2) (w 0x191435e83cf0e22 0x29445f43478e46 0x22fa1a6c5c70b92 0x1a1c304834f9e42)) (q (w 0x2c1d48a4b151a 0x228c156837b104e 0x231c282813f1212 0x22041a686450cd2) (w 0xeac7674351868e 0x27ac18c8263075e 0x8ec011820b1462 0x31b41a5882703d6))))) (q (q (q (q (w 0x28c21aac2d506f6 0x2a5c45f8eed0a42 0xd5432286bd069a 0x2a5c7ad83511012) (w 0x19144618669118e 0xd341a388810d7a 0x82c744435190da 0x44c305860d0846)) (q (w 0xd5e211897c86ab 0x2a341d4825f0636 0x1af4322811306aa 0xd762fa88be86b3) (w 0x7c41698ac10559 0xab64f58315068a 0xea45258687069d 0x82c54b8261055a))) (q (q (w 0x20241ae88210c1a 0xd341a888b106b2 0xab643686bd0c8a 0x38c43868d0f1335) (w 0x169432285bd0782 0x1a5c3228a7f055a 0xe221a6c2ad048a 0x91615682450d2e)) (q (w 0x9142ca8fc30a25 0x23d4211834d1162 0x19141568219132a 0x1c444aa8aac848b) (w 0x916122883e855b 0x38c21a6cae70619 0xd8a1a7c5c50b7e 0xa0a1a8c6d70d7e)))) (q (q (q (w 0x124c53742c5858a 0xd8e01187e686bb 0x28a21b6c503008a 0xcdc16f832b0422) (w 0x158c2b58b9086fb 0xdae1b5880c8703 0x24a2113c2df044d 0x89e16f8227066e)) (q (w 0x89c1ed8a95107d 0x89e1b581b10d82 0x20fc19b837d11cd 0xe1e3608f9707b6) (w 0x7c455c868715e1 0xcac1088b0b0e42 0x1b0416f833706fa 0x89c1c3804307b6))) (q (q (w 0x10a113c36b0362 0x89c1b5c3db0f06 0x1fac02687e8844f 0x13441287bc870f) (w 0x6ac0218ea516e6 0x35d4297853116ea 0x3d42e989910672 0x1a145234389824e)) (q (w 0x20c402883d1065e 0x2be4592439585be 0x3e40ad802b12d2 0xede09383390356) (w 0x174c1ca8991103d 0x6ac19c80f502b6 0xefe1db81270712 0x1fc41e0c0790085)))))) (q (q (q (q (q (w 0x2c0c0d5815b0366 0xce409382df1286 0x23a21e2c3bf01ea 0xea44c787d318e2) (w 0x1b46ea86c70662 0xce42e9815b05be 0x621e5ca1b006a 0xf141e583951322)) (q (w 0x6cc07a815b0ba6 0xce411381ab077e 0x89e1db81270712 0xf5c5f481371929) (w 0x250c3f9850112d2 0x1a1416f85830206 0x1b1441943398d26 0x260a19cc6c70672))) (q (q (w 0x24343de8137160a 0xb7c187839f0102 0x1ef452988a48713 0xcc409b813111fa) (w 0xe2616f838907a2 0xb7c07f8a531165 0x1f540288982872b 0xf445148081161a)) (q (w 0x2d9c198832f1492 0xb7c1c4804d072a 0xce40d58387098a 0xe1e11381ff035a) (w 0xc241eb837d0085 0xe1c35d81031286 0x10a1bec33905be 0xc3c80a890715aa)))) (q (q (q (w 0x16d4531833107a2 0xb7c19c837d0276 0x1f6c0d887ec8673 0x6b40d9880886fb) (w 0x200c1638b46870f 0x2064420438985be 0x2041c481b1103e 0xcc41e8830f09ce)) (q (w 0xb7c363813b14c6 0xce41c3837d0356 0x2b6c41f4389844e 0x28a41878b0d103e) (w 0xcc61988a4907a2 0x230441f842304ad 0x81c05442579b5e 0x250c5758091052a))) (q (q (w 0xcac12b88a30d76 0x294c187807d07a2 0xcc40848f9701fe 0x1b14460420785be) (w 0x7fc0d888b1040e 0xce41c3837d0712 0x10a0ffc2270356 0x7fe0ff8207866e)) (q (w 0x3022113c6d7170d 0x360a12bc86b03c6 0x1f5c036808d0586 0x29dc0e7839d14ae) (w 0x5ac1f880a8852b 0x234042895302f2 0xd2465787d700da 0x4a414a8a77039e))))) (q (q (q (q (w 0xa6c2158bd4810b 0x20c0368c8f1e1e 0x1ecc0c687d70122 0x2141d180f5049a) (w 0x4a44f381cf14ee 0x25d40368b4a810b 0x67c0c4818513da 0x260a054c083039e)) (q (w 0x1b404181cf0986 0x6364f385c51e1e 0x1cc1d182bb0691 0x4a40e78caf14ae) (w 0x1cc0b487d680e7 0x6344ba87b3030a 0x17147878083039e 0x554637407393ce))) (q (q (w 0x7540c983f712ea 0x20c0548073073a 0x279c0e785c51e1e 0x5ac0bc82dc80e7) (w 0x2144a981a915b6 0x73c07b8c0900e6 0x2a6046806d024a 0xaec55780830cc5)) (q (w 0x1cc042881b00be 0x1ecc03681cf13ce 0x1eca02fc2570152 0x1e4079807d0576) (w 0x1cc53b80850fae 0x17e0e7805f04ae 0x17c2c8857d1e1d 0x370c1b8809a80db)))) (q (q (q (w 0x102449540738ace 0x1e63e687bb0806 0x21635f81291c11 0x23f2054c6bb01e1) (w 0x16cc24b40f18206 0x5ce370817282ab 0x2d9a0bcc5c51a39 0x16d41a7418d8276)) (q (w 0x67e30f89668327 0x5ea0e7c1cf195d 0x1f1c006417b8e42 0x9363568eae83ab) (w 0x11a139c45304e5 0x1afc21940478d76 0x50e0e58142852b 0x320e5cc130019))) (q (q (w 0x1ac41af429b9dba 0x2ae32480aa8577 0x2e52161c6bf13c9 0x18642f242dd8d82) (w 0xcde35c8ab08663 0x2d72189c3130019 0x186c4e8433986f6 0xd3e30c8c0c8693)) (q (w 0x22e20bec74702f9 0x1aec1a6435f86f6 0xdf62ce8f8a869b 0x19921c3c6cb1f6d) (w 0x240c4c743898392 0xe7e1fa83f2872b 0x10a010c0db0041 0xb0402140db857a))))))) (q (q (q (q (q (q (w 0x7c60f88042857b 0x10a158c2b10085 0xcec02142c18596 0xcee1a080428597) (w 0x10a166c2cd0085 0xad4021422b8456 0xace1598042856b 0x10a118c2310085)) (q (w 0x1dc0214235846a 0x1d603a804280ef 0x10a037c06f0085 0xcfc02141f783ee) (w 0x8461088042867f 0x10a109c2130085 0x86c0214215842a 0x86610c80428437))) (q (q (w 0x10a0fac1f50085 0x8cc02141fb83f6 0x8b611680428467 0x10a11bc2370085) (w 0xd140214217842e 0x8ee11d80428683 0x10a11cc2390085 0x8f402142418482)) (q (w 0x8f630c87328087 0xd161f48e7d07cd 0x2edc29580ad09f1 0x7e430140ad8d6e) (w 0x5c42d443b78d72 0x329c31f83711006 0xb0403c81eb03ea 0x42408c8040877f)))) (q (q (q (w 0x1b0c05685290f7a 0x200c3eb87d9076e 0x207c0c989a3120e 0x101c20284030812) (w 0x1802056c45b08aa 0x13a431487bf077e 0x102420183b713fe 0x1efa1dfc0790ace)) (q (w 0x171c4678803147e 0xefc3e986bf010a 0xedc03c8407080a 0x25321dfc4090806) (w 0x1f5c1e2c55d1522 0x18443e9821913fe 0x7ac3ec8db30d86 0x1adc18086030c52))) (q (q (w 0x101c20283bf0f7a 0x1e4056845b08c2 0x2b62048403076e 0x18421dfc2c10481) (w 0x296c0ad43cb8432 0x1adc30143dd9006 0x3b9c170894287bf 0xf8e13081eb00f2)) (q (w 0x18a43e983c513fd 0x82435b83011b66 0x1e41f187bf05de 0x101c0f584090806) (w 0xf1622d8461080a 0x1efc4f583a91d7d 0x1f6410c87d71dce 0x7ac03c827703e2))))) (q (q (q (q (w 0x9de115822d0416 0x9dc11682150789 0x19f463642778fb2 0x1f5c10c87d8878b) (w 0x3c2c3ec427784ee 0xa2412683bc87c7 0x8241318c9907d6 0x3b9c0d8837b0f6a)) (q (w 0x329a104c1eb00f2 0x1adc29b84f90aba 0x7ac2018209015a 0x1e41bd881f080e) (w 0x116c22a84611b8a 0x5c44b542098e06 0x1e21f5c7230582 0x14042ae82ed0cee))) (q (q (w 0x1efc0b882c101ee 0x7d43148407078a 0x1adc1ef85fd03d6 0x1eec03c84090806) (w 0x242c1f187d285db 0x157420286a50812 0x100c03c840716f2 0x2acc3ec43c585da)) (q (w 0xc1417081f104ee 0x377c1b883390fa6 0x56c08483c507ba 0x28e46d381bb0782) (w 0x14c42ae881f0682 0x118422d84ff16f2 0x1f54203840508aa 0xbbc07e8a3d0f7e)))) (q (q (q (w 0x100c27282ed0d76 0x9de09f80790812 0x100c20483b70f75 0x207c4d187fc85db) (w 0x2b605687ba8673 0x1f5c1e2c6c50795 0x36cc3e9859d0626 0x2b43ea87bb0fb2)) (q (w 0x1ef420480790ace 0x116c19c840504ee 0x9dc202845508c2 0xfdc1088ab684ef) (w 0xb2c09d83c70652 0xce61ef87ba8627 0x82604c87d30412 0xcc21e5c37b1691))) (q (q (w 0xb5c31087d3070e 0xbcc13684710032 0xf2c1af908305ee 0x200c03c86ad06f6) (w 0x39643eb401984ee 0x9dc40183a9078e 0x180a1e5c0ad0faa 0xff41b882f303d6)) (q (w 0xf2c3dd86b70582 0x73439684090806 0x30aa00cc0190f7e 0x34420187bb0d6e) (w 0xff200cc5830032 0x1f621e5c3710582 0x2c643dd80ad014a 0x44447f898087bb)))))) (q (q (q (q (q (w 0xee43c3847d0ede 0xadc36580d90786 0x3ef21dcc59d11d2 0x9341dc894d10aa) (w 0x1f4c2ce88e9056e 0x6440f87bf07ba 0x9dc40180ad0faa 0xce21dcc7b500f2)) (q (w 0xee40f584090806 0x100c03c87b50412 0x200c00c881f0812 0x75440f401984ee) (w 0x1f5413b8803009a 0x6600c87bd015a 0x2eb4124407985da 0x122c07085248413))) (q (q (w 0x124416c40e18bba 0x3844508846b179e 0x16746958e63056e 0x88445642498d96) (w 0xb663538d148443 0x1daa0ebc1d71639 0x10a024c0490232 0x2362176c2cd0432)) (q (w 0x10a19cc8d114d6 0xee681e82bd03ea 0x236419c805b00a6 0xee21e1c21711a2) (w 0x36ac03c43dd8276 0xae015823707bf 0x8de19f807707bd 0xcc76383710505)))) (q (q (q (w 0x145430088ad0816 0x204c81e82bd0c62 0xf7409d802b046e 0x17d4306849f0862) (w 0x236419c86c5001e 0xb2c1df428391a2 0x1b1c19f8e748673 0xf7635d830c877f)) (q (w 0xa0a1efc21700f1 0xf0e10c82838786 0x7f21f1c2cd1705 0x7f634d868701fe) (w 0xfc615e82b504c1 0x18021f9c5b51141 0x3a0a1fac62f0826 0x29445a43fb89ae))) (q (q (w 0x104c35b83fb08a6 0x40c16743fb8afe 0x101e0268220859f 0x340a204c0eb1c31) (w 0x484204441180ee 0x204c0f188048813 0x14140c7867e882b 0xea434f871e831f)) (q (w 0x6640848329065e 0x1e20ccc6c50432 0x1076837841b80e2 0x93417b802303dd) (w 0x1d7c3b7837705ae 0x1086073807885af 0x109608080ef00f1 0x10ae10b813d0651))))) (q (q (q (q (w 0x135c6598d071139 0x26a421044338d8e 0x1086097816302be 0x18e44f481f51849) (w 0x3ac03c443d8d62 0x2212226ccd309fa 0x47c03c445390ea 0x5bc67e4457824a)) (q (w 0x10ce097843282df 0x29ea22cc3a91495 0xfc222ec5f503f6 0xcfc1df824105ca) (w 0x119e20c8a3c88c3 0xa2234c28f1dad 0x86411b4029805a 0xb8c0fc830a88ef))) (q (q (w 0xb8e35d83411046 0x12061219017047d 0xca4197836f0481 0xca4108826086df) (w 0xca644d899b05ca 0x2b2a241c2bd0485 0x3b24145448983f2 0x12464608219067e)) (q (w 0x1b1416f8127065d 0x125e4608219067e 0x230410c833f1665 0x231c24b84911102) (w 0x35c2248c50510b2 0x1c403b80790242 0xddc5b18dcc892f 0xb543658bcf076a)))) (q (q (q (w 0x98415281a0876b 0x33c42d86951232 0x207c26d816902de 0x364407b815b00e2) (w 0x22040e2845d02e2 0x231c248886d04b6 0x23042fa850510b2 0x100a0b7c8a30d6e)) (q (w 0xedc16889691cd6 0x17d422e834103f2 0x222432080fd0d6e 0x228c0b782ef1102) (w 0x124443688c10d96 0x5be2828859118e 0xdc42ae81bb15d9 0xa141c38b7f04c2))) (q (q (w 0xb6c3bc80c3047a 0x16844d9845105a6 0xec449f8abd01ea 0x17d446182ef1102) (w 0x185c365829b1182 0x1244436816f0996 0x141442c88c70d4a 0x336c1da8f3a8187)) (q (w 0x30c02c81a71e2e 0x230c0b784cb0c2e 0x231c248886d0d96 0x30e45f850510b2) (w 0x23020b7c2190481 0x68606188c9068e 0x9601380251299 0x1832013c3770a89))))))))) (q (q (q (q (q (q (q (q (w 0x49c194423d8432 0xa9610c88c08537 0xcfc15284970481 0xa9606188c90d82) (w 0xca64608eed117d 0x25221dac0c31192 0x1e2201c1f71b22 0x3d403880770592)) (q (w 0x3b9c07a84028593 0x2164463824303d6 0x100e0d088810a0a 0x27ac1d481690571) (w 0xf0416480791b22 0x82c201807100ee 0x121c3178e308593 0x2e2c4308e7f0c02))) (q (q (w 0x6ac0db8363013a 0x98c28d855d0eaa 0x391c10e87351c3e 0xea40848117117e) (w 0x27ac53a80d10046 0xdec16a8ee7090a 0x330c1648341045a 0xa9443683b50416)) (q (w 0x2324352813f1186 0x231c0d088810186 0xae20d0c50510b2 0x5ac7998a750212) (w 0x82c06188c9164a 0x6dc14d886c836f 0x30c46482310456 0xfc416682b50652)))) (q (q (q (w 0x30c46481a1057a 0x68623883308187 0x31ba0dbc21914d5 0xdbc11f421d80de) (w 0xcac4bd823a8457 0xb040b889c28537 0x277423a89ce854b 0x1b5c31982270dee)) (q (w 0x103c71642278d6a 0x9840f882428573 0xbea164c21300a2 0x1534316903b0576) (w 0xdbe10a8fcc8653 0x4400a801700f1 0x562c285750023 0x17f482d8a4d1771))) (q (q (w 0x322c1b2869707e2 0x5e358862d05f6 0xbee316800f0c39 0xd9631882bd0ce9) (w 0x35921dac1f90c01 0x100e35f85b30a4e 0x12465bb862f0769 0x191449e8a07111d)) (q (w 0x80420b8106892f 0x127c20141078c7a 0x135c29589450e2a 0x5c470642018b66) (w 0x105e0ec8de28807 0x8ea24cc1d918f1 0x12e400842c98592 0x32241608251155a))))) (q (q (q (q (w 0x18dc33844a58c8a 0x14c46a844a7897e 0x12e42b98010895b 0x77c256827b0bd6) (w 0x2b1c00844ad8a62 0x734258c62500aa 0x104420e44bb8a56 0x14c40ef8409067a)) (q (w 0x10261658fae867b 0x42258c52b0961 0x4202ac0550b72 0x77c5638ac9063e) (w 0x12b413d8054863f 0x9ee0ef853100ab 0x192410a80ab1505 0x18c428a44ad8bea))) (q (q (w 0x12b424c44c183ea 0x17d450e44ad8582 0x1004125864906de 0x130e19d82c1145e) (w 0xc9c30780530481 0x2cec3488649042a 0xffc20084c30496 0x1ea029c33b0582)) (q (w 0x90c11d802d0436 0x1ee2fa81f9076e 0x1ac431d81f50bfd 0x1c403b80188497) (w 0x285a261c2e7064f 0x3a44f844d183e2 0x294420e44d98242 0xf7a20ec2df0682)))) (q (q (q (w 0x13644f889ad01f2 0xc2a07cc3410d82 0x4f40a243df83ee 0x134209ec207042e) (w 0x51635a82070742 0x93a1d0c0c31161 0x7c4592424f8ace 0x34dc5af851e89a3)) (q (w 0x1afc38987150d32 0x1b603687e289bb 0x13860f787610f85 0x138e4388de71195) (w 0x13640a8814f0839 0x1b0435c848901f2 0x13a446c40f9867e 0x232c43880f909c6))) (q (q (w 0x2fc4430801081f3 0x5460cf88dc829f 0xcdc182840b1259 0x102c1da441d83f2) (w 0x10ec00844d98c52 0x3e042be905b0752 0x277c41381eb0016 0x1c6c05f86d70d4e)) (q (w 0x232c67683711afe 0xd04477803a8017 0x232c09f80bf0016 0x291426c84f08017) (w 0x13a41a0841d01a2 0x232c00588d90ace 0x89c008400b81f2 0x1afc378829501f3)))))) (q (q (q (q (q (w 0x7fc3ff441d8e36 0x196c5d5443b8362 0x254434b82c31e66 0x13662e383b7076a) (w 0x13c41b880d10531 0x159c20580331b86 0x1bc47c080108533 0xa5446586d70e36)) (q (w 0x13a446c800d116a 0x84451442959196 0x81c16f820d0536 0xc3214dc8cb03f2) (w 0x148c350869d1be6 0xdc43bc8a350212 0x165424580e10936 0x176444b8bbd0bba))) (q (q (w 0x1a9c5d38bbf0d72 0xa6426c40e18ace 0xa6c43880e10356 0x7e435f841d11b2) (w 0x3864658539052a 0x1ca14dc6c10535 0xa1c18a82d30882 0x126c3bc83af07d2)) (q (w 0x225c5de85dd0916 0x159c5d38bbf0bb2 0xa6c43884fb0d4e 0x1ae4070867f11b2) (w 0x14e4465829503f2 0x1dc03c400b8016 0xad4164824300e7 0xb4407a8b251456)))) (q (q (q (w 0x3860fc83410d72 0x1802005c00b114d 0xa5631881f50532 0x18fc52287f509e1) (w 0x10762b380dd0537 0xcca005c00b1109 0x23020abc32702ae 0xd0401d400b8016)) (q (w 0x5c60080148077 0x2c39088cb11b2 0x13844cb43338d7e 0x138604980108883) (w 0x14ec00884b91ac5 0x5ea271c72103f2 0x4425c864b044a 0x1c840e08b93048e))) (q (q (w 0xb0c15e86bf0b66 0xccc353800b0e42 0xc12005c00b1066 0x1344585422581e2) (w 0x2c45342478682 0xb0e105823a8017 0xfdc06d82b11615 0xcec4da83cf037e)) (q (w 0x13461f5800a8667 0x13761e785c709b9 0x2c39184d10a72 0x139e318903e89a3) (w 0x2c26885b30181 0x13460e889c88183 0x203406e89051181 0x2c1f082bf07d6))))) (q (q (q (q (w 0x30441988a70182 0x21ba005c00b0666 0xcc41af40c189d2 0x110412644eb804e) (w 0x13ac06c83bd0d9e 0xb5c3be82af18a6 0x1aa455f83e70512 0x9361bd81b10a36)) (q (w 0x195c28d85d11bb5 0x3b9c01182d50c9e 0x7c42414289890a 0x102c34f809a877b) (w 0x26e35c86010bfe 0x74c5a744838c52 0x20bc2058b0889ef 0xc944bd823889f3))) (q (q (w 0x21dc13c829a8473 0xc96026848e8537 0x30ea241c3710905 0xffe0ec83ff0562) (w 0x289c214869d0109 0x10400d8914810b 0x13fe1d0880889f7 0x4bc19f84770455)) (q (w 0x142e2fa82a10432 0x150402081b1134d 0x143e06e8877118e 0x1f4228bc2bb1afd) (w 0x283400881a5020e 0x2f1452588ab0376 0x29d44f581090752 0x21b2083c70310ee)))) (q (q (q (w 0xaac22a451989d2 0x22ac0a785c714ee 0x157408483a90376 0x7ac27c8a7513d6) (w 0x41c1bd85191dce 0x17d41b780c7168a 0x3bb410c820b0d7a 0x1ffa083c00b0a2e)) (q (w 0x204c404880f049e 0x3bb410c8517020e 0xefa083c5050016 0xd42155c21911ea) (w 0x191446883518e36 0x93c45f43bf8016 0x14746be4455833e 0x36dc30688f5151a))) (q (q (w 0x21bc10c82ab0406 0x1af408383bf08aa 0x41e282800b0c8a 0xdec51f870110d9) (w 0x3bb428b82190a1e 0x2f9c4ec42ab8016 0xefe38188770e36 0x143e10c88f51af1)) (q (w 0x13ec32286bd077e 0xefc51f8244877f 0x2c083813f0a72 0x7d43188cac820f) (w 0x2f0c5d58687141a 0x2a6416a83150752 0x17d4776836f0416 0x2c32286bd0e06))))))) (q (q (q (q (q (q (w 0x22ca083c1071106 0xefe00687ad0a2e 0xfc40b744fb8016 0x36b409083d3064e) (w 0x86447a833f0f96 0x21bc7a483d38c8a 0x2c2b3873909d2 0xaac45f451789f6)) (q (w 0x376c56b42ab89fe 0x132c6ee8b8f1e7a 0xb5477380d701be 0x145c39c84550622) (w 0xaac51f856709d2 0x41c35384fb06f6 0x376c39f849a81bf 0x36bc207840d022a))) (q (q (w 0x121c16a8f171ff6 0x3bb405284231532 0x132c44388831b66 0x25b4445856710fe) (w 0x2c08380df1102 0x289c25f801081bf 0x16cc6738697092e 0x129a083cc890e42)) (q (w 0x1c3c16e8155057a 0x1af410c860d0d2e 0x27da08ac7210c8a 0x2d146d984f90aba) (w 0x201c0e988b30e42 0xdec7738d1f03d6 0x41c02682690f5a 0x41c026811510d6)))) (q (q (q (w 0x41c1fc800b01be 0xc9a06fc00b01be 0x4560af8165023e 0x1c8c2f783430021) (w 0x165405342ab8c8a 0x159c37585d70d92 0x12ac31482ab0f5a 0x9443368aad20a2)) (q (w 0xb043918645068e 0x29e06f86a70016 0x37c05387250949 0x102c14e40a78016) (w 0x1ae42ff86030c52 0x4206fc5f503f2 0x1bc438d82270bde 0x9461e18876844f))) (q (q (w 0x37cc13082e10615 0x14840fc86b906de 0xb84183429d8bea 0x3c2404f83e885bb) (w 0x12bc22887990606 0x310a04fc4b50362 0xdbc58543438d7a 0xd1e35e85f50a42)) (q (w 0x1af4322822711a2 0xdbc34b8d0a8787 0x171c123840b8d7a 0x3ab45068458848f) (w 0x19bc15482bd056a 0x122c5538bc10c52 0x176444b84ab0b2a 0x191438181b10722))))) (q (q (q (q (w 0x115635385671c56 0x159c06f82471015 0x1914113850508aa 0x220a113c3c30d7a) (w 0xf0c113856701be 0x982113c00b014e 0x37cc1b782479456 0x17d429081f90d72)) (q (w 0xf0e00586bd014e 0x115615a82150481 0x89e11383c3117d 0x21ba1dfc00b077e) (w 0x2c05380df06d6 0x1b9a1e1c3bf0ace 0xbf4482840f086e 0x159c06f88b30d4e))) (q (q (w 0x2c11380a70786 0x16541ac40df877e 0x13fc1b5886d04ba 0x2c11380df1162) (w 0x37e0538333014e 0x1c8c3228aad0555 0x4e45ea42278582 0x976217821b00de)) (q (w 0x3e63908c0101f1 0x3bb427182310539 0x622118cc890d7a 0x1c841fc82ad0356) (w 0x3bac140836706c2 0x125c33583f108fe 0x4425f8aad140e 0x41c07c82311052)))) (q (q (q (w 0x1af43228c890e42 0x3e606f80a70016 0x3e419d8b2b0649 0x1d0a053c0a701be) (w 0x8c071836d0ea2 0x3c9439b40df800a 0x369454e40e38ed2 0x3e6105821b14ea)) (q (w 0x62600586450a1d 0x183455483c11ab9 0x2a340a781a907e2 0x312c0dd8085152e) (w 0x4fc094836d0752 0x22b42428ee70e06 0x21a435e864506a2 0x89c053887d0312))) (q (q (w 0x2d4c4b240858016 0xeac15487730476 0x367455f851b075e 0x214402834b0362) (w 0x3b9c24281eb0046 0x21a41a888ad06f6 0x22a4113887d0312 0x2c32280a71146)) (q (w 0x86477688a4810b 0x128a0a7c0a70016 0x17044f582bd0416 0x27641d48f330b92) (w 0x191435e871b0012 0x2414488ac8013 0x228445188a90016 0x29c0a78869010a)))))) (q (q (q (q (q (w 0x241f5887c8013 0x1e42004c0a7027e 0x3640698a75123a 0x59c0898e590b2a) (w 0xb54004880506b2 0x214450814f10d2 0x962004c00b014e 0x2a5c493834307e2)) (q (w 0x322432286bd0b76 0x2c00480858e42 0x241a388a48013 0xb62004c0a70016) (w 0x1b7c13040a781ae 0x159c0628a4481af 0x3fc58f830c818b 0x6261708a20829f))) (q (q (w 0x21da118cb930021 0x9bc375425987b6 0xbbc405426fa0e6 0xaae1bb8ba88503) (w 0x1cf471e810b19ad 0xa0614088828217 0x1c8464488910021 0x242400442ad8c8a)) (q (w 0xbf608183dc85b3 0xc96296833f0865 0x1bc474585790021 0x2032199c6bf18ce) (w 0x20c10e42d985b2 0x8760f3801100f2 0x3c2406985f90e79 0x146c43884851d36)))) (q (q (q (w 0x5440d888d91b3a 0x2419988c10687 0x106426c42d985b2 0x10e0fc8042868f) (w 0x232a10ec1bd0439 0x241ea80110922 0x1e41a388ca86a3 0x1afc53183511a66)) (q (w 0xb6616c800909ae 0x197a1a3c1af2101 0x140c53a83a90416 0x194421485290212) (w 0xd4600484d70d7e 0x1212041c08307c5 0x37e4008ee701be 0x3441d4821f1495))) (q (q (w 0xd865a98a74843f 0x292c546836f1419 0x22400843678c8a 0x7f434f8a4b144e) (w 0xf54514807907ba 0x1afc26b8d2114c6 0x2a5c13081f10206 0x2adc17541fd8816)) (q (w 0x19b41fa864b098e 0x232c31881f506ca 0x95439182c10012 0x2212175c6bf184e) (w 0xccc175880d0686 0xd0e00489091182 0x16b216cc2d91109 0x309c19d84dd0726))))) (q (q (q (q (w 0x232c0fc82d90e46 0xb6635f80090686 0x1e4c242821f1b39 0x18dc337847508e6) (w 0x54406f83d50022 0x242411384e506a2 0xccc468826307e2 0x2a5c13084c110de)) (q (w 0xb6420586450d7e 0x98426088bf0012 0x191435f840b152e 0x35a10fc00905b2) (w 0x3bb42fa8521042a 0x191410f81fc81af 0x7f600486bf05b2 0x2212080c1011cd9))) (q (q (w 0x2304175880d049a 0x2a94199870311b2 0x7f418881e50012 0x3674122421f8a0a) (w 0x220c4058a8d0752 0x864776860d0506 0x1afc10f8645044e 0x240fe8aa50666)) (q (w 0x27c45738528843f 0xf7a113c6bb09ae 0x89c09a8079020a 0x1aec16f8207027a) (w 0x1afc00481fd043e 0x41c0ca8200826b 0x4d439087090962 0x41e2e380090d7e)))) (q (q (q (w 0x203207dc0fb04ed 0x2a8446341358542 0x8646db419586f6 0x22345ed82a483fb) (w 0x11846d583268403 0x804472421f8432 0x89e07980ac8403 0x56a122c7290549)) (q (w 0x82213bc33f025e 0x2ba104cbe50316 0x2be0de8d5d09c2 0x2bc152c4bd0021) (w 0x1f8a057c2cd1aba 0x2b202fc87700be 0xf040e7827701ce 0x3cc13b41cf867e))) (q (q (w 0xcb4173832700f2 0xb6619f86c70856 0x86410b81cf0fe1 0x24c4f7817e839f) (w 0x1f8c036805f0782 0xf4056405f90ee 0x34407380f300ba 0x171402f405d8d52)) (q (w 0x17e094887700da 0x187c30d888903c9 0x2b6073822680db 0x36c158813b17d5) (w 0x1b1c1e383f701b7 0x20040d5892f0ffe 0x89e1e382d882ff 0x1d2c27880250e69)))))))) (q (q (q (q (q (q (w 0xb540228dff01ca 0xae427842b1814e 0x7d412140a7814e 0x1c1451d870a8573) (w 0x234c361850a85d7 0x41c46d8879102a 0xd0e21e80108667 0x31c2fa89e706de)) (q (w 0x21bc43882790d86 0x85c05643518aba 0xcfc363822b04ee 0x2b426f839486cb) (w 0xd941eb8071064e 0x6ec094835105b2 0xf411b40ad820e 0x17c0e7809504ee))) (q (q (w 0xc8c51c805d1892 0x14140f283e1020e 0x1fc2cf81290376 0x2b435485d90bba) (w 0xd0a02ec33307c2 0x13a46b782831c6a 0x86406385f51832 0x203440586c70276)) (q (w 0x173402e85390ffe 0x220c285888480bb 0xcc300407f8d8e 0x25631881f5058a) (w 0x17d41b78ab70b52 0x219416086c3015b 0x89a0e7c86f10e2 0x73c097807f03a2)))) (q (q (q (w 0x9de015823a846f 0x10ac160821902de 0x20043ff83c7101a 0x17602e892f046e) (w 0x17e1f080c100bd 0xd9403b81570841 0x6cc094805f067e 0x1fa02fc1ab020e)) (q (w 0x24bc0e7812f044e 0x17e02e81ab00be 0x13a481e824b1025 0x1fe2fa82190276) (w 0x1fc4008ab702fd 0x203440585f51832 0x17602e805f0ffe 0x18b4125836f1849))) (q (q (w 0x1fe15d86b100bf 0x21c443b86c30bea 0x92c61240c190de 0x5fe358862d02af) (w 0x474267844309dd 0x51c0a6803f0042 0x37428286a90362 0x1b9414d402180ba)) (q (w 0x17406e886f0182 0x221410c83b8807f 0xb0415c40c19106 0x86410888cb17d6) (w 0x18406082cb0456 0x3740a3814d0212 0x222c0158b50839f 0x107410c80c104ba))))) (q (q (q (q (w 0x220c4428b410fca 0x30636381cf035e 0x6ac06082c10625 0x8401f86c7039e) (w 0x1fc472402180ba 0x234c12786c30bea 0x41c28288e111b6 0x1744175403f8042)) (q (w 0x3b5c5c6828f07d2 0xbe4413826b06e6 0x280402282b101ca 0x141401f806d0762) (w 0x3efa01fc0210d52 0x3a6c087810b0ec6 0xfc06e81b119ae 0xea4158403f8042))) (q (q (w 0x159c1b78ab707ee 0x5c410082c10bea 0x205446986c303a2 0x41c28288db111a) (w 0x1fe7b6817e80bb 0xea42fe856f04c1 0xdc431482950532 0x2b7c4ff81bb0562)) (q (w 0x31c03f888b0ace 0x22142fa86c306de 0x173428288011106 0x306010803f00ba) (w 0x159c56f901f0561 0x7440b8824511b2 0x2342072c2c1101a 0xb040b88245015a)))) (q (q (q (w 0x204c3948328815b 0xfda056c0ad1016 0x1802085c1d102e2 0x165414c8b9f03f6) (w 0x14e440580bd037e 0xdc431483a90216 0x2e9c56f89ff0562 0x1b0c05686e50ace)) (q (w 0x17406082c101ca 0x8435485cd0a0a 0x3ae4053405d807e 0x236c46982f116a2) (w 0x295413581eb01ba 0xe0a056c70105aa 0x19ec6b98bcf034e 0x13c427785d10ace))) (q (q (w 0x37435480251d36 0x1c0416a8a5504d6 0xfc02e80ad0082 0x40f2010c021020e) (w 0x264456813b0496 0x201410c85f51152 0x41c45786c30a16 0xb0413b8338807f)) (q (w 0xa8401f887d0596 0x55a01fc5f50432 0x22b448982bb0d62 0x3440ba405d8bea) (w 0x7ac0fd894d0032 0x37cc0c181868033 0x132444980190c06 0x1de429c84630d06)))))) (q (q (w 0xd4c2b7816b0216 0x2540df82611232 0x69c43e82c1156e 0x1b94365805904b6) (w 0x22bc45486a900ba 0x1b0c2fa836f020e 0xfc43482d5114e 0x173401088a5114e)) (q (w 0x113c2e290688033 0x6f409d84bd0126 0xfe1d483208043 0x18402ec1bd015d) (w 0x24e841814d0fc6 0x25631685f502ad 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,32038932544244374887899155),(3,3910970977696532963332),(4,2089172),(5,17114644692),(6,8322211925),(7,127008962437172),(8,14631420108),(9,8523265057949247488166),(10,139103322218702),(11,9445872502354197840084),(12,118211727859765),(16,118211393020049),(18,37936842579973),(19,563013729055580180),(20,9002984003701568512133),(21,7932924201697455186054),(23,66498447197157976790220944),(24,139649050722388),(25,14228693133),(26,138548733771828),(29,1031441972680376372),(31,1153027620096835647),(32,382836208453230596),(33,1031421082832273460),(34,34088551882759),(35,990910679573217332),(36,21460388860218506077192210),(38,15100207189),(41,9445867999851934122036),(42,77379554463064066933129369),(43,2353021985120352432259614323712020),(44,572025875844210733),(46,14630920328),(47,76473634987714878440751324),(49,17614035674735994145716470661859393540),(54,69826169716801),(55,9731907719),(56,10268778631),(57,84122438541446),(58,9731907717),(59,10268778629),(60,9798992004),(61,69823915520289692475064372),(63,76473007717337832644526144),(65,112710680453256),(66,17114652897),(67,4279914871318385139757),(68,7859236318339858276500),(69,8080633277118218895492),(71,571996308160163752784331743285),(73,65893172076603785038995476),(74,9335151506615074259118),(75,139101174431904),(76,38388006936217794862555161),(77,71335072812815776356147252),(79,17614238560736589261707130940143378449),(80,1393954483540653834911134820249645906774982681),(81,1765441293854621702),(82,1148544913942167758),(83,27808430036343973631655942),(84,959370085729984564),(85,1040435979339817095),(88,1139534413735321653),(90,139103322161239),(92,954869236491780148),(93,1139536614907363414),(94,4686036002956274024533),(95,16979255381),(97,123155570753623),(98,604183958513105492052617633812),(99,127008962699471),(100,125909249400884),(101,990910129816936500),(106,1108012517094465743),(107,77078097897522193027973172),(109,9076766464300205662385),(111,3894599015455906428034838541205528),(112,15369183284),(113,1787976884512931844),(116,84122639949876),(118,10000425012),(120,81922609545268),(122,10268876852),(124,4685692230856549504012848441253941),(125,959350843269857414),(126,117108257234996),(127,10000310324),(128,1031445275377049733),(129,14295408692),(130,117107988668468),(131,2089175),(134,1842020078028251140),(138,7969822190145161560117),(140,29138736037893),(142,3173083187703512612868),(154,8338896695852117581848),(158,118209782014004),(161,1153045214430617745),(162,139100503253044),(167,73752592410659409078820916),(168,138551350878261),(170,1148541615004549206),(172,139103321989175),(179,391843407707971604),(183,1040432681274704008),(184,12953526425),(185,120960977658043),(187,262462028818774684700781150247),(188,118761685901447),(189,1148541614803247264),(190,869298641998848141),(196,74357940935341591244529716),(197,38388006936217795735068689),(198,100615448461398),(199,139098422173749),(200,51682885427207),(201,122609976574048),(202,554662125221656728397125492789),(204,8523224524999086555223),(205,1139528917520515124),(206,1416255229237827490728993231439817550812348436),(207,105561505751093),(208,490943490566766636),(211,572024226576769071),(219,127008962560183),(229,436900846740611104),(234,436896998315434009),(235,1013406682913538184),(237,8522967772538641825847),(238,8301827550826086908040),(240,572010484829167671),(241,16980287575),(242,7181353014),(243,9002979499001959817349),(244,8449171782446002642969),(247,160531650748420),(248,11611185204),(249,7896075746246969507926),(250,15369347237),(251,11074052148),(252,15369281588),(253,15369281669),(254,140203236311223),(255,100609676443681),(257,860288144343277592),(258,1099005318041018564),(259,12416639028),(260,21104030036375405640023172044881756192),(262,125906699345972),(263,161631296610310),(264,12282355879),(265,11745419399),(266,15503581351),(267,12282290311),(268,15503646887),(269,15503515783),(270,604180633561493903118041235601),(271,8523364137141049434165),(272,76170222797018131323084825),(273,8523364137141049639047),(274,6936804524215174332468),(276,101709120962584),(277,9076626847212990808200),(278,12416508069),(279,9076811514592278274198),(280,1153045214564925646),(281,12416508041),(282,11879620745),(284,57733181584621353059934344),(285,101166882275492),(286,1108016365720846519),(287,101166211170440),(288,101166882275464),(289,101166882259080),(290,16980123801),(291,9002794828874430709812),(292,314474553190471606979357237273),(293,139103590695085),(294,311998672742925414964320968729),(296,138553968263222),(297,1806001728584532012),(299,139102583701558),(300,1148556456263385142),(301,572025876515315765),(303,391851654649405465),(304,12483674284),(308,139103322161238),(311,563017031415988269),(312,9335151509363248971899),(313,1040457422635442381),(314,122106193817080500637327413),(316,9298113876332685008950),(317,1153045213960741017),(319,1144053407936053374),(320,125348620959768),(321,138550747381884),(324,2535563673064448541073374492139544),(325,572025876515373109),(329,604186074244249500324219756569),(331,932341890627543173),(334,9076838541687331946548),(335,4279937391515544993798),(336,1040455773166428295),(337,963886880704430134),(338,119860794851473),(341,563013731270221877),(342,1148544913942257870),(345,11879702673),(346,1450159),(347,572025878663061551),(349,1139537714687484116),(350,1450157),(351,140202094542912),(352,1581233),(353,101166882258983),(356,6863017554519419576372),(357,12953526455),(358,1450129),(359,959372835851370548),(360,9002839860471919697972),(363,118781573985631578251182124),(366,9002857887516893413428),(367,12282388532),(368,12550823988),(369,7969952790685729054772),(372,74357940935334443680751763),(374,1040432130243567752),(375,12953264180),(376,30238247649287),(377,32988905898004),(380,314462765019847561098163421208),(381,76473339781261803480842292),(382,959370086669647924),(383,16980410582),(384,8707894651365021622478),(385,15089819488501457166344),(386,846777896022474804),(387,9002857885867223318580),(388,9002857885867223187508),(389,9002839868169239298100),(390,9002857882567748780084),(391,101166680678452),(393,968380035039101088),(395,571995401465826033167269027893),(398,9371972933317009530965),(399,9445746394417134575769),(402,8486470664937018941593),(403,84122438541365),(404,9445872503453977837761),(408,490934144717930540),(410,1099002018432221337),(411,8449491592452016078900),(412,106115154362504),(413,12953526324),(414,1013427027100229785),(415,12416639129),(416,12416393268),(418,32038932575770670985846806),(419,53327991832593),(420,499949041896489006),(421,864792845495762997),(422,64382642545394937442123828),(423,490941842641748012),(426,74357719596934544566444057),(427,140203235270695),(428,9408879931157423513625),(430,499951789333135404),(431,563009331411722260),(432,14646962521644497838084),(433,3099219650765100589062),(435,9408947490108697198764),(436,71334445664062866655125668),(439,135255434215599),(446,38387305919405101037068309),(448,314474552821491687309802381374),(449,37480611406061045989883948),(450,37480611392548597437677612),(451,572025876515356719),(452,8117436691073865973896),(453,1153045214564941969),(454,12685107252),(455,139100906020916),(456,4612122914325856264217),(459,139101174472756),(461,9002839860471583375411),(463,9298199470020815724729),(464,123159664861280),(465,16980090932),(467,9298023808194401632309),(474,129757741613108),(475,125909249589300),(478,101166680703028),(480,10268844169),(482,127008761233591),(484,140203236270263),(485,1153027620230922301),(486,69825297276990),(488,12819292332),(489,1148544910854660149),(490,17114554581),(494,7859159749997756579892),(498,76170481055921719178928181),(501,17114341529),(503,391851654649405462),(504,1523889),(505,1013432525932642388),(506,125908377247908),(508,1013427578131185728),(509,9408870925615893160022),(511,1153045212618539192),(513,9445746381771072995481),(514,109411205955716),(515,623989789773346277933753753625),(516,15101075639),(520,8301994206005149507717),(522,684615318920396824),(523,1153045214564819137),(525,84122438541444),(527,123709421002838),(530,14295408774),(534,8265109703064537825376),(536,117661570228358),(538,571985728915503451014106456151),(540,38386973832974677137629204),(541,5608247083309310836769),(543,8522967770889374326806),(544,37783433161274262630473732),(548,68010194893606654997430422),(550,73752592536779443454288006),(552,1837526928123871308),(553,1013428127954108480),(554,127005942472840),(555,10268893316),(557,113809252466820),(558,127008962683013),(559,69827377619015),(563,8449577176787116400692),(564,4095654597812812046342),(565,4612235521360111845453),(566,563017031415865413),(567,19275956035250212647053680357761236998),(571,8523364136589280223366),(573,1139535514053419196),(574,1769943792292634630),(576,8486331036304395010182),(577,69217054195936639607873588),(578,562985691240636436),(580,1031425482019733556),(582,69827377635407),(583,1013427578131193942),(587,9445881521648483180752),(588,9445746381771072995502),(596,77078319199902630703136940),(598,9445773423162395467966),(600,1153045214095122592),(605,1153045214095122625),(608,127008962683053),(609,824257148368265269),(616,7969862735735947329669),(618,14351972260597132320786),(627,8449563661041774395524),(628,8449171789044414685237),(629,309520071474311755290623967252),(632,50583239688212),(634,21442624430087),(635,8302007711854148780084),(636,8449347444823514849340),(639,123159664394264),(641,34088551882774),(645,9076838541687533265049),(648,123709353918617),(650,1062976521022120100),(653,562985691106353184),(656,127008962355252),(658,2535588431865418743148354831089696),(666,2576175537922954643422806941294636),(669,1153047412446986404),(670,1139534415213011132),(671,53332421533776),(680,4686036002954126278716),(683,887255859863134228),(685,74357719596914759800504470),(687,2576175536713659902444100064493628),(695,134702926627003),(709,139103657697473),(723,2150173131189928839054456491794476),(741,628941247698974383220416757902),(751,53332622712849),(752,123709488275664),(753,4381475898375874837300598340198453),(761,3186787),(763,626473226745166383067178696836),(764,30238717452295),(765,139102516609076),(768,129757741613220),(770,4645206653715735392532303786188850),(771,1099002018633785491),(775,130857387475110),(777,117112150016204),(782,589330793846625478553500041268),(785,64077754475566205757743129),(786,9445746394417134674080),(787,1013428127484280985),(801,201218077605934),(811,232759024621528839717696741380),(812,628945781760990156851004973196),(817,1035947775090065607),(819,287227478770277146952586117126),(827,68726725247036),(831,16980426966),(860,16443547700),(861,16443416628),(870,135805122830390),(872,2353021986329647209277567204425748),(874,986405429000274068),(881,628949711360505988119847649435),(889,76473634929166983102111922),(892,8522967767039405907993),(896,382838957366747161),(926,222652312633348),(928,309517049934656576951461183520),(930,3252501),(931,12953575613),(932,16980426977),(934,3252503),(937,8522967767039607234585),(939,382841706011369489),(940,3318049),(941,1139548160517644462),(944,3252517),(948,3252519),(949,207187024543793156),(953,1783483730447679532),(955,1819512527466643500),(956,1842030525603495980),(965,38085074315869460088864812),(969,8523377663884393971776),(971,1148544913942167745),(973,1783483732595425356),(974,14647120165776485146642),(975,14757823148216879308818),(976,3252323),(977,8523368657784918974599),(981,8214690355266556165292223898001429),(982,138552828133500),(984,9445872500154771898583),(985,1139531663681945745),(987,1139528366354497600),(1006,1153060608197230779),(1008,1144038014773264510),(1017,14295687315),(1020,8523368657785120546951),(1032,68726724976693),(1043,32989040254996),(1046,382843355748802580),(1048,855785096552194183),(1049,126458938441940),(1052,38388006958721498878427180),(1059,9076694405056833142919),(1064,7084373967159050666048),(1065,490925348289355796),(1066,572025875709927444),(1067,138546787024920),(1075,887309742174822532),(1085,1324088530372313094),(1092,572024230267854903),(1098,572008835561209860),(1103,1787980734951243780),(1122,6789226075724599967870),(1131,1139534415212847257),(1135,869295895434543239),(1137,53332421566486),(1140,69827377741886),(1142,127008023109798),(1144,108313439240333),(1146,130857387319462),(1154,53332153114644),(1157,572025879938170940),(1159,84122774044758),(1160,727992162191468812486081421316),(1161,130306355986516),(1164,12953575596),(1165,7969862735735947444360),(1166,423386197420032007),(1168,32040076422541273759072332),(1169,563017030140862524),(1175,101709120978968),(1176,69827377872990),(1177,382836208453320729),(1178,1013431426019287174),(1179,123709488275508),(1180,69827377872958),(1181,29319845718424221232062489),(1184,563017030878896181),(1185,959367887646474292),(1190,30240126828564),(1191,69825095983126),(1195,3099161102320341663748),(1197,32039854985043497118449708),(1198,1153060606586519697),(1199,1098981675520647220),(1204,1112490274037334068),(1206,1139528367697559616),(1207,571993285661066193087746924678),(1211,26297235877349137984954372),(1212,2576128482599275283236973575503878),(1213,12819341489),(1215,963872035351216180),(1216,563017027187785773),(1219,125359426887766),(1220,968379483135443008),(1221,9372085527150213128245),(1222,571992890495336480),(1225,990909028627644563),(1228,1103486374659940518),(1229,140200551833772),(1230,9297843613625530097688),(1232,88520954478656),(1233,123709488152729),(1242,12953559092),(1243,7969961819877632319636),(1244,73752887684684618646315140),(1245,8523220012053610373207),(1250,38386973832958183657906197),(1251,571992890495352870),(1253,1040455223410811033),(1254,19275956097152051163218941701987237908),(1257,522446696249237523),(1258,959349193935314996),(1259,869298637636034585),(1262,139100905914420),(1263,522450545815232548),(1264,851249057237991532),(1267,16980336855),(1269,34088551882790),(1272,74357940746170611323273268),(1273,75566866777478066511241399),(1276,53332153065504),(1277,1139511873076502580),(1278,51682885673030),(1279,69827377856604),(1280,571992890495377446),(1282,1013422079700615318),(1285,833265998501306502),(1286,140204578291884),(1289,140750441873584),(1293,139100503089204),(1294,9445868003702573760684),(1297,4685909891720541552693),(1298,130855843790957),(1300,12685000756),(1301,1098981124422664244),(1305,846777894210412596),(1307,62871226962398830050476096),(1310,968391031027605556),(1311,4612122914324849532953),(1312,75566940623001156505264275),(1313,1648387290794016846),(1316,9076626847213594787892),(1318,139103322087600),(1319,137453853434069),(1325,84122774044726),(1326,1022420481855488052),(1327,1130530511204114494),(1328,1022418281489924148),(1329,14429610036),(1334,7121298999747529801873),(1335,499942443484299308),(1336,8523287566048020906046),(1338,30240126844950),(1340,125356741148724),(1344,238708374114467845),(1346,9076770979996205498463),(1347,8522967772538641850423),(1349,8117414164280642797701),(1356,1040437078246555702),(1360,139102651064473),(1361,1031425481684066356),(1362,999917329071923353),(1370,15053020599040051159118),(1371,12953559214),(1374,4612235521357964099629),(1375,436884902009765913),(1378,9445746394417134698656),(1382,77380587606836832525320352),(1384,65289927187891973176582196),(1385,1139511871801598004),(1388,8449622214436684669076),(1391,69827377725500),(1392,563013732344012859),(1393,17593863946245),(1394,604180029024783576820607852604),(1396,9076811516241478590614),(1399,16913170549),(1401,1112492474402897972),(1402,8117526762517664243845),(1405,8264825944947502260245),(1407,684629065969598488),(1408,1040457422433992870),(1411,69827377741871),(1421,123709488275639),(1427,9445746381770670342316),(1428,1139534415213011092),(1430,69825498677327),(1433,869295895434543257),(1438,1040455223410622617),(1439,139103322226833),(1440,968379483134885942),(1442,140203236565127),(1446,139100570148916),(1448,139103724937380),(1450,7121289990348714803263),(1452,1139494274447351832),(1457,47832917008403),(1458,34088551653395),(1461,572010485097603104),(1470,8117553797861739757620),(1471,68727664902236),(1472,1139548160517644476),(1474,123315045764145496264917068),(1477,5111711973284187454607561032073269),(1478,69822679752751),(1481,140752589668557),(1485,138546250604604),(1487,1040453574210543748),(1488,125358017388685),(1491,68727262240860),(1495,140200686092464),(1497,3099287203109908037636),(1501,16980287681),(1503,563013731270271035),(1504,68726725238869),(1508,1153060606787821713),(1510,968378385771675814),(1511,69825297080375),(1512,1139544860908855470),(1513,8523702366),(1516,950363987329343654),(1517,141295700901952),(1520,9003002018100078477460),(1521,572024229395554336),(1524,108312969494662),(1534,572024229395554366),(1535,69826370822199),(1541,1139548709937668268),(1544,4949465081598539522601394424545431),(1545,563003286044188704),(1546,63778855731250),(1548,127008761110703),(1553,33539064520742),(1556,1153027620231151761),(1558,105011884048467),(1559,73752887684684622807072900),(1560,391843405828882440),(1568,604183655986736918782690312340),(1572,14610393321811267543116),(1574,1153048512159940783),(1576,77078245480472634096861318),(1582,8523395679381877997718),(1598,53332622385169),(1600,4685909879624235933721),(1601,67102983767830900373586054),(1615,7969822190145161560199),(1620,4686035998007666155573),(1622,1099008066954502308),(1634,563003285842878496),(1636,563017029335531597),(1638,131404458352765),(1643,436884899660742676),(1647,32947139726638968994431054),(1649,9335065933273747423377),(1651,1153061709118496990),(1663,423386197419933721),(1667,9076770979996205965462),(1673,572025878461554743),(1677,8191327264457945718919),(1680,9076838537839242788999),(1684,53327991848977),(1685,4686035998007800373303),(1686,562982942461566996),(1699,571992890830938160),(1703,3914970574576625371637837124608087),(1705,571992890495352854),(1706,571992890495377430),(1707,9076798003793396162695),(1710,923334691372802184),(1719,1108005919353659542),(1722,8302007711856162185364),(1732,7969880750134456926341),(1733,8302025743848535490655),(1734,9335178535360133562461),(1742,4612122903329531928601),(1748,1648387288914878542),(1750,8523251547150365376678),(1752,67625804152854),(1753,140203236565190),(1755,140203236311206),(1767,855785096552431769),(1778,17181450424),(1782,828762948495523990),(1785,9003042556543971393685),(1786,4612235521359776063533),(1795,97317584117822),(1797,1040455223477985427),(1800,572025879535558743),(1802,8523395679932775022742),(1803,140752589643984),(1807,1787976884513071108),(1818,1139532215585275928),(1819,999917878961954963),(1822,1824004580007124998),(1826,986405427121127564),(1828,1153051809688305837),(1829,69824827506767),(1831,69827377856572),(1832,14610298741271156154444),(1834,562985690569318417),(1836,391847256133115929),(1842,117661570228361),(1843,7969952812678377578646),(1847,1842001386330562566),(1849,1787946645930033170),(1859,116561924366485),(1862,68725986926624),(1864,7896134314484615553175),(1866,139103523545184),(1869,247727118711201797),(1871,4685909891719199383577),(1878,436884902143983641),(1884,9372080965826292457557),(1890,572010485164728400),(1893,1148543262258602160),(1899,3910970977696532979718),(1900,14905541226988472623148),(1905,105014568083509),(1907,562985691240636452),(1909,1153061709118496958),(1915,1099008066954502340),(1923,855785096552431751),(1926,563013732343971891),(1929,1135026966690889852),(1932,7231862348606625349765),(1943,140754602934447),(1945,17114325164),(1950,287221736446443471758726152198),(1964,6494042131851214160008),(1967,11678351515),(1977,105007051874342),(1990,9076820505846466666662),(1995,1008906931979452512),(2006,9335065933273747808416),(2009,141302344679488),(2014,32038895686787773938122796),(2022,1108012517094187174),(2037,12483657775),(2039,563003285440184340),(2042,9445746381770670342309),(2047,35735805804561),(2057,1143998428126150782),(2062,1135007721545826428),(2065,131406002446473),(2078,1040432130780610710),(2080,864775251229179968),(2085,117661570228367),(2093,139103590695076),(2103,7969822202790015082632),(2110,4685864843627626668057),(2113,35735805788177),(2114,1130507972356915350),(2118,4685909891720541560857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720568 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fcc16680210439 0x7d41b486008043 0xcb2056c2bd0c62 0x2be1e8826105ca) (w 0x17d4357862d0525 0x39620784408183 0x14f439381810961 0x3eb4008410b9652)) (q (w 0x1c9c2da81c11726 0x5d6037807882af 0x7040bd87210461 0x20e1e0808282f7) (w 0x20120bfc2b31eb1 0x3ae44574181933a 0x264c3a381a48307 0x4ce0df813302d2))) (q (q (w 0x34840d2c45d00f1 0x24620d7c4d70d86 0x37941cf83fd1516 0x1d41c441cf837e) (w 0x8060df8af500fa 0x5a44c9817d0309 0xc4a077c1bf01de 0x1b0c690417d837e)) (q (w 0x14bc396831e843b 0x1b1c06d817c844f 0x3bc03c40db8596 0x16342bd801081df) (w 0xbe7af802e82fb 0x8c61bb837f0ee5 0x8635989e70041 0x1bac266840d069d)))) (q (q (q (w 0x5a11bc4ed09e2 0x93e2c4810b0e4e 0x26dc12ec0eb064d 0x180a13bc1291236) (w 0x1a2c34e8d8903f6 0x346c6838e3700f2 0x14bc09786c70b62 0xcfc10f4295867e)) (q (w 0x57c0738326843f 0xaac3c540e782c6 0x5e60bc845a8533 0xa6e22d812d1a0d) (w 0x268c56286250cc5 0x3ffc3fb42b1838e 0x17447398e508567 0xb1631485148573))) (q (q (w 0xf1211ec5f50479 0x1b1416582191f1a 0xb0422e81ce85b3 0x6fc55b83f6839f) (w 0x1cb4626849885cb 0xb2c10c823a85d7 0x211c34b8c508627 0xc7e6db860d11ea)) (q (w 0xc8e10c832187b6 0x5ee2c183d502f5 0x1b54370827d074d 0x1bb213eca4f1c8a) (w 0xcce365890b19be 0x20b4179826d01c9 0x40f2072c37b06be 0x1284825426d8432))))) (q (q (q (q (w 0xe6447843438b96 0x136c4c98501030a 0xc9c0ad418582d2 0xd4619f8198869f) (w 0x86419784c30455 0x3ea115c33f0d8a 0x3ee04680eb81d6 0x49c0dd87f3069d)) (q (w 0x1432197c0f7067e 0xd3e2118343185a 0x9821b2c58f0f65 0xf0402e417f82fe) (w 0x77407d85e286d3 0x71c29882cd0782 0x35d412e906e81f7 0x776298833f038e))) (q (q (w 0x139a1b5c121064d 0x184c27e436d8a76 0x4560dd81148713 0x1fcc03c821711bd) (w 0xe5609b80788727 0x1f921ccc0d10229 0xe9e030806b00ba 0x338a0bac07502e9)) (q (w 0xee63f788bf1d2a 0x18c404086590cd9 0x1e2040c255058e 0xb1472742c79372) (w 0xefe4e28166858b 0xd863b98ed706c1 0x14fc26a43c38bf2 0x7bc3ae85f30d06)))) (q (q (q (w 0x1b1411e43c58d52 0x6c44c0829887ab 0x64427a8db10ba2 0x34c146876b0092) (w 0x44c72c831901b2 0x64635482d502ce 0x28a14cc67f11b1 0x59c08985f908fa)) (q (w 0x1b0c36640a385aa 0x22240ac888687af 0x186c0f288e111ba 0xdfc1b041598c3e) (w 0x21c21b0cd2d05e2 0x84419540db81b6 0x1f840f188e487b7 0x145443743df8a0a))) (q (q (w 0x420c44243e390e2 0x3c3417b440b8fe2 0xd7449c440d8d52 0x111a207cfbd11d2) (w 0x107623681b90966 0xa7c03144218eb2 0x39606e80e480c7 0xc000811b10f5)) (q (w 0x15e41528bc88237 0x7246148acd1232 0x25741ce87290d66 0x22d20e4c2c10e52) (w 0x228214fc8c10032 0x24a152c8a30032 0x72443281b113ce 0x24e00c83470fc6)))))) (q (q (q (q (q (w 0x8ea0e4c2691175 0x279c0ab439d859a 0x236c08388b482af 0xafe15f88bc8853) (w 0x10ae435810710f1 0xac150869f0445 0xb0416583390476 0x224842402b8432)) (q (w 0x279c1d2875b0022 0xbb2044c2550276 0xd1c0a687f700c2 0x114143846e8447) (w 0xec4500898d16ca 0x4721a3c6a905aa 0x3640698d29007a 0x1fcc20587f100f2))) (q (q (w 0x4041a388710042 0x162c44281b10b1e 0x22d446588c1053e 0x21b2010c8d90e92) (w 0xdbc03f403d8126 0x2eec44180c70bea 0x25203fc0210d86 0x6c414288bf0b1e)) (q (w 0xd1c1788b6508de 0x1aa416a83b11402 0xd1a01ec03d0d66 0x17a049cd550282) (w 0x24c43785f50b1e 0x1b0c359807f007a 0x9cc008403d8042 0x5f4130817300bf)))) (q (q (q (w 0x31c2fa84c106de 0x1b0c01e88d100ff 0x2fa477b403d8042 0x18b45a882e70542) (w 0x1e4c44186f30bea 0x1fba080c6b30d86 0x1e40f5845d05da 0x10bc08e80b313a6)) (q (w 0x4242ed85950a52 0x1840328069088a 0x1b0c0d8814d028e 0x1aa4841831109ae) (w 0x17d460c809480d3 0x18cc0444095917e 0x279c09d801104da 0x163c04a806901a2))) (q (q (w 0xa0c47686b30202 0x8401e82190056 0x24c5dd887e807b 0x184c4f94069929a) (w 0x3064605864704c2 0x1a443586c5047a 0x130477b81eb0826 0x1acc2fa862d16a2)) (q (w 0x8401e88bb1166 0x1a635880c0807b 0x22ca049c8c7117e 0x24c00c88bb00d2) (w 0xf6010803d054a 0x6ba049c10b04d1 0x234429585b51c16 0x5a04ac0931176))))) (q (q (q (q (w 0xee200bc7270576 0x261c44181ab035a 0x173402080b11d36 0x25742d580108163) (w 0x1d5c3f782cd167e 0x86401588ed1106 0x5c45280b110de 0xe0a058c2690e4e)) (q (w 0x9840d3835312f2 0xdc427780ad0cf6 0x24cc178802503da 0x37435480410e02) (w 0x1b0c2fa836f04a2 0x2c445d88ad11a2 0x86010803d012a 0xf6469803116a1))) (q (q (w 0x256052849d1b65 0x1b5c38d88b319ce 0x22ea01ec03d020e 0x2322058c8e5020e) (w 0x1394004827f0032 0x234a01ec0b1007a 0x9a40498107002e 0xf6214803d0162)) (q (w 0xa945e884f3173d 0x16541b78ef70072 0x2d440348159110e 0x1b0c2fa86b10c5a) (w 0x237446688890e0a 0x186c46a81e5116e 0xf438180210c3e 0xe610c89ba8043)))) (q (q (q (w 0x141414c83bf10ee 0x222c1d484ac807b 0xa6483e8e591f66 0x16c13640698a0a) (w 0x8f40db86470862 0x130403488770d8a 0xa6401e88c70f5a 0xe7c1fe403d8a0a)) (q (w 0xf4468405b9bca 0x3baa01ec021031e 0x6c41d4869717b6 0x1af40518e5906aa) (w 0x1a628282990c8a 0x1a5c12c884718a1 0x8640fe860d11ea 0x1af4322806910ee))) (q (q (w 0x1a6282829911ca 0x23940348085118d 0x14140c78299007a 0x46444a40218042) (w 0x50c70b805e807b 0x14d202fc4c50b06 0x2f8c52186430b32 0xf12034c6cb1d1a)) (q (w 0x2b7c06c80d30baa 0x1aa43658d2d13be 0x36a2049c05905aa 0x28e3ce879f0896) (w 0x28c00180d306c1 0x8c412987a10d06 0x1f24034809306ee 0x69c02c82d505ae))))))) (q (q (q (q (q (q (w 0x290a001c6cb0d52 0x13940014069891a 0x2354460829f10e2 0x348409980788127) (w 0x135c2ae845d0b2a 0x2e9c4668bd30d86 0x1aa400188b7033e 0xbc4053400389ca)) (q (w 0xa9406e89330ace 0xe02c80930006 0xf0a03fc6c300fd 0x1fc45f40a79d36) (w 0x2ce00188b10126 0x984317856f0525 0x2b41d4819306de 0x22fc4f58b9f0bea))) (q (q (w 0xbc41b08ed70036 0xa9406e89d7004e 0x220436180b30a72 0x69c00188c31162) (w 0x1aa4365805904b6 0x21ba001c0210126 0x21b4435801900fe 0xe01080930006)) (q (w 0x24e45a80db1109 0x2ce015807f1105 0x22cc165845d0725 0x8da059c0b310fe) (w 0x3742b38855165a 0x26404980b3054a 0x1aa418881e50d96 0x9b413183308127)))) (q (q (q (w 0x250456f84710276 0xdec14583b3075a 0x2304458802b1102 0x8436580030126) (w 0xff476b8f728007 0x3744eb802705e2 0xb0425888a70127 0x22d444281c10e5a)) (q (w 0x1b2c35481a700b2 0x114c39684ba8167 0x1d1c05689188183 0x1cb445280db895a) (w 0x16439682c10126 0x24e36586a9034e 0x13240b5821d1905 0x6e42778261013a))) (q (q (w 0x941b780ad1312 0x17d41b8801b1d36 0x3743808041018e 0x24c2da887d1106) (w 0x30416b87550382 0x69c02c85cd0d86 0x1aa412d80b30d96 0x21fa020c0210006)) (q (w 0xb0401f4093883e 0x67c4eb89390e5a 0x30402088a90c36 0xc010825b0126) (w 0x12ec06d886e807f 0x10643888650e5a 0x13140848fff0fc5 0x2762da85e115d2))))) (q (q (q (q (w 0x10404e80e510d1 0x1061eb80210d96 0x1cb43398ccd05d5 0xfc020886a813b) (w 0x155c300403f8006 0x2b40fa863106e2 0xc445a0826d1106 0x2214229887d01ba)) (q (w 0xfc00180930812 0x2ce36580e48083 0x25bc03c80751ab9 0x1a84173842f140a) (w 0x31740d48255057a 0x4ec0e0903d179a 0xea445383f30432 0x3060598b1b0516))) (q (q (w 0x11c41c388550661 0xdec56f86cb1282 0x11740c6826c81b7 0x22d445980e58982) (w 0x10405980c11142 0xe0018021007e 0x107201fc72d1bc9 0x168c2d3875900ca)) (q (w 0x9d439e84f50092 0x34c4a78a75007a 0x39640d388c301b2 0xefc0b380590226) (w 0x3ba020c6a90d96 0x8cc02e857b0402 0x183c10d821505ca 0x1f8c1d481090686)))) (q (q (q (w 0x31f4474803d0c82 0x384416081bf10d2 0x21b443281d50b3a 0x1c0c010804110e2) (w 0x169a020c0030a0a 0x1b2c35482750842 0x1cb41e540c180b2 0x6ac060819f1736)) (q (w 0x1242d1806509ea 0x29d401e83a90ed6 0x69c06c80d3129e 0x1b940b381131cb2) (w 0x1262e686a90d96 0x1aa442a8027081d 0x12fc04580108183 0x2740e784c50972))) (q (q (w 0x1cb437280d10b06 0x1304437408b8582 0x2adc20b838b005e 0xa1458385950b06) (w 0x1cb40e6808b0182 0x21c443982a310ca 0x8402085cd0092 0x2b92020c0030a0a)) (q (w 0x8441b88bd91332 0xf1c0df82e507ee 0x10d445340498596 0xb9402482111146) (w 0x12616082cb078e 0x22144408a991375 0xa14172408b8622 0x230a04ec3c70596)))))) (q (q (q (q (q (w 0x122077c61b1c22 0x27406080d101ba 0x3bc04582c10622 0xc28280210a6e) (w 0x130444140498082 0x28da04ec10904da 0x1ac3f284c5059a 0x1fcc04e814900c2)) (q (w 0x102428283f9110a 0x204466f82aa813b 0x29bc49c40c18d52 0x157c13740dd9f7a) (w 0x168c06080dd06fe 0x30635486cb0b42 0x19041d481090ab5 0x1b1449888e9007a))) (q (q (w 0x109c086804a807b 0xa4423284511cde 0x191c49c8011051a 0x220a025c0d90c82) (w 0x9f41d3804b047a 0x16542d085a30182 0x27406881c1007a 0x221454c83f90d8a)) (q (w 0x17340268409033e 0x1b9402083110092 0xf600185050042 0xf840cf809910d9) (w 0x1aa401380da8083 0x22fc22e8f968093 0x3b6410c8263207a 0x2643d588c11146)))) (q (q (q (w 0x11c41f0819f0516 0x1b2c4a0837b15be 0x2cc024907d0082 0x253c72583328083) (w 0x146c4c081410d02 0xeb406d87ab1db2 0x11c41f0819f0516 0x1b2c4a0837b15be)) (q (w 0x2cc02085cd0d52 0xe0108003007a 0xf6446810710fd 0x1061e4802b1179) (w 0x64083807f11a5 0x2b44694049857e 0x22bc4eb83fd1232 0x232439681d90962))) (q (q (w 0xb04020842b0092 0x10a415f8107007a 0xebc05340418006 0x9946ce819f0756) (w 0xdec1f08ee7157e 0x41c46940498362 0x22f432283208097 0x1b1410c80e50096)) (q (w 0x28fc15280490856 0x41c464404b8852 0x12e02580999162 0x178408484c50565) (w 0x16d438088af15d2 0x22bc0f488d2813b 0x1b0c04e842b1636 0xdec0258085117a))))) (q (q (q (q (w 0xc01080410852 0x21e401883128083 0x238446d819103aa 0xea4256805a8097) (w 0x10240e688791cb2 0xb0402588c90e5a 0x12e37288db111a 0x1c8c43882cb1425)) (q (w 0x230444281910582 0x17d4620405b91aa 0x17242e086890d3a 0x59c1ac835501a2) (w 0x27632286bd0012 0xb043cb8ecb175d 0x191404e832310ca 0x8429b805b0d7a))) (q (q (w 0x16e02085050006 0x3cbc16083cf0931 0x2142dd8721110a 0xc010804b00b6) (w 0xae444f404b8082 0x1e6c06c80d3021a 0x273402dc4510a4a 0x6c466289f91d1a)) (q (w 0x67c1bd86a91182 0x16c11140a787c2 0xc44fc8e8d10f2 0x7540d88049198a) (w 0x67c1bd86a91192 0x93202dc0a707c2 0x1261f0819f0092 0x12404e832310d9)))) (q (q (q (w 0x29c02d86bd0c8a 0x141400180210a6e 0x5ea024c04b0082 0x236c419805b8b76) (w 0x82c1ce87f6813b 0x44c53a834b1ffe 0xf8402080030622 0x5d417640a78096)) (q (w 0x34c08880628167 0x6b47ff8e551502 0x2cc3fb806b2106 0xc405388790fe6) (w 0x1341bd86a90fc2 0xf840cf8049013a 0x104282804b0042 0x12404e80850006))) (q (q (w 0xe02085050006 0x222a010c25710ed 0x214c20640418f6e 0x46c0f7404986fe) (w 0x8c43a687610ed2 0x209c40986cb034e 0x203c4a681eb16a2 0x201c0838815101a)) (q (w 0x12e00187ff05aa 0x201c400802b1016 0x2532031c003101a 0x204a035c82704d6) (w 0x18a04ec1eb16a2 0x200401587ff00d6 0x18e0018807101a 0x80c17b82d31799)))))))) (q (q (q (q (q (q (q (w 0x27ca035c6a906f6 0x302c130807909be 0x2d44358824b03f6 0x86409a806b1026) (w 0x202c2fa836f0096 0x203440386c300c6 0x274405404b8006 0xde400182f310aa)) (q (w 0x205440680630096 0x12e0018807020e 0xdbc180857917a1 0x1b0c06385f50c5a) (w 0x18e39483290d66 0x1e8434180b70145 0x9841a9877304a6 0x1ae35484e50982))) (q (q (w 0x24e4474835306b9 0x12b405683a904c2 0x6457d8ab70e5a 0xb5c3e4806b100a) (w 0x12c40786a9034e 0xdbc01587ff05aa 0x204c36586c30bea 0x41c40a880d00c6)) (q (w 0x20044058003100e 0x164409406b8006 0x1ffc035880b00c6 0x205440688010056) (w 0xae0018807020e 0x6c1b885f717c1 0x23b452f8e3500fe 0x11410589570cce)))) (q (q (q (w 0x1aa41d88a01000a 0x205435984e5101a 0x344403880f020e 0x16001802b0096) (w 0x23b413686350111 0x143ff82190276 0x3440018807101a 0x21c6a340058096)) (q (w 0x9b200dc3790d52 0x98c00d87ff0276 0x6400b8afa80d7 0x201c4068005100a) (w 0x16001880b0096 0xecc1d681a11281 0x1b2c1bd8adf0516 0x205401580051026))) (q (q (w 0x1ac0018807020e 0x201c08388150056 0x23d2002c003101a 0x5bc6d682d92046) (w 0x1ffc4978219078e 0x111a015c8010582 0x21ec284850700d2 0x4012801f0d06)) (q (w 0x9c3b980070f42 0x1d9c3e482d5129a 0x1b2c0d386a905ae 0x9400e84468003) (w 0x1dcc70f845f091a 0x69c5e7843f1486 0x1cb425640078d96 0x190c40489390752))))) (q (q (q (q (w 0x400385a30b3a 0x202c0d382d70f92 0x204c40786a90d96 0x1414015880116b2) (w 0x1e0028003101a 0xf3c3368e490951 0x2d6432287970e46 0x203428288010582)) (q (w 0x1a00ec0050006 0xac00e881500b2 0x2d644098505101a 0x692003c003000a) (w 0x9b440581370262 0x134402833104c6 0x11c410c89bb1012 0x393c1c387ff075a))) (q (q (w 0x203412d828b15be 0xc5ac881306f6 0x37a00ec005000e 0xf845ac8813101e) (w 0x242728005000e 0x1e001801d102a 0x1af410c8203063d 0x2541b3401f8c8a)) (q (w 0x1c131880b1e66 0x205435e801f0ffe 0x14145ac8813003a 0xe001880d000a) (w 0x161d881771401 0x1e46981071165 0x7645281b710d1 0xc5c105859514e1)))) (q (q (q (w 0x22ba00fc3b11402 0x15a45c240278012 0x12e04988b08057 0x13aa034c48f10fd) (w 0x1052024c6a90092 0x1aa4302406b801a 0xc10f88b2810f 0x3a4411540899196)) (q (w 0x6dc285849f0127 0x25600186c507aa 0x230445a82950c4d 0xc19f8089012a) (w 0x22f412d80688113 0x2760e483a0812b 0xc113825b1105 0x28e08388d310de))) (q (q (w 0x12fc5268e070be1 0xec44e580150022 0x235c39388830f62 0xc29780a311a2) (w 0x41c469808910de 0x5646588bf1166 0xdec17a81eb0589 0xcd2051c2d50d52)) (q (w 0x339a053c00302e2 0x55425c80b3892e 0x22f4052872107f6 0x1adc053887f0146) (w 0x28c00480948147 0xc1d0886b013a 0xba204ac089002a 0x1e8c075807915b2)))))) (q (q (q (q (q (w 0x117426084d704c2 0xdbc063852f0d6e 0x23a04ec6c30bea 0x5c459e408f83a6) (w 0x23e001808f0147 0x1174296842d1ccd 0xc12d888102e2 0x3b5c4f540b78132)) (q (w 0x9841d48353008a 0x74455b80ad07ee 0x22040b882c1016e 0x1641b7825b034e) (w 0x264461886d0d96 0x542fa8003011e 0x23e04480950d86 0x4438584bf1b15))) (q (q (w 0x8bc0e989350c82 0x355410581090c1a 0xec400f842f1402 0x5c44580b110ee) (w 0x17d4063809d0146 0x5e001852f0d86 0xdc40ca82bb0dfd 0x22040f586db13be)) (q (w 0x18c1258b5104c2 0x231c1b786b10c5a 0x1b0c047801710da 0xc35485f5012a) (w 0x221200ac0150112 0x5e001825b044e 0x236439387b10561 0x22d4438852f002e)))) (q (q (q (w 0xc00a88c10852 0x134403c40158112 0x39c091812d064e 0x49c115401782e2) (w 0x18e396827a803f 0x22625c85b70165 0xea419f82191b9d 0xc12d828b10d6)) (q (w 0x5c001408f916a 0xc433822a802f 0x2664095844c812b 0xcfc10c822b17b2) (w 0xea42ae886f0006 0x14c41bd828b15be 0x27600a80030186 0x30c04e81dd10ed))) (q (q (w 0x27600a81e30006 0x141404e801f0545 0x41ba04ec0150006 0xcf442880771342) (w 0x14c409f892f0456 0x2192051c0030186 0xc06180a300c6 0x8ac1b5833880c7)) (q (w 0x18c15183f90432 0xc0618505013a 0x96c4684063802a 0x15204ec01503c6) (w 0x14c444181df0e5a 0xc061809d0006 0x1eb202ac01500c6 0x141404ec25b1316))))) (q (q (q (q (w 0x8ea051c703002a 0x1cb47fa84031dc6 0x28c1fc81710582 0x30c282806300aa) (w 0x2cca02ac0150006 0xc9c11f40638432 0xf4c11580310242 0x28e001833f0432)) (q (w 0x30c02a808511a5 0x304202ac0150006 0x25432382050c26 0x1adc1ea81b70456) (w 0x216001853108ba 0x112420980d10711 0x71c52d8ef70092 0xecc4a0862908e2))) (q (q (w 0x2b7c145855d0752 0x141401086cb06f6 0x12600185310d6e 0xf9428880f71715) (w 0x3ec0228b631e7a 0xb541d881c708ae 0x1aa426080850092 0xc00a81e30186)) (q (w 0x1261f0805508ba 0x2560ae8607064d 0x71c820800101a2 0x2194443888b00b2) (w 0x1adc0f18085014e 0x30c298805508ba 0x60248003002a 0x12639080890559)))) (q (q (q (w 0x13f40ae84db064d 0x3442ae81c72026 0x1454314835f0cee 0x1241ef803106f6) (w 0x14c422e86b7009a 0x15406180010006 0x2232042c003002a 0x22635b8049014e)) (q (w 0xc0af825d02c5 0x222056c457014f 0xc0618001010a 0xa000c055002a) (w 0x741ea849f0126 0x274457401d8546 0x154000801d0012 0x141400180c3009a))) (q (q (w 0x1dc121401d802a 0x1cb47fa8b2706da 0x741fc81710582 0x30c28280550002) (w 0x20ca000c0150006 0x141400080c303ba 0x232a00ec003002a 0x115c04a40558002)) (q (w 0x21c0688419038e 0x7443882d5090a 0xa641bd80550d6e 0x141400088330a62) (w 0x7600180150186 0x5c402ac4110159 0x14c400e888503be 0x141406180011066))))))) (q (q (q (q (q (q (w 0x21aa000c003002a 0x58200ec003065e 0x21619f812f08ee 0x177c3f181c30bc5) (w 0x21409485230b2a 0x14b426b87a301d6 0xf84001801d0d86 0x1fe40758084803b)) (q (w 0x7400040858a5a 0x283426d8a40803b 0xdbc260840504c2 0x21e435e8db3168a) (w 0x117435b84e50146 0x8b42ff40878bea 0x18a407b815b0c1e 0x393c32083c1069e))) (q (q (w 0xdec70887e30376 0xe40108a5b0bbe 0x17d404387030b3a 0x173400186b708ba) (w 0x21bc00e80010a0a 0xe61978002803b 0x4fc144401d803a 0x3ccc1b340878006)) (q (w 0x36cc05284c1093a 0x21c47280898d7a 0x54400e850509ca 0x24e1f081e30002) (w 0x2344043c0870001 0x13940f181510126 0x22f2049c01d07c2 0x24c04ac07f0112)))) (q (q (q (w 0xbda049c093000e 0x4fc35482f506c6 0x3dc1b2409d8006 0x3852056c0030fd6) (w 0x22ea058c52d09ae 0x6cc2ca80b1015a 0xa1c14783e90e16 0x2741b98005050a)) (q (w 0x6c4e3804500da 0x400185030212 0x741d882d509ca 0x24c1d8828b0126) (w 0x24c1d881db003a 0x5a002c01d0002 0x7440f980178a5a 0x6e002803d0006))) (q (q (w 0xc47283eb1115 0x7600d81e3000a 0x1163a287691221 0x24e16a81170139) (w 0x8c001813f0cad 0x1aa416a82f705ea 0xeec2b482aa813b 0x29d4146809d1ca2)) (q (w 0x1143c480930a06 0xbd417b8b9b0046 0xb54001813f0d52 0x22444140238002) (w 0x1400d888d0a0a 0xc41618314808b 0x10041fb87230752 0xdc416a81c50582))))) (q (q (q (q (w 0x1400d81e30046 0x1140b8801d09ca 0xfac43c401b8006 0x6c27280030146) (w 0x117c015401b808a 0x12dc0338ec5088e 0xc09f8741036a 0xadc3bb87590ef2)) (q (w 0x16745e7805917a6 0x27411880e3004a 0x78c272888b056e 0x16745e982d5123a) (w 0xb041fb401d8002 0x2740e283a906e2 0xc0b8859d11d2 0xb045aa81da8047))) (q (q (w 0x5c42ce809d06e2 0xc00084e5038a 0x76002801b003a 0x6c2ce819910c9) (w 0x1400e892f0002 0x6a012c003027e 0x1449780011a9e 0x74400e82c1027e)) (q (w 0x19ca015c0250006 0x128424a82a707da 0x192410a860f1cca 0x14140158ab708aa) (w 0x4fc002801d125e 0x9601282c10006 0x24bc012819910ed 0x4fc0f1859d003a)))) (q (q (q (w 0x6c00280010006 0x341c6b78792803b 0x14b426b86c30252 0x74002800310fe) (w 0x191c06a8a24804b 0x6142ae817d13fe 0x33c34a868d0d3e 0xf0448784db02d2)) (q (w 0x7400d8077064e 0x6e00180f70582 0x139400d80f90481 0x94160800302e2) (w 0xae29682768037 0xc01281c50035 0x74400b88ba8037 0x6c00e8003048a))) (q (q (w 0x2144324017804a 0x18c435401b90fe 0x6c09f892f004b 0xc002801d002e) (w 0x6c09f892f0056 0xc002801d002e 0x34ac0f0887c800b 0x2234274831c802f)) (q (w 0x242e68017115e 0x23c43f401b8622 0x2400d88bd003b 0x22ca00dc0050002) (w 0xa9417c81eb16a2 0x25b413f83b103b6 0xc09f801b0f5a 0x1400085cd0012)))))) (q (q (q (q (q (w 0x6e00080050032 0x22bc45e83991209 0xc00d81710012 0x1400085cd0a66) (w 0x2f3c41c89fc8063 0x42ce8e110046 0x11636581a700b2 0x39c08a80f3121d)) (q (w 0x6c0b881c5008a 0x42e685330006 0x1eb2018c031000a 0x6c0018031048a) (w 0x140008019000a 0x1eb427488d28037 0x24457827f111a 0x16665488688063))) (q (q (w 0x6c001835110ca 0xc4000859d000a 0xc400e8001000a 0x8200ec001000a) (w 0x6c001801d003e 0xce43238e64803b 0x86446981b707aa 0x6c002800910f2)) (q (w 0x2f4434401f803a 0x173400d819901de 0x1674001801d02e2 0x143d68001003e) (w 0x140318868803f 0xc00e81710036 0xc405f801e8063 0xc00e8171004a)))) (q (q (q (w 0x400280190036 0x140438884800b 0x236427281e302a2 0x236a00dc1e3000a) (w 0x6c002800307d6 0x77c29880548037 0x6c214401d8742 0xcbc438401b800a)) (q (w 0x6c00fc0050006 0x2214695801e8037 0xa64000801b000a 0x8c438401f800a) (w 0x6c272801d000a 0x2364001801f02e2 0x22d401c81e3000a 0x1445a401b800a))) (q (q (w 0x22146958058803b 0x6c00588db0002 0x114438401f800a 0x236c14c801f000a) (w 0x7e002801b0016 0x8e438825b1109 0x1400d800b11b5 0x1451188a68017)) (q (w 0x2c00f83110036 0x62005c01d0002 0x1400188d91542 0x8a00dc0010016) (w 0x1446d801b000a 0x6200dc00b020e 0x6c0b8800b0056 0x2a92000c0010006))))) (q (q (q (q (w 0x14b40538325032e 0x4bc19f80050032 0x5400580030002 0x236a000c00b0a0a) (w 0xd2001c8d30a2a 0xa6a002c0011542 0x7e41a082e312d2 0x119c26b852d01fa)) (q (w 0xe8c5c0400b8002 0x78c01d40158002 0x160008005006a 0x236200cc0010311) (w 0xa6200dc8bb00fe 0x3a7c010800f0a0a 0x6c28280051026 0x136c202401d8002))) (q (q (w 0x1af435c845d01ae 0x7e0008b451b66 0x2946d9849d06b1 0x141400288130532) (w 0x7600e88e50036 0x8e010800f0531 0x400d8505003a 0x231c49b88ba8037)) (q (w 0xa6200ec0010036 0x204c00e85050ea6 0x12414c4005800a 0x74282801b118e) (w 0x1414011800511ca 0xb3a002c001003a 0x222c0fc801b8676 0x52002c001000a)))) (q (q (q (w 0x7e4316905b0d2e 0x10a002c0050002 0x415a821300de 0x41c787dc802b) (w 0x1e42a48d56803b 0x119c4b482d10022 0xd04005852d0196 0x1fc1fa880d01fa)) (q (w 0x2e00081f90d72 0x2c000803b100d 0x8e00080e08017 0x8c012cd2b1001) (w 0xcd2015c00b000a 0xc600086b90682 0x29bc1428103048d 0x1454260862915c2))) (q (q (w 0x2af447485a3101a 0x7e436586b91272 0x41d880050d4a 0xac27f80311002) (w 0x17fa005c00b0a0a 0xae1b8862914ba 0x40fc801b0015 0xc600089d48017)) (q (w 0x205408380891019 0x3c62005c0230016 0x5403c841900ea 0x28ac0de808104c2) (w 0x7e435c810314c6 0x6c43f40158002 0xe603f88c0806b 0x2af45fe82091d59))))))))) (q (q (q (q (q (q (q (w 0x1b2c35283b10362 0xec00d88848077 0x140fc807f11aa 0xd201cc0390002) (w 0xe445b88b10076 0x4005800503f2 0xd404a8428806b 0x6e000801a806b)) (q (w 0x1ea01cc6a50491 0xcec160837114da 0x18a444089191c9e 0x230428a87530982) (w 0x7e409f80ef0072 0x1e6a022c001000a 0x2ecc07184d3182a 0x52c571806512ee))) (q (q (w 0x6c466b8e8d13f2 0x408988e30d4a 0x223400f888480ab 0x1394002804500aa) (w 0xc64068839a80b3 0x8ec030820b1862 0x7e435c82c10486 0x18e000833b0226)) (q (w 0xd40fc801b00b1 0x230202cc0010016 0x11402c88c9003e 0x22f200fc0350016) (w 0xd6000893700b6 0xa3c18a82d305f9 0x15441b8837514de 0xec455e806d03f2)))) (q (q (q (w 0x1b2c44484930d4a 0x400280351a26 0xd449b804a806b 0xd6000801f0b9a) (w 0x186c16d842708d1 0x354c1f78abd0636 0x1b2c1d880459112 0x97a025c1130d4a)) (q (w 0x183c15384230752 0x196c13082150122 0xc46d805f0c62 0x28ac02d83f10fee) (w 0x40fc86b90206 0x1402581131ffe 0xfc405582608007 0x12c17082fc8097))) (q (q (w 0x393c1b880a900f2 0x130437c86290752 0x14442851508ba 0x2212025c00103f2) (w 0xc025888d0092 0x7c005803500c6 0x173407780388007 0xadc2b083488017)) (q (w 0x384423585d913f2 0x7e36586a50b3a 0x8c3ff800f1019 0x52007c0030002) (w 0x2f8c0c587e300fe 0x6c432872f0876 0x21b4439813f0dca 0x21ac365870303f2))))) (q (q (q (q (w 0x3c00280030856 0x22443840158002 0x219421d801f10f2 0x14140fc813f0036) (w 0x54000886d000a 0xf72007c003001e 0x854324837111ea 0x130431482611c9e)) (q (w 0x28ac002887107c6 0x40fc81030d72 0xc438804910f2 0x25ec4184003801e) (w 0x85c103823b047e 0x40c24440058002 0xe0018001040e 0x11c531817902f9))) (q (q (w 0x26a007c00109ae 0xe8c00086b91b1a 0x56316905b0d2e 0x120c4ff40358002) (w 0x604023c4f90073 0x2440a803510ae 0x7e40018341100a 0x3a457f404b8002)) (q (w 0xdc15a82c900f2 0x297453089dd071e 0x7e4316905b076a 0x1dc24040378002) (w 0xac27c405980f2 0x201440a818113fe 0x7e400186b90046 0x4025803710ae)))) (q (q (q (w 0x11a015c0030012 0x456940378002 0xe601c8922808f 0x3202025cd2b00d5) (w 0x17e00488af06e2 0x17c186847b1d0d 0x244c82d83b50d3e 0x1ae44578623115a)) (q (w 0x40fc80030012 0x17741818ab480bf 0x19cc02184ab00c2 0x308c5f186410416) (w 0x1cbc1c2835b17fe 0xaa45c682670076 0x263403683e7006a 0xf8400485cd0762))) (q (q (w 0xc02f81f90362 0x7e400a40358002 0x28460940158002 0x5447281830722) (w 0x17c353803511c2 0xd60d880030012 0xc434801504f1 0xdc00a88768087)) (q (w 0xd4434842b0086 0x40fc802b0006 0x2474f88ae806b 0x24ec84681828087) (w 0x10e0048043017e 0x21cc43c837d0871 0xd4004804310d2 0x83a015c0030056)))))) (q (q (q (q (q (w 0x2f3c6118c490ed2 0x99c2b38565070a 0x1dfc15740358002 0x167c02b809f1c7a) (w 0x43c01a85d90bba 0xd141f38b8d04ce 0xec4036898d16d6 0x89201ac6a70362)) (q (w 0x90c0288001136a 0x7e419d82c10476 0x10e001887d0002 0xfdc52e80c91231) (w 0xcec16089b5037e 0x5400081f91116 0xac021856700af 0x4365803880bf))) (q (q (w 0x10c0fc805f00ae 0x31201cc0010056 0xcec1828a5d01a2 0x239400086b903f2) (w 0x40018009136a 0x10c01c888d002a 0x5601580030012 0x26d44af8a3300f1)) (q (w 0x8ec12180510002 0x1ae40fc833b0582 0xe3416e402b8002 0xb419b40398002) (w 0xb24121807901fe 0x1ae4531803907e2 0x2012016c00103f2 0x10e000800301c2)))) (q (q (q (w 0x192417d80b504d1 0x215c393801d04c2 0x14600085210006 0xc2a02bc001060d) (w 0x4187405f8002 0x196000830880c3 0xc12033c0010619 0x4081407b8002)) (q (w 0x206000810480ff 0x1ae2042c0010d75 0x416f40878002 0x23e00082e08113) (w 0xe5a048c001071d 0x41d140938002 0x26e0008228812b 0x27c204ec00112fd))) (q (q (w 0x44fd409f8002 0x28e0008a288143 0x2922052c0011479 0x453140a78002) (w 0x2ae00083848153 0x250a056c0011369 0x453c40b18002 0x2de0008aa28167)) (q (w 0x2bca05ec00115a1 0x450d40bf8002 0x3160008b4c8183 0x2df2064c001126d) (w 0x430e40cb8002 0x34e000819a819f 0x3c206ac00110ad 0x429040d78002))))) (q (q (q (q (w 0x36e00085fa81b3 0x3d206ec00101d9 0x407e40df8002 0x38e00080fe81c3) (w 0xeda072c0011455 0x40fc40e78002 0x3ae00082ee81d3 0xcea076c0010681)) (q (w 0x405c40ef8002 0x3c6000834c8173 0x7fa079c00103ed 0x410340f58002) (w 0x3e600081f081ef 0x83207dc00105f5 0x424440fd8002 0x40600084f681ff))) (q (q (w 0xef2081c0010289 0x402941058002 0x426000813c80a7 0xa72085c0010501) (w 0x40a7410d8002 0x192413887068003 0x18b407d82bb0c82 0x3faa07dc003010e)) (q (w 0x44537810f8032 0x33c314862f15c2 0x344c55e86410926 0x3ec06a86cb1272) (w 0x220404c86a70762 0x36407580c70d86 0x202427f80c30bea 0x5400180871182)))) (q (q (q (w 0x14415840998086 0x354393852f0f62 0x33c324826080a3 0x2032061c00301b2) (w 0x2ec00e80c300a2 0x354006862d0e4e 0x1e406686e2803b 0x28c0478001030e)) (q (w 0x2c047e6842f04c2 0x1b0c06c85f5010e 0x15ac087895a8003 0x27fc5e08ae10022) (w 0x344c314862f0926 0x24e432080cf157a 0x1aac00180870762 0x31c36580d90bea))) (q (q (w 0x26c08640518d86 0x201c36180510006 0x2034024804d102a 0x10c00e8023101e) (w 0x11e4008401d8132 0x24436d80190dfe 0x31c3618ef70186 0x3446388b10c5a)) (q (w 0xc00a88a3010e 0xac44040118bea 0x232400888c300a2 0x5400188a30012) (w 0x2202008c0151182 0x44458875300c6 0x7400488c91182 0x3c4a008c0150006))))))) (q (q (q (q (q (q (w 0x32b4130862f0032 0x36406386c306de 0x3a404388d90bea 0xda00cc011049e) (w 0x188c49c861b0702 0x8e1d880150006 0x37cc31489e100cd 0x21c34886950bfe)) (q (w 0x39413040438006 0x1b0c024c36f1be6 0x8c21485f501b2 0xc04380e90032) (w 0x1e200cc505003a 0x2c04000842f01c6 0x14605a80ba8003 0x1a040a08cc90da1))) (q (q (w 0x8a031c9c70636 0x1eb4110804d01d2 0xc00487e100a2 0x6600c801d0022) (w 0x21f4011c0ef007d 0x8c445403f8006 0xbc01981d680cf 0x282c073862f0146)) (q (w 0x32b41b7821b0466 0x221400085f501b2 0xac01680a90382 0x93c0748003010e) (w 0x1b2c02180370aba 0x24033803f01d2 0x64127800315de 0xac01e40018022)))) (q (q (q (w 0x628280190002 0x1f84028840700d1 0x6400080030012 0x24c2000c011003a) (w 0x15ac2b189210692 0x17d406c80488023 0x21dc365804310e2 0x1a9c04380e9049e)) (q (w 0x54436800310d2 0x2b403240198002 0xc00c82a2803b 0x21e200ac0150002) (w 0xc00080150012 0x132454283cc8003 0x5604782608007 0x6639283cf07fd))) (q (q (w 0x22405b80dd00f1 0x1400080f701fe 0x600080e901fa 0x1bc0d1816d00b9) (w 0x160de8139011a 0x1403c829703cd 0x62c3ed82cd037a 0x2a46898bfd0b2a)) (q (w 0xec404280ed101e 0x202a015c0d50d96 0xae000802b1542 0x14b40948d89185d) (w 0x135c04280e1014a 0xe40bf402d8002 0x3cc030807500fa 0x1f6c0de800500f2))))) (q (q (q (q (w 0x23a42ca859f0316 0x203c06d80d50152 0x2141d8802b005a 0x3c014815c800b) (w 0x38429681290376 0x1604280050ffe 0x6ec079841b02b5 0x4a402380a901be)) (q (w 0x14452400f81da 0x27440340058002 0x39145d080ca8053 0x1fac1b480830af6) (w 0x22ec3658bfd0316 0xec445b80db0376 0x2284014800101c2 0x220c002886b100e))) (q (q (w 0xec46840058002 0x3c2014c00100da 0x23d4307821d17d2 0x82c2ca86411196) (w 0x2ac6118bcf17fe 0xf9c5c6806d04ce 0xec426b81b1131a 0x2a404a80d30002)) (q (w 0x443780290dca 0x22cc00088a5000a 0x22fc00088830002 0x109404f40058002) (w 0x1b1c04280f70212 0x35c03d40298276 0xea41f380f906e2 0x424053832d015e)))) (q (q (q (w 0x3d4044813b01ee 0x3cc02f402b8d8e 0x12016c0850102 0xae00088b30056) (w 0xac43e802910fd 0x3c06a4005800a 0x3e411a8a1c801f 0x3440dd807b02b6)) (q (w 0x2ff40ce83710c82 0x2dfc56f89390e5e 0x1b9436585671bea 0x1a9c0368703001e) (w 0x3b400281290762 0x21bc000880b0002 0x445f400f8002 0xd4437400f801e))) (q (q (w 0x1400788bf0002 0x1dc20d40058002 0x14441400f82b6 0x1841e840058002) (w 0x4ec054832d00f2 0x42407b86c70112 0x1e2002c0050053 0x22ca015c0c50142)) (q (w 0xfda002c001000a 0xbe05681bf1232 0x3bc00d80f90582 0x44524033800a) (w 0x1fc00e40338066 0xf84085401d810a 0xc7f788d0806b 0x2fc03c80d10272)))))) (q (q (q (q (q (w 0x3e403083a900f6 0x2a4160802f07ee 0x14e407780ad037e 0xe00084e501d6) (w 0xc07781bf012d 0x445f80050066 0x26a001c0011166 0x229a002c0ed0096)) (q (w 0xc282896d150e 0xc00680d503c6 0x41400a80b0805f 0x54c018401588aa) (w 0x1dc03882c700f2 0x384019c085002a 0xc69588850002 0xdc00b8002806f))) (q (q (w 0xc002802f004a 0x141474f8040800b 0xc002800b001a 0x14140608020800b) (w 0x1400180d500d6 0x1f8c0d9801e802f 0x3b443880150782 0x5407a801e802b)) (q (w 0x96000886e802b 0xd442ce81cb114d 0x54012859d01ea 0x3dc101832a802b) (w 0x1ffc10c86c50112 0x221200ac015101a 0x54400886506a2 0x1400180170b3a)))) (q (q (q (w 0x3dc1088dec802b 0xb480e80b1002f 0xbe07b808903c6 0xac07b82171e0d) (w 0xbc3d6810307a2 0x141401080f70a0a 0x7a010c003000a 0xa00fc0030362)) (q (w 0x14012801f0116 0x30ba002c021002a 0x1fc00e80f30d42 0x407780850036) (w 0x3ac28280158a6e 0x2e200dc003000a 0x14143d68093001a 0x3600d8003000a))) (q (q (w 0x4a00dc0010069 0xb2c04488cb0432 0x2c000886f0002 0x14001800d0036) (w 0x417f88d08007 0x400188be800b 0x173474a81568007 0x445980030002)) (q (w 0x12005c00111a2 0x1ca002c00b0a0a 0x37c08080bd193e 0xc29780ed03a6) (w 0x2e00088b31016 0x2e34147806307d1 0xec435280030b9a 0x1b2c4448d130926))))) (q (q (q (q (w 0x445df8a6e801b 0x2af446685cd001a 0x344c24983b10d4a 0x1b2c00580031112) (w 0x2292005c001000a 0xc459800b0192 0x734029400b8002 0x232c00588830e5a)) (q (w 0x400286e50006 0x22cc014886e8017 0x115a005c0010016 0x71c0af816500ee) (w 0x384001853101da 0x13445280011016 0x36000800b0006 0x1b2c1d881130089))) (q (q (w 0x14352800b001a 0x1fcc1ca8016800b 0x2cc044802d0162 0x2294002800110de) (w 0x40058003009a 0x140118882800b 0x3a001c0010006 0x160dd80df0062)) (q (w 0x3dc04483d907b5 0x224058400b8d82 0x234a005c00b01ee 0x1a006c0010006) (w 0x162003c0010006 0x115c092811f01e6 0xca002c0ed000a 0x400480e101da)))) (q (q (q (w 0x202c0068009000a 0x16c46040058002 0x1394083829900aa 0xd5c289400f8012) (w 0x44c1ac859519fe 0x14003800d001e 0x22002c00110de 0x1e00188db0016)) (q (w 0x17c11c804f0849 0x266c04280f900ae 0x23146d6800d0012 0x3dc04480070432) (w 0x52002c003000a 0x14441400781d6 0x6400340018002 0x41c00080ef001a))) (w 0x60018027001a 0x3400084e50011 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h52 h59 h60 h64 h78 h79 h81 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u36 Z2655 36) 52) 60)
  have u50 := (R u60 (R u52 (R u36 Z2661 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2664 36) 52) 60)
  have u20 := (R u60 (R u52 (R u36 Z2667 36) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3925,(R u1 Z3 1),(R u1 Z3 1)⟩,Z928,Z1658,(R Z2590 u116 116)⟩,⟨⟨(R u78 Z287 78),Z4070,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1112 85),(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨(R u78 Z503 78),Z1328,Z2168,Z3210⟩,⟨(R u78 Z709 78),(R Z1521 u14 14),Z2367,Z3598⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3995,(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,(R Z1762 u100 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z383,Z4114,Z383,Z383⟩,(R u85 Z1169 85),(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨Z541,Z1375,Z2218,(R u120 Z3298 120)⟩,⟨(R u79 Z771 79),Z1544,Z2394,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4026 u20 20) u50 50),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1040 u116 116),(R u52 (R u36 Z1830 36) 52),Z2806⟩,⟨⟨(R u65 Z440 65),(R Z4134 u51 51),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1221 120),Z2052,(R u121 Z3038 121)⟩,⟨Z566,Z1431,(R u37 Z2284 37),Z3328⟩,⟨(R u79 (R u78 Z807 78) 79),(R u79 Z1582 79),(R u79 Z2424 79),Z3810⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1898 101),(R u120 Z2893 120)⟩,⟨⟨(R Z480 u14 14),Z4160,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u121 Z1268 121),(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨Z615,(R u85 Z1475 85),Z2332,Z3491⟩,⟨Z823,Z1606,Z2469,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3931,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z934 u81 81),(R u101 (R u65 Z1704 65) 101),Z2639⟩,⟨⟨(R u78 Z293 78),Z4074,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1131 21),(R u37 Z1959 37),(R u121 Z2932 121)⟩,⟨Z512,Z1337,Z2185,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z721 78),(R u78 Z1529 78),(R u78 Z2371 78),Z3609⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4003 u51 51),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z988 u81 81),Z1808,Z2753⟩,⟨⟨Z400,Z4118,Z400,Z400⟩,Z1182,Z2009,(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u79 Z545 79),Z1388,Z2222,(R u120 Z3305 120)⟩,⟨(R u79 Z775 79),Z1553,(R Z2408 u15 15),Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4032 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1049 21),(R u37 Z1876 37),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1225,Z2064,Z3105⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1442 u124 124),(R u101 Z2304 101),Z3420⟩,⟨(R u79 Z811 79),Z1586,(R u79 Z2428 79),Z3820⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4054,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1080 21),(R u37 Z1907 37),(R u120 Z2905 120)⟩,⟨Z488,(R u121 Z1280 121),Z2135,Z3178⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1488 85),Z2343,Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2483,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,(R (R Z1737 u33 33) u50 50),(R Z2644 u116 116)⟩,⟨⟨(R u79 Z334 79),Z4084,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R u121 Z2936 121)⟩,⟨Z521,Z1341,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3259⟩,⟨(R u79 Z753 79),(R u78 Z1536 78),(R u78 Z2375 78),Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4015,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1020,(R Z1813 u100 100),(R u120 Z2792 120)⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,Z1213,(R u36 Z2022 36),(R u121 Z2977 121)⟩,⟨(R u79 Z550 79),Z1392,Z2262,Z3317⟩,⟨Z796,Z1560,Z2413,Z3752⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1057 21),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2849⟩,⟨⟨Z459,(R Z4146 u50 50),Z459,Z459⟩,Z1229,(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨Z595,(R Z1446 u124 124),(R u101 Z2313 101),Z3430⟩,⟨(R u78 Z815 78),(R u79 Z1591 79),Z2439,Z3825⟩⟩,⟨⟨⟨Z175,(R Z4058 u51 51),Z175,Z175⟩,(R u85 Z1103 85),(R u37 Z1913 37),(R u120 Z2909 120)⟩,⟨Z495,Z1305,(R (R Z2143 u44 44) u170 170),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u78 Z651 78),Z1500,(R Z2354 u14 14),Z3519⟩,⟨Z920,Z1640,Z2487,(R Z3911 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3983,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z971,Z1758,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z346 79),Z4093,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1159 85),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨(R Z533 u15 15),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2205,Z3263⟩,⟨(R u79 Z761 79),(R u78 Z1540 78),Z2385,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4021 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1036,(R u36 Z1822 36),Z2796⟩,⟨⟨(R u1 Z420 1),Z4128,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1217 120),(R u120 Z2045 120),(R u121 Z2981 121)⟩,⟨(R u79 Z556 79),Z1423,(R (R Z2275 u100 100) u124 124),Z3322⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1574 u15 15),(R u79 Z2417 79),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4042 u50 50),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1064 85),(R u101 Z1892 101),Z2858⟩,⟨⟨Z473,(R Z4152 u51 51),Z473,Z473⟩,(R u57 Z1245 57),(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨Z609,(R u21 Z1455 21),(R u101 Z2322 101),Z3473⟩,⟨(R u78 Z819 78),Z1597,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3872⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R u57 Z2918 57)⟩,⟨Z499,(R (R Z1312 u28 28) u154 154),Z2164,Z3206⟩,⟨(R u78 Z702 78),Z1511,Z2361,Z3525⟩,⟨Z924,Z1654,Z2577,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3927,(R u1 Z5 1),(R u1 Z5 1)⟩,Z929,(R u101 (R u65 Z1692 65) 101),(R Z2591 u116 116)⟩,⟨⟨(R u78 Z288 78),(R Z4071 u50 50),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1128,(R u101 Z1941 101),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨(R u78 Z504 78),Z1331,Z2169,Z3211⟩,⟨(R u78 Z718 78),(R Z1524 u14 14),(R u78 Z2368 78),Z3603⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3997,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,Z1765,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z386,Z4115,Z386,Z386⟩,(R u85 Z1170 85),(R u101 Z1998 101),(R u121 Z2945 121)⟩,⟨Z542,Z1376,Z2219,(R u120 Z3299 120)⟩,⟨(R u79 Z772 79),(R u78 Z1545 78),Z2399,Z3697⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4027 u20 20) u51 51),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1041 u116 116),(R u52 (R u36 Z1834 36) 52),(R (R Z2829 u51 51) u56 56)⟩,⟨⟨(R u65 Z441 65),Z4135,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1222,(R u120 Z2053 120),(R u121 Z3039 121)⟩,⟨Z567,Z1432,(R u37 Z2287 37),Z3412⟩,⟨(R u79 Z808 79),Z1583,Z2425,Z3813⟩⟩,⟨⟨⟨Z146,Z4049,Z146,Z146⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R u120 Z2895 120)⟩,⟨⟨(R Z481 u14 14),Z4161,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u121 Z1271 121),Z2112,Z3155⟩,⟨Z616,(R u85 Z1481 85),Z2335,Z3495⟩,⟨(R u21 (R u1 Z836 1) 21),Z1609,Z2472,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3932 u50 50),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z936,Z1712,(R Z2641 u116 116)⟩,⟨⟨(R Z296 u69 69),Z4077,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),(R u37 Z1960 37),(R u121 Z2933 121)⟩,⟨Z515,Z1338,Z2188,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z722 78),Z1530,Z2372,Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4005,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1016,Z1809,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z401,Z4119,Z401,Z401⟩,Z1190,Z2011,(R u57 Z2952 57)⟩,⟨Z546,Z1389,Z2250,Z3306⟩,⟨Z777,Z1554,Z2409,Z3743⟩⟩,⟨⟨⟨(R Z113 u131 131),(R Z4033 u20 20),(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1050 21),(R u37 Z1879 37),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z449 65),(R (R Z4141 u50 50) u51 51),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1226 120),(R u57 Z2067 57),(R u57 Z3106 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1443 u124 124),(R u101 Z2307 101),Z3424⟩,⟨(R u79 Z812 79),(R u79 Z1587 79),Z2429,Z3821⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4055,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1081 21),(R u37 Z1908 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨Z489,(R Z1282 u81 81),(R (R Z2138 u44 44) u170 170),(R (R Z3179 u64 64) u190 190)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1490 85),Z2346,Z3505⟩,⟨Z883,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2484,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,Z1755,(R Z2645 u116 116)⟩,⟨⟨(R u79 Z335 79),Z4086,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨Z522,Z1353,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3260⟩,⟨(R u79 Z754 79),Z1537,Z2376,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4017 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,(R Z1814 u100 100),(R u120 Z2793 120)⟩,⟨⟨Z406,(R Z4125 u50 50),Z406,Z406⟩,Z1214,(R u36 Z2024 36),(R u121 Z2978 121)⟩,⟨(R u79 Z551 79),Z1393,(R (R Z2270 u100 100) u124 124),Z3318⟩,⟨Z797,Z1562,Z2414,Z3755⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),Z2850⟩,⟨⟨Z462,(R Z4147 u50 50),Z462,Z462⟩,Z1235,(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨Z600,Z1447,(R u101 Z2316 101),Z3443⟩,⟨(R u78 Z816 78),Z1592,Z2444,Z3854⟩⟩,⟨⟨⟨Z178,Z4059,Z178,Z178⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨(R u78 Z496 78),(R (R Z1309 u28 28) u154 154),Z2154,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u78 Z654 78),Z1501,Z2356,Z3521⟩,⟨Z921,Z1643,(R (R (R Z2511 u33 33) u50 50) u51 51),Z3913⟩⟩⟩,⟨⟨⟨⟨Z35,Z3985,Z35,Z35⟩,Z972,(R Z1759 u100 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z349 u69 69),Z4094,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨(R Z534 u15 15),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2206,(R u120 Z3292 120)⟩,⟨(R u79 Z764 79),Z1541,Z2387,Z3665⟩⟩,⟨⟨⟨Z87,(R Z4023 u20 20),Z87,Z87⟩,(R Z1037 u116 116),(R u52 (R u36 Z1824 36) 52),Z2797⟩,⟨⟨(R Z429 u137 137),Z4131,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u120 Z1218 120),Z2046,(R u121 Z2982 121)⟩,⟨(R u79 Z557 79),Z1425,Z2276,Z3323⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z1577 u15 15),(R u79 Z2418 79),Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4043 u51 51),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R u101 Z1894 101),(R u120 Z2887 120)⟩,⟨⟨Z474,(R Z4153 u51 51),Z474,Z474⟩,(R u57 Z1248 57),(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨Z612,(R u21 Z1456 21),Z2325,Z3475⟩,⟨Z820,(R u79 Z1598 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3895⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4066,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨Z500,(R (R Z1314 u28 28) u154 154),Z2165,Z3207⟩,⟨(R u78 Z704 78),Z1513,(R u78 Z2362 78),Z3545⟩,⟨Z925,Z1655,Z2586,(R Z3922 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3929,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z930 u81 81),(R u101 (R u65 Z1698 65) 101),Z2592⟩,⟨⟨(R u78 Z290 78),(R Z4072 u51 51),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1129,Z1957,(R u121 Z2930 121)⟩,⟨Z505,Z1335,Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z719 78),(R Z1525 u14 14),Z2369,Z3606⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3999,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z983 u81 81),(R u36 Z1770 36),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z389,(R Z4116 u50 50),Z389,Z389⟩,(R u85 Z1171 85),(R u101 Z1999 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u79 Z543 79),Z1384,Z2220,Z3300⟩,⟨(R u79 Z773 79),(R u78 Z1546 78),(R Z2404 u15 15),Z3701⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4028 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1045 21),(R u52 (R u36 Z1837 36) 52),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1223 120),(R u120 Z2057 120),(R u121 Z3040 121)⟩,⟨Z576,Z1434,(R u37 Z2291 37),Z3415⟩,⟨(R u79 Z809 79),Z1584,(R u79 Z2426 79),Z3816⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4050,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1077 21),Z1905,(R u120 Z2899 120)⟩,⟨⟨(R Z484 u14 14),Z4167,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u121 Z1274 121),Z2117,Z3158⟩,⟨Z617,(R u85 Z1482 85),Z2340,Z3498⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2481,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3933 u51 51),(R u65 Z19 65),(R u65 Z19 65)⟩,Z953,(R u36 Z1723 36),(R Z2642 u116 116)⟩,⟨⟨(R u79 Z331 79),Z4078,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R u121 Z2934 121)⟩,⟨Z516,Z1339,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3247⟩,⟨(R u78 Z723 78),(R u78 Z1532 78),(R u78 Z2373 78),Z3611⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1017,Z1810,(R u120 Z2790 120)⟩,⟨⟨Z403,Z4122,Z403,Z403⟩,Z1196,(R u36 Z2016 36),(R u57 Z2953 57)⟩,⟨Z547,Z1390,Z2253,(R u120 Z3310 120)⟩,⟨Z794,Z1557,Z2411,Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1052 21),(R u37 Z1880 37),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z450 65),(R Z4142 u50 50),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1227 120),(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1444 u124 124),(R u101 Z2310 101),Z3425⟩,⟨(R u79 Z813 79),Z1588,Z2435,Z3823⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,(R u21 Z1083 21),(R u37 Z1910 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨(R u78 Z491 78),Z1288,(R (R Z2140 u44 44) u170 170),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1493 85),(R Z2351 u14 14),Z3506⟩,⟨Z900,Z1636,Z2485,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3939,(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,Z1756,Z2646⟩,⟨⟨(R u79 Z343 79),(R Z4088 u50 50),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨Z528,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2201,Z3261⟩,⟨(R u79 Z756 79),(R u78 Z1538 78),Z2382,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4018 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,(R Z1815 u100 100),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z408 1),(R Z4126 u51 51),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1215 120),Z2026,(R u121 Z2979 121)⟩,⟨Z554,Z1421,(R (R Z2273 u100 100) u124 124),Z3319⟩,⟨(R (R Z798 u14 14) u15 15),Z1566,(R u79 Z2415 79),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R u101 Z1890 101),Z2851⟩,⟨⟨Z463,(R Z4148 u51 51),Z463,Z463⟩,(R u57 Z1239 57),(R Z2086 u33 33),Z3129⟩,⟨Z605,(R u21 Z1449 21),(R u101 Z2317 101),Z3470⟩,⟨(R u78 Z817 78),(R u79 Z1595 79),Z2450,Z3866⟩⟩,⟨⟨⟨Z179,Z4060,Z179,Z179⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨(R u78 Z497 78),(R (R Z1310 u28 28) u154 154),Z2156,Z3204⟩,⟨(R u79 Z656 79),Z1504,Z2358,Z3522⟩,⟨Z922,Z1645,(R u121 Z2516 121),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3987,(R u1 Z37 1),(R u1 Z37 1)⟩,Z979,(R Z1760 u100 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z353,Z4100,Z353,Z353⟩,(R u85 Z1167 85),(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨(R Z538 u15 15),Z1372,Z2214,Z3293⟩,⟨(R u79 Z765 79),(R u78 Z1542 78),Z2388,Z3666⟩⟩,⟨⟨⟨Z88,(R Z4024 u20 20),Z88,Z88⟩,(R Z1038 u116 116),(R u36 Z1825 36),Z2798⟩,⟨⟨(R u65 Z434 65),Z4132,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1219,(R u120 Z2047 120),(R u121 Z3036 121)⟩,⟨Z558,Z1426,(R u37 Z2278 37),Z3325⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1579 u15 15),Z2420,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),(R u101 Z1895 101),(R u120 Z2888 120)⟩,⟨⟨Z475,Z4158,Z475,Z475⟩,(R u57 Z1251 57),(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨Z613,(R u21 Z1458 21),Z2329,Z3488⟩,⟨Z821,(R u79 Z1599 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3898⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4068,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨Z501,Z1325,Z2166,Z3208⟩,⟨(R u78 Z705 78),Z1515,(R u78 Z2365 78),Z3546⟩,⟨Z926,Z1656,(R Z2588 u116 116),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3930,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z932 u81 81),(R u101 (R u65 Z1703 65) 101),(R Z2593 u116 116)⟩,⟨⟨(R u78 Z291 78),Z4073,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1130 21),Z1958,(R u121 Z2931 121)⟩,⟨Z509,Z1336,Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z720 78),Z1527,(R u78 Z2370 78),Z3608⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4001 u50 50),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z985 u81 81),(R u36 Z1774 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z397,(R Z4117 u51 51),Z397,Z397⟩,Z1180,(R u101 Z2000 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u79 Z544 79),Z1387,Z2221,(R u120 Z3304 120)⟩,⟨(R u79 Z774 79),Z1548,(R Z2406 u15 15),Z3703⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4029 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1224 120),(R Z2059 u100 100),(R u121 Z3041 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1437,(R Z2299 u173 173),Z3418⟩,⟨(R u79 Z810 79),(R u79 Z1585 79),(R u79 Z2427 79),Z3817⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4052,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1078 21),(R u37 Z1906 37),(R u120 Z2901 120)⟩,⟨(R u78 Z486 78),(R u121 Z1277 121),Z2124,Z3168⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1487 85),Z2341,Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2482,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3934,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z959 u20 20) u51 51),(R u36 Z1727 36),(R Z2643 u116 116)⟩,⟨⟨Z333,Z4082,Z333,Z333⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u121 Z2935 121)⟩,⟨Z520,Z1340,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3258⟩,⟨(R u79 Z751 79),Z1533,(R u78 Z2374 78),Z3612⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4013,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1018,Z1811,(R u120 Z2791 120)⟩,⟨⟨Z404,Z4123,Z404,Z404⟩,(R (R Z1205 u20 20) u56 56),Z2020,(R u57 Z2956 57)⟩,⟨Z548,Z1391,Z2256,(R Z3313 u124 124)⟩,⟨Z795,Z1558,(R u79 Z2412 79),Z3747⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1053 21),(R u37 Z1885 37),(R u120 Z2842 120)⟩,⟨⟨Z455,(R Z4143 u50 50),Z455,Z455⟩,(R u120 Z1228 120),(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨Z592,(R Z1445 u124 124),(R u101 Z2311 101),Z3427⟩,⟨(R u78 Z814 78),(R u79 Z1589 79),Z2437,Z3824⟩⟩,⟨⟨⟨Z173,(R Z4057 u50 50),Z173,Z173⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u78 Z492 78),Z1294,(R (R Z2141 u44 44) u170 170),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u78 Z650 78),Z1496,(R Z2353 u14 14),Z3517⟩,⟨(R (R Z906 u20 20) u50 50),Z1639,Z2486,(R Z3910 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3981 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,Z1757,Z2700⟩,⟨⟨(R u79 Z344 79),(R Z4090 u51 51),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨Z532,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2204,Z3262⟩,⟨(R u79 Z760 79),Z1539,Z2383,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4019 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1029,(R u52 (R u36 Z1821 36) 52),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z415 1),Z4127,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1216,(R u36 Z2029 36),(R u121 Z2980 121)⟩,⟨(R u79 Z555 79),Z1422,(R (R Z2274 u100 100) u124 124),Z3321⟩,⟨(R (R Z799 u14 14) u15 15),Z1571,Z2416,Z3757⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u101 Z1891 101),Z2852⟩,⟨⟨Z469,(R Z4149 u51 51),Z469,Z469⟩,(R u57 Z1242 57),(R u121 Z2093 121),(R u121 Z3132 121)⟩,⟨Z606,(R u21 Z1452 21),(R u101 Z2320 101),Z3471⟩,⟨(R u78 Z818 78),(R u79 Z1596 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨Z181,Z4063,Z181,Z181⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u57 Z2915 57)⟩,⟨(R u78 Z498 78),(R (R Z1311 u28 28) u154 154),Z2158,Z3205⟩,⟨(R u79 Z660 79),Z1507,(R u78 Z2359 78),Z3524⟩,⟨Z923,Z1653,(R Z2537 u81 81),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3990,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,(R Z1761 u100 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z372,Z4102,Z372,Z372⟩,(R u85 Z1168 85),(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨(R u79 Z539 79),Z1373,Z2217,Z3294⟩,⟨(R u79 Z766 79),(R u78 Z1543 78),Z2390,Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4025 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1039 u116 116),(R u52 (R u36 Z1828 36) 52),Z2804⟩,⟨⟨(R u65 Z437 65),(R Z4133 u50 50),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1220,(R u120 Z2051 120),(R u121 Z3037 121)⟩,⟨Z565,Z1428,(R u37 Z2281 37),Z3327⟩,⟨(R u79 (R u78 Z806 78) 79),Z1580,(R u79 Z2421 79),Z3774⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R u85 Z1073 85),(R u101 Z1896 101),(R u120 Z2889 120)⟩,⟨⟨Z479,Z4159,Z479,Z479⟩,(R u121 Z1265 121),(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨Z614,(R u21 Z1461 21),Z2330,Z3489⟩,⟨Z822,Z1601,Z2466,(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z286,Z4069,Z286,Z286⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨(R u78 Z502 78),Z1326,Z2167,Z3209⟩,⟨(R u78 Z706 78),Z1518,Z2366,Z3550⟩,⟨Z927,Z1657,(R Z2589 u116 116),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
