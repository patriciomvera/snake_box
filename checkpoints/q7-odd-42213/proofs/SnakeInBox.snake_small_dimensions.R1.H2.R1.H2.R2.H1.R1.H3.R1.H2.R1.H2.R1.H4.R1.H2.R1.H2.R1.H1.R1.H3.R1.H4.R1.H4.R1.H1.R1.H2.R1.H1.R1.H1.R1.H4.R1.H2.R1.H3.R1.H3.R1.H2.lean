import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 15906218149) (lf 132506252353741) (lf 140203773255855)) (node (node (lf 9887797121270329483268) (lf 15772319828) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 99517816152213) (lf 6241869907) (lf 16980549861)) (node (lf 1476558856) (lf 1564847) (lf 17114587351) (lf 141304358756543)) (node (lf 10846892702916925472774) (lf 876635) (lf 1071984270166769830) (lf 3227973))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 14295916691) (lf 141303419347177)) (node (node (lf 7674638247921714299016) (lf 131956428636256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 104465954128038) (lf 68725718605909) (lf 8523833435)) (node (lf 10805797007) (lf 1614019) (lf 141302345441489) (lf 3162371)) (node (lf 22542538801160) (lf 7315497029) (lf 1958123) (lf 3211615))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 7583703057) (lf 8117540287063797563540) (lf 1007735)) (node (node (lf 7748434236364146507923) (lf 16912449643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845873339) (lf 123709890928845) (lf 563017031416119388)) (node (lf 811043) (lf 125908377182341) (lf 59930162274341) (lf 3293463)) (node (lf 8560118009301034123400) (lf 6375989319) (lf 139104396091621) (lf 3309935))) (node (node (node (lf 1140924423) (lf 15436636262) (lf 1140924423) (lf 1140924423)) (lf 1482931) (lf 122610110881943) (lf 2056371)) (node (lf 117110136283269) (lf 8389107757) (lf 12913288357932669026382) (lf 9445872513900345000124)) (node (lf 99517413531813) (lf 127008023044231) (lf 9003074085041038983332) (lf 3244331)) (node (lf 1925307) (lf 1712209) (lf 69826572574799) (lf 15771762704)))) (node (node (node (node (lf 1106053) (lf 15436374118) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 1080987069898670284) (lf 1974385)) (node (node (lf 9731956871) (lf 123159664394326) (lf 9731956871) (lf 9731956871)) (lf 103915996881045) (lf 14967087323) (lf 16443547829)) (node (lf 1270064576834265106) (lf 4228358193) (lf 53332622934096) (lf 1153061709118554334)) (node (lf 127005338443943) (lf 1794253) (lf 132506789404841) (lf 3227975))) (node (node (node (lf 4630683653) (lf 125355600674856) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 1744981) (lf 141303419314353)) (node (node (lf 1204243) (lf 15301697636) (lf 1204243) (lf 1204243)) (lf 104465551376534) (lf 68725987057749) (lf 16980599003)) (node (lf 14966595727) (lf 1613893) (lf 9445746397716005126304) (lf 3252619)) (node (lf 101716168335525) (lf 14832771277) (lf 68727060930661) (lf 3162467))) (node (node (node (lf 2617434119) (lf 131953475846196) (lf 2617434119) (lf 2617434119)) (lf 132503030849681) (lf 9003002018649834291348) (lf 1007699)) (node (node (lf 5704425491) (lf 138554572243056) (lf 5704425491) (lf 5704425491)) (lf 16845856923) (lf 1008927827197329612) (lf 563013732344234044)) (node (lf 1859747) (lf 1630279) (lf 4280131069392286416932) (lf 3178789)) (node (lf 483373) (lf 7449731087) (lf 139104396091565) (lf 3219847))) (node (node (node (lf 1140924421) (lf 1925315) (lf 1140924421) (lf 1140924421)) (lf 1466515) (lf 122609976533143) (lf 1126034062429536434)) (node (lf 5838659603) (lf 8389107757) (lf 15101321435) (lf 2089087)) (node (lf 125906229469349) (lf 4765294601) (lf 531485236082262054) (lf 3178801)) (node (lf 4094042157) (lf 62128917192783) (lf 110620845065368920025317422) (lf 11275624488)))) (node (node (node (node (lf 1204359) (lf 16107044899) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 5839167571) (lf 62129722499121)) (node (node (lf 113811198713999) (lf 15772336214) (lf 113811198713999) (lf 113811198713999)) (lf 9002857885867424759956) (lf 16846151899) (lf 974935)) (node (lf 119859250946194) (lf 4161241136) (lf 141302345490649) (lf 1148555359906676926)) (node (lf 11745419399) (lf 1925327) (lf 131957033582760) (lf 3244363))) (node (node (node (lf 13221568645) (lf 131952670539816) (lf 13221568645) (lf 13221568645)) (lf 7583703087) (lf 522468140014780436) (lf 8892402629997261095088)) (node (node (lf 5570224147) (lf 139653278580836) (lf 5570224147) (lf 5570224147)) (lf 4228358203) (lf 8389402717) (lf 16846119099)) (node (lf 999903581619536014) (lf 5704818693) (lf 6913040483) (lf 3326211)) (node (lf 128104984289447) (lf 13758931085) (lf 68727060930605) (lf 3195245))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 47834326425623) (lf 679987)) (node (lf 696341) (lf 499771) (lf 69825498701915) (lf 139105067180221)) (node (lf 29139809902597) (lf 5839052807) (lf 130307766132901) (lf 3162407)) (node (lf 1433773) (lf 16040730831) (lf 130307497500845) (lf 9664225296))) (node (node (node (lf 2751602697) (lf 16913031292) (lf 2751602697) (lf 2751602697)) (lf 29140480991253) (lf 999917878962077846) (lf 958549)) (node (lf 14429642899) (lf 138551150198956) (lf 140202833862863) (lf 69826438225983)) (node (lf 125906229436549) (lf 43985163288584) (lf 131407277777095) (lf 3227955)) (node (lf 7315234853) (lf 7584096337) (lf 132507192058063) (lf 1597475)))) (node (node (node (node (lf 1597587) (lf 17046683683) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 5839151123) (lf 62129655382064)) (node (node (lf 26939175837705) (lf 125359358771296) (lf 26939175837705) (lf 26939175837705)) (lf 12819308711) (lf 1810525) (lf 2056315)) (node (lf 50579279872012) (lf 565315) (lf 141302345474265) (lf 141304224686305)) (node (lf 1384489) (lf 5436448837) (lf 909419) (lf 3178833))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 3288702993) (lf 121510599237829) (lf 974965)) (node (node (lf 14161191059) (lf 138553901154406) (lf 14161191059) (lf 14161191059)) (lf 8254906427) (lf 8389369933) (lf 68727732019261)) (node (lf 1335331) (lf 97926681115943859833552900) (lf 1876069) (lf 3326221)) (node (lf 6789194545579406164104) (lf 1695823) (lf 110016824881924623630630988) (lf 3162479))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (lf 1466419) (lf 531476438915366934) (lf 2007251)) (node (lf 5704425477) (lf 4094074925) (lf 69825364451415) (lf 141304224653501)) (node (lf 55528894275589) (lf 98531217821735768159698950) (lf 9003074085041039229092) (lf 3309863)) (node (lf 1433763) (lf 13893165199) (lf 1957999) (lf 123154966773776))) (node (node (node (lf 92918464454789) (lf 123159530176596) (lf 92918464454789) (lf 92918464454789)) (lf 522450545680990228) (lf 15034163414) (lf 8389566517)) (node (lf 1761431) (lf 1432213954964701230) (lf 14967070935) (lf 572024230268092478)) (node (lf 1368103) (lf 647245) (lf 131407143297191) (lf 3277119)) (node (lf 12685025453) (lf 101553901350691461298487312) (lf 132507191861423) (lf 14228414548))))) (node (node (node (node (node (lf 548871) (lf 15301640227) (lf 548871) (lf 548871)) (lf 12684992653) (lf 123709085556881) (lf 8855513644349823500462)) (node (node (lf 112709673787525) (lf 131955623329876) (lf 112709673787525) (lf 112709673787525)) (lf 103916265447589) (lf 8255152219) (lf 16980549845)) (node (lf 180232) (lf 17114325167) (lf 17114587343) (lf 140204578824415)) (node (lf 10847144904496058220550) (lf 12175328519692063703106) (lf 1071983720075411622) (lf 3293509))) (node (node (node (lf 2483101701) (lf 116559507521576) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 14698602707) (lf 132507057856721)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 104465954128022) (lf 6241869909) (lf 8523833403)) (node (lf 10805764239) (lf 1630403) (lf 141302345441441) (lf 3187075)) (node (lf 26391030841352) (lf 7315628109) (lf 1925347) (lf 3277151))) (node (node (node (lf 1543577607) (lf 126455917625396) (lf 1543577607) (lf 1543577607)) (lf 91882494582086001678942224) (lf 9003002018649834406036) (lf 974931)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 12819325083) (lf 139103322218709) (lf 563017031416119356)) (node (lf 1351843) (lf 954875284410613892) (lf 522476937181675588) (lf 3326231)) (node (lf 8560118009301034107016) (lf 7449731143) (lf 132507057823949) (lf 3342703))) (node (node (node (lf 2751537159) (lf 876611) (lf 2751537159) (lf 2751537159)) (lf 12550840499) (lf 119311441649815) (lf 1859795)) (node (lf 98966046916740) (lf 1024061) (lf 12913288357382577635406) (lf 9445872513899808129212)) (node (lf 95119098552453) (lf 963883583311200390) (lf 1892455) (lf 3260715)) (node (lf 1053944579064430754) (lf 6510223439) (lf 69826572574767) (lf 131951059927056)))) (node (node (node (node (lf 1204357) (lf 1925155) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 1008921229322190992) (lf 62129856946257)) (node (node (lf 96216999387271) (lf 125358687682646) (lf 96216999387271) (lf 96216999387271)) (lf 134702322458773) (lf 14832853203) (lf 16443416757)) (node (lf 12550627475) (lf 4161241136) (lf 6510329948) (lf 1153061709118554302)) (node (lf 11342766215) (lf 1925325) (lf 132506789388457) (lf 3293511))) (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 3288719401) (lf 51132995510293) (lf 132506789224625)) (node (node (lf 1543675923) (lf 15772450916) (lf 1543675923) (lf 1543675923)) (lf 12416622761) (lf 6510321749) (lf 16980598971)) (node (lf 14966513807) (lf 5704884293) (lf 9445746397715736690848) (lf 3260675)) (node (lf 128104447402149) (lf 15906513101) (lf 62129722662989) (lf 3309923))) (node (node (node (lf 4764917767) (lf 138550545711156) (lf 4764917767) (lf 4764917767)) (lf 97318390276241) (lf 1761367) (lf 1007667)) (node (node (lf 5704425491) (lf 139654083887216) (lf 5704425491) (lf 5704425491)) (lf 9224227824150620029082) (lf 1135030266232520908) (lf 141304224768221)) (node (lf 1351717) (lf 5839118407) (lf 522476937181429796) (lf 3227941)) (node (lf 483375) (lf 4058707078566841466894) (lf 132507057627309) (lf 10939924496))) (node (node (node (lf 2751537157) (lf 16107044931) (lf 2751537157) (lf 2751537157)) (lf 12550824083) (lf 999917878962176198) (lf 2007157)) (node (lf 5838659591) (lf 139100906021045) (lf 123710025162959) (lf 69827243663455)) (node (lf 125905424130181) (lf 5436399625) (lf 531481387455791142) (lf 3211569)) (node (lf 7315267629) (lf 6510223437) (lf 110621361578709332567638062) (lf 12080021539)))) (node (node (node (node (lf 1335431) (lf 16107462768) (lf 1335431) (lf 1335431)) (lf 7449600047) (lf 6107603027) (lf 62129789829200)) (node (node (lf 11745222791) (lf 131955757547606) (lf 11745222791) (lf 11745222791)) (lf 9002839869819446395028) (lf 14698569883) (lf 8523800679)) (node (lf 4093812749) (lf 507952) (lf 141302345490641) (lf 141304359002353)) (node (lf 15503581351) (lf 1794243) (lf 131957033566376) (lf 3260747))) (node (node (node (lf 10000375941) (lf 138549740404776) (lf 10000375941) (lf 10000375941)) (lf 3288703017) (lf 522464291522641940) (lf 9445818464107209818288)) (node (node (lf 3025491222364862709779) (lf 15435915366) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094124083) (lf 68725718556749) (lf 9372081034554964132026)) (node (lf 999903581216882830) (lf 6778560517) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 101716168335497) (lf 15906611405) (lf 62129722466349) (lf 3244397))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 797232803100295312) (lf 52232641372183) (lf 4501537042519412064306)) (node (lf 3556941829) (lf 8389107771) (lf 53332690001999) (lf 139105067049149)) (node (lf 55528894308389) (lf 6912794631) (lf 128108474179749) (lf 3211559)) (node (lf 1417379) (lf 14027448463) (lf 139104127393965) (lf 13087408144))) (node (node (node (lf 139273) (lf 17046683715) (lf 139273) (lf 139273)) (lf 33538661720085) (lf 999917328870719638) (lf 958517)) (node (lf 14429642899) (lf 1564735) (lf 15101321423) (lf 572024230805094494)) (node (lf 6641602578041397330052) (lf 4698177544) (lf 131407277777063) (lf 3277107)) (node (lf 4094009357) (lf 6510223377) (lf 132507192058031) (lf 1335363)))) (node (node (node (node (lf 873787397950718084) (lf 17046986878) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 102157552558725185994768402) (lf 141303419363565)) (node (node (lf 44533509398537) (lf 126458870415456) (lf 44533509398537) (lf 44533509398537)) (lf 12819308695) (lf 53332555817045) (lf 8523849851)) (node (lf 50581561622548) (lf 581699) (lf 141302345474257) (lf 141304291885280)) (node (lf 26940786663461) (lf 6241787981) (lf 876643) (lf 3211601))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 7583703085) (lf 119311307415701) (lf 1007733)) (node (node (lf 12013723795) (lf 139653412798566) (lf 12013723795) (lf 12013723795)) (lf 12819341499) (lf 123709890978005) (lf 68727329366109)) (node (lf 303139) (lf 125908377247941) (lf 59930162520133) (lf 3211535)) (node (lf 8560118009301034123428) (lf 5436465223) (lf 110016382146554406048989228) (lf 3211631))) (node (node (node (lf 13356032135) (lf 15301640259) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 531472590289027094) (lf 2007219)) (node (lf 5704687637) (lf 499765) (lf 69825364418639) (lf 139104127525053)) (node (lf 88253503491431971867082756) (lf 127008023109831) (lf 8707908163813707907236) (lf 3326247)) (node (lf 1532079) (lf 16040845519) (lf 69826572574823) (lf 125353990062096))) (node (node (node (lf 79174032212100) (lf 125358553464916) (lf 79174032212100) (lf 79174032212100)) (lf 522446697188851732) (lf 15034163412) (lf 7852564565)) (node (lf 14429642887) (lf 1564859) (lf 17114587355) (lf 572022031244836926)) (node (lf 25841275035655) (lf 630851) (lf 1071984270166999238) (lf 3326271)) (node (lf 15906250925) (lf 132506252353743) (lf 140203773452495) (lf 14362001443))))) (node (node (node (node (node (lf 548883) (lf 15302156388) (lf 548883) (lf 548883)) (lf 15906349229) (lf 132505178579089) (lf 9372026984762365821102)) (node (node (lf 112161729912964) (lf 138552693194836) (lf 112161729912964) (lf 112161729912964)) (lf 103916265447573) (lf 6376087635) (lf 16980549813)) (node (lf 163848) (lf 2089151) (lf 1843297) (lf 140204578824383)) (node (lf 10847144907794593103878) (lf 1695949) (lf 132506789404901) (lf 3342661))) (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (lf 16040452239) (lf 14430134419) (lf 132507057856689)) (node (node (lf 7674638256168252850312) (lf 139653010145376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167016493206) (lf 8389369947) (lf 8255135803)) (node (lf 12819112087) (lf 1728707) (lf 9445746397716005191888) (lf 3195139)) (node (lf 26391030824968) (lf 3984911095072614285324) (lf 2056427) (lf 3318163))) (node (node (node (lf 2617319431) (lf 12080472116) (lf 2617319431) (lf 2617319431)) (lf 97318524493969) (lf 9002984002601856041108) (lf 974899)) (node (node (lf 172051) (lf 17046683755) (lf 172051) (lf 172051)) (lf 16845889723) (lf 139103322218701) (lf 563017031415988284)) (node (lf 1368227) (lf 1026932878448541828) (lf 522476937181675556) (lf 3244315)) (node (lf 385069) (lf 5302181903) (lf 132507057823917) (lf 3252619))) (node (node (node (lf 73735) (lf 1925187) (lf 73735) (lf 73735)) (lf 12148170899) (lf 122609976631495) (lf 1859763)) (node (lf 116558232961156) (lf 68723570810925) (lf 123710025195735) (lf 9335178535360133824700)) (node (lf 125905692598437) (lf 1035941177349128326) (lf 61029808136231) (lf 3309867)) (node (lf 1417261) (lf 7583965263) (lf 69826438291535) (lf 139647641436176)))) (node (node (node (node (lf 1335429) (lf 1335403) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 1080978823360118928) (lf 62129856946225)) (node (node (lf 11745239183) (lf 126458199326806) (lf 11745239183) (lf 11745239183)) (lf 6936804533563976614036) (lf 16846135515) (lf 1040503)) (node (lf 14698111123) (lf 4161241136) (lf 6510329936) (lf 1153061709118423230)) (node (lf 15503532199) (lf 1695939) (lf 131957033582820) (lf 3162443))) (node (node (node (lf 9463472261) (lf 11275165736) (lf 9463472261) (lf 9463472261)) (lf 62125695688745) (lf 64327135043605) (lf 9445818464107210014928)) (node (node (lf 3422724115) (lf 131956697071716) (lf 3422724115) (lf 3422724115)) (lf 12416614568) (lf 68725987057741) (lf 17114816731)) (node (lf 855771900466610318) (lf 6778626117) (lf 9445746396616225063072) (lf 3293443)) (node (lf 101716705222823) (lf 14832738501) (lf 62129722662957) (lf 3342691))) (node (node (node (lf 4765048839) (lf 139650057355316) (lf 4765048839) (lf 4765048839)) (lf 132503030833321) (lf 52232641470535) (lf 811091)) (node (node (lf 172037) (lf 139654889193596) (lf 172037) (lf 172037)) (lf 1548349) (lf 1826911) (lf 141304224768189)) (node (lf 29140078370853) (lf 6912860231) (lf 125909316706469) (lf 3309861)) (node (lf 876603) (lf 14027448519) (lf 139104127590605) (lf 92368640737296))) (node (node (node (lf 73733) (lf 16107724912) (lf 73733) (lf 73733)) (lf 1482805) (lf 999917878962176150) (lf 1024117)) (node (lf 1252047976952643590) (lf 139100905971885) (lf 140202833862871) (lf 69827243663423)) (node (lf 125906229502117) (lf 5436383241) (lf 531485236082032678) (lf 3244337)) (node (lf 4094009381) (lf 7583965261) (lf 110621361574202983892762670) (lf 12080930868)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 4058562945784431820814) (lf 5704933395) (lf 62129789829168)) (node (node (lf 13892968591) (lf 138552827412566) (lf 13892968591) (lf 13892968591)) (lf 9002857884217955877012) (lf 16846119067) (lf 8523800663)) (node (lf 6241624085) (lf 491568) (lf 141302345490593) (lf 141304359002337)) (node (lf 15503515783) (lf 1053962173398220994) (lf 1925227) (lf 3293515))) (node (node (node (lf 11074117765) (lf 139649252048936) (lf 11074117765) (lf 11074117765)) (lf 26941055115281) (lf 522468140014665748) (lf 9445818464106941382832)) (node (node (lf 10134659219) (lf 15772467302) (lf 10134659219) (lf 10134659219)) (lf 4228341811) (lf 6241820749) (lf 2072701)) (node (lf 15100813457) (lf 55531042086981) (lf 15504023779) (lf 3178765)) (node (lf 101716705222793) (lf 15906480269) (lf 68726792429645) (lf 3309933))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 1080961229026328744) (lf 531476438915366982) (lf 2056437)) (node (lf 5704425477) (lf 68723570860085) (lf 69825498701911) (lf 141304224719037)) (node (lf 55528088969221) (lf 56630687948871) (lf 130307497435301) (lf 3227943)) (node (lf 1532077) (lf 14966972615) (lf 8855504637150434525356) (lf 116557896908816))) (node (node (node (lf 335881) (lf 17047249022) (lf 335881) (lf 335881)) (lf 270245118056103956) (lf 123709622509781) (lf 8389566565)) (node (lf 1237127) (lf 8523341883) (lf 17114603743) (lf 572024230805094462)) (node (lf 8412490009117514285188) (lf 5369282568) (lf 128108608413863) (lf 3309875)) (node (lf 7315365933) (lf 7583965201) (lf 140203907735759) (lf 1597603)))) (node (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 14430150867) (lf 132507192107217)) (node (node (lf 360314359609655304) (lf 15033262176) (lf 360314359609655304) (lf 360314359609655304)) (lf 12416508055) (lf 68725987057755) (lf 8389615707)) (node (lf 50581561622540) (lf 680003) (lf 123709890896033) (lf 141304291786976)) (node (lf 26940786647049) (lf 7315529805) (lf 1007723) (lf 3293521))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 3288670225) (lf 121510330671253) (lf 958547)) (node (node (lf 14161207443) (lf 16107044971) (lf 14161207443) (lf 14161207443)) (lf 12685107379) (lf 139103322218715) (lf 68727329366077)) (node (lf 319523) (lf 117111747289221) (lf 59930162520101) (lf 3162391)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 110016824881924623630434348) (lf 3244399))) (node (node (node (lf 7305658333200028598407) (lf 15302418532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3557187603) (lf 531476438915268630) (lf 2056419)) (node (lf 46732801122309) (lf 8389107765) (lf 105785658228184424664186958) (lf 9445872513900345131228)) (node (lf 88255274378863047984037892) (lf 118211393151111) (lf 9003056068993060733092) (lf 3162411)) (node (lf 1925295) (lf 16040714383) (lf 62129856897103) (lf 126453501706256))) (node (node (node (lf 92368171745412) (lf 126458065109076) (lf 92368171745412) (lf 92368171745412)) (lf 522450545680875540) (lf 1794139) (lf 7852564533)) (node (lf 1543675913) (lf 17114325179) (lf 140202699579599) (lf 141304358985967)) (node (lf 56628003282983) (lf 745549) (lf 1071984270166999206) (lf 3350935)) (node (lf 12684992677) (lf 123709085573265) (lf 140203773452463) (lf 14362632278))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874339) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 132506252353681) (lf 9372022478413690945710)) (node (node (lf 1216014781417381894) (lf 139652204838996) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 101716973625493) (lf 8255168603) (lf 16443547861)) (node (lf 1269787) (lf 17114325167) (lf 53332690051153) (lf 140203773386943)) (node (lf 11745435815) (lf 1679555) (lf 128108608659625) (lf 3211591))) (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 141303419347121)) (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465954029718) (lf 53332555767885) (lf 17114833147)) (node (lf 14966595735) (lf 1859779) (lf 9445746397716005191840) (lf 3227907)) (node (lf 97318121824421) (lf 14027432133) (lf 1941613) (lf 3342687))) (node (node (node (lf 4764803079) (lf 15772057652) (lf 4764803079) (lf 4764803079)) (lf 132503030849705) (lf 9003002017000365523092) (lf 1007715)) (node (node (lf 3556941843) (lf 17047576702) (lf 3556941843) (lf 3556941843)) (lf 12550824091) (lf 139103053717709) (lf 563017030879117372)) (node (lf 1466531) (lf 1026937276495052932) (lf 522473088689405988) (lf 3277083)) (node (lf 368675) (lf 7449862223) (lf 139104396091597) (lf 3187075))) (node (node (node (lf 2751537159) (lf 1597547) (lf 2751537159) (lf 2751537159)) (lf 1532083) (lf 118211661586583) (lf 1728691)) (node (lf 1237015) (lf 8389107765) (lf 140202833862875) (lf 9445872510601273245884)) (node (lf 99517145063557) (lf 5436399685) (lf 531485236082262086) (lf 3326251)) (node (lf 3288703013) (lf 5436465169) (lf 69826438291503) (lf 11274616867)))) (node (node (node (node (lf 1597573) (lf 1925283) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 1728595) (lf 62129856716849)) (node (node (lf 13892722831) (lf 14362173526) (lf 13892722831) (lf 13892722831)) (lf 9002857885867424759972) (lf 14967070931) (lf 974951)) (node (lf 14698373275) (lf 507964) (lf 6510313552) (lf 1153061708313116862)) (node (lf 127004935774343) (lf 1794255) (lf 128108541542568) (lf 3195211))) (node (node (node (lf 10000343173) (lf 15771959336) (lf 10000343173) (lf 10000343173)) (lf 3288719377) (lf 522468140014780484) (lf 9445818464107210014896)) (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 6510321741) (lf 17114816699)) (node (lf 999903581619568790) (lf 6778691653) (lf 1859683) (lf 3318163)) (node (lf 97318121824393) (lf 15906480325) (lf 68727060930637) (lf 3178861))) (node (node (node (lf 10134560903) (lf 14227767363) (lf 10134560903) (lf 10134560903)) (lf 132503030833297) (lf 52232641470487) (lf 811059)) (node (lf 434197) (lf 4094124085) (lf 53332690034775) (lf 139105067180253)) (node (lf 55528357437477) (lf 6912925767) (lf 130307766132933) (lf 3326245)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 139104127590573) (lf 98965710602256))) (node (node (node (lf 2751537157) (lf 16912449603) (lf 2751537157) (lf 2751537157)) (lf 33538661834789) (lf 972895731106496662) (lf 958565)) (node (lf 1237139) (lf 103916332548268) (lf 15101321431) (lf 69827243532351)) (node (lf 125905692565637) (lf 5369282628) (lf 4353927053985891008550) (lf 3195187)) (node (lf 3020201997) (lf 62128917192781) (lf 140203907735783) (lf 548899)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 6107619411) (lf 62129789599792)) (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (lf 9002857885867424645268) (lf 9224371956933029675162) (lf 7986798679)) (node (lf 32987093827596) (lf 1597507) (lf 123709890961617) (lf 141304358904033)) (node (lf 8486285992611741450374) (lf 1679437) (lf 893035) (lf 3342667))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (lf 62125695672361) (lf 117112149942421) (lf 9445818463007429755056)) (node (node (lf 12013707411) (lf 131956831289446) (lf 12013707411) (lf 12013707411)) (lf 4228341787) (lf 8389369941) (lf 68727732019293)) (node (lf 15033704592) (lf 55531042021381) (lf 8634112179769926238370) (lf 3244301)) (node (lf 128105521225897) (lf 8707854109071898083468) (lf 68726792429613) (lf 3342701))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 1080961229026328720) (lf 423386199232135190) (lf 2007267)) (node (lf 5704687637) (lf 8389107771) (lf 69825498701903) (lf 141304224653533)) (node (lf 55528894341157) (lf 56630687883271) (lf 9003074085041039229124) (lf 3260711)) (node (lf 1925293) (lf 16040714439) (lf 9298240007368015970476) (lf 117657408552976))) (node (node (node (lf 92918464454791) (lf 117661971955796) (lf 92918464454791) (lf 92918464454791)) (lf 522450545680990244) (lf 14564376788) (lf 8389566549)) (node (lf 14429642887) (lf 8523341871) (lf 140202699612375) (lf 572024230804963390)) (node (lf 8412526037914533249156) (lf 5369266184) (lf 131407143526599) (lf 3211583)) (node (lf 11879686309) (lf 62128917192721) (lf 140203907735727) (lf 14227767331)))) (node (node (node (node (lf 872488965) (lf 11274838056) (lf 872488965) (lf 872488965)) (lf 11745419407) (lf 14698586323) (lf 132507192107185)) (node (node (lf 7674566190327676371080) (lf 15772418144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819161239) (lf 6510321755) (lf 8389615675)) (node (lf 10805797015) (lf 811075) (lf 141302345474209) (lf 141304157569248)) (node (lf 26391030841380) (lf 6241755205) (lf 1941739) (lf 3227987))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7583703081) (lf 9003002018649834406084) (lf 958515)) (node (node (lf 14161240211) (lf 16108052592) (lf 14161240211) (lf 14161240211)) (lf 12685107355) (lf 139103053766869) (lf 68726792364093)) (node (lf 417827) (lf 125907840311429) (lf 55531981545509) (lf 3277079)) (node (lf 8560118005452542083208) (lf 7449747535) (lf 110016824868412175078228012) (lf 3285391))) (node (node (node (lf 1122313) (lf 15435874371) (lf 1122313) (lf 1122313)) (lf 11289668610479358230546) (lf 122610110881991) (lf 2056403)) (node (lf 117110136283283) (lf 499757) (lf 12913153249393756520526) (lf 9445872513900345131196)) (node (lf 88255274414894044026257412) (lf 127007486173319) (lf 9003074083391570215076) (lf 3195179)) (node (lf 1532067) (lf 8781650092566125265038) (lf 62129856897071) (lf 9664552976))) (node (node (node (lf 1155085) (lf 14227955796) (lf 1155085) (lf 1155085)) (lf 103915996995749) (lf 6376104027) (lf 7852433461)) (node (lf 180244) (lf 17114325179) (lf 14967038159) (lf 141304358887647)) (node (lf 56627600613383) (lf 647235) (lf 1044962122311188646) (lf 3178821)) (node (lf 11611185293) (lf 132505178595473) (lf 131407143362735) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3fa467c34f08a9 0x196c14b48d181ae 0x984151428d851a 0x234e34d86f6852f) (w 0x10ba46ac41108b1 0x1bda46bc6c10c92 0x115a46cc6430c92 0x1b8a22bc45d0c86)) (q (w 0x9e222ec6e70caa 0xd3c22b46e381ae 0x156c32b85608dcf 0x1586332857c8ab7) (w 0x1c2246dc5db0de9 0xec1a248dd8cbe 0x1b7421f84430b82 0x237e20f86830d52))) (q (q (w 0x2386322865108b1 0x110622486590881 0x1a0c36e865f0885 0x1a0c35386dc8893) (w 0x2396208843091c7 0x9e2473c69b0d89 0x23ae16d88e9819e 0x442476c6510c7a)) (q (w 0x1d5a477c26904ce 0x170442047578f7e 0x159a478c8491096 0x170447148f38a62) (w 0x20c441a88331052 0x1f243c748f59046 0x23e635386e091ef 0x1c5435382ed0dc1)))) (q (q (q (w 0x23f618282a691f7 0xa8a47fc64d0a8d 0x17042ab4901860a 0x241634d86f29207) (w 0x1bca483c4ef08d9 0x242e22a89098c92 0x12ac21ac6710869 0x243e34d86f4921b)) (q (w 0x78a488c6a70dbd 0x50c0b081691156 0x24560c7805c9227 0x1bd248bc71511f1) (w 0x5840f149198d1a 0x247617983129237 0x247e24c85a70dc9 0x192c12d86f305f1))) (q (q (w 0x9f431f82749243 0x9f62e0845c84eb 0x20ea31fc72f0e81 0x45a397c6850d06) (w 0x1a3437b401f803e 0x1d943d287948e83 0x78a491c1cf0706 0xa92492c5a10bee)) (q (w 0x99414849278316 0xf24485492981be 0xbcc15143c5878a 0x126416686e08793) (w 0x73c39987669257 0x24b620884328ecf 0x78a497c64f0a8d 0x133428649318d56))))) (q (q (q (q (w 0x1d0e39987429267 0x16020fbc1f703c5 0x61c1534935831a 0x24e617e81e2926f) (w 0x24ee14a8667088d 0x117249ec5310a8d 0x19c4496493f8b4e 0x250635086f6925b)) (q (w 0xa924a1c5c10c59 0x1aa424b49458cce 0x25262628524928f 0x73a4a5c6510865) (w 0xf5c30347658eca 0x253e32d86dc929b 0x14c44a8c5db0acd 0x1724126863692a7))) (q (q (w 0x255e46c845892ab 0x25660a281470549 0xc524adc2290629 0x8f43ea495d8482) (w 0x2586358866892bf 0x9e24b1c2e704ed 0x23dc3dd49658ca2 0x25a62f489678706)) (q (w 0x1a9c384496b85ee 0x25be3e2872692db 0x175a4b8c0070ec2 0x25ce2ab855d0402) (w 0x25d617582ed03c5 0xe0c003896f0f21 0x25de330871092df 0xa4a4bcc2e30d89)))) (q (q (q (w 0x191c2a2491b9236 0x1a5426a845492f7 0x1b94166831092fb 0x2606166829092ff) (w 0x302398c7330e61 0x19342a1473384ca 0x78a4c2c42f1307 0xa4c14882fb03fa)) (q (w 0x19a24c3c261052e 0x262e358898984ce 0xca42ab498d8846 0x26460a9819e931f) (w 0x11524c9c26703c5 0x1b024cac4110d2a 0x1aa433449978d36 0x12ac06d84309333))) (q (q (w 0x54c2a3499b8cfe 0x267e1f8850e933b 0x268631a81fb0c59 0x1b0a4d1c6af03c5) (w 0x39c08149a58b62 0x26a6197842e934f 0x1a4d5c3e10a1d 0x1b12393c7290e4e)) (q (w 0x194421847298cee 0xf8431a49ad84f6 0x26c62a081a0935f 0xdca4b0c42312c1) (w 0xcbc42049b380ea 0x26de16e8728936b 0x18c24dcc7670f85 0x39c07f49bb8b4e)))))) (q (q (q (q (q (w 0x26fe1d086c0937b 0xc4a4c0c0c31301 0x264c15149c18452 0x10d24c9c1450326) (w 0x98414749c38186 0x271e1628668938b 0x1bd24e4c18903c5 0xfc41ba49cb85e6)) (q (w 0x73a4e7c075139b 0xca42ae497192e2 0x192c13c49d18296 0x26de33b89b705ba) (w 0x9ac33449d381ae 0xfc41b749d58d5e 0x1d863b081ce93af 0x276621886490d81))) (q (q (w 0xe0a4edc6470a85 0xb0448d47918f22 0x1b1248dc5a50cc2 0x277e21789dd8c92) (w 0x27861f880751061 0xdba4f1c4cd0e21 0x279e1f889e5865e 0x26424f4c05f0209)) (q (w 0x252c13d49eb847e 0x27be0fe829093db 0x27c603a80730f99 0x1bda4f9c5cf0ab1) (w 0x129c21749f58c96 0x1c8c390800693ef 0x1c8e25584308e43 0x26524fcc4ab0a15)))) (q (q (q (w 0x39c22b499589aa 0x268e2d289a293f7 0x39c4fec0c301fd 0x2806353870a93ff) (w 0x26e2501c20505dd 0x1bdc10985e905ea 0x1b408249b98de6 0x281e1a0855c940b)) (q (w 0x282610282c105e1 0x282e33a85a90d81 0x412506c3050e21 0x54c0d04a0f81a6) (w 0x9e432586c49423 0x285612c82a29427 0x285e41284d51069 0x286621082690cd1))) (q (q (w 0x239250dc2ff0e21 0x287606d867f0956 0x19a250fc41d08d9 0x1b0a163c2c9058e) (w 0x1e82164c5b105ca 0x138c47bc38311ee 0x286e3578a1a9443 0xc52511c0e708b5)) (q (w 0x7f41784a25847a 0x28a62f186f2944f 0x28ae2ae83af0ab1 0x1112516c5a70c29) (w 0xb8c18a4a2f883a 0xb9c25b87289463 0x28ce32785448e53 0x1d40d14a3584f6))))) (q (q (q (q (w 0x116c3268566946f 0x28ee04680a49473 0x10c251ec5db0de5 0x17f40f14a3f896e) (w 0x271415d82f09483 0x13ac2354a438072 0x3cc212846e948b 0xcbc47f8432948f)) (q (w 0x13d438648ff8cf6 0x292e29885689493 0x293602c805b0549 0x248a527c3d70c09) (w 0x15aa528c5e50bce 0x14d42be4a538c9a 0xa8c10e819694ab 0x15a252bc667128a))) (q (q (w 0x191c2b34a598bb6 0x2976277852a94b7 0x297e1fd84eb0a55 0x160a530c5a90d85) (w 0x29962ec8a638692 0x299e23785750549 0xa4c14882bb144d 0x29a61fa8376944f)) (q (w 0xa82535c08d044d 0xd3c2b54a6d8326 0x159a538c53114df 0x19b44734a738bb2) (w 0x29de529845a94eb 0x234a53cc5d90de5 0x11d450f4a7b8d1a 0x29fe194854694fb)))) (q (q (q (w 0x294e1a78a5308a9 0x12dc208866d0861 0x19b433888849503 0x2a162e086de9507) (w 0x7da543c34f08b5 0x14c2bf41f78432 0x2a2e1a483749513 0x235251fc671147d)) (q (w 0x176c4824a8d8d22 0x195c332828e951f 0x1cc639880069523 0x2a4e29a85850afd) (w 0x4c254ac1950549 0xc0c49c4a97811a 0x1a240b882929273 0x2a6e11082a09533))) (q (q (w 0x2a7635383030e16 0x98414b821d0549 0x2a7e35581e3043b 0x11b24f7c9ef0525) (w 0xbcc1534aa189da 0x1852552c1791547 0x17643884aa78bb6 0x8fc11e87e29553)) (q (w 0x2ab616086689557 0x12dc557c2e311cd 0x2ace49c82969563 0x261a55ac5310ad5) (w 0x1a5c5384987843a 0x2ade1a7837294e3 0x25d21efc08f07bd 0x28254ec261153a))))))) (q (q (q (q (q (q (w 0x130c2214ab983fe 0x2af629a857a9577 0x1c3c38685f71345 0x2b0617188b8957f) (w 0x2b0e36e865d0abd 0x268c0f182ff0e19 0x2b1e19788ae958b 0x50c01a81ff02e9)) (q (w 0x1ace2d286b2806b 0x180a303c5a10c0d 0xc8c1b246038b42 0x14de193853686cb) (w 0x109a1b1c32306c5 0xc841a14427864a 0xd1619083448687 0x65a1a3c321068d))) (q (q (w 0x16843024197828a 0x17562cf85d48c0b 0x5d22ebc59f0bad 0x50c0b941758286) (w 0x5de0a1817682e7 0x28224a6c5a11299 0x50c0fb4a098da2 0x293e2d08a4e83ef)) (q (w 0x16fa2dcc5970b71 0x165c2de45bf8b2e 0x16ee2cb85ba8b7b 0x6020c1c13d0305) (w 0x4f40c24181827a 0x97e09f825e830b 0xce220dc31d0835 0xc6c1ac43398632)))) (q (q (q (w 0x56e09d815a86b3 0x17b22f5c5990bd5 0x16642f445ed8b32 0x14ce2cd85328bd3) (w 0x57a0aec13b02b9 0x1a1447d415f8276 0x27ce34089f291f7 0x233a503c687140d)) (q (w 0x1a4c46d4ac98d2e 0x2b2e33e899c91b7 0x246a561c6811585 0xe4c46f491b8caa) (w 0xf1626d83c491bf 0x2a1a528c59914a1 0x1cb40034a878d2e 0x1c9639280068e5b))) (q (q (w 0x73a003c72b000d 0x1d7c0e7472b8eba 0x73e3b181ce8ebb 0x97a3afc77104bd) (w 0x1dbc12f47638ee6 0x97e3ba825e8edf 0xe0a3b8c78d0705 0x1e4c1c147738f1e)) (q (w 0x1e363ca83828eeb 0x106a1c1c7970705 0x1eb4299441b8f3e 0x1e4e3d585328f1f) (w 0x1cf2299c7a90a65 0x1f1c3a8473d8f8e 0x1e563e387b88ea3 0x1dc2395c7c70e55))))) (q (q (q (q (w 0x1f1c29947718f8e 0x1e5e3e487b08a67 0x1d72392c7c90e49 0x1f243b7475d8f92) (w 0x1dce3e487728edf 0x1d523a5c7c50e95 0x1f143c047558f8a 0x1e263e287888f03)) (q (w 0x106a3afc7c50ebd 0x1efc003441b8f8a 0x73e3df81ce800f 0x1e0a3bac7bf0ee9) (w 0x1e943c547838f4a 0x1e763d2879c8f17 0x1e32396c7a50e59 0x1df43bd478d8f4a))) (q (q (w 0x1d3e3be874e8ef7 0x1ce23adc77d0eb5 0x21a400d47398efa 0xe361c6801a8efb) (w 0x6a192c3250035 0x1fc400d43218642 0x1e96433801a8f3f 0x6a18bc3170035)) (q (w 0xc9c00d43238646 0xe1e1c3801a864f 0x6a1c9c3930035 0x217400d47a99042) (w 0x1eb6428801a8f57 0x6a3d8c8710035 0x21b400d47b990ea 0x1f1642a801a8f7f)))) (q (q (q (w 0x6a3e3c8610035 0x20e400d47c990b2 0x6e3e9801a8fe3 0xe5200cc0190729) (w 0x3c1ca47d38fea 0x5600a8394801f 0x1df21cac80f0fa5 0x52429b477d901e)) (q (w 0x1e7e09c879e8a6f 0xc5a3d2c80d0f49 0x52419343178fe6 0x1e3e0a0878e864f) (w 0x14ca3c9c1410f25 0x1fa43d445338282 0x1eae40287aa8f53 0x1ec23d6c7f90f59))) (q (q (w 0x206c3dc47b1902e 0x1efe40987be8f73 0x1f1a3e2c7fd0f89 0x20043e447c79012) (w 0x1f4e3f687f08f93 0xa9a00dc7cb0035 0xe2446f47cb9326 0xf1634a83c48fe3)) (q (w 0x9ea3fac6451241 0x54c51a480f8c9e 0x5400783249043 0x20e621088dd0bea) (w 0x214636485a70abd 0x9da42ac1530a95 0x25c242cc153125e 0x54442ec25d04b6)))))) (q (q (q (q (q (w 0x2162430c27504f2 0xb6c18a48598cfa 0x21a633a8a6090cf 0xbba436c18d0afd) (w 0x1b7431b86ab049a 0x162c34085c108ba 0x170c200862c90e3 0x237610286e090eb)) (q (w 0xebc32f88df8baa 0x112434184430882 0xbc414844498986 0x248633086af13de) (w 0x21ea4c9c9390545 0x248a51ac6710cde 0x151c2cb81eb0742 0xd3c4214a618a8a))) (q (q (w 0x10641a88726959b 0x210a567c45908ae 0x22c2568c8490bb6 0x9041894ad3865e) (w 0x2b5e0b3829295ab 0x248256cc68504c2 0x237c36e49218caa 0x19b433788ae91bf)) (q (w 0x2b761fd852495b7 0x2b7e33786731081 0x1a9c21f83af11bd 0x2b86261868311c6) (w 0x6fc15082fd03ed 0x17bc2c485610382 0x16242b041f7831a 0x6342be4ae38bde)))) (q (q (q (w 0x14d4573c5ef15cb 0x19f413b4ae98b16 0xca42234aeb82a6 0x2bbe01c828e95db) (w 0x2bc620a841312dd 0x412579c3f106ed 0xfbc2874af581a2 0xa340a5854695ef)) (q (w 0x10d421780c30c9a 0x8042ea4af98cf6 0x2bf64a5827895f7 0x117437081fb1261) (w 0x5f40bf89709263 0x2bfe353870c92e3 0x2502580c0750209 0xfbc1c1494189a2))) (q (q (w 0x1bb43294b0387d2 0x2c1e32f846e960b 0x3b2584c0cd0209 0x1862585c0070e7e) (w 0xfc448fc50f123e 0x2c3e11f8314961b 0x2c462cb85990c29 0x2c4e09e813b033d)) (q (w 0x109458ac0f10181 0x12ac0688430962f 0x2c6e06884329633 0x2c2a39fc0070e7d) (w 0x34407f4b1d8092 0x1e343da85be963f 0x14ee29d86529643 0x142a591c49b085d))))) (q (q (q (q (w 0x2c9e24d8b2589a2 0x21cc2a185a71221 0x2ca618c831f10b6 0x159a595c3b30ba9) (w 0x14043884b2d8d1e 0x2cc635586e0965f 0x2c9257bc4a715ed 0xec40424b25893e)) (q (w 0x3140668b1c9667 0x2c7608281030346 0xc5259acb1300ea 0x31407f4b3785be) (w 0x2cd418d89ce9673 0x2cee03a81a4966b 0xecc3704b3d8296 0x2d06062872c967f))) (q (q (w 0x2d0e0d285410c31 0x2d1603a832f06ed 0x231c00780150f71 0x2d2604180a6968f) (w 0x2d2e2cb85990c25 0x4ec0a085451005 0x2d3e1e38612969b 0x40a59ac23f1669)) (q (w 0x3340404b5180ea 0x1ee208ec11b023a 0x16a42a14b5381f6 0x2d5e254850e96ab) (w 0x165c2ce86c31181 0x2d6e34d886896b3 0x1b125aec59d0d81 0x15a25afc2d70d3e)))) (q (q (q (w 0x1bd25b0c5df02fa 0x10ba5b1c20b041a 0x1bea5b2c31d0632 0x18ca5b3c20b041a) (w 0x4125b4c6f50bb2 0x98414a4b6b8186 0x40c02481a096db 0x1c457a4b6f80c6)) (q (w 0x2dce1828afe96e3 0x1ebc2de4b758e26 0x7ac1ce8b778ee2 0x104c4d44b798b2e) (w 0x142c1de8b6516f2 0xcbc4c24b7b8a1e 0x2dee59a866f16f6 0x7ac5bbc59716ed))) (q (q (w 0x2dfe0a581a096fb 0x152a5c0c72b0ed1 0x1dc43cc4b838052 0x2e160f585bc8f33) (w 0x64c535c30114d5 0x1c4c4b64b878be6 0x2e2e01481049713 0x2e3618d83191365)) (q (w 0x3b42cd87430705 0x25d23a1cb6f0a8a 0x16544598b8f8326 0xaa452581451246) (w 0xc3c17986f105ea 0x2db416682610456 0x1d0c0a581e70336 0x30c05580e7169a)))))))) (q (q (q (q (q (q (q (w 0x2e34082810316f2 0x19bc59a807507d6 0x13443468685077a 0x2e462cd85448e87) (w 0x2dbc02585411365 0x16f43d7873d01da 0x40c08280ab03d6 0x1c4c57f4b9380ea)) (q (w 0x22f45ba88c4972b 0x1cfa5cbc4cd1442 0x2dbc2a580ed0666 0x40c08280ab171a) (w 0x1d7c3b0473f80ea 0x22ea5cdc2b51733 0x2e3e0a288c7171e 0x5142d0822112e9))) (q (q (w 0x2e7e3538710973b 0x14fc329868f171e 0x2c2c5ce804b1366 0xbcc13082a91736) (w 0x5545b682cd061e 0x1214243873f0296 0x8ac1198b970702 0x2ac0738b93169a)) (q (w 0x2e3408281030186 0x2cd4136807507d6 0x1a141de84cd0cde 0xe06287850b0e86) (w 0x1a8c3a1c5e90de9 0x66c2b587bb05ea 0x1cfc29f87731246 0x11cc1a489b307d6)))) (q (q (q (w 0x107440a88c101f2 0x8cc115886f16f2 0x1334337868d09a2 0x1ec25cbc885077a) (w 0x18c25d0c0fb01e6 0x17bc2ba87111412 0x2e6c329868f1172 0xaa45b682cd061e)) (q (w 0x1cfc182814b0a7e 0x26cc5108485090e 0x2ac07384730692 0x4140818b930186) (w 0x9b4130807507d6 0xef41f0866f0452 0x1a2c43788151182 0x2334119822b083a))) (q (q (w 0x22145cb84cd1192 0x2dec287850b0702 0xacc3294381966a 0x1cfe0aa81a08a7f) (w 0x248a5aec59716b9 0x1764319886b1022 0xc24169871b0dea 0x2d8c37486b50452)) (q (w 0x6825bdc1e90d36 0x2dea5c9c13d0276 0x134436085a70b6a 0x1414346869b14ea) (w 0xf843378b5d166a 0x1b225bdc50f077a 0x2e8e2db8b9783d2 0x2e962da83351309))))) (q (q (q (q (w 0x1b025c9c0751725 0x2e9e2da839913b6 0x2e34491869d12f1 0x143c5d383bd16ba) (w 0x2e4c5d4c66f16be 0xe043378ba30456 0x2e8e0a58b6c8703 0x15aa1c0c3810a15)) (q (w 0x8245254bab8096 0x3540824bad841a 0x14c42a24baf80d6 0x2bc25d9c66f1763) (w 0x2d942188435066a 0xf041e38566866b 0x2e2e0358b8a96cb 0x1db25d5c0491755))) (q (q (w 0x1404466476d8e4e 0x2ede2f78634976b 0x6825dcc5310a85 0x5545c14bbb80ea) (w 0x2ef61f187909707 0x152a5dfc3031401 0x1c9a5e0c39f0746 0xaa25e1c791018a)) (q (w 0x19843704bc581f2 0x1cf40764bc7852a 0xe8c5be473d8f5e 0x2f26025837496fb) (w 0x40c08280ab1616 0x2f2e283819d02aa 0x1dcc17a87bb0e85 0x2ecc323859b1246)))) (q (q (q (w 0x1a343378bc10a8a 0x2df45a68bcb0e87 0x19bc59a847f09ae 0x2f2e119822b0702) (w 0x165c5c287670f6d 0x16742cc86f2979b 0x2f4632386f2979f 0xbd424f83e31245)) (q (w 0x30c5b682cd061e 0x52c09d819d020a 0x14341cd82330456 0x25025e9c68d179e) (w 0x2f565e68b7d05ea 0x15145d986471371 0x1a345e7866f17aa 0x191c5e6854497ab))) (q (q (w 0xefc37d86f305ea 0xe6c346866f17aa 0x14345e98b9317ab 0xe0459a86851796) (w 0x2f0a5e5c2330456 0xe7c1bb4bc99792 0x55408181051792 0x135c5be8743033a)) (q (w 0x8cc115850708fe 0x1d023a1c8151182 0x2f425bec2f50d46 0x2f344918543077e) (w 0x2214593842b16fa 0x6745e981050d16 0x1d0c286839b17aa 0x2cd45e588c1102a)))))) (q (q (q (q (q (w 0x8ac34683810cde 0x1cf408147438466 0x151c2a1819d170a 0x1418c831f06f6) (w 0x19bc59a87430006 0x1d0e23f8a208e7b 0x2f1a5e4c3a30a85 0x17bc3874bc78d0a)) (q (w 0x232446688b9176a 0x2f2e3458884976b 0x1a3c5e8c5311755 0x23341828bb497a7) (w 0x2e3c5ce8b2e976b 0xc3c17982610552 0x1a145b682cd0d9a 0x2f5620e8446965f))) (q (q (w 0x10ac59788850d16 0x12c5e989b30652 0x30c07384991616 0x4140aa814b0156) (w 0x2802597c19d0206 0xbcc1548b8f173a 0x9845e382cd061e 0x39c5858bd3176a)) (q (w 0x5540a58499165e 0x40c08280ab0186 0x1cf41c08b35033a 0x2e145d98184833b) (w 0x1cc439287b70ea6 0x2cbe0d081050156 0x2cba55ac68f1569 0x19bc5e08b6f00ea)))) (q (q (q (w 0x612597c22b16a2 0x2e1429887af0ea2 0x2e2c0d0854b0a8e 0x2dbc5e08b2f00d6) (w 0xe043378b35033a 0xb44187419d8456 0x2cbe0358b088ea3 0x1a9c5c7c5a70db9)) (q (w 0x2d345dac6850e26 0x2f0640a88191022 0x21ac4398bb50a85 0x67418c831f10de) (w 0x19bc59a873d1782 0xdd20cec3810932 0x18fc076473d80ea 0x14341df86f2976b))) (q (q (w 0x165c5c84bc189ae 0x16dc0f486c29723 0x2f6617a830e97af 0x1ade35b853d0ca5) (w 0xdd24edc9db0d85 0xf41904bdb87c6 0x2f7e1f9837697bb 0x2f862db897b17ad)) (q (w 0x6761c084b10339 0x2c2a1c0c0df0f55 0x1d408280ab019a 0x1dc25f1c85b1006) (w 0x57c1ba874907c6 0x4031804b16de 0x127c2578b5117c6 0x216c454826d0466))))) (q (q (q (q (w 0x2e2c19c4be3833a 0xd2403a83eb06e6 0x2f9643d841d08e6 0x1cc25f3c0e716a1) (w 0x2e2c055815f16de 0xdcc3a78103020a 0x2f941a4878500ea 0x200c1368be708e6)) (q (w 0x2dbe43d841d10b6 0x2dba5c5c0270341 0x2c42184b6f8466 0x18c57a4be58192) (w 0x216c4018be51616 0x2dbc3388b1f175e 0x2dbe285850f099a 0x3c00c80150f55))) (q (q (w 0x6745f18b6e97cf 0x2dbe0f58b96833b 0x1c3438885ef0e3d 0x55403581a4972f) (w 0x2fa60618b0097c7 0x2f2a5f5c68f1495 0x3843d84bcb8d0a 0x2db40a581a497db)) (q (w 0x2fc60ca82a897df 0x2f725f9c2f30ded 0x13342384bdd8286 0x2c4c5c68b1c97eb) (w 0xe744c24bf780ea 0xd245fa4bf98732 0x165c2cd854297eb 0x2ff635186f497f7)))) (q (q (q (w 0x2fda58ecb131639 0x17d44b6419d833a 0xbb42e4891097ff 0x1c4c47c4c018d0a) (w 0x235a601c68511f3 0x16ea602c399073a 0x17a2603c78d0f6a 0x12a42854c098f86)) (q (w 0x5e439f87249817 0x17bc1ac85830f0e 0x1b1239fc3490ac6 0x2e143c3c49f0d3a) (w 0xb343db8383062a 0x52c0aa8b6d0e62 0x223429885430a8e 0x12c1dd83eb0e7e))) (q (q (w 0xca4331837306ee 0x224c34584410886 0x19bc44788530ff6 0x2c2a39fc0ab0186) (w 0x2ebc19783730096 0x1d408181050156 0x1cc45928382970b 0x13445bc4c0d8156)) (q (w 0x14c44dc850716f6 0x2e0c2a382330c8e 0xfac606815517c6 0xddc346804b0776) (w 0x1cfc194889706e6 0x30c5c288770882 0x11e403a8103020a 0x214c3fd8b350a0a))))))) (q (q (q (q (q (q (w 0x674445866f111e 0x8ac1198ba88e7f 0x2f625bdca310a16 0x8cc3b24ba985a6) (w 0xbdc1894bd98456 0x17cc0c9857c981b 0x2dee3fd8b7a981f 0x3c1a485f507bd)) (q (w 0x1114194834506e6 0x11e403a81050186 0xf8426688910a0a 0x1c4c41c83f30fae) (w 0x2dec44a84c7097e 0x224459a88930d16 0x142c266850f0ffa 0x674445873f0932))) (q (q (w 0x20e63898c0087bf 0x1fec1ef8b8510ed 0xf7e0ce888b10a6 0xbd45fe8bd30bd1) (w 0x2ac06687270f82 0x4143c8878d1246 0x1a3403a83eb0206 0x214c3fd82330456)) (q (w 0x134428783bd111e 0x225c5fb84990a16 0x222c59a873f07be 0x543e2419d833a) (w 0xf7e4488019001e 0x1bdc37c86930bd1 0x2cd63bc82f88e7f 0x1c325bdc65d0e21)))) (q (q (q (w 0x1a9c3898c011272 0x2fde20e8472970b 0x1eec17a86a30e7d 0x10ba39fc7731246) (w 0x190437c4c018826 0xccc1b946f98df6 0x304619683828df7 0x110c22283ad0689)) (q (w 0x132a609c00b01be 0x1aac36f4c15871e 0x30661de850a982f 0x2bfc4b682231589) (w 0x25d42e486de9837 0xca41b94c1d83c6 0x308600a8bdc983f 0xd12611c4b10a15))) (q (q (w 0x11141d68c25801e 0xc1c55f4c278886 0x30ae25889789853 0x30b626b84d10f19) (w 0x30be26b84d10f21 0x2c8a271c47f09c5 0x645a34b238826 0x14044434b47918e)) (q (w 0x30ce07c89009863 0x142a61ac1790549 0xf5c3884c378932 0x30ee1e684089873) (w 0x30f60a38143051d 0x39c61fc34908e5 0x11cc331857e9883 0x2be416689de9887))))) (q (q (q (q (w 0x6400a87be95f3 0x37c1914c45917e 0x312634e86c0988f 0x11aa625c2e10629) (w 0x168c29b4c4d89fe 0x119c4ac8a568a6f 0x2bbe5778290989f 0xc92628c48d0d65)) (q (w 0x9846194c53884a 0x171c26388e298ab 0x17dc183870a98af 0x29b61808a6c98b3) (w 0x181221ec43d0529 0x1cc5ef4c5b87a2 0xdbc1e0850c97bf 0x317e155882898bb))) (q (q (w 0x3172630c74f02b5 0x1940814c5d87c6 0x31965d6831298c7 0x19d419685b50a85) (w 0x31a61d7834498cf 0x1432635c14b0379 0x1e0c3da4c6d96ca 0x2e9633a8ba498df)) (q (w 0x90a60ccc190a1d 0x17c0de4b819702 0xefc1dd856698e3 0xdba636cc6d18e7) (w 0xc7c2a14c758692 0xdb40824c778632 0x31ee3dd85ea98f3 0x31f618d831906dd)))) (q (q (q (w 0xc5257cc67515f1 0x61c15042398472 0x32064ff829698ff 0x56a641c4f708d5) (w 0x16245734c8583e2 0xcdc06a843495cf 0x321e16e86c2866f 0x32262b883d706c9)) (q (w 0x1641ea846906c5 0x294016808488d3 0x39c153402d8146 0x2a3e3498a8e9917) (w 0x1b72646c4cd0e81 0x133422a4c8f8e32 0x324e26184409923 0x2be264ac5c10db9))) (q (q (w 0x19d44ed4c97865e 0x3266197837293b7 0x2a2264dc5a70ab5 0x15e40cb4a8980a2) (w 0x143264ec05b0442 0xd342b34c9f87e2 0x13344fc4ca18bba 0xf42a981749947)) (q (w 0x17140b6855882eb 0x26a633d89a8994b 0x234a653c5350ab1 0x88c54d4ca98d2a) (w 0x3bc07a87a89537 0x32b620e846e9957 0x1ea2657c69711a9 0x1bca658c0e101be)))))) (q (q (q (q (q (w 0x7c45bb4cb38bc2 0x3a40758730996b 0x32de3c88383159e 0xd2c1e2c3c50795) (w 0x1a4c51e43cb8bc2 0x2d5633a8b54947b 0x56c65cc74b0f21 0x32f619785469977)) (q (w 0x65a534c07314d1 0x130c22e4cbf842e 0x32b607d8cac9983 0x142a661c9830865) (w 0x331e24e8cc5899e 0x2dbe1708b6f0629 0x10c248cc69b1231 0x1f42664c47f090a))) (q (q (w 0xf84203837100e6 0x243a1b8c3190636 0x10ca665c5d905e6 0xc6418e867101ae) (w 0x2c6e3388b1a999b 0x110a667c69b0ca5 0x3fa668c43f0076 0x3444864cd3819e)) (q (w 0x33562fb870e921b 0x24b266bc2250261 0xc6c4eb4cd981b6 0xb6c13c49d78632) (w 0x216c337854299b7 0xc7c18c85a70b82 0x337e3378c7699bb 0x1c64670c4070a51)))) (q (q (q (w 0x33962f7870899c7 0x339e18e831b12f9 0x116a674c2e3061d 0x1c3a675c31d0636) (w 0xc5a676c5f509e2 0x2aba677c019001e 0x36c66d4aaf8cda 0xc6418d837299b7)) (q (w 0xc7c18c899c99e3 0x2e3440f499d8ce6 0x33d627a870e99e7 0x33de2fa85030e1d) (w 0x33e606782e704f1 0x2aea58dcb1b109d 0x171c36e4cfb8d06 0xf542374cfd8932))) (q (q (w 0xeb42224cff88da 0x4d42954d018886 0x11ac02c846c8a57 0x34161ae84709a07) (w 0x341e02f82510379 0x1572684c5c10ab1 0x13342924d0b8686 0x40a687c3e11a1b)) (q (w 0x94431a4d1180e6 0xfc42ec87d110d6 0xdbc2b383e107e6 0x344e18f83190636) (w 0x325268ac35d08e5 0x33344274c958d02 0x34662ed89189a2f 0x305a677c01519dd))))) (q (q (q (q (w 0x21946774c178b82 0x346e10c863299df 0x251a68ec5350ab9 0x1a045424d1f89ca) (w 0x139c3568496950b 0xf3c1e8870e9a43 0xc7c18e8cce87a3 0x269617089a49a47)) (q (w 0x185a692c4f50a55 0x175a693c24107ea 0x108c6814d29840a 0x34b611f86169a57) (w 0x23a2697c58b19e5 0x1fbc5c04d318ce6 0x15ac42f4b8190c6 0x34d62fc862e9a67))) (q (q (w 0x11aa69bc1990b1d 0xf443194d3986ca 0x34ee211846c87a3 0xc3a69ec2db0d91) (w 0x6340df4d3f85b6 0x350e16d830c9a83 0xaa26a2c91d0e21 0x35263338d47860a)) (q (w 0x240a675c69119d5 0xc6c4a849038d02 0x1c6413e4951863e 0x194c12c82a89a97) (w 0xc7c18e82f30dda 0x170438986dc9a9b 0x17aa6a7c6810d4e 0x1a0c21f4d518422)))) (q (q (q (w 0x1c544714d538986 0x6341524d558986 0x356616e88589aaf 0xa4a6adc69108a9) (w 0x28026aec2610d12 0x13b43844d5f8bb2 0x2ffe2788bfe9ac3 0x11e26b1c7550309)) (q (w 0x6346994d658a0a 0x34ce18f831b02f2 0x359e18f831b0acd 0x19cc154825911d5) (w 0x1e743ac48eb9a66 0x1cc0c083f91ad3 0x31f41b989510bce 0xdfc18d8d670ad6))) (q (q (w 0xdec18f83190006 0x15642e28a4e9acf 0x14d42c3857d0afe 0x78c0b28d6710be) (w 0xc1418082fb10e6 0x2e3440f8d3311d6 0x21943f986871aca 0x116c0738ccd109e)) (q (w 0x23ae429831b063a 0x18440de858910d5 0x52c433818d0452 0xdcc2a3854300be) (w 0xc7c18c831b18fa 0x34ce4ce881f0ce6 0xc3a6b2c22910cd 0xb3c12d86530572))))))))) (q (q (q (q (q (q (q (q (w 0x55c0c087530eba 0x2ad42b385470422 0x216c4ce8d3310be 0xc7418d867311d6) (w 0xc6400188630fde 0x283443948eb863e 0x176426686990dd6 0xc3c1598b988dd7)) (q (w 0x1443187ef1736 0xc4c6a682f88567 0x1d5c3bb81810466 0xacc0e487630ede) (w 0x8440bc80050006 0x159c2b586eb0ca6 0x39c18f831d0636 0xc7418d845b08aa))) (q (q (w 0x250a159c8eb10a6 0x21ac1b887191a5e 0x21cc26a895110ae 0x39c2ec81791a8e) (w 0x116c22a85670ad6 0x19b4337886f10b6 0xc7c18e831b0566 0x23ac41b826110a6)) (q (w 0xa941558cf28567 0x39c475883704c2 0x1bac0c68cf28dd7 0xc6c22d82b310be) (w 0xa42159c853063a 0x1ac450c46eb8556 0xcec5ee81e319de 0x1fcc2ac855702ca)))) (q (q (q (w 0x33ba358c68710ca 0x17142e181e31316 0xd6c1b085f30d62 0x14d43438a930afa) (w 0x162420e88650fe6 0x94463546b1831a 0x17c03987d10a8e 0x1ac442d866f19e2)) (q (w 0xc7c18c8589031a 0x1c6a358cb8d103e 0x7c431985bd0d6a 0x19bc63b85470b4e) (w 0x21ac1bd831f0632 0x18c466e871a86f7 0xdec42d8d2f1a26 0x1e5c3e185eb0dd2))) (q (q (w 0xf840c087530eb6 0x31f412885d90422 0x1cc3e885670ad6 0x207c358885f19e2) (w 0x215c4eb8b8d10d6 0xc1bf831b08ea 0x3572159c2b3063e 0x2c6a1bdc2ab02d2)) (q (w 0xace18c831d0566 0x1764358c9771a8d 0x1dbe2b5856702f2 0x275c42b84751a2d) (w 0x1dde159869110a6 0x1cc0dc824b0fa1 0x24e40b08cf100be 0x20dc13082ab0542))))) (q (q (q (q (w 0x21943f9818d0eee 0x1a3c42f868d10e6 0x351a3bbccf30566 0x2b8c2c4858108c6) (w 0x214c5c6881f031a 0x1ddc43585ef0d22 0x1a3c42f868d10e6 0x643d642b38566)) (q (w 0x1dde4408015001e 0x11c4236836118a5 0xd8404489148fa3 0x245610d860491d7) (w 0xe0a4bbc41108b5 0x5ca4c5c3a308fe 0x8440c0499d807a 0x21b2571c5670ad6))) (q (q (w 0x12a44ef4b1b8a6a 0x108406f87329733 0x12f42118d1e98a7 0x31de49c8a0098d7) (w 0x1b7410282bb03c5 0x33c4244c7d8dc2 0x337645f881312ea 0x311645f800f1889)) (q (w 0x320a42ec85d04f1 0xb943624c838846 0x58c12581bc99df 0x17442af4d1380f2) (w 0x31140b7833f1a2f 0x204c32a86ad1346 0x2c6e2c38b1a9a3f 0x180a697c1f10d91)))) (q (q (q (w 0x9da699c22507ba 0x29ba697c2e51a5e 0x29be0a0813d0d2e 0x162c4088a59100d) (w 0x4f45c987e70b0e 0x200a52cc68d0282 0x50409d8a59197a 0x3843cf4d4d8cda)) (q (w 0x1a2c6098445195a 0x1a2c0708ad69acf 0x87448d829095af 0x1a2c13080f301be) (w 0x3ec493491b8556 0x2b5c48d879f124f 0x14dc53787fb0cd2 0x20441558589100e))) (q (q (w 0x2d3420785a90fce 0x296432988031726 0x1a6c6a687f70d16 0x50409c813f0d1a) (w 0x2aca48dc66d04c2 0x1e7c07980df13de 0x9844058139124e 0xa826a6c2ab0d16)) (q (w 0xa4c4f781ab1272 0xaac130880b0272 0x62c07a82a48357 0x35ae0d580df0f3e) (w 0x246c40c82610556 0x2e4c3f34d6d8d16 0x35b63fb8d6d1adf 0x35b407081ab1add)))))) (q (q (q (q (q (w 0x246c40c87f70d16 0x35b6225819c8357 0x32f26b8c2ab1add 0x1fea65ec1410276) (w 0x161c4038a6f1866 0x19b41308cbd1006 0x6ac6b8891b1032 0x12dc17189de9237)) (q (w 0x201c347856b06d2 0x8fc40188110b0a 0x1f9c58981a1197a 0x50409d813d1236) (w 0x20620d5c1ab0cda 0x2b5c6a68b77164a 0x1fdc1d087fb069a 0x2d342a38a6f0ad6))) (q (q (w 0x201c337868f197a 0x18242c585891006 0x71c0a0813b027a 0xaac0d582610fde) (w 0x1fbe07c82a4838f 0x163426a818d0ff6 0x35aa48dc811193e 0x2b5c0d588150d0a)) (q (w 0x246a4efc2610556 0x71c4ef881914b2 0x267a48dc2ab04c2 0x71c40889df8956) (w 0x71e6b7891b0fee 0xd2420e84751acd 0x15ac19487f70ff6 0x151c65e868f14e2)))) (q (q (q (w 0x162440188070cde 0x50409d813d0b16 0x2a7209ec1c70ffe 0x296414788190e2a) (w 0x984405813902d2 0x1ffc0d588150d0a 0xc3a0e3c2ab038e 0x39c17980ff1302)) (q (w 0x16340c682a50542 0x6ac40a868504c2 0x1f9c0e3813d0556 0x14dc4e3413d9726) (w 0xa2c0b0816903c6 0x20520d5c80b0272 0x206414786851562 0xaac13082fd0576))) (q (q (w 0x33a440a41c78ce2 0xbcc17ec6850517 0x7e44f481c28b1b 0x71c0f1858d051e) (w 0x37c05c87f70356 0x30c09e880b0272 0xa940c68297043a 0x2bba0d5c2ab04c2)) (q (w 0x71c0f181f90b1a 0x59c01787f70386 0x62c0d5879f15ae 0x4e4152821d052e) (w 0xaac09e82611016 0x70e07a879e8357 0x6ae06189bd0355 0x61c0e3c301054d))))) (q (q (q (q (w 0x20542088cce8b1b 0x4fc34586850fee 0x29fc22347e78282 0x12dc20787f70fff) (w 0x1a6c47386530932 0x4e409f8975102a 0x19bc0a0813b1016 0x3bc0e14141859a)) (q (w 0x5040c38301054e 0x1f9c148829302ce 0x200c33782ab04c2 0x50634881ab06f6) (w 0x20540e1c0d11501 0x1e7c56b8ad90fee 0x206448080ef01ea 0x6ac15582610282))) (q (q (w 0x1e7c0b381ba8283 0x87415080f30432 0xaac493813d030e 0x3e43fd413d84c2) (w 0x2b6414547e78282 0x1f9c14b82f30356 0xbf44f7428b8556 0x109406082c303c6)) (q (w 0xa5c179828b0f3e 0x1fec493813d0fce 0x98440581390282 0x116209cc1ab0556) (w 0x4f63488711099a 0x23920a0c19314a9 0x242422c41ab8ce2 0xb0e17186c28517)))) (q (q (q (w 0x27ca09cc1391add 0x17bc50042fd82da 0x169c16686e48f3f 0x143c30c83150932) (w 0x23aa1fbc24107ee 0x15dc23947e780ee 0xe841b745778cd2 0x1fee266870e8fef)) (q (w 0xebc1a148038bb2 0x202e32f846c900f 0x204634d84d50de5 0x142240ac4b10a1d) (w 0xf5c1b1481986ce 0x184a475c57d11cb 0x23ac43649098bb2 0x24fe166893e9237))) (q (q (w 0x1fac09d813f04f5 0x197c223413b8272 0x26061228a3a827f 0x142a4e3c6a10ca5) (w 0x33c09d4a3b89aa 0x4e609c87eb0ce6 0x2f041dd864912f9 0x1fae01e83428277)) (q (w 0x29562e384010c6d 0x107434184751575 0x29be2668c9e94b3 0x1e3a3c9c31f0f25) (w 0xc7c299478f863e 0x1e7e389879e8a67 0x305a53fc2ab15b1 0x3dc3f34a818d02))))))) (q (q (q (q (q (q (w 0x254634989508fcf 0x1fc24c5c5971315 0x19f442a47f1897e 0x2486353892090ab) (w 0x2de2558c68b1825 0x19d45eb4abb8c22 0x2c4e2598ba495b3 0x2bf2570c71515c1)) (q (w 0x165c5904afd8cfe 0x261633d89849643 0x27725a6c67b17f1 0x1a3469149dd8c7a) (w 0x28e634b8a3896f3 0x25da5c9c65d1a3d 0x19f441049778d22 0x2e963428c1c9043))) (q (q (w 0x30125d3c675174d 0x79c5f04bd78cee 0x1ade35d86b697c3 0xf2a35dc3851829) (w 0x1a5414543cb89b6 0x254e34989528517 0x2042558c4211561 0xe6c5a648118d2a)) (q (w 0x2de63368b78969b 0x2f5a5d3c39b174d 0x19d45f04bd78966 0xf2e1f283ca97c3) (w 0x2fe624d84a70705 0x2d02565c5311595 0x30825a0c139019a 0x19cc13c4c058032)))) (q (q (q (w 0x30560ac827a9827 0x305e0bf80630341 0x338260ec71512d9 0x14dc3344c218e2e) (w 0x333e1d7845c997b 0x1faa4d7c5d9135d 0x3a422d4ce1875a 0x1a5c1a78d1f8832)) (q (w 0x192c514885c9a47 0x4e413a827902ae 0x90c5c0876c9453 0x154c1a2476d8272) (w 0x159a5c0cd01007a 0x359e2988d4d869e 0x19a25f3c8ab17cd 0xbb422e4d6b8d4e))) (q (q (w 0x13145f34d6f8b92 0x31f455f4d71897a 0x139c4b685f7040a 0x245c36e85c717ce) (w 0x20144558bff1ae2 0x1140c04abf8d4e 0x35ce07484589ae3 0x1154074835512dd)) (q (w 0x13824b7c139195e 0x150a657c7730f42 0x193431e832d0b56 0x311e0708c468c7b) (w 0x35d625989bf085d 0x57a6bbc2110bd9 0x1bf43344d7983ce 0x16a44bd88688dfb))))) (q (q (q (q (w 0x160c2d08a4092f7 0x10d41988af09483 0x4e435f85af0862 0x35f627684729af7) (w 0x35fe10482110c2d 0x190e32486431965 0x2c82659c4751aa5 0x3606309861703d6)) (q (w 0x1d2c393806302b9 0x9843754d838272 0x361617086c48dd7 0x14e027805308e1) (w 0x361e35084d90de5 0x4e426c84db1245 0x1b8e12d86e29b13 0x111a6c5c71516e5))) (q (q (w 0x142a6c6c6570cc6 0x26e26c7c50d0736 0x4e452849b98272 0x218609c886094a3) (w 0x29824b8c13912e1 0x4e43904a618272 0x1e09c80068e43 0x2bc2392c1390e49)) (q (w 0x4e43984af18272 0x1c9e09c87268e63 0x1d92396c1390e59 0x4e43b347658272) (w 0x1d8609c87608ecf 0x1d72395c1390e55 0x4e40e7475d8272 0x2b3e09c8ace839f)))) (q (q (q (w 0x2c2a19ac1390669 0x4e439f4b0b8272 0x248e09c89228e7f 0x2f625cdc1391735) (w 0x4e45e14bd98272 0x2f3609c8bcc9787 0x217265bc139196d 0x19144fa41398272)) (q (w 0x27d6196854290bb 0x6026c8c72d0ec9 0x2eac6c9c72d0eb2 0xd4c2b54d958156) (w 0x17a439387bc9b2f 0x2b244be83c306a2 0x6342c3857c9b33 0x1cb43a64d9b8a6a))) (q (q (w 0x1d843aa81809b3b 0x36861f886169b3f 0x6400780150f91 0x1cc41c14da3913e) (w 0x1094079846c9b4b 0x333e1d68cce9b4f 0x22ea4a7c661129d 0x27226d4c68d0d1e)) (q (w 0x124c08849c9828a 0xd942384dab817e 0x5bc2ad4dad8fa2 0x1bcc1de86129b5f) (w 0xd2c22a4db18bc2 0xbba6d9c68d09b6 0x4e26dac1d103b6 0x9d4075802303ce)))))) (q (q (q (q (q (w 0x36de33980ff020a 0x9da59ac1cf1669 0x27126dcc67302ae 0xd842bf4dbb8556) (w 0x133c3c8418f831e 0x1a544a04dbd89a6 0x370610685e89b7f 0x284e25b80db1425)) (q (w 0x336a6e1c9390e21 0xcac6d24cdb8cfe 0x371e1558ad69b8b 0x10d2531c17914c5) (w 0x6342c14dc981b6 0x169434086de9b97 0x35c0d54dcd8b3e 0x155c3f585589b9f))) (q (q (w 0x1fae2d1859f0716 0x28da6e8c1790b05 0x168c2d0873d14c6 0x12a422e88c294c7) (w 0x1b7a6e9c59f0932 0x37562cf85a50d06 0x2b926ebc55b1155 0x15f26ecc5a30b42)) (q (w 0x54c0d24ddb8b0a 0x65452685829bbb 0x1df26efc5a30b42 0x2bbc14886690172) (w 0x160a6f0c5a30b4a 0x1a1436f4de386c6 0x230a6f2c59f0b4a 0x239c4634de79baa)))) (q (q (q (w 0x37ae07a877c9bd3 0x2b226f6c5a119e9 0x16943854def8822 0x16c44914df18b42) (w 0x169420e86689be7 0x37de1308df58b46 0x28dc4174df98d16 0x15f40bc818d1bf7)) (q (w 0x27a6fec5a30b42 0x1cc44c5409f810a 0xaa41a489fa9bff 0x155a700c58313f7) (w 0x22024cec559133a 0x103c20886690d16 0x37f2701c5a30b4a 0xcbc6eb4dfd8452))) (q (q (w 0x28326ebc59f0652 0x16842d28e05899a 0x382617188c29c0f 0xb8c4238de51185) (w 0x8a418a8867059a 0x6746ee88469bcb 0x14aa6eec8ab0452 0x1d46ee889f09de)) (q (w 0x18ac3148253105e 0x75c12a8dfd0b0a 0x26ca295c44b03ba 0x18ae23a8881065e) (w 0x18ac44f80751bb9 0x22ac41783490a56 0x75c12a8dfd0b0a 0x28da295c44b03ba))))) (q (q (q (q (w 0x14ac2c18ddd82f2 0x20bc11485a30b42 0x13640748da48a57 0x116c1de832d118e) (w 0x10402c8d4708aa 0x984701873d1366 0x160c423834906c6 0x68c0d2817902a6)) (q (w 0xe442d0807517c6 0x8a443285a30b2a 0x14ac4488691105e 0x9546fe85851156) (w 0x379a295c1dd03ae 0x1e426f3c2cd05ba 0x382e39384a3096a 0x8a42d085a51a89))) (q (q (w 0x230c1668dd49a8b 0x186437885a90622 0x22fc38e83f10c2e 0x8a42c385891156) (w 0x2b9444f88c70a56 0x14ac2d185a11a8a 0x160c1a489e48623 0x22fc1f885a30b42)) (q (w 0x161c2c481b11156 0x14ac18888811bfa 0x162445f8c9f113e 0x1b72188c89f0a56) (w 0x2b962cf85a50d06 0x77445589130ab1 0x7862d1859f03c2 0xc4629583111bb1)))) (q (q (q (w 0x32ca489c2db108d 0x22041948cb3883a 0x33426a2c9e506de 0x37562618683083a) (w 0x2bf26fec94508d9 0x383606b832f05b6 0x98423a88471102 0xc4407c8d571bfa)) (q (w 0x366c45581b7031a 0xc462958dd90b42 0x9841798d43108d 0x1646ef8d43854e) (w 0x160c0db831106c6 0xe442d0818d1bb2 0xc4629582290b46 0x231c18687011bcd))) (q (q (w 0x98417988470e82 0x14ac1148d57054e 0x10444408311099a 0x6dc34884550c92) (w 0x11a41a484cd0a56 0xd84448805b0622 0x299a380c52b1bb2 0x6346ec81b71a86)) (q (w 0x1c041b1845f08ca 0x14ac114839108d2 0x16846e543118622 0xc4429584658b46) (w 0x14ae16c8db88623 0x191c6a647019b3e 0x94445f85db11b6 0xc4445a868f0fc2)))))))) (q (q (q (q (q (q (q (w 0x176c1a78a3894cf 0x28ea6a1c311116a 0x13b43884db98932 0xd926e5c5a10b4a) (w 0x13d43884ddf8112 0x383e0b3877c9bcf 0x782708c2610541 0x2a1a0f0c8ab0d12)) (q (w 0x9841528e0301ce 0x224418888b50556 0x1512701cd65108e 0x6fa709c1ed03ea) (w 0xaac13089271c1e 0xaac13082a501e6 0x6fe7018d65108e 0x6fc0da82610fdd))) (q (q (w 0x6d66b288471c06 0x6fe2d085a51ac1 0x25c26b0c0f9054d 0x30ba701c25b04ba) (w 0x3e42384e0f8e4e 0x385e34385589c2b 0x33a2557c499155d 0xb844914e1985e6)) (q (w 0x2ac0138b0a9c37 0x694081810502fe 0x244a70ec0750346 0x5440d24e1f84c2) (w 0x388e07382a89c43 0x40c70f8e2585e6 0x8a403a83150626 0x37c20dac1b5105e)))) (q (q (q (w 0xc5248ec229123a 0x278c2854e27859a 0x1a1416686e50932 0x1c7c4338847062a) (w 0x247431489c105e6 0x167c2d085a50a0a 0x1d8248ec1b50452 0x128436049c18e96)) (q (w 0x8a451849e38d3a 0x379a714c7151186 0x38ae17985a10b4a 0x38a648e8e29113d) (w 0x1694716c3051491 0xb346e68e089c5f 0x33d26e6c229061a 0x38ba67ac5a105e6))) (q (q (w 0x247648e889f1c52 0x11ca6b0c2f31ac1 0x33224a2c0f9128a 0x211c52882950186) (w 0xb7416989191aea 0x220446186710d36 0x199c207841d0dbe 0x21942cf85a50cb2)) (q (w 0x24744638311116a 0x2cec0f6814b059a 0x211c13086890cd2 0x2a144618a7b05ba) (w 0xc442d185a50b1e 0x75c12a8629105e 0xc3416681b503ba 0x35d648e88c70452))))) (q (q (q (q (w 0xaa4704c2610559 0x38a61798d6101f2 0x387c3f74d759aea 0x35d40db8d61061a) (w 0x22023f7c1b50452 0x19cc33888471bee 0x18a46f24d758cd6 0xbcc6454de5836a)) (q (w 0x6dc5338d431917 0x22fc12b8255012e 0x6d40ee81d71bca 0x1fbc448891d118e) (w 0x1440d78196836b 0x65c02d8cac835f 0x1fbe130866884af 0xc5416d88470d16))) (q (q (w 0x8a42d185a5083a 0x6c40d38558923b 0x5e47038a5294cf 0xc4445a868f036a) (w 0x168c2cf8a669a87 0x350c4484a67836a 0x2714423491d923a 0xb3416d814b0532)) (q (w 0xc340cf80550262 0x20bc1298197026a 0x39c26686f1113e 0x2a1c22a897d14ce) (w 0x15b4455864d0d0e 0x75c1a78a710ad6 0x6d40bc822903ba 0x22d448e88c70d1e)))) (q (q (q (w 0x13bc2354d438622 0x10741c8818b06ca 0xc440da847504ae 0x95e6a1889103ba) (w 0x25fa533c68714cd 0x1c6c24c86f10d06 0xfcc316850f0a1a 0x22fc12887e10816)) (q (w 0x299c4558a4b0bb6 0xe2c2d085a50362 0x5e4114859f0722 0x95c44f868f036a) (w 0x24744638311116a 0x6d40bc82291bf6 0x27e09a809e84af 0x2bf248ec05b06c9))) (q (q (w 0xd3c448497f81ae 0x211c640828c94cf 0xc4c6b282cd05e6 0x69c0d68229062a) (w 0x101c04f41a7836a 0x15412981af04aa 0x65c00481d70716 0xc440da81dd034e)) (q (w 0xb746f4409f913e 0x211c4618df10952 0x3734344868105e6 0x240a583430abe) (w 0x9540cb819f0c52 0x7740eb81b1105e 0x8a42d1859f0716 0x27c33881b502f2)))))) (q (q (q (q (q (w 0x6be12b88810622 0x192c6eb814b04ed 0x12a416e86c51732 0x1a2434088471186) (w 0x220433881af0fd6 0x248a0d7c09f04ae 0x1bc428541b18bbe 0x1d9c3e18bf90bd6)) (q (w 0xc5418982130562 0x9540cf8609029e 0x7740eb81a7105e 0x220411488650b2a) (w 0x1a3c52583c304ae 0x6bc455809f156a 0x6d40bc8311116a 0x69e25489d2813f))) (q (q (w 0x16a40d7c1531761 0x1a6c36141b58cf2 0x776107892283af 0x1d62129c4d5193d) (w 0xc4657182578e5a 0x248a314c14b04e9 0xd924e9c5ad0b56 0xb346984c8180ae)) (q (w 0x350e03983749a63 0x1cc0df8a6706e9 0xe441c587e10816 0x11c4448438b87c2) (w 0x102e01c81728723 0x194a533c0751515 0x31c12e81010162 0x35961bb83330e4e)))) (q (q (q (w 0x150a6e6cdf91121 0x37d2642c547190a 0x96c13b4dd78d0e 0x135c2f286f29bcb) (w 0x37c617987109bd3 0x37de39887850671 0x308a6fdc5891bb1 0x1ad4282871b1c0e)) (q (w 0xd241a783909c3f 0x376445a439186ea 0x1cc08180e70722 0x144c29084070fc2) (w 0x167c2d0863107c2 0x2f4c6b24391813e 0x1dac12180730206 0xc545b187610eba))) (q (q (w 0x14c443285951752 0x1a3416e86c30b6e 0x2bf2289c69b0cda 0x1cb26b2c0d7065e) (w 0x1cc0818a0f17a6 0x1e7432983f904ba 0x2d8c49187650902 0x21942ca8ba9062a)) (q (w 0xb7436185b70a62 0x31cc34d866d0d1a 0x319c16e8a750a26 0x22026ecc68d0a62) (w 0x38be1bb832f1bf2 0x151c1a685b71975 0x2be4250836f0a86 0xaac6fc8881065e))))) (q (q (q (q (w 0x21942ca8e2f00da 0x19b42988c670332 0x1941884af9908e 0xd3c691837500da) (w 0x1a344328af91122 0x56a57cc5310332 0x151c39685b70e9a 0x220419780d50a86)) (q (w 0x4140558bd31bf2 0x14c433688650206 0x2b8a65dc8471156 0x1941b583f91ad2) (w 0x14c46398c6700e6 0xccc6ca4d698d1a 0x29c46b383730bce 0x41465d8891069e))) (q (q (w 0x1a344328d690206 0x300265dc8ab0a62 0x37e61978d698942 0x38be20b84d908a9) (w 0x22ac6ec8cbb15f1 0xe442c4858b116a 0x227c38b88c70332 0x2ac6c84391917e)) (q (w 0xb8402682f7004e 0x6945d48103020a 0x8f418a8a370626 0xf84203873d0fc2) (w 0x32ee03a88650b2a 0x2d8c6ecc72b0f5d 0xc541d181eb0b76 0x1a6c2ca8a750d86)))) (q (q (q (w 0x38c6336868d1752 0xa448c856506e5 0x6840d289710612 0x211c3448b6d0296) (w 0x38c416682dd05c2 0x40c08280ab0186 0x1d443285951752 0x2c2a718c539105e)) (q (w 0x38c42c74e3384ba 0x20bc65d86310ac6 0x22fc04f889f118e 0x2f62718c59f0b42) (w 0x283c18a80490e5a 0x21942ca82dd1422 0x1d408281030156 0xb8c5ec83149c6b))) (q (q (w 0x12c1998e378e5a 0x21942ca873d06ee 0x28da71cc0ab00ea 0x160c3c5817917b2) (w 0x16542d0844b06b2 0x38ee1a488b50b46 0x38f60a782330349 0x38ec4dc84531121)) (q (w 0x1a342ca804b0776 0x18ae3158a2e9c77 0x18ac44880eb1c6d 0xcbc19988810d16) (w 0x38e471d89b30652 0x2ac0618e35108e 0x16545d48103020a 0x22ac71e869b10ca))))))) (q (q (q (q (q (q (w 0x32ec31888b50b0a 0x167c2d088bf013e 0x1e641fc462b80ea 0x20bc718862a8f33) (w 0x227c38b88c70722 0x2b8a1c8c8bf1c3e 0x14c43478bd308a6 0x5fc1ab8ab48c57)) (q (w 0x38c626d83829c3f 0x231c11e8cf50625 0x18cc2038cbb0fc2 0x32ee04f859f0b42) (w 0x127425683c10f21 0x32ec44f850f0a1a 0x12c05580290e4e 0x1d41bb8103020a))) (q (q (w 0xf8443285950e7a 0x27c2cf85a10c66 0x231c2898af89977 0x22d41f084070716) (w 0x20bc2c588ab0b12 0x27c31786331976 0xe2e45f859f0b42 0xf841c58815113d)) (q (w 0x167c2d083910c66 0x22021c5c8bf013e 0xdcc24c840f15da 0xd3c51d8ac9132a) (w 0x1d457a439189aa 0x1d4240ac82f0a27 0xe7c287475185ea 0x38724cac3eb06ee)))) (q (q (q (w 0x21942ca8c2d17b2 0x2f641a98bb495f3 0xb34194831506e6 0x142c24c86e5088e) (w 0x220420e875115f2 0x1a041c88891102a 0x16542d285630b1e 0x30c38988c70b3e)) (q (w 0x265408181050156 0x1c6444f882f00ea 0xe4645f838b1186 0x211c39380491421) (w 0x30bc5bb819d1706 0x165426884d709aa 0x19bc055807510ca 0x2f6460648159156))) (q (q (w 0x26e4350878d0e7e 0x20545be850d07c6 0x22d42c288ab1c7a 0x1a3443285950722) (w 0x4140818713118e 0x227c4178075132a 0x22fc1c588c30e32 0x12c0148e0e8723)) (q (w 0xf8439e83770a1a 0x2ac4ca83910c62 0x227c03a8103020a 0x16843898719118e) (w 0x27c432859f0b2a 0x20bc1c588c3117e 0x414089809c8723 0x1f8403a823d062a))))) (q (q (q (q (w 0x18cc1f0882f080e 0x27c2cf85a10722 0x2d144404815917e 0x126464a8ae51156) (w 0xf8440a889f0a1e 0x169441783910c66 0x22fc04f859f0b42 0x151a1c8c38b1186)) (q (w 0x2ac3938333004e 0x2194081810517a6 0x10ca40ac5310cde 0x1654578832f0192) (w 0x2b8a508c66f10ca 0x2ce43aa80e7187e 0x1c9c5088881083a 0x30bc40a806d00ca))) (q (q (w 0x14c434688650b2a 0x284626a8891099a 0xfac1968bc90a1d 0x1a0c6fa889095cb) (w 0x194c4408ac904b2 0x1a342418b270902 0xdac5714af98a16 0x1e443ac881500ca)) (q (w 0x28442868af90f1a 0x19bc2988c6d15ca 0x1a3446188650b2a 0x224412c8dd6902b) (w 0x19cc16d84d504ee 0xf84423814b0a1a 0x18c40f087eb0ab2 0x1684455858b0d02)))) (q (q (q (w 0x78604f85a30b3e 0x1b403287250ed5 0x37ec45a47eb8486 0x231c0cc81e1102a) (w 0x230c38c889f0e26 0x32cc44841e1917e 0xca4197834f1102 0x1f84039837706ea)) (q (w 0x25b23f0c3e1080e 0x205428688c7099a 0x22d445587e1113e 0x18cc2c4858b07c2) (w 0xe440cc81e10c5e 0x168445f838b1186 0x2ff204fc09f0b3e 0x190c22a41e185ea))) (q (q (w 0x2f94585438b8776 0x4140d583918086 0x19c45d780d1163e 0x1b9424c84c31102) (w 0x1f86432859f0b4a 0xb343f086851225 0x20bc11f889f062a 0x28c446147e1813e)) (q (w 0x27c417823f0fc2 0x205603a81008fc3 0x1b0245fc0d11991 0x1ac3964a11896e) (w 0x1d41bb4af9820a 0x2e0e10781a29673 0x22d25dac3a30a1d 0x27c30b85db14c6)))))) (q (q (q (q (q (w 0x1f8411f809f07e2 0x11ca531c09f105e 0x379a533c0f914ce 0x2f262d085a5060a) (w 0x38ac4634be5918e 0x16842d28df097fb 0x32ee2668a63118e 0x375e34e847f0d81)) (q (w 0xb644c8849b03b9 0x1a0c45588471102 0xac437286810d0a 0x363c24c83e9059a) (w 0x1694285850d062a 0x20bc432859f0b2a 0x1c2a0eec09f0fc2 0x18242d085a50e3e))) (q (q (w 0x1f842828a63118e 0x7760ee82f3013e 0x1f8607480eb0e61 0xc4c65d81dd0625) (w 0x77604f882f047e 0x20be34f82d50d85 0x115445a834908c9 0x1a8420b8a3d1323)) (q (w 0x298e34881dd013e 0x22d42d58d9b1155 0x7d42ed85e11246 0x16542d086190c2e) (w 0x32ee0ee809f10ca 0xe2c16f83ed1245 0x165453183151976 0xbdc348809f10ca)))) (q (q (q (w 0x1c5467a438b85ea 0x227c1c588c719eb 0x23642ed89908717 0x1a440ee809f0df2) (w 0x230c44f838b17ca 0x11941a48d448717 0x176c1be88b50b7e 0x27c30c86171976)) (q (w 0x1d9c3db88c303ba 0xaac4894cbb8b2a 0xe742df4d459ac2 0x22d42ed8aa717d6) (w 0x32ec6a28179031a 0xc5416f87670f6e 0xbdc0ee809f0b2a 0xbcc6e588c705ea))) (q (q (w 0x35162f187609977 0xe2c4488cbb0625 0x37ac14b438b913e 0x379e2d185a51432) (w 0x191c0758d9f0ad1 0x37ae2ed8a3d0516 0x11541e5863d1245 0x11946cd83491156)) (q (w 0xbd45318deb116a 0x27c43285950b42 0x298e34881dd0332 0x26426f8ccf5118e) (w 0x16545be88d91bd6 0x1a440ee8199013e 0x8ec1188df117ca 0xa5a4c8c8c3013e))))) (q (q (q (q (w 0x28a46c14deb8556 0x9d4012804304ba 0x25fc07f81051826 0x27c432859501ae) (w 0x211c53e88810d1a 0x1d8407c84ef1bd6 0x33d44638d7505ea 0x7742ca82f30612)) (q (w 0x28a604f82310476 0x248c6cd89f51155 0x176c2f0860d116a 0x1be45be86470d42) (w 0x16542d0868d0dee 0x8c411d81dd10ca 0x1c540df49f5813e 0x1bdc31d89f4837f))) (q (q (w 0x6fc4638a290d1a 0x28a60f4892293eb 0xe2c4c889f51121 0x298a1c5c8c3113e) (w 0x19b434d82f7134a 0x227c1c58bfd013e 0x26446548be49323 0xd8a4c8c38b113e)) (q (w 0xaac42349f580b2 0x22ac4348d6105ba 0x28f445a818d1b36 0x1a6c04f81dd0b42) (w 0x227c1798dcb118e 0x26461c589911122 0xe2c44f8a7b17c9 0x8ec186438b9322)))) (q (q (q (w 0x327c1c5499185c2 0x1a14423438b813e 0xc5416682d90dca 0x298e2cf85a50476) (w 0x366c1a489e71155 0x27c0ee85a108ca 0x3ac012873088cb 0xe0c07f810501d2)) (q (w 0x21942ca84db09b2 0x37b24f3c39f0716 0x3444f388c70e2a 0x36224f3c8c3113e) (w 0xc4c16f82d10462 0x27c4328595061e 0x1c225f2c2f30716 0x2ff62d085a50e2a))) (q (q (w 0x6ac1cf8be513cd 0x2ff446380d1125a 0xe2c26688c3113e 0x2f961d1861293cf) (w 0xc5411d8d890736 0x165437882f705ea 0x33d61c5809f10ca 0x1c9c631c0eb18c5)) (q (w 0x16546db80d3018e 0x1a0c37282cd10ca 0x35862d284c30b3e 0xaac1308dc71bcd) (w 0x8ec3b08d61108e 0xbcc17b82f5062a 0x231c0ee809f0b2a 0xb341c584cd17fa)))))))))) (q (w 0x130c2cf86830dca 0xcb41b74bfd8b4a 0xb345fe830e9ac3 0x220426186830dca) (w 0x230c2cf85a513ce 0x9e7913e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(15,270230272635641861),(22,62871669684270893737582734),(26,125355601207437),(41,999917878961578119),(79,1925232),(142,81001424457396277244805136),(156,19275956037725488262696618093675855876),(157,4686004472810408910927),(158,77078245444430635421286422),(159,9261364524271848161428),(160,1071984270167023791),(173,10773132750418941878276),(174,10773348923201055662084),(175,10773348927599370608644),(185,810742502202318980),(186,1049447026616762533),(187,1026919682362613892),(192,1324083581899038726),(193,1324114368224616454),(194,1324114368627269638),(199,8560329705974398263431),(203,1035923583082487942),(206,1026920227353051177),(211,68725986992181),(213,50583374045204),(215,4280131070491999248425),(216,18777597050402363529304283675741339692),(218,4612194981816908029993),(223,1148557008972816599),(225,8389320789),(227,101166815166614),(231,1806001728584532012),(235,572025879938302012),(238,1925288),(240,69826908110907),(251,77077913385045456638517384),(270,101167217893526),(284,4026900497),(297,69826572460119),(299,1328598175166021636),(303,1819486138784964626),(314,32988905898004),(318,9445872508951536042172),(325,572017632124526614),(326,846777897163456660),(331,104465954152598),(345,1777731),(353,68727664967788),(355,1099002567986733211),(356,4612235521361185251373),(382,9335097462319832539309),(392,2393579378500255320350705835884548),(395,80273342496835),(400,887298196832829572),(401,896305396087570564),(402,950348591616016516),(403,124804368744580),(410,2353021987840693798823959604543492),(411,55531511914501),(412,11953940565911115702276),(417,116561924366468),(418,125358017388676),(419,125358554259588),(428,12027736550504854511622),(433,117661570228358),(434,126457663250566),(440,132506252353603),(445,125906229469332),(448,68916630846242718391238756),(449,15053020595190753755202),(451,923326993851793540),(453,1925214),(454,932334193106534532),(456,287229897581282183179411726340),(457,986377388634980484),(458,119860593524899),(482,38387453479846891496267846),(484,101167016362047),(485,69826572378191),(488,633902378027517763353822347440),(495,981902380337037398),(507,9335178535351878426641),(517,810742502202318997),(525,14647120165776485146642),(531,981902380739747986),(538,50583239688212),(542,604181540181999570305777287332),(544,990910679573102740),(548,633901773527669425848832401556),(555,51682885550102),(558,1153060608667254972),(562,129208119205973),(564,14966907031),(625,12913288357382778961998),(649,696361),(661,55528894382125),(665,213861857525859),(667,15436906723),(669,302093037177446991626880196658),(671,36876591452319023630884923),(685,1062977070777794724),(688,1071984270166614182),(699,5071206587893929989214439466221718),(710,101166815191190),(732,13429788193594314358860),(733,13429734148748914294828),(734,13429788193594314162220),(735,13429788191944442740780),(746,1080994217999302828),(747,1135039063399170220),(756,13503521126143398363182),(757,13503584177088541343790),(758,13503584176538181550126),(769,1080995317645164718),(770,1144046262788145326),(771,1144045712428351662),(788,90713736257556),(789,88859848225870223514075159),(798,62129185644621),(799,3318039),(801,572019281391935567),(856,9408911456361728229526),(857,1144052860663316666),(859,309520677154868823049275588645),(861,138553499295951),(881,522464290046173237),(883,56631157776406),(885,1098981675319500948),(892,69826371108926),(893,55530034888709),(894,77682892848727232232439986),(896,2150185499406392676243147325759494),(912,1751936540138848260),(913,522470888793849876),(914,1769950938648330244),(915,1787965337157812228),(916,68727664713781),(917,1751958533056086060),(918,1823994134176776196),(919,139104663273524),(920,1842008532686258180),(921,7748447747163028619411),(924,3350797),(926,5369282601),(927,21103766325432849875462237062840041516),(928,69827176415294),(929,311992929939435873002104389698),(933,3252517),(935,3350821),(936,1040443),(938,3252519),(939,3285287),(941,3350823),(942,1769972931565568044),(943,1787960941393371154),(944,1783483730447679532),(945,1801471740275482642),(946,1819512527466643500),(947,1842030525603495980),(950,18610368442077862137924355328336510980),(951,631416522428970904949583790150),(952,14352044320389790793794),(953,14499618272979467206722),(954,14794766178158820032578),(955,981901280825409620),(957,3350847),(958,129202415255684),(960,3252549),(961,3318085),(963,563013731606028348),(964,3252551),(965,3318087),(966,14942340130748496445506),(967,224307217989731),(968,14610298737421724516418),(969,222108194734179),(970,3187055),(971,3219821),(972,2271892347914856037619194541916176),(974,3318097),(975,1148557009375518910),(978,80273342496875),(980,756685010740740136),(981,1026900988382969956),(982,954843394345042004),(984,1134987379439861884),(988,1143994578694602878),(991,1080944183911415920),(994,963850593599782998),(995,1035908187637710950),(996,1008886589873487968),(997,8634116662475946819734),(1000,69823657410009289765077124),(1001,810728206269186100),(1008,1842020080779714564),(1011,1040449722765156487),(1013,2271793298505211346592742542278665),(1015,1126034062429536437),(1016,9445872508950864920789),(1018,96113661366432238636785710),(1019,59928753053766),(1021,1153061708312854623),(1023,4949452701291341344350569797271588),(1025,1153061705090981983),(1027,130306356584580),(1029,1130525566757953686),(1031,522471986157617172),(1032,572025879535558743),(1034,2751643668),(1036,436900847076040773),(1040,486444288650321940),(1047,563013732343963701),(1052,1148557009375109293),(1064,4949474988140540958171541778694204),(1066,486444289657053225),(1068,454900949786730537),(1070,69825297104947),(1072,19275956037725488262696618095085256710),(1075,434224),(1076,563017031214735420),(1078,1044962122311188649),(1080,633901773564567414846562664617),(1082,77380144857964065217847501),(1119,63778050498645),(1127,531481387187494994),(1128,5704687638),(1129,572025880072405054),(1130,531476438915391510),(1131,4612208495363965493316),(1132,69825297276990),(1133,572024230469492798),(1134,77380587633871627382128813),(1135,633901773896676373164203933900),(1136,51682885394454),(1137,9445881522748330311893),(1138,131406002446470),(1139,572025879938170940),(1140,63775701377074),(1141,70126220951341722831732870),(1142,679989),(1143,14631198875),(1144,8744567407048492089396),(1145,531485236082286662),(1146,5192841602931646757680385245216808),(1147,12950091770787864870978),(1148,9408979022454189686972),(1149,9408979012007419617453),(1150,140200081932438),(1151,55531041751060),(1152,140200082030742),(1153,9335137996365948010692),(1154,572025880072536158),(1155,1013428677844287638),(1156,131399223705680),(1157,4686004479957704302662),(1158,6510256196),(1159,572025880072536126),(1160,9445881522748867313852),(1161,15772057661),(1162,1144046262788145329),(1163,9408979022453115945148),(1164,69827377872958),(1165,70126220951341720818466950),(1166,126457663250599),(1167,626473226744986180251500019760),(1168,1148555906038276244),(1169,262470492037476332793191841836),(1170,9408924976506190790818),(1171,968375086901174407),(1172,9002970478057333629075),(1173,9445872513900343959613),(1174,47834460618772),(1175,522473086676000804),(1176,5192923329947815094563755007525026),(1177,14966071376),(1178,1071984270166769833),(1179,855785096015585430),(1180,1148546560659128482),(1181,604181237950540163048856125588),(1182,522474188402360356),(1183,1153060607592603709),(1184,572022030372397118),(1185,77380587593335931865440464),(1186,999917328065298598),(1187,9335052421375286984858),(1188,77380587521269540660576461),(1189,522464290582978580),(1190,1144045712428294318),(1191,1153060608667254963),(1192,69826572509251),(1193,572019281996062790),(1194,77380587593332631719485609),(1195,4686004471161141313558),(1196,12349366422),(1197,1450044),(1198,7583793169),(1199,954842291477291049),(1200,9003029041897000100018),(1201,563013728652902436),(1202,522463190534496276),(1203,13540387581146570522690),(1204,2271904730338006202848682145497134),(1205,21103766337815877488550785764095967295),(1206,1153061709319880926),(1207,1315888263552598458348155313837068493636288516),(1208,2150190453584585897409895756611588),(1209,5111771407403575510474127448834244),(1210,9335106447525834768546),(1211,47834460635158),(1212,68727664967772),(1213,4612208498113348337700),(1214,572010484829143110),(1215,46733808074805),(1216,7674633757517434462344),(1217,522476937181552708),(1218,486444291267928132),(1219,73753108901480723838582932),(1220,1126034062429536443),(1221,15053034108739421585474),(1222,1099002568590942395),(1223,9003074085041039228997),(1224,68727060545581),(1225,77077654905419305472770198),(1226,6510190600),(1227,572025879938302044),(1228,9335151503865624019122),(1229,53332018872373),(1230,604186074354943536044875022504),(1231,7584096348),(1232,9445818464106941382829),(1233,1148555905367113890),(1234,563017031416160301),(1235,1237000),(1236,55531511914578),(1237,14026547292),(1238,4280059002999135305748),(1239,9445818460804647608401),(1240,4021845109566949605384),(1241,4698177577),(1242,1026919676791791668),(1243,563000536660877332),(1244,2576168112700792003370089796190252),(1245,8892402627796626964589),(1246,1237012),(1247,4612235521359776161861),(1248,1319612968828518444),(1249,81919790981188),(1250,1098981675520925860),(1251,38387748726837310703419442),(1252,8634116660276118233255),(1253,860257356004376686),(1254,62128917102600),(1255,62128917102633),(1256,9003056068993059692581),(1257,2292182188181463838263381710028846),(1258,9408938480159858057363),(1259,7584096323),(1260,4612208495363965493268),(1261,563009333827764284),(1262,68725651431484),(1263,7584096341),(1264,1080956276055875593),(1265,563013732344225877),(1266,55531042111558),(1267,129200938549335),(1268,1122324),(1269,508962286787174438),(1270,4280027468455894876180),(1271,9002839869819446468756),(1272,11275468809),(1273,9335097462319832473764),(1274,117661570228375),(1275,4280081520999218651204),(1276,6510329941),(1277,7342659923133277651031),(1278,1220630),(1279,1237141),(1280,1153061709319880894),(1281,130304812990644),(1282,163845),(1283,8560320698775009263749),(1284,16846266557),(1285,563017031214735452),(1286,140204511707358),(1287,3556835333),(1288,563017031416119381),(1289,563013730800468021),(1290,104465953898547),(1291,9371909852130196578344),(1292,1126034062429560979),(1293,140203706269883),(1294,53332153114677),(1295,999917878962200726),(1296,311992929939422362203222278210),(1297,680108420758126662),(1298,4026867729),(1299,76171329507118304313360532),(1300,2150158270771006118243477641109550),(1301,9003056068993060806820),(1302,130299712094256),(1303,9002984003701568995476),(1304,1024048),(1305,522476937181290532),(1306,15302557813),(1307,3221561382),(1308,495452589698629654),(1309,69825498677335),(1310,572024230469492830),(1311,68725181661204),(1312,631419243840446821342454792354),(1313,623995531322313148934646833285),(1314,8302007728900404797638),(1315,118761685827731),(1316,1153061709118447806),(1317,531485236082286630),(1318,109413756452999),(1319,1144046262788087982),(1320,314470321470415540720478142508),(1321,531481387187494950),(1322,77380587593332632860598448),(1323,69521019982594984262156422),(1324,1139534415213011092),(1325,554007632735428678),(1326,9445746394417134698656),(1327,77380144799408473029337248),(1328,19275854704914700384683229046326542372),(1329,1139539913105874989),(1330,1040455769877504071),(1331,999917328869752873),(1332,7583858705),(1333,1071953480082833553),(1334,127005942497455),(1335,14966202465),(1336,56631627538470),(1337,1076425189040603206),(1338,69827377725500),(1339,4353895519990527082518),(1340,1076430138118160478),(1341,69827377741886),(1342,1013431976379195542),(1343,1139510222869659781),(1344,9445872508951535780027),(1345,16913170549),(1346,9445872513900143747260),(1347,56630687973398),(1348,1044962122310688903),(1349,13355319304),(1350,51682885672982),(1351,572025879736934494),(1352,1022420481855627428),(1353,1085494519158849702),(1354,1040432680938946695),(1355,8191210148874247389329),(1356,8449437547608159715461),(1357,131403989008559),(1358,633902378470221580884275273890),(1359,626473528607488225424522363030),(1360,9408852906269715611798),(1361,101166211055679),(1362,101165136601127),(1363,572019282331623472),(1364,1148555358832672879),(1365,131951059410985),(1366,9003029036947452944562),(1367,14832099453),(1368,1026939476591943827),(1369,77077654905420954740211862),(1370,56631627399206),(1371,56630687858696),(1372,62870636653088117823225992),(1373,37480722203630075017445425),(1374,1071984270167023814),(1375,633902378470266645470804451428),(1376,138553900974141),(1377,77380587570812985120686244),(1378,77380661348778229326250146),(1379,1135032458745126981),(1380,56631157776466),(1381,463926291520200745),(1382,1035926876180766772),(1383,119990241451739539201769476),(1384,8855473082259450224692),(1385,1144039658134085701),(1386,7583809553),(1387,7859141737249454235781),(1388,563017030409003053),(1389,16913301621),(1390,77380144799411771899838671),(1391,15302295669),(1392,631425893449098665299034153170),(1393,88860401637201282181955590),(1394,522473088689643597),(1395,1148550411634622633),(1396,1148550411634647209),(1397,454896551270432809),(1398,9003002017000365129797),(1399,9002857885867424759941),(1400,262468981064678267941168398340),(1401,62128917086216),(1402,696328),(1403,62128917225549),(1404,14942159959821473955846),(1405,1080994217999302821),(1406,382843355748802580),(1407,1153061709319749822),(1408,335892),(1409,123314603042287727034376258),(1410,314472437570309799925858689074),(1411,1130522268155822230),(1412,65541),(1413,3173137230899041058820),(1414,76473782561643820831481904),(1415,7583793193),(1416,7584178224),(1417,68726255427661),(1418,7933045805483725848723),(1419,968371786755506323),(1420,63778184667218),(1421,127008962560169),(1422,387345855059140616),(1423,696342),(1424,307042076661112988414421516332),(1425,522470889196527684),(1426,8523620443),(1427,69825498669141),(1428,633901773675243358091503108163),(1429,1080994217999442092),(1430,60480052543558),(1431,335877),(1432,9445872510600199241915),(1433,108313439215748),(1434,4649056922773817245740),(1435,393261),(1436,5369266217),(1437,3221561380),(1438,11073355817),(1439,77380587633871627382005948),(1440,222655533981702),(1441,34155881006742070077235208),(1442,55531042111529),(1443,1144034165945630846),(1444,62871706577752443080212613),(1445,7584178256),(1446,55531042119757),(1447,508966137896763471),(1448,335894),(1449,9371914346387263750270),(1450,563012082607079492),(1451,68725986992208),(1452,138546250604604),(1453,572025879736918076),(1454,68727262240860),(1455,68727262117947),(1456,4353940564784772931625),(1457,572024230804594735),(1458,531481387455995983),(1459,572022030170726447),(1460,5192893616968061177324143782051902),(1461,1220616),(1462,1098981675319459988),(1463,68727262117933),(1464,5704589329),(1465,140754603188446),(1466,140204713058526),(1467,307042983687519092713074475052),(1468,69827377520690),(1469,1148548762098712766),(1470,8523595835),(1471,90712461066248),(1472,604185167070210948325298184340),(1473,283753167957860360),(1474,77078356138430074877026466),(1475,1085494515601891473),(1476,1148557009375576286),(1477,184668476852469765),(1478,548905),(1479,9445872513900345000045),(1480,63778855886884),(1481,631425288986193351135894478960),(1482,1148557009375445182),(1483,77078319285472674971369662),(1484,4612208489316181639228),(1485,32038858743756181790359570),(1486,1139542110049312935),(1487,1148557009174118590),(1488,1135025313731870844),(1489,1098981675319328805),(1490,5192923331761462141452026243301538),(1491,68726255394893),(1492,8523849787),(1493,531481387455406087),(1494,531481387656945711),(1495,5704589317),(1496,522476937315917860),(1497,59380540940324),(1498,59929893929037),(1499,77380661380308928101482672),(1500,522476937315917892),(1501,2751774756),(1502,119687567288490562035482690),(1503,1153061709319880879),(1504,572024230804987983),(1505,262470492037476332790708486148),(1506,118210252128422),(1507,77380587498732848476881044),(1508,17114685665),(1509,134702322122836),(1510,307042983687456031321362907180),(1511,69826908086366),(1512,531481387656732679),(1513,56631627014151),(1514,9003002018100078477460),(1515,68725181653069),(1516,1819512527466668073),(1517,53331616120840),(1518,108312969494662),(1519,6510116881),(1520,68726255132717),(1521,55528558764037),(1522,508967237274173517),(1523,1026940575633997924),(1524,1220649),(1525,60480052568102),(1526,76170185763930494244798588),(1527,73751411787496994084560904),(1528,1040435979473830023),(1529,860257356004376670),(1530,972895727079120967),(1531,999917329072046230),(1532,123314344747336099095494722),(1533,63778855886916),(1535,9445881522748665897167),(1536,522468140417458244),(1537,9408979020803512697013),(1538,8634058124478226407589),(1539,2271899778577775274351287710793772),(1540,15053047628335000698926),(1541,68725987065941),(1542,8523218991),(1543,1085495069049110703),(1544,123314344765348847867699266),(1545,32988906012692),(1546,4280099517803394138117),(1547,56627600588807),(1548,6510313551),(1549,77380661434353222537281698),(1550,1148557009174143198),(1551,13221019656),(1552,77077913344508114605703313),(1553,8389402718),(1554,8634103167071704154309),(1555,4949487368146208612756414021615764),(1556,77380661380303426784952482),(1557,68727664967777),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1560,1004420928631717972),(1561,140202162454706),(1562,101167016362023),(1563,14831853662),(1564,9408965499558397796542),(1565,1080987069898653895),(1566,1098981675520925859),(1567,999917328870326343),(1568,999917328869679127),(1569,70126220933327874010955926),(1570,1080983771162443888),(1571,7859209291242790887558),(1572,563013732344234075),(1573,8389001261),(1574,972895731106570438),(1575,69521167678161807784345734),(1576,1144052860663341242),(1577,959366236768223379),(1578,140202162454709),(1579,9445881522748665798861),(1580,1153061709118578863),(1581,1144046262788169902),(1582,6510207044),(1583,1026922432013565992),(1584,15089670863666976956420),(1585,712711),(1586,531481387657052207),(1587,68726255534157),(1588,130307430326404),(1589,1139534415481462938),(1590,531481387456012367),(1591,2990405),(1592,8560081976655523119113),(1593,531481387455881295),(1594,13355319364),(1595,77380661434355422365843618),(1596,5436383252),(1597,14462814868921438027822),(1598,5192923331761572821935160869372066),(1599,855785096216961193),(1600,126457663250575),(1601,1148538315999994054),(1602,722992045518114597826852093956),(1603,563017031416119349),(1604,131407277514886),(1605,101166210342935),(1606,122604070322238),(1607,76473782561672966145056988),(1608,1004367593928802374),(1609,9335065929974743072916),(1610,9445872513900143747292),(1611,6789217039383924539477),(1612,55531042029576),(1613,1044961020786016365),(1614,131404995559591),(1615,7584096350),(1616,531486885349703759),(1617,14966071381),(1618,73753367372096930460377261),(1619,9003074085041173471396),(1620,572025878461734974),(1621,92369111253032),(1622,972895731307823239),(1623,311992929976338370547801489474),(1624,7859128219301800099880),(1625,1139534415213011140),(1626,307042983687519092713074475045),(1627,2393586804932303177377161226502148),(1628,10810269458237556883522),(1629,8670983142765469622320),(1630,9224471041622993944754),(1631,1035925232349929606),(1632,9445872506202488479932),(1633,4280131069391414001684),(1634,53332488708183),(1635,68725987041367),(1636,522469789684899860),(1637,1076465322825850998),(1638,5704802357),(1639,1153060606586691772),(1640,9003002018649834406021),(1641,434198),(1642,9445881516150320775343),(1643,8818543570815791923350),(1644,47834460618805),(1645,5704687666),(1646,9335133469123128721429),(1647,7248584771),(1648,121510263562405),(1649,76473450434700800018350225),(1650,9445881521099398504670),(1651,69825498636355),(1652,1024062),(1653,5839020054),(1654,9445881516150522241214),(1655,4612235521359775965229),(1656,548872),(1657,1376323),(1658,8670541722929294991420),(1659,1153061708514320574),(1660,68727261798450),(1661,9335065929974743187604),(1662,77380587633871627650441309),(1663,972895731106570390),(1664,9002984002601856114836),(1665,999917878962176135),(1666,8191327264457945694343),(1667,72846340682231216505757705),(1668,76473561187228334476247204),(1669,604184865318429938479590047876),(1670,9445746396616225063007),(1671,9445746396616224137297),(1672,180241),(1673,8560068465856640852101),(1674,8191322758109539254407),(1675,73752924623204367514050724),(1676,572025879736934462),(1677,77380144857966262831538351),(1678,9003056070092773687460),(1679,64877025083411),(1680,9408852908469007302810),(1681,6912925715),(1682,9445881507353825247377),(1683,7584202769),(1684,1135039063399170237),(1685,999919528296767623),(1686,62129789599785),(1687,4612208486565254938669),(1688,12684009522),(1689,131957436235919),(1690,77380144848956864486310063),(1691,128108541542441),(1692,69521425955105635693084806),(1693,999919528296767638),(1694,563013732344234037),(1695,507957),(1696,8560329682881567031432),(1697,5369282577),(1698,119688342123810798424244268),(1699,140199679279254),(1700,140201893871766),(1701,9335137994716412084412),(1702,531485236082262103),(1703,1148557009375502556),(1704,13503584177088541343783),(1705,9335065929974743187652),(1706,1148557009039925461),(1707,1040432680939102358),(1708,563005483322351657),(1709,51682885648454),(1710,1031425481885646996),(1711,1153061709319487599),(1712,55530706542662),(1713,1787985130246430726),(1714,55531041947701),(1715,531485236082286679),(1716,563013731203326020),(1717,9408979022453182972082),(1718,1026938924687958057),(1719,9445872508950931742893),(1720,1324083581899038729),(1721,531476438915366931),(1723,13503584176538181550119),(1724,10773348927599706152964),(1725,170160459558590301192717897321488241033222),(1726,9408852905719624155286),(1727,62127776063527),(1728,2515298598550835422096582739853378),(1730,563017031415988269),(1731,572022031244812375),(1732,2576128491667288936085707345477676),(1733,140204712927454),(1734,1022438075987951764),(1735,6510329933),(1736,262463237744553761983627837444),(1737,19948973304261589440970756),(1738,19608202268672881920623616176022528004),(1739,531481387455528967),(1740,172882053839365383047538598449724981919748),(1741,130857387729065),(1742,1319590975911280644),(1743,32038674249289998237229062),(1744,62129789739056),(1745,1008926177124515936),(1746,262470492037476332790507159556),(1747,122060287959187),(1748,17047535735),(1749,14161494171),(1750,549710667369995814319500083332),(1751,8707908163811694452869),(1752,4686022498755535536207),(1753,69824827506767),(1754,12685050031),(1755,262469584900317699310814085140),(1756,121504558489687),(1757,1098981675319500964),(1758,119687567288493311217205314),(1759,572010485097619518),(1760,13503521126143398363185),(1761,77078245444454833737531554),(1762,2150158272886700103058918511525892),(1763,959366238378991749),(1764,50583239688245),(1765,1148547112696996030),(1766,129206911934550),(1767,50583374045237),(1768,1071983720075411495),(1769,9445791415012325826645),(1770,9335065929974877429893),(1771,563013732344258651),(1772,1643872141999194156),(1773,8892402627248280846502),(1774,11207573545),(1775,1035941177348726927),(1776,73753145812984920309907590),(1777,71939609680763667063554182),(1778,522450546083668004),(1780,4686022498754864357455),(1781,104465752727702),(1783,56631157776469),(1785,20771479616327491572077834781940203566),(1786,1099007516124815538),(1787,247613398103503846055725809668),(1788,563013731874463829),(1790,8191327264456402321558),(1791,269899643983874462136911577092),(1792,589329282504707858800415850583),(1793,2150190453584401461496005454520324),(1794,140204511707231),(1795,17114685535),(1796,12416606376),(1797,262471398990104467993576652804),(1798,6778691637),(1800,104465954152614),(1801,522473088689348653),(1802,122060287959238),(1803,8707908163813708046500),(1804,1564797),(1805,2535563670948496279326199804018734),(1807,463926292795170823),(1808,238717171281231877),(1809,104465551376407),(1810,97867675459607),(1811,1548336),(1812,118208775635007),(1814,140754603163873),(1815,572022029969711174),(1816,1010197459362780703868869771330),(1817,25994340330651076257693700),(1822,55528357437448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e25fec2310ec9 0x211c57e82750056 0xbdc6f583090476 0x21942ca82f31976) (w 0x6fc46381dd013e 0x6fe46180d10ce2 0xaac13089271bc1 0xc3c16689130d0a)) (q (w 0x10c07381dd037e 0x230c06880ff020a 0x6fe44f89e71122 0x37546d38d030ef9) (w 0x6fc4408475083a 0xe2c26689e71122 0x231a0dfc89f1186 0x2c62489c4d51c0e))) (q (q (w 0x1a141308669081e 0x168e33885a30b4a 0xb3411886e30ec9 0x374c5318617185a) (w 0x165424c8507094e 0x1c74338838b10ca 0x141404f86090dd2 0xfbc0158af093cf)) (q (w 0x143c2188435135a 0x165426b85db13ce 0x119445a867110ca 0x3fc08280430716) (w 0x27c2d1884701ae 0x1656253850e88cb 0x16942328a0d118d 0x230c1c584cd0b42)))) (q (q (q (w 0x12bc2874465837e 0xe2a432c3ef0b47 0x267a4f3c1bf1226 0x2bf63728a638932) (w 0x119444089e71b99 0xe2c489889093cf 0x9646988afc9227 0x27c2cf85a51bea)) (q (w 0x279c42389130d06 0x230c0df84651102 0x119644881c3037f 0xb34455814b12f5) (w 0x984375837b0526 0x6fc33681dd0556 0xbcc187459f813e 0xb8c0c582a71157))) (q (q (w 0x37c07f877d01ce 0x9842cf8dc70186 0x1a2c0df81dd0556 0x119623288471102) (w 0x16bc360839b0c25 0x6fc67a8a748b3f 0x1df438888c68efb 0x169416e830f05e6)) (q (w 0x22441c584cd0b42 0x3462232c465037e 0x37ac46388b505e6 0x98407c8bc91aae) (w 0x6fc0ee809f0556 0xdba0eec465113e 0xca42d0c3bd0782 0x1df607c8a7c8b4b))))) (q (q (q (q (w 0x1a6c0ee8729108d 0x13343be41dd837e 0x774440889f0716 0x38646e541dd88ca) (w 0x227c23281dd118e 0x12c44cf41dd837e 0x27e04f81bf03ba 0x6fe17b82f50ec9)) (q (w 0x7762ed8a5b11b5 0xe2e0bc8aa311b5 0x119613a814d10c1 0x284a394c1790ad9) (w 0x236456448478ce6 0x224632385689103 0x248a44fc5db147a 0xbcc3fd48b5893a))) (q (q (w 0x83c10985688ff7 0x231e0cd82769187 0x266a489c2cd061d 0x1d924bdccdb0ca2) (w 0x4024f3c78d029e 0x185a509c06301d6 0x6fa551c3c7077a 0x362a57ec31505be)) (q (w 0x1c5457f4b1989ea 0x1cc41ab845a9793 0x11fc6004cbb8fc2 0x7343b1865299eb) (w 0x13645be41cd8b3a 0x120c32947638706 0x11541e189049a63 0xad43294d7589b6)))) (q (q (q (w 0x362e19784329b07 0x30826d3c6710822 0x1c5c3874c2189ea 0x373627a8dcb860a) (w 0xc143cf4dd38bde 0x7362cd81cc9bc3 0x369a6f3c47f1785 0x16dc3614da781a2)) (q (w 0x362e3388d8a9bdb 0x6840d282090309 0x3fc3f08bf89be3 0x1044338843109a6) (w 0x37ee02681a09beb 0x97a6c3c6911b0d 0x37c4329815f0392 0x32dc3a9874d0906))) (q (q (w 0x1cb43c780750696 0x3ac07487e10e4a 0x7341cf84550636 0xc6c07580e9000e) (w 0x9846a3448388aa 0x1a7c3614e07919a 0x38760e281849c1f 0x9b46f783310905)) (q (w 0x10c42198691151a 0x369c06884110ce2 0x1cf41de83828907 0xc643f08007039a) (w 0x1a44198845301d2 0x284c2418cc904da 0x19c42188433073e 0x184c45e41cd8822)))))) (q (q (q (q (q (w 0x7360e688148907 0x68a509c3990a1d 0x24243884da7847e 0x6846bc81a29bdf) (w 0x73606881cc9c57 0x1a4422a83690209 0x10443388e358866 0x116c1b481009c6f)) (q (w 0x37d401281049c73 0x37d633884110866 0x2c643f08e311069 0x28fc0828833004a) (w 0x332471c8df5104e 0x20b440f86911c6e 0x19c42188433073e 0x10ca0e6c1cd0822))) (q (q (w 0x732718c4111c72 0x2bf418941cd81a2 0x2c644264afd97b2 0x9d271bc84b107e) (w 0x1cb412f4e3985b6 0x1c8e33887229c77 0xc6c3f0834b0705 0xb640ab82749c7f)) (q (w 0x96416e8c129c83 0x390e58c89011066 0x38d271fc4a31c7d 0x1044338881d01ae) (w 0x283a71ac513039a 0x136c1c187e1004a 0x38c40738e43106a 0x20b440f8691055a)))) (q (q (q (w 0x10442188433073e 0x35c71a8cc9104e 0x19c40e68513103a 0x144c0e6881d143a) (w 0x28761708dec839b 0x383a5dfc5fd177d 0xd2c6d24ded85a6 0x8fc5884e358662)) (q (w 0x358e6b187609c87 0x15fa54fc09f153d 0x2fcc1514e45832a 0x3647054e478d32) (w 0x2e2e0108b8a81b3 0x382e01080270349 0x39262ce859b0ca5 0x392e2cb89971181))) (q (q (w 0x39360a682d904e9 0x157a727c6a10705 0x22402e4e518b9e 0x1a8c15886f69ca7) (w 0x16142f78abc9cab 0x226458c88b09caf 0x1e4e3c687929cb3 0x8de11b822d0ec1)) (q (w 0x396e25984a10f21 0x2cda6f2c2d51bc9 0x206422a4b378466 0x10443488671085e) (w 0x204c2e78c1a9033 0x1a043538c950dba 0x1c4c4504c1b813e 0x18a45614e5d8e2a))))) (q (q (q (q (w 0x18a62e0827d059a 0x38d272fc04306e9 0x37ea71ac32b06a2 0x10c0d04dfb808e) (w 0x37ee6fd845b0092 0xa82730cb731149 0x376a731c147028a 0xdca6edc5350bde)) (q (w 0x2122732c35100ce 0x692733c83f0e32 0x1e0c3a64e6983e2 0x39b604081169cd7) (w 0x362737c65d0aad 0x376c45e40cb8196 0x39ce2fe8c1c9ce3 0x212273ac5850aad))) (q (q (w 0x210442688431bb6 0x231473888b29cef 0x173c0b94e719152 0x39ee11f86189cf3) (w 0x39d273ec115061d 0x21243408e758a6a 0x23c6420884311e2 0x1f2a0f1c09f03c5)) (q (w 0x27c4c347cb813e 0x25ce04f8972930f 0x25d249cc09f1271 0x27c5624975813e) (w 0x2a7604f8a9c958b 0x264a559c09f1565 0x27c0fb4993813e 0x3e04f800e83ef)))) (q (q (q (w 0x52498c09f1261 0x27c00c4015813e 0x2e1604f8b848033 0x309a5d2c09f1749) (w 0x27c6124c27813e 0x31f604f8c7c984b 0x301263bc09f18ed 0x27c6e14c05813e)) (q (w 0x27e04f89c89b87 0x184c30c820d0bd9 0x39fe5ae88c09393 0x2022740c1f102bd) (w 0x201440d88131bb6 0x8b430c4e83828a 0x1f4a742c6130bda 0x3d41534e87801e))) (q (q (w 0x3a2e71d86529d13 0x1f1a065c0cb0865 0x3a360078019002a 0x116a747c3050541) (w 0x547434e918692 0x17142ac4e878032 0x3a562c58e9382ca 0x156a0d5c0d10355)) (q (w 0x3a5e2c581650b8a 0x1382428c2cd10a1 0x1ea274cc37906fa 0x335274dc00f0032) (w 0x33564ba8307860e 0x116a5d5cbab15c5 0x1f840818731008e 0x3a7634884110192))))))) (q (q (q (q (q (q (w 0x73274fc64b04ed 0xe641c14ea18556 0x34762c38d1c9d47 0x3a9616782d90ec9) (w 0x20fa753c0ef0f55 0x1e9c74c4ea981ae 0x3ab674f86c49d57 0xa4a757c20712e9)) (q (w 0x248a758c1470286 0x35474e4eb385b2 0x1c4c66a8c029d3b 0x3ad625581aa99ab) (w 0x347275bc2d3061d 0x31fa75cc68902d2 0x39c4804c7f9272 0x98406880ff1d77))) (q (q (w 0x3447184ebd9d42 0x3afe23f8cae9c63 0x40a6face9d1be9 0x3afc0d5406180c2) (w 0xd2458d8acc9d3b 0x3b0e0e18e369d83 0x78a75ecebd1d6a 0x36da762c247049a)) (q (w 0x397416d88670462 0x228c42b84cd1cc2 0x3af41368eb51d52 0x8bc4334db78386) (w 0x45c0f781390102 0x1c9c39b87450212 0xb6c37182750056 0xf0422d80eb01d2)))) (q (q (q (w 0x10446668433195e 0x141423f86910ce2 0x12d475e80db1b6e 0x2c64419422f8356) (w 0x1a240b48dba8dc7 0xc0417d81e29b6f 0x3aa62988ae29cc3 0x2fe275acb1b1175)) (q (w 0x36da5fcc4d31bea 0x15b445881811d5e 0x1c9445d87530c56 0x3ac07480251aae) (w 0x4141e083c701ce 0x34474e843301fe 0x10441308ea1096a 0x144c41a86910ce2))) (q (q (w 0x2fe40e188cd1036 0x70e0d5822f10e6 0xc2c0f780990101 0xaa408482f3022e) (w 0x1c9c0c687370e8a 0x9d42b380251176 0x964327825b020a 0x3ac0748cdb05b6)) (q (w 0xf041e3845b01ce 0x35c219839f1d3a 0x10445fc81c3109a 0x6ac23f86910ce2) (w 0x8bc4398513106a 0x20425588188103 0x6ae0fe845c8133 0x70e34289750dc1))))) (q (q (q (q (w 0x2a3407382611201 0x63456641ef8102 0x2a34073845511fa 0x204348841103de) (w 0x3a8476141cd839a 0x1f4a04cc099039a 0x140c6d141cd84d2 0x38d406541ef89f6)) (q (w 0x128c33884110696 0x228472e8c948197 0x35c04c422f8d4e 0x10c407480ca8617) (w 0x12c66686710616 0x2a34208869108aa 0x18ba04cc0810132 0x32e2c485ef049a))) (q (q (w 0x25ba185c0151d35 0xe7c2518105004a 0x22ec06884330862 0x213475082611aae) (w 0x20d434886710822 0x39c04c88730a26 0x128e0408a8d01d6 0xd241a78eb515a5)) (q (w 0x115425180d70866 0x20434886710822 0x20604c8513106a 0xc4a04cc2611aad) (w 0xeec1c144a38462 0x14345938d8f0fc2 0x12d618d84d501aa 0xa82315c5a70a89)))) (q (q (q (w 0x19941504745831a 0x25be05a87d29033 0x78a569c18b1d11 0x17c0dc4bf98596) (w 0x3a2600e87309beb 0x1f226e2c3311b89 0x1cc274dc0ef01ea 0x38c274ec0c901aa)) (q (w 0xc52718c6910ce2 0x3abe0f68ea183ce 0x10cc6e2c3191b89 0x38c407480eb01a2) (w 0x136c26c86710822 0x178c37a4e318102 0x116c02183729d6b 0x5847304ebd86a2))) (q (q (w 0x191c46d4ec39b76 0x25d410c81b89d8f 0x3b0e4ba8ec29d93 0x10cc21780ab01b1) (w 0x115418d8a8d0096 0x1a4433884111b66 0x1e3c4e340d98102 0xcbc71a87e11c76)) (q (w 0xd3c06c80e90662 0x1154025831b16fa 0x2a3434886710822 0x25d2040c0811c62) (w 0x293c6cd40d9926e 0x366c568478f9636 0x336404049c78bb2 0x38d60f8827699b3)))))) (q (q (q (q (q (w 0x370637a8dc10619 0x3b2e38c83fb0a51 0x1852766cb630619 0xc0466b4ecf8bc6) (w 0x335e436857d149e 0x162c2e086811cdd 0xe7c71f4e6f992a 0x104434884550662)) (q (w 0x336666c8e31151a 0x1e42718ca510df1 0x33646e74e3f8eaa 0xe6c1b740818102) (w 0x6342b488b28737 0x33662cd859902f2 0x22cc1978eb91151 0x166c2cc86911a9a))) (q (q (w 0xca42898081105a 0x2e444544dcf8866 0x373a768c14b02d2 0x204422841101a2) (w 0x388c07f4dcf8ce2 0x2c6446286f505e6 0x336412c8599113a 0x194c64388c101ae)) (q (w 0x144c416859b0822 0x165c2ce8dcf0d22 0x351a769c0810ce2 0x3b5e07f8ed581ce) (w 0x96476984d5118a 0x144c06b882d19b2 0x10442ce86910ca6 0x2043388dcf0b36)))) (q (q (q (w 0x39c6a388c49b9f 0x33646e78a8d0de6 0x19c4208865304b2 0x166c2cc859d0d22) (w 0x2062898081105a 0x1cb2475c8eb0afd 0x12d422a4a8d81d6 0x12d634a841111aa)) (q (w 0x27ca46ac2891d91 0x17cc2be4dcf82ca 0x3b4e2798eca9d93 0x1b6c12385f90c65) (w 0x1c6464a46db92ea 0x296e2ed8a5a9db3 0x3b6e2e0858b0ab1 0x156276ec3ad0685))) (q (q (w 0x3b3a76fc55d100e 0xec4034ee196c6 0x78a403c55d0ab2 0xa44146826302c2) (w 0x37ce2d78df29dc7 0x1b6a614cc291589 0x17ec60e46db87f6 0x12f42628e869dcb)) (q (w 0x3b3617b8ecc9dcf 0x402767c2311d9d 0x254a774c0eb00ca 0xca464d4eeb869e) (w 0x4c469987109937 0x3bb61a88da49a67 0x1ec2777ca4d0645 0x3502778c0ef01ea))))) (q (q (q (q (w 0x12844914d418b0e 0x37642dd4ef38966 0x3bd618082a89bb3 0x36f277bc18d0f1e) (w 0xb640ae4ef98eaa 0x78a13dc27904f6 0x6fa122c24b048a 0x197476d4efb8e5a)) (q (w 0x78a77ec6811db2 0xaa433282671d92 0x10046024eff9cc2 0x21c473786a907f6) (w 0x9d2438ced91dfa 0xfcc1ba4efd8046 0x233e34a88ce9e03 0x3c0e07583571471))) (q (q (w 0x204a495c92b04f1 0x2bfa782c1431db6 0x3c1e353870b07b6 0x2082784c221054d) (w 0x353249fc275127e 0x7f40b94d4d8d2e 0x263e2d3898e9e17 0x1a042ab8e790ab9)) (q (w 0x34263408d089cf3 0x23ba786c5fd0af9 0x4b6098812d09d2 0x18a2232c0eb08c9) (w 0x172406548ef8932 0x78c04f8f0c8197 0x11742e481e29e1b 0x1b8432e86ab181e)))) (q (q (q (w 0x3c4617f81e29e1f 0x2d1a317c2170c5d 0x85c31a4f138b8e 0x78c73082a90442) (w 0x3c5e2fb8c769e2b 0x1562317c2210c5d 0x294278cc99d03fa 0x3c6e37b86f305ea)) (q (w 0x19743558c0f03c5 0x329e2c28ca69e3b 0x1f2a78fc5fd18ed 0x1c408247cb9cc2) (w 0x3c862668b7280e3 0x2dcc27d85031889 0x7be0f78b729e47 0x40a792c39d1641))) (q (q (w 0x13ec7464f2780c6 0x3cae12d89229e53 0x3bd2796c2bb05dd 0x6ac4f94ef58326) (w 0x7f42af41ab8b9e 0x3cbe1188ea493e7 0x6c2798c5fd0281 0x124c21341b18bba)) (q (w 0x262416580bf817e 0x19c0d142cb84ce 0x24c1128de280cf 0xdc5994093812a) (w 0x2cce1308dc68927 0x2626e3c4751ba9 0x1c545ff40998556 0x295638c8a5497ff)))))))) (q (q (q (q (q (q (q (w 0x265a6eac68d1209 0x4d461049978cda 0x378e3408eda9843 0x2bc276dc1491e09) (w 0x14045c24af1863a 0x2f360f58bcc9e0b 0x3052677c67919dd 0x1a5c6b34c158cfa)) (q (w 0x23c635a88f09acf 0x37a2164c6790591 0x19ec6fc4de98d26 0x321e33c8c869bf3) (w 0x3b8a69ec6791a79 0x2c640f74ee3987a 0x3ac6758898683df 0x34ba5ccc6771731))) (q (q (w 0x1c4c55f4d2f8cf2 0x26b633f89ac957f 0x37ca529c69714a5 0x165c4e94df38b2e) (w 0x227e349889e93a7 0x24a0d8c5990361 0x19b43624093843e 0x391e3308e469e67)) (q (w 0x1b6a46ac28511a9 0x19ec19a46db8e32 0x32ee34b8cba866b 0x3c6a4dccbcf1371) (w 0x1af46bd4f1b8d26 0x35ee3408eda8d7b 0x6ba423c2e7108d 0x165c35e41af8cfa)))) (q (q (q (w 0x2bfc7398c7c8d7b 0x3b6e17f8ba49ce7 0x185a79ac14512e9 0x39841504f259e4a) (w 0x3ce60b48de29e6f 0x335a79dc0730209 0x19841544cd7831a 0x3cfe0fa86149e7b)) (q (w 0x1e7a7a0c4f519a9 0x1c4c3538bbf1db6 0x2cfe59f89109db7 0x245c47d8f1f12e9) (w 0x8ec11887669e3f 0x3b8e4ba8ee29e87 0xa8a7a2c0e70131 0x7f44ce4f478cca))) (q (q (w 0x24e27a4c535194e 0x32e389879f0196 0x2b9a7a5c10f092d 0x1be2065c0cb0292) (w 0x19942ec82a905e6 0xd24073857f0b02 0x3d3626a897d08b2 0xc5411489ab0c6d)) (q (w 0x3d4607a87b89e9f 0x25f2771c6851dc5 0x1044496810506d2 0x25d459881e28823) (w 0x17bc2be492d8d0a 0x2cc60a281491036 0x195e32e86570dc1 0x3d4e33282671e19))))) (q (q (q (q (w 0x3d560c689390542 0x25aa7abc4e71889 0x25ae46c86f31782 0xc4a49fc153127d) (w 0x3a407f4f59837e 0x9d40ac81389eb7 0x1f4a7aec67d1c82 0x3d246a54f5f81de)) (q (w 0xc2a7b0c5850b82 0x11027b1c4bf098e 0x3c844654f658072 0x3d665ec8f589ecf) (w 0x20d27b4c4d51c8d 0x23744714f219e42 0x25f246ec6830d4e 0xf8c1b58cb7082e))) (q (q (w 0x28527b5c69100da 0xb6c187827905e6 0x207433980ff01ce 0x20c250ac2ad1602) (w 0x30dc46e4f6d993e 0x1e7c6728939099a 0x64c0f14f6f8d4e 0x3dce1158c0c9ee3)) (q (w 0x22927bac2db1eb9 0xc4a7bbc7190e26 0x3cbe0df830f1e5e 0x3ad27bccb011039) (w 0x25643e54f7b85ee 0x13cc04781308f97 0x14b623b852c9efb 0x1a0c2e6833b0abd)))) (q (q (q (w 0x334407184429eff 0x1a0c354841f1432 0x3e0e10c81e29f03 0x15f44368ef5149d) (w 0x63437086570cc2 0x246e0c6891a9f0b 0x15f27c3c3ed0c25 0xbdc7594c5b98b6)) (q (w 0x105c46c82791782 0x2df46c786510c92 0x1a4433984d51e9a 0x964495850a9d67) (w 0x1a9c5b98d47099a 0x3fc0738eb3110e 0x21fc41d88790ce6 0x3c3a495c081109e))) (q (q (w 0x1fb441f884d1b72 0x3fc712830e9b73 0x3e2e13c82591f13 0x36e43398f8d85b6) (w 0x31c26dcc0cb031a 0x3e3e18a81050452 0x3e2e0c686731f15 0xf844aa89bd1dfd)) (q (w 0x20fc42684d50a1a 0x32c0c68f8b0fda 0x3e326dccdb9059a 0x6fa7c5c673031a) (w 0x99c76b4f918476 0x3a1c26388dd03c6 0x2dcc5df850309f6 0x20fc4248253109a)))))) (q (q (q (q (q (w 0x6344958f8b0fda 0xc74759492b9b72 0x1a4426a8bcf1e9a 0x192420b896a9b73) (w 0x213426a8d8f1e9a 0x3e2c4228837107e 0x1a442b186090e26 0x12fc372496b831a)) (q (w 0x6f41008479184e 0x1f3c689824b01c6 0x373c08283f700be 0x9a42b08f0d0bf6) (w 0x112c332866704ce 0x20441d86a7031a 0x3ace41f88490fda 0x3b5e29a816b140d))) (q (q (w 0x92c0de81fd1d65 0x4141fb805f0f9e 0x351c33282671e1a 0x1fb441f8849137a) (w 0x25ac38e86a71f16 0x24ae50a892b031a 0x17642c0856113f5 0x192446c86f305e6)) (q (w 0x221a4b5c4d51e9a 0x21e46dc80ff1daa 0x24ac32d86830e5e 0x24ae50a818d0102) (w 0x1b94053865d18b5 0x6340de820103fe 0x101c3e741ff8496 0x63477f89551e76)))) (q (q (q (w 0x8064de87190fda 0x3e3c13381fd03c5 0x3e141668db51f12 0x2c6426187ed031a) (w 0x1f3c09a81fe83fb 0x3bd41798e6115aa 0x2c643f6818d0552 0x3e0408841ff9092)) (q (w 0x4b428a85230266 0x21b45278301044a 0x199413382690ac2 0x4b658c84c3031a) (w 0x4b47c482cd03fd 0x26f40fe810500be 0x20ec261818d0402 0x24ac50a80811f16))) (q (q (w 0x19ac7c6872e825b 0x28540c68081025a 0xdbc1968dbc825b 0x3ac229806d0e4e) (w 0x327c07f810501d2 0x20fc424884107e2 0x6347c68845106e 0xd7c00a41fd95be)) (q (w 0x8c42f1821483ff 0x161c56f8f8c8403 0x2a3210aca15031a 0x145660a80ff01d2) (w 0xb4416f8bfd0625 0x39c1548f8905e6 0xb7c3b2492b81fe 0x3e4418a495585a2))))) (q (q (q (q (w 0x6fc10049fb861e 0x60c4fd82df12aa 0x1cb439d8753010e 0x3a4075806d0e4a) (w 0x3cec1e580ff020a 0x211441b88491c6e 0x6642b186b5042a 0x7f42828a150b12)) (q (w 0x4b450a85870b12 0xcb41f683a4825b 0x16ac7c341fd8b56 0x24ba10acd870706) (w 0xe960ac8c150666 0x2b3c20b863d0f21 0x942a345ab88b2 0x1c5427a8e728c7b))) (q (q (w 0x714752492f8d4e 0x358250acf2f13f6 0x114c26c878d07da 0x24e413382a8951b) (w 0x316e12d827897fb 0x176417988190b05 0x115c14588d90692 0x3a8413a428b88b2)) (q (w 0xd241b94d6185b2 0x4c7628a549b73 0x111c2f88363184a 0x1aac354857d0afe) (w 0x130c341865d0cbe 0x16466b4e738b12 0x161c29a8b1b1236 0x3a46748886c99af)))) (q (q (q (w 0x198434c8a791c01 0x380253cc6950cba 0xbbc3028d8d04ce 0x8146da8385075e) (w 0x29e437086dd11be 0x29e2750c6830dd2 0x29e634c869517e6 0x366c1a485d91215)) (q (w 0x338a485c6951636 0x641904bf3826a 0xd0419d8395002a 0x64192844699c7) (w 0xe5400a800f184a 0x1a540c6896a984b 0x33c096496b8b12 0xd246c6886c9d67))) (q (q (w 0x3b561bb83750652 0x246c1b983291b19 0xe0c398804106a2 0x3b562258ed507da) (w 0xddc1ba832d1dd9 0x33c407e8cea9ddb 0xc6c18e8d5a99e3 0x36fc17b8d989e5f)) (q (w 0xf8c65b84171b0e 0x21026ccc4d50d2a 0x335c08a811303fa 0x1c9c09a89fb0f22) (w 0x1cc03287cf1682 0x31441b88450dd2 0xdca66bc849019a 0x114c3f088411822))))))) (q (q (q (q (q (q (w 0x335c76a81030b0e 0x30c22584cd09b2 0x3340628837108a 0x174c7304c119092) (w 0x242c46f86dd1d42 0x6341e58c1114f2 0x130c39787ed0186 0x29e642480811076)) (q (w 0x28dc552c0e71549 0x8fc03a81030626 0x212453c82ad103a 0x6f253cceb3025a) (w 0x1f4c02f8d8d007a 0x3d407781031236 0xc5477f822901ce 0x3c3c64782cd040a))) (q (q (w 0x63443885891ce6 0xdca438c4c30fda 0x114c1c18cd78732 0x1d477681030fc2) (w 0x20dc42284d909b6 0x391c2e48c8e9ce7 0x39cc5a880e70f96 0xab440e8f611082)) (q (w 0x3140668a7910e2 0x1a5409680c30896 0x3acc41d84c30e5e 0x94c42448718102) (w 0x3da42e486dc94f3 0x28ec07384990f96 0x25ac156881d16a2 0x204397869514f2)))) (q (q (q (w 0x21c67598871107e 0x8544fd85e312a9 0x16ac07587e11682 0xf2c608890b1082) (w 0x212441b88450d2a 0x334040883b0986 0x242e0758f26842b 0xc4c16f81bf1682)) (q (w 0x85440e823f062a 0x1c744248837108a 0x21c475986e9025a 0x2d040f281be842b) (w 0x39c0758e7d0f96 0xab440e8b511476 0x20dc422812d12d6 0x21c410a86091cce))) (q (q (w 0x366428642159d66 0x1a5426a8bcf132a 0x255a3e5c0d3018e 0xbd45ec48718d2a) (w 0x25ae18a830f12af 0x24ba53ccb191035 0x2bb41b9492f8986 0x28b61098a2c9823)) (q (w 0x1cc43dd898b1391 0xca42078ebd0e4a 0x11e426984410886 0x112c1f8899f193e) (w 0x338a4e4c6910a0a 0x17645064d998bf6 0x30c2b189c89c8f 0x4b406680c5106e))))) (q (q (q (q (w 0x854426892f107e 0x20441d87ed0e5e 0x21245318eb31092 0x854426892f107e) (w 0x20441d87ed0e5e 0x131c743412d9d66 0x31f427d85031393 0x1c4c3cf8ce518b2)) (q (w 0x4b462cc6a70fda 0x2134040872f1076 0x2722096ceb3042a 0xafc1774215897e) (w 0x399e20b84589393 0x186430b85b31a89 0x8de3c8823707da 0x363c2868b251779))) (q (q (w 0x351611f8866977b 0x1f32532ca6508a9 0x280a739c23f0482 0xaa437086dd04ce) (w 0xf7402e4a039e7a 0x1be202ec35f0b06 0x2baa1eec8d914ca 0x30c57648d99466)) (q (w 0x28ce341893f10b2 0x354a532c7671811 0x1a046534aed868a 0x39f616d8aea9813) (w 0x1a0c25f841f087d 0x160c1ea83629d43 0x3af600981450292 0x3b562e085851e91)))) (q (q (q (w 0x119261acc3517d5 0xffc3194465819e 0x119407f4f278fca 0x1ffa232c673019e) (w 0x157a7a4c40f0c9a 0xbfc67b443d887a 0x3d3620f866885ff 0x3e060a38149072a)) (q (w 0xf3c2e481f90c65 0x3e1e07184469f0b 0x3e2e03a80cf0209 0x325473786a919c5) (w 0x22640d7889a9cdf 0x38a0d7c83f104e 0xca442a4f8f8032 0x215632f85a7088e))) (q (q (w 0x323a7c8cee90271 0x2bac32f864f0c56 0x54c26186831466 0x330442a86e08c57) (w 0x24fc061862b059a 0x3e3a315c4c30d06 0x1cf242acc25001e 0x210c5668d67135e)) (q (w 0x24fe420881d0b1e 0x20124d7c65f087d 0x30c3144a338c56 0x18ca314c683088e) (w 0x102c2234c2587b6 0x315c0f7440b8abe 0x31dc7c2896c83df 0x27246904f858bea)))))) (q (q (q (q (q (w 0x3e3e20f84c3106a 0x3e3c3158abf1161 0x339255fcadf0d06 0x172455f4f8f89ce) (w 0x2f9c315830a957f 0x22c431588349f27 0x2afc7c98bff1f2b 0x3e5255fcadf0b8e)) (q (w 0x2afc56f84c311c6 0x18ae33e862a957f 0x3e4e56f8f951099 0x18a47cac3291365) (w 0x20d445d8f97869e 0x1a0c7b08d4f109a 0x3d862618c950cbe 0x1f627ccc503060d))) (q (q (w 0x8a411e863307fe 0x3c5e78b892c8fb3 0x3c5a7cdc4c31e81 0x35bc3418bff1f02) (w 0x3c5e62b86a70986 0xd3c0738ef51175 0xca403a89b30206 0x3e762618683088e)) (q (w 0x3c4c04a84f30265 0x323c5a880e71cc2 0x1a0c32f841f1b56 0x2560ed881b0986) (w 0x98404a8be91f39 0x3c5c41a881b125a 0x151a04ac4c31ade 0x22ea6d5c1550666)))) (q (q (q (w 0x17e43168585156e 0x111c1948ce307f6 0x24b403a8b6b0cbe 0x20435a88f51036) (w 0x14e46b786090d06 0x325435485c11a9e 0x131c6d14ab78986 0x34d40f14f13897e)) (q (w 0x19743558dcf1d8a 0x215269ac58b0b82 0xe947c848558d06 0x78a1d2c27502ae) (w 0x139c69082bf060e 0x23743418917083e 0x130c62b88550986 0x13a44e4849690ab))) (q (q (w 0x107c64786e10b92 0x272626186830d52 0x16242ec8d671175 0x3b14690ca550c66) (w 0x171c2008c8f0d56 0x215445889c9168e 0x41242ac4c30d06 0x111c06182891bea)) (q (w 0x2ccc1558187068a 0xe24354841f0dc2 0x272612384c30d06 0x2d1c2e384011a41) (w 0x91c7cd88b11392 0x27262618d6f125a 0x23742788f2d0e1d 0x130c34189170bea))))) (q (q (q (q (w 0x1f940678f3a9a43 0x21342798ecb026a 0x2b3a279c4c31a42 0x1dcc3f08cbb090a) (w 0x17ac3dd87c30f7a 0x348c4798333065a 0x19bc298834f0a86 0x22c446288731176)) (q (w 0x18d42d385891e82 0x81c12385f90c66 0xee43488609125a 0x206a123cd6f07f6) (w 0x130c279824717fe 0x1a0c6688aec848f 0x34d473744858986 0x2b243268d4c89e7))) (q (q (w 0x38a576c5d9159f 0x197c6a94d21816a 0x1a0c66086e10a9e 0x384c5bb454f8986) (w 0x2b2c5758bb3065a 0x3b926a9c53102a6 0x35bc4964df589e2 0x33dc7cc8f109cdf)) (q (w 0xc146af8d669dcb 0x140c27d8be69abf 0x3c4662b8d5f16e6 0x244278bce7d1055) (w 0x107c2d38e8d1f0a 0x9643278d6b0a8a 0x20ac4048f1702a6 0x19cc62b86830a6e)))) (q (q (q (w 0x2f646fd872c9e2f 0x194412d825d0052 0x2e44575885904ea 0x2166339869102a6) (w 0x2bae7888de11e2d 0x22644028f6f114d 0x3ca2575cf1115d6 0xbfc7464f118a06)) (q (w 0x335418384bf174a 0x1a9c40488431e22 0x3b6c62c42ff98ae 0xbfc67285ef1d7a) (w 0x1a9c341844b1abe 0x3c1c5f342ff95d6 0x20e423c89390fe2 0x2bac17f88051082))) (q (q (w 0x354a17fc44b18ae 0x359c32884170bca 0x1cf2575c6731592 0x17642d3862d07c2) (w 0x54c1a78d671766 0x19443804ba5906a 0x2b242f38bd118b3 0x2f3c5388d670dce)) (q (w 0x219a6a9c69116fa 0x354c6afc2db10b2 0x163c5d284d519ce 0x21cc6af4ba58ac6) (w 0x17a43fa4d53906a 0x248c3bc87bb0a56 0x2d9c1f187750ee6 0x14346c78b25061e))))))))) (q (q (q (q (q (q (q (q (w 0x2df45e782db10ce 0x1a4467384d50c12 0xf8c3c68bd89abf 0x2e946af8d529e23) (w 0x21641864ba585fe 0x2bac6b382db0de2 0x209c452812d1136 0x182435a8ba510ae)) (q (w 0x3c42575c26d05fe 0x219c2868d8f164a 0x20a445884d516fa 0x2bac44c88a910b6) (w 0x33407f4aeb85fe 0x744124802c974b 0x354e1f585a2805b 0x2bf6592878d15f9))) (q (q (w 0x105c3508ac91371 0x363c1f18afc9abf 0x2df44228f118a1a 0x2074426883709aa) (w 0xd9c326897c9e2f 0x2f340f3854b0a8a 0x81c4918955062a 0x12643c68d6f125a)) (q (w 0x354c286850b07c6 0x20d450b8b7d164a 0x1ad440f87e9105a 0x25f633786090896) (w 0x17ac6b38b871175 0x1eec49682070492 0x127c3b987e51ade 0x142c1f183f30932)))) (q (q (q (w 0x23145c686090a1a 0x1f825c3cd531036 0x1d45808103019a 0x134c2678f298706) (w 0x2e344628d53170e 0x2e347884b8792fa 0x13545e78b7d09aa 0x1a4478b897d170e)) (q (w 0x38f24bec2ff15d6 0x2d047ac4b8780de 0x2c0408180eb1c7a 0x209c44e885700ea) (w 0x25f44528f118ea2 0x255418a497d85fe 0x39bc5ec82071e2f 0x2c941f184990f1a))) (q (q (w 0x2df46c7850d0a16 0x20a442088b109aa 0x2264454880510b6 0xbfe17f8aeb12fa) (w 0x238c16685a711b1 0x1a9c0a986830dc2 0x2ec40cd8bea91b3 0x9c45d9419b8cde)) (q (w 0x9c618a8f5d179a 0x2bf409dc6910275 0x2be24bec50d1b1e 0x3c5a575cb411eb6) (w 0x242c5754af997b2 0x3c5e5be8af915d7 0x39c796c1791e79 0x1d043738a5305e6))))) (q (q (q (q (w 0x112c47a8a171056 0xd3c4d94f418d32 0x18ca7b7c8bb1eb3 0x143418a83e10452) (w 0x3e6e37985d91f23 0xca47a08f6f09aa 0x1ad41368ed50c52 0x182434886830102)) (q (w 0x197c2e08d4f0a72 0x9f41668c950d32 0x2b0c14484469e83 0x8f479342898d06) (w 0x338c2fc83150452 0x213440d8e6f0512 0x14e430486b511ea 0x1aa432f8d4f0b82))) (q (q (w 0x23d613e82cd192a 0x1a642e086911f35 0x135413e82cd192a 0x23d60408f4111ea) (w 0x20d47b188ab19ed 0x3c9e3868b469587 0x17d4462887308c9 0x13341f086331e4e)) (q (w 0x143c114822b05e6 0xb3418a830f0a16 0x170416686d31586 0x23d424c84c7097e) (w 0xc5411584648da7 0x20d4462887305b6 0x170434186d31222 0x1b4e47a84991476)))) (q (q (q (w 0xc3c11482f307a1 0x213474385f5062a 0x3e421e8c2cd0b82 0x25d42fb830f0ff6) (w 0xb342e08b47072a 0x17d440d89748ff7 0x26ac3194ac38bf2 0x2b0c793c3150452)) (q (w 0x12642e083d10ff6 0x1b4c16684c7097e 0xfac49143d191ea 0xb44285850f099e) (w 0x21cc4628f2705be 0x5b40f182070bf2 0x2d1c426843d0772 0x244432e86611036))) (q (q (w 0x1a0c1e88a851502 0x131c25f84990b82 0x126451d86d311ea 0x3c4a1e8c2ff11ea) (w 0x1a0c11789111f0a 0x200417f85c10c12 0x9240f1422f87a2 0x1fee1948f588da7)) (q (w 0x9b476a8f971135 0x197c1e888270d06 0xc5247ac2ff192a 0x338c561c5f90fb2) (w 0x23d441f89750512 0x170464a865f0d52 0xf44413880105fe 0x3dcc23248f5859a)))))) (q (q (q (q (q (w 0x20fc166889d10ae 0x2b0c4ba4465904e 0xb3447a8f1308ca 0x209c40082ff0b82) (w 0x8be1e8822f114a 0x35342b6864f118d 0x17642f8889b069e 0x19cc34883150fb2)) (q (w 0xaa2232c5c105b6 0xc4c463c2f31d36 0x17e43ec819f02f2 0x52c0b8816d03c6) (w 0x3c4c232883f087a 0x2a0413e865d0cc2 0x2004413822f150a 0x1a0c17f85c107a2))) (q (q (w 0xbfe1f88612845f 0x66a1e8cc9f1091 0x1c3a21ecaa70bb6 0x216442444658c02) (w 0x180611f886b115a 0x3db435384cd0e19 0xbcc18a8601106a 0x49c6a347d9861e)) (q (w 0x2dcc0468b9d0146 0x237c1da826118ee 0x25d473986a711c6 0x1a0c3f48831106a) (w 0x49e1f082ed0452 0x4141df81551785 0x17c0cd8e1f1762 0x2345df80a1116e)))) (q (q (q (w 0x127c46f85a7076a 0x25d433786a711c6 0x22f440988ad1196 0x49c11f8aab10d6) (w 0x142c2868d8f07c2 0x1f6418a82290d06 0x20d2093c22f059a 0x66c45b48df96e6)) (q (w 0x1c3c5df85a70bb2 0x22b4465897511c6 0x133446f823f1026 0xc3c17987d9024e) (w 0x49e166822f062a 0x22b442488d91195 0x311423289748337 0x8fc30088131196))) (q (q (w 0x142c17984cd11be 0x131c1668315061e 0x8bc0938499097e 0x183c6c3878c824f) (w 0x20c2232c31513f6 0x363c09d846515fa 0x1a445e78ce70a1a 0xb3409384d516fa)) (q (w 0x140c5b94127845e 0x1a0c35386e11ec6 0x119450b8c9e88cb 0x142a232c44b1062) (w 0x1a9c37084991ece 0x2552300c6831196 0x84c24f87d98f1a 0x169c353861510e6))))) (q (q (q (q (w 0x12641f4845d0dc2 0x1a0c285850d1b1e 0x8fc18983151c86 0x84c3c68af891b3) (w 0x39ec30a887307de 0x117437085a70d4e 0x237e11f8e430d06 0x3fa47acb731099)) (q (w 0x198414a80c30fc2 0x52c0aa85a70dbe 0x83c109819f0c2a 0x19bc5948b031246) (w 0x351447a823f0d06 0x133426984cf07de 0x84c30a48f59c86 0x2be659089231587))) (q (q (w 0x1ad416f88f510b6 0x134c158823f1c86 0x126428783ef099e 0x236426984cf11be) (w 0x8fc18a83130562 0x119246cc4650c02 0x1a445e78ce712fa 0x49c46c84d516fa)) (q (w 0xc7422a4127845e 0x1a645c744658636 0x28f432488ce91b3 0x1a0c4d786e0919f) (w 0x23d661e87ec91bf 0x232c47185cd1e45 0x3d9c61b822f024e 0x357c3c648e3845e)))) (q (q (q (w 0x14346c781bf0276 0x1a4418a8233061e 0x4ec3c6497d89aa 0x6fc2868d8f164a) (w 0x135418a830f0466 0x21ac166897c935f 0x8bc4718831117a 0x238c7908c9e91c7)) (q (w 0x238c1668b0f04a6 0x22f44358afc91c7 0x143409d8d8f16fa 0x238c300883109aa) (w 0x298c3704601845e 0x25f634188350d4e 0x126430a88030a15 0x1a9c48886e10b4e))) (q (q (w 0x133c1f78af89007 0x1264285850f09a6 0x18541098b3494c7 0xb7c531845d0b4e) (w 0xac472185390d6a 0xbcc4018b0f10e6 0x25f4341823f0626 0x94c30088e3024e)) (q (w 0x236455341278c02 0x2c3c4134601947a 0x49c11788a1059a 0xc4c1798f069007) (w 0x8bc4508827047e 0x1a0c35386e11e26 0x49c45281271006 0xc5457589549007))))))) (q (q (q (q (q (q (w 0x8fc44e88571ee6 0x209c11788a11006 0x2c2465b4127824e 0x143409d86911ed6) (w 0x285c117cb251b1e 0x207c2258713106a 0x28b43724803905a 0xc5418982cd12aa)) (q (w 0x33400f810491b3 0x1e341f7891e803f 0x238e18a88d9059a 0x3fc12c80e70545) (w 0x9b406788e9055a 0x23a618782f30cde 0x2f0c0238f4908b5 0x56c07f81030186))) (q (q (w 0x1d2c15b801f0fc2 0x12bc6de83831246 0x47248fc4cf09a6 0x248c39c811d856e) (w 0x247c28783ef1606 0x20b440f830f11d2 0x134c41886910cde 0x8c411d8955099e)) (q (w 0x134c3c683f711c6 0x133c4188865103e 0x200c38e86a71eda 0x20b43418505024e) (w 0x28342fd882a91c7 0x2554109820f1496 0x23a641683150626 0x248c4aa811d061d)))) (q (q (q (w 0x23a408ec2310476 0x1ce447184991ec6 0x134c267878d0706 0xfdc4328f6d099a) (w 0x200c38e88310d4e 0x207c28281270d06 0x1ce63488829105a 0x3fc08180631785)) (q (w 0x1ac50748e38fc2 0x17741aa88f280d7 0x4ee09d850c91d3 0x22f24becbcf1189) (w 0x238c1c14a179c86 0x28b659783e311c7 0x142c286897d093e 0x298e34884651b1e))) (q (q (w 0x238a016c08d0059 0x2314471cb2f1aa6 0x134c2678aeb90e6 0x49c3898a6309aa) (w 0x28b2531c7390a0a 0x127c3488d8f08ca 0x28b650b850b0a1a 0x2c3257cc86b1e51)) (q (w 0x8fc57ecb0f059a 0x2be435386831613 0x28b426784d3142e 0x49c531871d1aa6) (w 0x1cfa39cc7390a0a 0x4ec16f8f73164a 0x4ea4d7c4d5135e 0x13546c7413b89aa))))) (q (q (q (q (w 0x1bcc10985e8945b 0xdbc03783388bd3 0x2c82037c3f1139a 0xd3c74285ed038a) (w 0x1dcc3bf87bb00de 0xfc46c085990ee2 0x1c843bf406f971a 0x298e0a58ca6939b)) (q (w 0xd3c3268bab08ad 0x127c2854af99592 0x2c845614b0d899e 0xb7c16887671587) (w 0x2c3c58183e90626 0x2ca66c7850d047e 0x2b0e16f8ac312a9 0x2e3e1f18b2f196d))) (q (q (w 0x2e762328831117a 0x1c4c4be8b8f1005 0x363c2868b0d173a 0x1414093869108ca) (w 0x1c4c5758802971f 0x200e26984d5161a 0x21ac41888bd11c5 0x2e3c2698b0d1006)) (q (w 0x2f0a401c505024e 0x3fc0818457008e 0xc3c15b801f0fc2 0x8c411d89551246) (w 0x20b4581878d11b2 0x1a442328865161a 0x14341f4850b0932 0xfa450b8b2887d3)))) (q (q (q (w 0x2c3434886b508ca 0x391c6c043e98c12 0x219440f86a70d6a 0x1cd43c6811c91b3) (w 0xc4a08ec8650ee2 0x141c08e83151586 0x207c416878d11b2 0x1a9c1fb88650d6a)) (q (w 0xfa4269806f099a 0x219438e86e90d4e 0x1ad458688030c12 0x141409386830102) (w 0x26ba037c7390a72 0x5419243e9945a 0x142c24f8b028e6b 0x176c6c347398a1a))) (q (q (w 0x236607386e69007 0x105c3aa8de90f21 0x2f3c5648af90c92 0x26be5b3895491c7) (w 0x28b6462879f1165 0x22ca561c34b0b55 0x120a575c5991ace 0x31ea241c5970b32)) (q (w 0x359c53887730422 0x8a431b4b0395d6 0x12641668f4e9653 0x9419c4b8f950a) (w 0x35c25cec37506de 0x177c1ba8ae51df2 0xd3c6b38a710a62 0x1e046de4bbf87e2)))))) (q (q (q (q (q (w 0x143c1b7839f173a 0x14341b5845698f7 0x3143938d531b7a 0x363c4714ce78042) (w 0xbb463f897491c7 0x31ea63fc2610556 0x2efe1f8834f177e 0x31ee326844d0acd)) (q (w 0x13ec334800f0e69 0x17dc7c081e3057a 0xbcc57f870b1e0e 0xb3429b830f1432) (w 0x315c47c8d4f11ba 0x1a9c09686830e26 0x357e4768ac8857b 0x3fc22b804719cd))) (q (q (w 0xf42673c4650206 0x142c24c8d5f057a 0x283c0ac863c87a3 0x304c3bd87f48c7b) (w 0x1ce43078231061e 0x143443382db019e 0x66423288e28e73 0xf446af884d0d22)) (q (w 0x1ce445b43d180de 0x12643488465057a 0xf4442188b30a16 0x1f2c08242bd825a) (w 0x143434884651ed6 0xaf445d82531b1e 0x4b41e888b31086 0x8c4078baa857b)))) (q (q (q (w 0x3fc08284530fc2 0xe0c3aa80cf07a3 0x19cc26784d31b7a 0x1dee43287398d22) (w 0x1d6c348867307a1 0x34c0638cba87a3 0x12bc39c43d187a2 0x1ce615e806f0332)) (q (w 0x3ac04d80230ed9 0x358410582b504ba 0x9d460980ff020a 0x219c16d80cf061e) (w 0x31ec6a8856a8047 0xf44326844d0137 0x1a443b983830f76 0x1ce4011850e87a3))) (q (q (w 0x22f239cc06f0332 0x2dd4435476d96ea 0xaf4266876d0e72 0xf4401185a28e73) (w 0x66439c88c510e6 0x133c26984d500de 0x66415e877b057a 0x166c6a6402380de)) (q (w 0x2aa2011c0230b32 0x21cc18285670d4e 0xc3a1e8c31b063e 0x36044aa866f123e) (w 0x219411d82310f1a 0x1a4428786170932 0x230a2d1c4cf09a6 0x255416f85bf0a62))))) (q (q (q (q (w 0x47418983150c2a 0xfbc3b887af0f1a 0x21241fb85a30a0e 0x1a9c38887130bb2) (w 0x2134422830516e6 0x1a0c35a83d10046 0x133403781990d22 0xaf426784d309aa)) (q (w 0x8c47958c128047 0xb6c06788650476 0x47443343d18c2e 0x22dc1fb83d10a0e) (w 0x1a9c38887130bb2 0x217c45d830516e6 0x133c01188b31086 0xaf426684d509a6))) (q (q (w 0x37aa011c683025a 0x1a4467380e7060a 0x300a08ec06f0046 0x47440688bd18fe) (w 0x8c037850b0932 0x1a44673411d993e 0x24dc79a82a6857b 0xaac166830f05e6)) (q (w 0x62c6db87aa87a3 0x18843138bb30382 0x1b9402f871d0b4e 0x58454f81050dc2) (w 0x30f406180df0296 0x2ccc1e886eb138a 0xfbe28286830556 0x142c15e849901ce)))) (q (q (q (w 0x1bc348811d12fa 0xca449d411d8046 0x169c5d985430296 0x14c433786830dca) (w 0xc3c1798e628b47 0x188615582cd18fe 0x30c0b089bd1325 0x188437589c5187a)) (q (w 0x1a0c313c2ab04c2 0x3d4239cc06f0046 0x3984569476d81de 0x37c0b0838d0ef7) (w 0x131c37589c5168e 0x1db41f783d1097e 0x1ce440d82ab1666 0x1bc341811d09aa))) (q (q (w 0x39c15e411d8046 0xfbe45b88bd0132 0x22ea310c62111f1 0xaf40738099045e) (w 0x1a441f7862112fa 0x1b82117c50b0932 0x2641e888bb1ed2 0x1c744be82bd01ce)) (q (w 0x126411786090c4e 0x141434886830a16 0x1bc01182ab023a 0x22ec3b68098845f) (w 0x2ccc11784d50c4e 0x474011806f0d06 0x217c5118098845f 0x474117831b063a)))))))) (q (q (q (q (q (q (w 0x8e03786910046 0x1a9c2e08b8f1a9d 0xeac1d3855680df 0x8be0678f8c823b) (w 0x24dc15ecad31d4d 0xaac6b78e6f1cc2 0x62c1c08ee28757 0xe0659982ab030e)) (q (w 0x3e1400c8015064d 0x353c4888c57097e 0xf462e086830e26 0x3d1c1f7c1a90551) (w 0x218c39546218cca 0x3ac0ae87490e42 0x9d4105825b04ba 0xc3c13c80ff1ac2))) (q (q (w 0x19cc16d80cf062a 0x1ce677e81048c4f 0x189e16d80cf0c4e 0x338a3e5c0f50649) (w 0x8f471047f59da6 0x1e6c3c083f90672 0xdd41cc87730f22 0x136c26c879b86e6)) (q (w 0x3ac5978da4901f 0x36cc5648a8709b2 0xca45f48445081e 0x348c39e83730732) (w 0x112c1a7847900ea 0x209c44e88570d06 0x219601181271eee 0xc3c18a8b4112ad)))) (q (q (q (w 0x3d6c3964867820a 0xc5417a8bd91682 0x197c3ff48e3861e 0x1a0c5b685a30296) (w 0x226a2d1c5310cde 0xe923ffc02310ca 0x207c56f82cd019e 0x29c4108881d105a)) (q (w 0x3cda1d2c8291ace 0x330437085c90cc2 0x20a45388179074a 0x130c34187e91056) (w 0xe963ff82ad0e32 0x193420b8c730f35 0x1cf43cdc80f1592 0x216c454834f00ea))) (q (q (w 0x1a44040862b157e 0x219638c86090046 0xc3471b82f512e1 0x38f44d982290666) (w 0x24fc03a8d23156a 0x20dc4228acd1082 0x1c6401186b510ca 0x219616687ff074a)) (q (w 0x1c64421862b114d 0x3c5440788d8923f 0x2f9c1a7807507f6 0x2043158a331152) (w 0x18ae38c86090046 0x24fc0f182171e6d 0x1214159862b0fda 0x198435586a91f26))))) (q (q (q (q (w 0x1b842e385c90cbe 0x247c4328cc1122e 0x1a0c56f858f074a 0x1ffc15687190986) (w 0x1cc09a87cc874b 0xca467183731da6 0x20ac40e834f0c52 0x3b64354865f0e32)) (q (w 0x27cc20544858986 0x1d473288668817 0x18a63fd885f1166 0x197c242840b0652) (w 0x3b647b082cd0cba 0x1a0c1d285c11a96 0xe963ff87190986 0x29ac1f08d430f99))) (q (q (w 0x30c2d1440b8c6a 0xc543e682cd1e76 0x5e420582290492 0xd3c6b38a710bb2) (w 0x1fa441588291cde 0x1ffc1d287190986 0x1cc43b1440b8b1e 0x38f41998c7312e2)) (q (w 0x14c470f8a7115d6 0x2732242c3990d22 0x2cbc081833901d6 0x3d6439e8399090a) (w 0x2e341a780751a46 0x26ca2d1c0810b1f 0x114c3f08eed1d46 0x40c05584db09b2)))) (q (q (q (w 0x2cbc1038b011e2e 0x20244538e6f00ea 0x2542d1885f1166 0xe9438c84c30816) (w 0x85c319440b8ffe 0x39bc7308f3d0bf2 0x18a46b787e91956 0xca41a08ce307f6)) (q (w 0xb3432f86a90512 0x17046a58ed9156e 0x1c6426183a50816 0x380c73e42898ffe) (w 0x27ac29885ad1b56 0x227442b8899035e 0x6be41f88271136 0x52c18288190ab9))) (q (q (w 0xab40d281790652 0x6bc03a8a371eb2 0x8fc341883f0ce6 0x2284093871d104e) (w 0xa242c880231136 0x103c7028ac8835f 0x359c2ec82611ad6 0x1a9c44d85371132)) (q (w 0x110436b855a874b 0x11e40d283290296 0xe9403a8be91eb2 0x228411f871d035e) (w 0x112c44d8127104e 0xa242c880230d06 0xe9635a86e2835f 0x5fc1c18e891cf1)))))) (q (q (q (q (q (w 0x35342b6859b0a5e 0x1cf419483990796 0x2e341a78f591a46 0x102e2ed8d870d22) (w 0x20d42ec88dd18ed 0x20c44148eeb1ace 0x6bc14484c30fd2 0x22b4242819a8b47)) (q (w 0x54c71b419b95be 0x1cc43c283391dd6 0x68c0d2817f0056 0x1cf41cc819b047e) (w 0xd3c03a8d231eb2 0x8c04086b5171a 0x6bc26182890b46 0x176447d8c768337))) (q (q (w 0x20a47758d67106a 0x121626187e91062 0x1f0418a823f0bd5 0x5f44b8872d05a2) (w 0x29c471e833318e6 0x39642988e1f1ace 0x1d46918f590e7a 0x2045c6834f0b1e)) (q (w 0x12142c7ca170d22 0x6bc14480230336 0x191c073838a8337 0x176c6a68a390ada) (w 0xd3c41883a5106a 0x2c643cd88ca8717 0x12161a780811092 0x38dc0bf81511bed)))) (q (q (q (w 0x8fc2058a37034a 0x3d6439e8399090a 0xe2c50b8b8d00ea 0x20435a834f1a46) (w 0x14e42c880230d22 0xa240d7819b055a 0xbcc54b892c8717 0x39c09a88db0356)) (q (w 0x13343e686470a5e 0x233c6938d4d1472 0x20c41d288350bb6 0x6ae1a784c30fd2) (w 0xce41d2c7e10f09 0xe64205cb2f0206 0x121603a8f590e7a 0x2041a781ab171a))) (q (q (w 0x16440cd838b0a72 0x20d20cdc1af0512 0x163c418882912a6 0x66c38a8023069e) (w 0x1dca0d5c1af0512 0x1d4c5538617073a 0xbdc6cf81810476 0x191c02488db05ea)) (q (w 0x353451c856d1b0e 0x20c441a83cb0bb6 0xd3c348881f105a 0x14e404084848717) (w 0x1c541c58b8d069e 0x6bc144819b0356 0x6ae71389168337 0x8fc26186831176))))) (q (q (q (q (w 0x3c5c54689548717 0xf2c18a8f730206 0x229c1c58075047e 0x20ac45b88b310be) (w 0xe2e14481af0336 0x8fc26186830355 0x39ec64d8b388357 0x163e5a08954890b)) (q (w 0x2c0418a8f731cca 0x52c24283ed0816 0x6ac45d8075034a 0x22dc11f838b0a72) (w 0x66c415885f1166 0xa240408591035e 0x6ae32788c28337 0x176c3008d0f0c2d))) (q (q (w 0xa2607a82a8835f 0xe2e6b386f10dcd 0x194c3a9825d0e49 0x121646186ef0302) (w 0x168e38c82471391 0x206c3538c571f01 0xd3c5d5838a8c03 0x2a9a314c5310d22)) (q (w 0xd5c6cf89d30476 0x254c4748a4b1b0e 0xbdc17a85db0d22 0x3ddc0f788a48c57) (w 0x192c38041ef8046 0x292c47986f306ae 0x316236bc2f705ea 0x159422b845517a6)))) (q (q (q (w 0x34c72046e38d22 0x31ec1ab84851b3e 0x14c43788a4b11e6 0x3b8a377c2f705ea) (w 0x1f24380c93701be 0xaac5998ad31d36 0x33c7ba47639002 0x1b5c371856b06ae)) (q (w 0xbdc3b1883f0dde 0x66434882f305ea 0x14c4337889d10ae 0x3a46c8479b8046) (w 0x21c42f3852b17a6 0x1f0637c8b7d10ba 0x21743e080d31829 0x1fee1808ec28f83))) (q (w 0x1d8e40086830ec6 0x1ffe3b18d3f107d 0x8c44c81ef0f36 0x91c136885483df) (w 0x1a0c300479b8e32 0x168c3cd8e368c03 0x91c01186b50c02 0x91e0cd81ef0e32))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,4026744837),(17,139102515896407),(22,8892267504412428337297),(26,125355601207437),(41,999917878961578119),(46,69823804943402543954854023),(48,1476534279),(51,26391030841351),(53,3557105669),(55,77380661434357071499534433),(56,2751627281),(64,712789),(73,1040455773099253903),(74,5192923329040788656930410067902551),(76,127005741097110),(77,498194322906789185868531540253608380055622),(79,1040433780048076967),(95,117661972979867),(101,1148557009375518889),(108,626455090828532135695547121814),(142,9003056068993060839629),(147,9445872499604613038167),(150,139103724535895),(156,19275956037725488262696618093675855876),(157,69825498636367),(158,77078245444430635421286422),(159,9261364524271848161428),(160,1071984270167023791),(173,10773132750418941878276),(174,10773348923201055662084),(175,10773348927599370608644),(185,810742502202318980),(186,1049447026616762533),(187,1026919682362613892),(192,1324083581899038726),(193,1324114368224616454),(194,1324114368627269638),(199,8560329705974398263431),(203,1035923583082487942),(205,1139537163857494103),(206,1026920227353051177),(211,68725986992181),(213,531481385106825263),(215,42540427918929781171698221403683479600),(216,279808000370424893023302664236),(218,4612194981816908029993),(223,1819524075560099884),(225,77380587633858429484122274),(227,101166815166614),(230,810746348211044404),(231,1806001728584532012),(235,572025879938302012),(238,4686004481607575584830),(240,69826908110907),(241,102266259734690),(247,626470506071758421544150032471),(251,9408924972108010037384),(254,508962289404715020),(255,1040451374381850759),(256,4685981935568133865486),(266,9335047913926496256052),(270,101167217893526),(279,11141021749),(283,8032148673972105493696688343695401),(284,4026900497),(290,837766848812695697),(291,626470506145563412234612039767),(297,69826572460119),(299,1328598175166021636),(303,1819486138784964626),(312,11327886675342454764609679558388916566151087374342),(314,32988905898004),(317,722992045481018437799791198212),(318,9445872508951536042172),(324,104465551376519),(325,571983914862439014447174049814),(326,846777897163456660),(331,104465954152598),(345,1777731),(350,68915782309537122891104356),(353,68727664967788),(355,1099002567986733211),(356,563017031214342189),(357,619043772456578838027178574011),(382,9335097462319832539309),(383,62129789829217),(387,1153061708514443439),(389,981897982156013608),(392,2393579378500255320350705835884548),(395,80273342496835),(400,887298196832829572),(401,896305396087570564),(402,950348591616016516),(403,124804368744580),(410,262473817100029646078455365636),(411,55531511914501),(412,11953940565911115702276),(417,116561924366468),(418,125358017388676),(419,125358554259588),(428,12027736550504854511622),(433,117661570228358),(434,126457663250566),(440,132506252353603),(445,125906229469332),(448,626466576509248672814679212132),(449,15053020595190753755202),(451,923326993851793540),(453,4685936921015021461526),(454,932334193106534532),(456,287229897581282183179411726340),(457,986377388634980484),(458,119860593524899),(461,51132458647620),(466,1463717712080592900),(469,42540427911503047630193047832244551780),(482,38387453479846891496267846),(484,101167016362047),(485,69826572378191),(488,631425893485996658145390510212),(494,571996608583544968053508464702),(495,981902380337037398),(500,38387527320871879890714665),(503,7010596011808570777750),(507,9335178535351878426641),(517,247614305093047989056840212488),(520,572010484829167636),(525,14647120165776485146642),(531,981902380739747986),(538,50583239688212),(542,4685981960860659916841),(544,990910679573102740),(548,633901773527669425848832401556),(555,51682885550102),(558,1153060608667254972),(562,64877494984771),(564,14966907031),(577,16107003984),(578,95043462333963380897215703913885834925628178676367364),(585,13221855373),(593,7583809583),(602,38387305919408949462474773),(625,12913288357382778961998),(633,5192923332063693573856379245240482),(649,696361),(650,122407465870133548290555924),(661,55528894382125),(662,77379554481079016473886880),(665,213861857525859),(667,15436906723),(669,302093037177446991626880196658),(671,36876591452319023630884923),(679,633901773269419512416526049468),(685,1062977070777794724),(688,1071984270166614182),(699,5071206587893929989214439466221718),(710,101166815191190),(711,3911007014740023222278),(714,53332018856013),(719,4612235521361185718349),(720,6375989316),(722,13221224527),(725,19608405112586538937914689754165854212),(732,13429788193594314358860),(733,13429734148748914294828),(734,13429788193594314162220),(735,13429788191944442740780),(746,1080994217999302828),(747,1135039063399170220),(756,7423676388583081296061343298338879),(757,13503584177088541343790),(758,13503584176538181550126),(769,1080995317645164718),(770,1144046262788145326),(771,1144045712428351662),(784,1022421580360491158),(787,54981420294184),(788,88860733678596259362365480),(789,2576145826152975343761680962674728),(791,9445818463007429484711),(798,522473088689283077),(799,3318039),(801,572019281391935567),(811,1153060608063275196),(856,9408911456361728229526),(857,1144052860663316666),(859,309520677154868823049275588645),(861,138553499295951),(862,2535581007851702181243768159764486),(873,8892168410377017901201),(875,172883050740102097772098399747742177337384),(877,5132046384833039917103665514881186),(881,151102985273179109390078757275879906541607),(883,56631157776406),(885,1098981675319500948),(887,1416257952659837381787717032304849009315848232),(892,69826371108926),(893,55530034888709),(894,77682892848727232232439986),(896,5131977049611373838014224675291283),(912,1751936540138848260),(913,53332018872340),(914,1769950938648330244),(915,1787965337157812228),(916,752166016339730502),(917,1751958533056086060),(918,1823994134176776196),(919,139104663273524),(920,1842008532686258180),(921,7748447747163028619411),(922,65894242622850079749456004),(924,32988905766917),(926,5369282601),(927,21103766325432849875462237062840041516),(928,69827176415294),(929,311992929939435873002104389698),(930,1040435979876712617),(933,3252517),(935,3350821),(936,1040443),(938,3252519),(939,3285287),(941,3350823),(942,1769972931565568044),(943,1787960941393371154),(944,1783483730447679532),(945,9335061424723700555872),(946,1819512527466643500),(947,1842030525603495980),(950,139648111247486),(951,631416522428970904949583790150),(952,14352044320389790793794),(953,14499618272979467206722),(954,14794766178158820032578),(955,981901280825409620),(957,828756900778885255),(958,123709958054101),(960,3252549),(961,3318085),(963,563013731606028348),(964,3252551),(965,3318087),(966,14942340130748496445506),(967,9372026980363983503529),(968,14610298737421724516418),(969,262474119626695511910847709250),(970,3187055),(971,3219821),(972,2271892347914856037619194541916176),(974,3318097),(975,1148557009375518910),(978,80273342496875),(980,756685010740740136),(981,1026900988382969956),(982,954843394345042004),(984,1134987379439861884),(988,1143994578694602878),(991,1080944183911415920),(992,2576128494085657165225368264097845),(994,963850593599782998),(995,1035908187637710950),(996,1008886589873487968),(997,950348591951659140),(1000,69823657410009289765077124),(1001,810728206269186100),(1004,32039854985043497655443502),(1008,1842020080779714564),(1011,1040449722765156487),(1013,2271793298505211346592742542278665),(1015,1126034062429536437),(1016,9445872508950864920789),(1018,5132046386042113369233624588132512),(1019,59928753053766),(1021,9335151484621620060322),(1023,9335061424722894651454),(1025,572019281995980887),(1027,73753035317191154599231637),(1029,1130525566757953686),(1032,572025879535558743),(1034,2751643668),(1040,486444288650321940),(1047,563013732343963701),(1052,1148557009375109293),(1059,8389304373),(1064,4949474988140541070782973543874652),(1068,30528586976008776435769385),(1070,69825297104947),(1072,19275956037725488262696618095085256710),(1075,38387305779778666228678662),(1076,563017031214735420),(1078,1044962122311188649),(1082,77380144857964065217847501),(1088,572013783833829438),(1096,554007632735428646),(1103,572019281996005414),(1109,1564732),(1114,20771337609745775615891122542405337132),(1119,63778050498645),(1121,531481387455733807),(1123,8264943077023875334207),(1127,572019281996005463),(1128,5704687638),(1129,572025880072405054),(1130,5131922579947303091869184766943368),(1131,4612208495363965493316),(1133,572024230469492798),(1135,77380587498748243787415740),(1136,51682885394454),(1137,314468809722737116886476046340),(1138,131406002446470),(1139,572025879938170940),(1140,4353940564784974585935),(1141,8560329705974331129990),(1142,679989),(1143,633901773564567401644704571412),(1144,76471790025011701868167220),(1145,531485236082286662),(1146,1098981675520778292),(1147,12950091770787864870978),(1148,9408979022454189686972),(1150,140200081932438),(1151,55531041751060),(1152,140200082030742),(1153,9335137996365948010692),(1154,572025880072536158),(1155,1013428677844287638),(1156,131399223705680),(1157,5838807047),(1158,6510256196),(1159,572025880072536126),(1160,9445881522748867313852),(1161,1548350),(1162,1144046262788145329),(1163,9408979022453115945148),(1164,69827377872958),(1165,8560329705974331154566),(1166,126457663250599),(1168,1148555906038276244),(1169,262470492037476332793191841836),(1170,9408924976506190790818),(1171,968375086901174407),(1172,9002970478057333629075),(1173,14905770943558038929428),(1175,77078356151939224693285026),(1176,633901773675207329297907171490),(1177,14966071376),(1178,1071984270166769833),(1180,140200551743650),(1182,522474188402360356),(1184,572022030372397118),(1185,77380587593335931865440464),(1186,999917328065298598),(1187,9335052421375286984858),(1188,77380587521269540660576461),(1189,522464290582978580),(1190,1144045712428294318),(1191,1153060608667254963),(1192,69826572509251),(1193,572019281996062790),(1194,222108462850094),(1196,12349366422),(1197,1450044),(1198,7583793169),(1199,954842291477291049),(1200,9003029041897000100018),(1201,563013728652902436),(1202,522463190534496276),(1203,13540387581146570522690),(1204,2271904730338006202848682145497134),(1205,1819524075560075305),(1206,1153061709319880926),(1207,6641507992001781465140),(1208,2150190453584585897409895756611588),(1209,623995533130310267332200071364),(1210,1139514621721690274),(1211,47834460635158),(1212,68727664967772),(1213,6510256181),(1214,139645896450142),(1215,46733808074805),(1216,7674633757517434462344),(1217,522476937181552708),(1218,486444291267928132),(1219,9002839869818372538516),(1220,1126034062429536443),(1221,15053034108739421585474),(1222,1099002568590942395),(1223,9003056068993060020293),(1224,68727060545581),(1225,9408668237791386419350),(1226,6510190600),(1227,69827377856604),(1228,9335151503865624019122),(1229,53332018872373),(1230,604186074354943536044875022504),(1231,7584096348),(1232,9445818464106941382829),(1233,1148555905367113890),(1234,563017031416160301),(1235,1237000),(1236,55531511914578),(1237,14026547292),(1238,414377898519330836),(1239,122106193785555305326157873),(1240,4021845109566949605384),(1241,4698177577),(1242,1026919676791791668),(1243,563000536660877332),(1244,314473646569920896649327657004),(1245,8892402627796626964589),(1246,1237012),(1247,4612235521359776161861),(1248,1319612968828518444),(1249,81919790981188),(1250,1098981675520925860),(1251,72543998596404359639982132),(1253,860257356004376686),(1254,1463706163987136516),(1255,62128917102633),(1256,9003056068993059692581),(1257,279807395833728110513388732462),(1258,9408938480159858057363),(1259,7584096323),(1260,4612208495363965493268),(1261,563009333827764284),(1262,68725651431484),(1263,7584096341),(1264,1080956276055875593),(1265,563013732344225877),(1266,55531042111558),(1267,17614319690372888063741565640026431525),(1268,1122324),(1270,4280027468455894876180),(1271,9002839869819446468756),(1272,11275468809),(1274,117661570228375),(1275,4280081520999218651204),(1276,6510329941),(1277,1819524076030214204),(1278,1220630),(1279,1237141),(1280,1153061709319880894),(1281,633901773675207330397620060310),(1282,163845),(1283,8560320698775009263749),(1284,16846266557),(1285,563017031214735452),(1286,140204511707358),(1288,563017031416119381),(1289,53332488593477),(1290,1819524076030214197),(1291,16107003945),(1292,1126034062429560979),(1293,140203706269883),(1294,563017031416061997),(1295,999917878962200726),(1296,311992929939422362203222278210),(1298,4026867729),(1299,76171329507118304313360532),(1300,2150158270771006118243477641109550),(1301,9003056068993060806820),(1302,9335137973269290639462),(1303,9002984003701568995476),(1304,1024048),(1306,15302557813),(1307,3221561382),(1308,495452589698629654),(1309,69825498677335),(1310,572024230469492830),(1311,68725181661204),(1312,631419243840446821342454792354),(1313,623995531322313148934646833285),(1314,8302007728900404797638),(1315,118761685827731),(1316,1153061709118447806),(1317,531485236082286630),(1318,109413756452999),(1319,1144046262788087982),(1320,314470321470415540720478142508),(1321,56631157776422),(1322,9335137996365679403184),(1323,69521019982594984262156422),(1324,1139534415213011092),(1325,4686027002355162865734),(1326,9445746394417134698656),(1327,77380144799408473029337248),(1328,19275854704914700384683229046326542372),(1329,9003096605238333579301),(1330,277332120402588641210264829996),(1331,999917328869752873),(1332,7583858705),(1334,127005942497455),(1335,14966202465),(1336,56631627538470),(1337,1076425189040603206),(1338,69827377725500),(1339,4353895519990527082518),(1340,139103321743486),(1341,69827377741886),(1342,1013431976379195542),(1343,1139510222869659781),(1344,9445872508951535780027),(1345,16913170549),(1346,9445872513900143747260),(1347,56630687973398),(1348,1044962122310688903),(1349,13355319304),(1351,572025879736934494),(1352,1022420481855627428),(1353,1085494519158849702),(1354,1040432680938946695),(1356,8449437547608159715461),(1357,131403989008559),(1358,77380661434328480975593634),(1359,76473819184912146277613718),(1360,9408852906269715611798),(1361,62128782958640),(1362,101159297933335),(1363,572019282331623472),(1365,131951059410985),(1366,9003029036947452944562),(1367,14832099453),(1368,1026939476591943827),(1369,9408668239440653861014),(1370,56631627399206),(1372,62870636653088117823225992),(1373,37480722203630075017445425),(1374,1071984270167023814),(1376,138553900974141),(1377,19608405112586538937914685905875156996),(1378,9445881505701738938530),(1379,1135032458745126981),(1380,56631157776466),(1381,463926291520200745),(1382,1035926876180766772),(1383,60480052510807),(1384,8855473082259450224692),(1385,104465954054279),(1386,7583809553),(1387,7859141737249454235781),(1388,563017030409003053),(1389,16913301621),(1390,77380144799411771899838671),(1391,15302295669),(1392,631425893449098665299034153170),(1393,88860401637201282181955590),(1394,522473088689643597),(1395,1148550411634622633),(1396,1148550411634647209),(1398,131398552502359),(1399,9002857885867424759941),(1400,32039670540121858879045636),(1401,62128917086216),(1402,696328),(1403,62128917225549),(1404,10847216996728403845160),(1405,1080994217999302821),(1406,76473782561602588071297065),(1407,1153061709319749822),(1408,335892),(1409,38217860739756093822885803305158148162),(1410,314472437570309799925858689074),(1411,1130522268155822230),(1412,9335178535351878426665),(1413,3173137230899041058820),(1414,6510305367),(1415,7583793193),(1416,7584178224),(1417,68726255427661),(1418,7933045805483725848723),(1419,968371786755506323),(1420,17114833121),(1421,127008962560169),(1422,387345855059140616),(1423,696342),(1424,307042076661112988414421516332),(1425,522470889196527684),(1426,8523620443),(1427,69825498669141),(1428,9445818463007429754929),(1429,1080994217999442092),(1430,60480052543558),(1431,335877),(1432,1085495069048594558),(1433,117110136447109),(1434,4649056922773817245740),(1435,368681),(1436,5369266217),(1437,3221561380),(1438,11073355817),(1439,77380661434362020106969276),(1440,222655533981702),(1441,34155881006742070077235208),(1442,55531042111529),(1443,1144034165945630846),(1444,62871706577752443080212613),(1445,7584178256),(1446,55531042119757),(1447,508966137896763471),(1448,335894),(1449,9371914346387263750270),(1450,563012082607079492),(1451,68725986992208),(1452,138546250604604),(1453,572025879736918076),(1454,68727262240860),(1455,68727262117947),(1456,4353940564784772931625),(1457,572024230804594735),(1458,531481387455995983),(1459,572022030170726447),(1460,5192893616968061177324143782051902),(1461,1220616),(1462,1098981675319459988),(1463,68727262117933),(1464,5704589329),(1466,140204713058526),(1467,307042983687519092713074475052),(1468,69827377520690),(1469,1148548762098712766),(1470,8523595835),(1471,90712461066248),(1472,604185167070210948325298184340),(1473,283753167957860360),(1474,9408979020803646857378),(1475,55528357437445),(1476,1148557009375576286),(1477,22542538678277),(1478,548905),(1480,63778855886884),(1481,631425288986193351135894478960),(1482,1148557009375445182),(1483,77078319285472674971369662),(1484,563003285440069692),(1485,32038858743756181790359570),(1486,11953940565911384195142),(1487,1148557009174118590),(1488,1135025313731870844),(1489,1098981675319328805),(1490,180229),(1491,68726255394893),(1492,8523849787),(1493,88860401637201282181955607),(1494,531481387656945711),(1495,5704589317),(1496,522476937315917860),(1497,59380540940324),(1498,59929893929037),(1499,77380661380308928101482672),(1500,522476937315917892),(1501,2751774756),(1502,14610393321811267534914),(1503,19276098113640914543315043491970039848),(1504,572024230804987983),(1505,262470492037476332790708486148),(1506,118210252128422),(1507,77380587498732848476881044),(1508,1148557008301703358),(1509,134702322122836),(1510,37480832969660160073408558),(1511,69826908086366),(1512,531481387656732679),(1513,56631627014151),(1514,9003002018100078477460),(1515,68725181653069),(1516,1819512527466668073),(1517,53331616120840),(1518,108312969494662),(1519,6510116881),(1520,68726255132717),(1521,55528558764037),(1522,508967237274173517),(1524,1220649),(1525,60480052568102),(1526,76170185763930494244798588),(1527,73751411787496994084560904),(1528,1040435979473830023),(1529,9335137992517187502225),(1530,972895727079120967),(1531,999917329072046230),(1532,619027450555899340452879679642),(1533,63778855886916),(1534,9408681745291330994326),(1535,1148557009375469775),(1536,522468140417458244),(1537,9408979020803512697013),(1538,981897982156251301),(1539,2271899778577775274351287710793772),(1540,9335137998565105508516),(1541,68725987065941),(1542,8523218991),(1543,1085495069049110703),(1544,73752592523266991143305224),(1545,32988906012692),(1547,56627600588807),(1548,6510313551),(1549,77380661434350473758605424),(1550,1148557009174143198),(1551,13221019656),(1552,1148550411231920273),(1553,8389402718),(1554,77380144848951916751347888),(1555,604183655986736918782690312340),(1556,9445881516150320627874),(1557,68727664967777),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1560,1004420928631717972),(1561,140202162454706),(1562,6789203542329541845093),(1563,14831853662),(1564,9408965499558397796542),(1565,1080987069898653895),(1567,999917328870326343),(1568,999917328869679127),(1569,70126220933327874010955926),(1570,1080983771162443888),(1571,7859209291242790887558),(1572,563013732344234075),(1573,8389001261),(1574,972895731106570438),(1575,69521167678161807784345734),(1576,1144052860663341242),(1577,959366236768223379),(1578,140202162454709),(1579,9445881522748665798861),(1581,522450546083667988),(1582,6510207044),(1583,1026922432013565992),(1584,15089670863666976956420),(1585,712711),(1586,531481387657052207),(1587,68726255534157),(1588,130307430326404),(1589,1139534415481462938),(1590,531481387456012367),(1591,2990405),(1592,8560081976655523119113),(1593,531481387455881295),(1594,13355319364),(1596,5436383252),(1597,4353927053985689821267),(1598,633901773896676362166604251298),(1599,9408978992213592973474),(1600,126457663250575),(1601,1148538315999994054),(1602,722992045518114597826852093956),(1603,68727664902197),(1604,131407277514886),(1605,101166210342935),(1606,122604070322238),(1607,76473782561672966145056988),(1608,1004367593928802374),(1609,9335065929974743072916),(1610,9445872513900143747292),(1611,6789217039383924539477),(1612,55531042029576),(1614,131404995559591),(1615,7584096350),(1616,531486885349703759),(1617,14966071381),(1618,73753367372096930460377261),(1619,9003096605238333579428),(1620,572025878461734974),(1621,92369111253032),(1622,972895731307823239),(1623,311992929976338370547801489474),(1624,7859128219301800099880),(1625,1139534415213011140),(1626,307042983687519092713074475045),(1627,2393586804932303177377161226502148),(1628,10810269458237556883522),(1629,123616465476733269268643844),(1630,9224471041622993944754),(1631,1035925232349929606),(1632,9445872506202488479932),(1633,4280131069391414001684),(1634,53332488708183),(1635,68725987041367),(1636,522469789684899860),(1637,1076465322825850998),(1638,5704802357),(1639,1153060606586691772),(1640,9003002018649834406021),(1641,434198),(1642,77078356138423477673042082),(1643,44535388880904),(1644,92919940694123),(1645,5704687666),(1646,9335133469123128721429),(1647,7248584771),(1648,121510263562405),(1649,1031444175731146949),(1650,9445881521099398504670),(1652,1024062),(1653,5839020054),(1654,9445881516150522241214),(1655,563017029805056045),(1656,5839020053),(1657,1376323),(1658,522469789684899908),(1659,1153061708514320574),(1660,68727261798450),(1661,9335065929974743187604),(1662,77380587633871627650441309),(1663,972895731106570390),(1664,9002984002601856114836),(1665,999917878962176135),(1666,8191327264457945694343),(1667,72846340682231216505757705),(1668,9335137996365948010660),(1669,604184865318429938479590047876),(1670,9445746396616225063007),(1672,180241),(1673,8560068465856640852101),(1674,8191322758109539254407),(1675,73752924623204367514050724),(1676,572025879736934462),(1677,77380144857966262831538351),(1678,9003051565391419875492),(1679,64877025083411),(1680,98966181159044),(1681,6912925715),(1682,9445881507353825247377),(1683,7584202769),(1684,1135039063399170237),(1685,999919528296767623),(1686,62129789599785),(1687,563000534513369133),(1688,35667591764660558150385714),(1689,631424986754742959875395158166),(1690,633901773933556344464017268898),(1691,128108541542441),(1692,69521425955105635693084806),(1693,999919528296767638),(1694,68726725247029),(1695,507957),(1696,8523427187534893187208),(1697,5369282577),(1698,7583735849),(1699,140199679279254),(1700,140201893871766),(1701,9335137994716412084412),(1702,60480052543575),(1703,1148557009375502556),(1704,13503584177088541343783),(1705,794701),(1706,1148557009039925461),(1707,1040432680939102358),(1708,563005483322351657),(1709,51682885648454),(1710,1031425481885646996),(1712,3557138452),(1713,32040297616812779986280454),(1714,55531041947701),(1715,60480052568151),(1716,563013731203326020),(1717,9408979022453182972082),(1718,1026938924687958057),(1719,9445872508950931742893),(1720,1324083581899038729),(1721,531476438915366931),(1722,4686036009552672604239),(1723,13503584176538181550119),(1724,10773348927599706152964),(1725,1139536611148849264),(1726,9408852905719624155286),(1727,62127776063527),(1728,2515298598550835422096582739853378),(1729,36876591452319023630901307),(1730,563017031415988269),(1731,69826371084375),(1732,2576128491667288936085707345477676),(1733,55531042127892),(1734,1022438075987951764),(1735,6510329933),(1737,19948973304261589440970756),(1738,19608202268672881920623616176022528004),(1739,531481387455528967),(1740,77077839584557265688633541),(1741,130857387729065),(1742,1319590975911280644),(1743,32038674249289998237229062),(1744,62129789739056),(1745,1008926177124515936),(1746,262470492037476332790507159556),(1747,62125158744072),(1748,17047535735),(1749,522473088689184773),(1750,549710667369995814319500083332),(1751,8707908163811694452869),(1752,4686022498755535536207),(1754,12685050031),(1755,125906699329705),(1756,13355221000),(1757,1098981675319500964),(1758,119687567288493311217205314),(1759,572010485097619518),(1760,7423676388583081296061342224465980),(1761,9408965508355497230498),(1762,32039855016569794759639046),(1763,1139534415213011077),(1764,50583239688245),(1765,1148550412104376542),(1766,140203907727585),(1767,9335097462319832473769),(1768,1071983720075411495),(1769,140203907670241),(1770,69827377872990),(1771,563013732344258651),(1772,277331515939669825596911108140),(1773,1148550411634647206),(1774,11207573545),(1775,1035941177348726927),(1776,140204713058535),(1777,9335137994716478775460),(1778,563013729055580196),(1779,2150170654704944627616123445100548),(1780,572024229798355023),(1781,104465752727702),(1782,68727262249019),(1783,77078245372373043128402000),(1784,10847144905045612494854),(1785,309519165997544756919495245870),(1786,1148557008704381135),(1787,247613398103503846055725809668),(1788,68726255476821),(1789,4353823459645763911687),(1790,8191327264456402321558),(1791,269899643983874462136911577092),(1792,589329282504707858800415850583),(1795,9297974255951700541564),(1796,12416606376),(1797,26391030702085),(1798,6778691637),(1799,563013732343971899),(1800,104465954152614),(1801,522473088689348653),(1802,122060287959238),(1803,8707908163813708046500),(1804,1564797),(1805,2535563670948496279326199804018734),(1806,1324114368560160774),(1807,463926292795170823),(1809,104465551376407),(1810,97867675459607),(1811,1548336),(1812,118208775635007),(1813,88255274414892394825711620),(1814,140754603163873),(1815,572022029969711174),(1816,2576121063724932449364843182899244),(1817,25994340330651076257693700),(1818,4280135550448905371693),(1819,810717210481524788),(1820,3557064724),(1821,19949416080169151068422148),(1822,55528357437448),(1823,10884056434532395089986),(1826,1044962122311188615),(1827,140204511576175),(1828,531488534885449778),(1829,1134976932871233628),(1830,29140078370836),(1831,123315119627687931564097602),(1832,76473561133181838197891236),(1833,7305658333200229924999),(1834,572022030170824763),(1835,1148550411634647238),(1836,1139536058506838112),(1837,119688268305299409180672066),(1838,1157565308946219104),(1839,43985162919943),(1840,12819202210),(1842,47833319546887),(1843,531476439183843350),(1844,490918750682685448),(1845,2662693),(1846,663558832861343966823993966596),(1847,77380587593326032837787810),(1848,6124886547604452458596),(1849,92368641335345),(1850,9003096605238333579460),(1851,54407786769205916978675764),(1853,62129655382057),(1855,138546250604636),(1856,10773389486384832880644),(1857,734156016010969188),(1859,981897982156111924),(1861,166077403523357972735960376847598039908356),(1862,1035947774888738918),(1863,140200082030758),(1864,574474002033188686918801047574),(1865,73753367372096930460311721),(1866,9003096601389706879145),(1867,1085493417432424617),(1868,1576329145255452749),(1869,123155436830816),(1870,1842018981268070406),(1871,554006529867948068),(1872,1139531116745236676),(1874,1819512527668027438),(1876,88860401637202931449397254),(1877,1837537923642941517),(1878,4612208486565724725284),(1879,368677),(1880,1098979476296089748),(1881,1139537711398051893),(1882,4686022498755535159343),(1883,8389115963),(1884,1040457421158785193),(1885,140200082030615),(1886,1071983719874216099),(1887,311992929976338372197068931138),(1888,8449419526606472929332),(1890,1085469776657326242),(1891,572019281996046398),(1892,8892375605650314879142),(1893,76473450434700800018735264),(1894,572024230804684847),(1895,69826572550191),(1896,815244452360519787),(1897,9335137992517053178016),(1898,626471413245770012427306827944),(1899,8560329707623531487365),(1900,9335178533710396661980),(1901,9408979020804250837154),(1902,121510263562372),(1903,73753035317191154599231620),(1904,4686022498755535536175),(1905,76471347307691621823561876),(1906,9445881516149313994914),(1907,9335065932723052249140),(1908,5838635015),(1909,572019281996062807),(1910,17614319690375608294463698737041571844),(1911,7342632901535245418628),(1912,138548599619708),(1913,2535563671855448907461402672087084),(1914,127005539819670),(1915,76775645023141753129345174),(1917,314468808947960346194156240900),(1919,72846340961457692071968918),(1920,53331011706888),(1921,60480052453383),(1922,9408979020803177095330),(1923,1153061709319626942),(1924,1076464776895651990),(1925,851279296895164548),(1926,631419546256495266526410383522),(1927,5192923329948073403047624855486626),(1928,8264898019585044512855),(1929,9335061429123894853728),(1932,604186074354943536045479067816),(1933,314473646016437503046470615084),(1934,76473819441645366543745186),(1935,5192928284428424314659184190070946),(1938,20605326119331164229889256190315462700),(1942,138001461198887),(1943,6308945987),(1944,1148545463832322223),(1945,68727664771132),(1948,9335137994716478873769),(1949,163857),(1950,138001461330070),(1951,508967235126427693),(1953,1842034377115516977),(1954,127005741096983),(1956,604181237950323950678954369060),(1957,9224371956933029675195),(1958,9224471039423366734002),(1961,77077581330112742876848290),(1962,77077581330115491655917730),(1963,77077876451020516003250288),(1964,56630687858729),(1966,262473816140686350512724017158),(1967,810730955048255540),(1969,9335047913926496157736),(1970,8117540287062857785477),(1976,1040433780048060578),(1977,8523210793),(1980,98967321214996),(1981,572024230805119023),(1982,8301967182756507205777),(1983,9335083949870810767524),(1984,9224471032275668664483),(1985,860289795288826018),(1987,604181237950603217841618567300),(1988,97867675435028),(1989,434217),(1991,77380661420846272550281435),(1994,13221019689),(1996,1153061708514320559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238420c852b1df5 0xe84138452b88b2 0x3a940ab85471766 0x11443968653037e) (w 0x15ac1ab852b01d2 0x2f3c36b86ed0dc6 0xbd4298866f0d22 0x1bc46b3427185ee)) (q (w 0x9c631e82708a57 0x14ae298866f0a56 0xdc41598d0d1e5d 0x14ae304852b06e3) (w 0x151e3488bcf0f81 0x1cc79d8d950205 0x194c22780fe8b47 0x298434c826f04e6))) (q (q (w 0x2eb416682cf0dc2 0x19bc3488313061e 0x151c26d84d90a62 0x14ac38c84c30d06) (w 0x130c38c83710d6a 0x18a45e9825684df 0x1bea12bcd230716 0xd3c12b827380da)) (q (w 0x1c641b882578332 0xa41b9438b8986 0x1f3c0398f3b0b46 0x29c42f384cd17e6) (w 0x14c45668d671102 0x36ec0a58a60889f 0xc4c18782cd05a2 0x179c2f284d90cde)))) (q (q (q (w 0x1a0c2278d671102 0x130c38c83710d22 0x664137838b0a62 0x9be0cd81ef048e) (w 0x1c9416c80d304f1 0x3ac32887530eba 0x1a443738ac915f2 0x8e21c5cd230ce6)) (q (w 0x1f6c0758d9f05b2 0x1bc45f98a390ada 0x1a441a7838b099a 0xbd4454871906e2) (w 0x2ccc1d5423985ee 0x8e469f438b900a 0x91c137838b1082 0x6640f784c30e32))) (q (q (w 0x3a409e41ef8336 0xd5c6c9413d8832 0x360a11cca4b11e6 0x1e4417c84170572) (w 0x1e00387270ef2 0x91e075835708ad 0x4f46d18397000d 0x1a4437f850309f6)) (q (w 0x2294179889d10ae 0x4f620c8d72800f 0x19bc0038e470471 0x14c446188a510ae) (w 0x91c09e863d0d22 0x1a4429888e90cde 0x9740638514800f 0x9bc31e823884df))))) (q (q (q (q (w 0x23cc1ab81810eb2 0x8e629888c31496 0x280438884cd000d 0x215c33782390bb2) (w 0xbcc45286a70d22 0xa840c587c8800f 0xaac1308b331432 0x1a0c1798007107e)) (q (w 0x8c45286a70332 0xd3c6918310800f 0x228400387fe8473 0x14c411c40078046) (w 0xd5c476845a84df 0x9ba15cc69101d6 0x19bc0cc82b90c7a 0x9be0cd86910a62))) (q (q (w 0x21cc66f85a71aa9 0x1ad463f8e368573 0x8c2618683122e 0x1c043dc431194f2) (w 0xaac5998ad30eda 0x29e41378311109a 0x14dc00382b905e6 0x34fc137c1ef0336)) (q (w 0x1a0c48989168573 0x1dec3dc43118986 0x36ec06f81610717 0x2ccc18782cd0dd6) (w 0xc4440d884d0556 0x1a0c003826f0572 0x1e0f785370336 0x1e00380231cb1)))) (q (q (q (w 0x1a4445e86ef04e1 0x1212137c5310cde 0x2f3c1ab8159089a 0x18ac4a98a4b1722) (w 0x19bc348826f0bb6 0x254443541598a62 0x6640ac8d3e84df 0x95a0acc26f0d6a)) (q (w 0x1dec3df425784de 0x1bac6dd80df02c2 0xaac599830f059a 0x9c634188131092) (w 0x5660ac82571dd6 0x56412bc1990c4d 0xae60f780070336 0xe043fd82bd054d))) (q (q (w 0xae44208c5f1666 0x7bc0038159100a 0x1e0cd81990d06 0x35ec26184f31db1) (w 0x2a9a0acc7190c12 0x1d4c11d87730b66 0x15b402481811b3e 0x1a441a783cb1472)) (q (w 0xbdc17a85db1b0e 0x176c7638d4c83df 0x35342cd81ee8573 0x95a0f7c2b90bb6) (w 0x1d8c41f42578a72 0x3d5a15ec02304ae 0x1c5460d85cd09e2 0xc4626188cb1aaa)))))) (q (q (q (q (q (w 0x1e8c1ba87571ae1 0x15ac65784e107da 0x1b9c543864d082e 0x2a9a1abc34f0d22) (w 0xe0611d82d91c6a 0x7141188f251d9d 0x66c12b8006838b 0x177c2ee83568757)) (q (w 0x2a1c51c831d0b32 0x2d04502431d869e 0xd5e3a987590e4a 0xc3c1798a7901b1) (w 0x39c6db82ab059a 0x1ad41888e37063a 0xaf40ac81990046 0x37c56987be81b3))) (q (q (w 0xbcc59982ab06f6 0x9bc0f782711092 0x5640cc83ab01b2 0x1e0cd8007057a) (w 0x1c44d8b191175 0x3ac7ae40d98046 0x33c16d8cd305ee 0x229c459885f1a7e)) (q (w 0x26020f7c00701b2 0x1f7402f8407026a 0x1c647378d110206 0x7f2138c4c31012) (w 0x27ec3c881150226 0x16ac396872709b2 0x40c01080c500ca 0x22dc1e5802181fe)))) (q (q (q (w 0x229c459885f04e2 0x5843bd87c68227 0x25d47718dbb01be 0x39c59982ab0b1a) (w 0x44c08ac8090d06 0x1a4406c81ef1086 0x8c003889b0336 0x36412b819a81b3)) (q (w 0x3fc061837a8227 0x3640898843022a 0x2552003c0070336 0x2d0418a8313041e) (w 0x5e415480e701fe 0x215c0d2819f00c6 0x984413823f113a 0x6546a34063860a))) (q (q (w 0x37c0708e9b0f92 0x984031814b16da 0x397411f812d1c4e 0x49c0038683114a) (w 0x22647888023104e 0x4b400340638046 0x44e561845681b3 0x364011876300c5)) (q (w 0x1b9457d829480c7 0x18c38c8094822b 0x219c0758102812b 0x66e03a82cd024f) (w 0xd8c1fd895b0c69 0x36341668c690012 0x303c7878581191e 0x130c341844b1e3a))))) (q (q (q (q (w 0x7be0c985f30e32 0x3bd4180812b044d 0x48c113412b8326 0x48e18782f30552) (w 0xb34091812b0a51 0x323c37086230c4a 0x48e0c985f30e32 0x24c18a8229044d)) (q (w 0x2db416681930602 0x197432f844702ea 0x39bc2f981ef0246 0x1c6b786830896) (w 0x18c261871904c2 0x66c5b6409381b2 0x24c0a1880d0fd2 0x24e06c8683012a))) (q (q (w 0x29b204accab1de9 0xc8a091c261050a 0x1aa42e3858303fe 0x48c370845d0cae) (w 0x48e73785f30326 0x3840918b010fd1 0x1c6404980c301be 0x36426180070d06)) (q (w 0x24bc41a409380c6 0x8fc59d41238d06 0x1c5478f412b8296 0x33720bac7e9106a) (w 0x40c11f80e71dea 0xb3403a83151602 0x2f1c09588ca83df 0x24c13081ef122e)))) (q (q (q (w 0x130c06c81750566 0x4ae341800700c6 0x8fc03a8e2717dd 0x4ac38a88cb03fb) (w 0x130c003868302ea 0xacc049806301b2 0x2d04502872c8257 0x255417b84a283ff)) (q (w 0x3ac07481ff13f6 0x20a441883cb0042 0x49a010c691105a 0x285c0cd425780ea) (w 0x25546fd8b408337 0x19bc0938f491602 0x694104823f115a 0x285c34880750342))) (q (q (w 0x840cd8b6d0296 0x36426186830256 0x49e159809300c6 0x1c58087e90245) (w 0x9840ca892a8247 0x10407f80e903fe 0x30c4168cb11062 0x9c60618b010257)) (q (w 0x1c1598093024e 0xdc4049412781b2 0x24e03184c30e32 0x45608a83af0dc9) (w 0x1c5446581fd1069 0x48a0fec6830892 0x18c06c81fd0186 0x452091c093024e))))))) (q (q (q (q (q (q (w 0x8432f86670336 0x130c3418cfb1926 0x24c091812701b2 0x364003827100c6) (w 0xa22010ccf30126 0x52448d4063832a 0xaac70840938026 0x22ac17682eb013e)) (q (w 0x1c34186eb059a 0x3fa08ac02101b2 0x1c08a80c31e8a 0x3c62010c02101b2) (w 0x25d45d141158db2 0x3ac1ab8ef51be2 0x2c0408180c501ce 0x48e13080750ac6))) (q (q (w 0x200442b80070d06 0x2fa4011882701b2 0x362093c023104e 0x8e01181270ec6) (w 0x3b22093c3410abd 0x14d42c285c10c5e 0x3e246318b408337 0x20c4130819313f6)) (q (w 0x5d6416881f02ea 0x5d40f7c26103dd 0x8426186830336 0x3644ba82cd000e) (w 0x5c409341758046 0x2561308094824f 0x1c6436c812703de 0x14d4341897502ea)))) (q (q (q (w 0x1c010802301b2 0x28645f8832482eb 0x1aac17d89891956 0x1a0c04a826103c6) (w 0x25600380210a6a 0x5c404a8b8d0245 0x1a0c0ba8b6d02da 0x48e003802101b2)) (q (w 0x30c1768b010129 0x4aa04ac0d901c2 0x2546a58b01103e 0x36426181230186) (w 0x8e00380210046 0x37c43a68d790629 0xa541ab81ff059a 0x40c06180c501d6))) (q (q (w 0x1fa403a8b01165e 0x8c0a381430fe6 0x9b429c85630d06 0x8e003802101b2) (w 0x2a242b0821b0379 0x98c190809f03c6 0xdec06c409584ca 0x19a2091c0210046)) (q (w 0x3ae404a85590da2 0x14d42c38dcf02d2 0x3b5c09184371b6e 0x3642c386831d72) (w 0x24c00380210046 0x8401185870896 0x1cac3b44007800e 0x2d0c57940218486))))) (q (q (q (q (w 0x1752011c3f1047e 0xf5c3014093999e 0x3cf423982210af2 0x256386870f0cbe) (w 0x28b446082e316b1 0x48e15581ba81b3 0x24e457f412b9da2 0x321c46087151b9e)) (q (w 0x14d42c3812b108a 0x13b42ce880d0b2e 0xc1406c412b831a 0x26441680d9942e) (w 0x23120bac8c51166 0xfc424140d981b2 0x3154462419b917a 0x2c0441641ef911e))) (q (q (w 0x7be06181ef0556 0x3b6c0ba866d1181 0x1d40818a1701ce 0x20b446288b3101a) (w 0x7be45481ef06f6 0xfc4114812b1139 0x6347388b4b1622 0x211433980d9105a)) (q (w 0x231445988a903de 0xcbc43f412b911e 0x165c64388c11966 0x19bc5fd83290b3a) (w 0x2304065819a83df 0x20b40f7889d190e 0x23142ce859701b2 0x22cc095866f111e)))) (q (q (q (w 0x211407c817481b3 0x223c095866f01b2 0xd240bc894481b3 0x166c2cc85670ad2) (w 0x223a095c4ed0d1e 0x38454c417581f2 0x19a41768a9083df 0x10741308ab302da)) (q (w 0x21fc42288a90d4e 0x19c4339866f1182 0x7f6406866b0cda 0x271461582ed1181) (w 0x2034559868902da 0x321c46042218b3a 0x8ba131c59d0b2e 0x884422856902f2))) (q (q (w 0x7f4347859b0b32 0x336447e41fd918a 0x165c5d98153105a 0x98461a41538d1e) (w 0x7f44548153108a 0x4ac44e859902ea 0x4ae44788c501b2 0x1e920a9c4a91e65)) (q (w 0x5d600a800f0032 0x230433684b11cfd 0x300c50b882c83fb 0xb6c42242218556) (w 0x88616684990442 0x1c4c5dc8a851151 0x267c28788bd06ce 0x159c35385970442)))))) (q (q (q (q (q (w 0xb34347859b0b32 0x36409588c503fa 0x32545dc88a88443 0x142c286849906ce) (w 0x66c3898b95099a 0x159c110830f05e6 0x1a9c2cd85990b2e 0x364462868f03fa)) (q (w 0x13f427b800e8443 0x1c4c62b8b8507a2 0xaac6b5882d142e 0x2114454841d04c2) (w 0x19c4339866f10fe 0x4ac40682210cd6 0x4ae44788c503fa 0xd240bc8d491af9))) (q (q (w 0x166434785670ad2 0x11aa0fec89d0b36 0x7f2110c41d08ea 0x2314447812b01f2) (w 0x13345e740d981b2 0x166c2cc85688257 0x4ae346812a83fb 0x19c4082839101fd)) (q (w 0x21fc068849910c6 0x21fc0688a050986 0x3cea142c4c304e3 0x4d43ef828981a2) (w 0xa14292847510fe 0xa161fd8719111e 0x297c765847504e1 0x9c64478719050a)))) (q (q (q (w 0x3df2142c0e70201 0x349c17987df01f2 0x16642ce868d0dea 0x349c09a87de857b) (w 0x9c445e82bd0b32 0x2af2138c88f01b2 0x159c45942bd8be2 0x21fc110834906b6)) (q (w 0x166c2cc8e4b096e 0x9c4460866d0d1a 0x2dfa138c88f01b2 0x15d4416855d00ea) (w 0x5e42b788b3031a 0xd2432c86670552 0x166c2cc847108da 0x1d418481a28623))) (q (q (w 0x37ac154882d02f2 0x321a1b8c2f304c2 0xdc21bdc59d0b2e 0x1b0c1bd884501f2) (w 0x16642ce85971232 0x230433680d9111e 0xeae1b284728723 0x249c07984250132)) (q (w 0xa821e8c2ab04c2 0x25d4017818711aa 0xf443d28aef14fe 0x98440682ab124e) (w 0x13140ba43d18d0a 0x1c647374175897a 0xbcc1548193142e 0x16642ce880d0dea))))) (q (q (q (q (w 0xaa2224c2610d1a 0x22cc0fe81791396 0x1a342cc859d0892 0xf4441680f904c2) (w 0x253c15141fd82ea 0x285c15687190b82 0x165c0cc88211152 0x96466d43d1908a)) (q (w 0x211407c8a7d10fe 0x364138839103fa 0x33641544449911e 0xbcc1e8882d0892) (w 0x211406780f90dea 0x16642ce868d03fa 0xe440ba888f01b2 0x4ae06c812b04e2))) (q (q (w 0x5d607980fb0f49 0x7f617980f90545 0x9c62cc859d0dea 0x159c0d08a631165) (w 0x11cc154834902f2 0x170441680f900ea 0x66c26682f30556 0x10744be86f504e2)) (q (w 0x19bc460887f1152 0x19ac31c866d0ce2 0x223c2cd85990b3a 0x19a21c8c2610dd2) (w 0x14d42c282fd1e3a 0x1a342b3819b1166 0x9842cd8599101a 0x13344be43d18d0a)))) (q (q (q (w 0x1a341e8834908e6 0xc421e8c6e9083a 0x198c1a48075183e 0xaac2368471105a) (w 0x1bd413884cd05e6 0x167423d868d12fa 0xf4413086e90b32 0x21fa138c0f9113a)) (q (w 0x39c0ba8ad7163e 0x292a0bac2ab04c2 0xa9445981790d26 0x20b415581751aae) (w 0x166413888a9033a 0x5d6447889d04c2 0x3e448c837116b1 0xe442cc81751182))) (q (q (w 0x159a0bac88f113a 0x194a138c59b0b32 0x3364154825911da 0x1bd417986730b36) (w 0x1a3407c85990b3a 0xc447c5882c8623 0x223c0958175108a 0x2594218412b81b2)) (q (w 0xc462d38c8682eb 0x11521b8c3a10b75 0xe4663983bd0c9a 0x10321e8c5a90c29) (w 0x11261c4838f0fe2 0x3341ba834b1dd9 0x1cc43d8105018a 0x1f54427840d1db2)))))))) (q (q (q (q (q (q (q (w 0xe3c040800710fe 0x12f4354838908fa 0x2a2c238440d87c2 0x21dc0398c6b023e) (w 0x10341f084490faa 0x12f42928527026a 0x113e14487d68893 0x1124206811f1a76)) (q (w 0x12f42928527026a 0x47c635844e823f 0x149c09a8449081a 0xdd208fc4bd0a4a) (w 0x38ca206c1031882 0x414609804300da 0x1d4142444981fe 0x113e0678448850b))) (q (q (w 0x2102241c0430209 0x19a2242c9b51986 0xaa2251c1470292 0x27c408244e180b6) (w 0x20ec040883c89e3 0x145604087ac89e7 0x4c3fe8529800e 0x2ee2295c017001a)) (q (w 0x224437a4547865e 0x16361eb86328adf 0x260a2cdc68d112d 0xb3422e84330b4e) (w 0x5147b845a392fe 0x1dda2d5c5350b06 0x47a2d9c3df0102 0x19cc41d45d589ca)))) (q (q (q (w 0x18ec36445dd8ce2 0xd6c2bd45df8d8e 0x3cc19045f38bf6 0x2d7c3b0460181f6) (w 0x2c4445e462396de 0x18a62768bc88c4b 0x3fc08280430669 0x1a9c38e4335866e)) (q (w 0x6f219bc45d0dca 0x11760b5855d0062 0x338c315c4c1087d 0x1a64646846c8c5f) (w 0x42c17846358cbe 0x94578410b98a6 0x41421a84310086 0x11c2b5463981fe))) (q (q (w 0x1165e98103008a 0x18f621282691629 0x195e191832508d5 0x16fe3b387b70b7d) (w 0x19ae34f869d1be5 0x1b1e20b84d91591 0x52c32583110ab5 0xc4616e827504f2)) (q (w 0x1b5e040800710f1 0x207236cc66d12c5 0x1b8e41d89b51672 0x1bbe0a281490afd) (w 0x1bee41e800709e5 0x53c5d881eb033d 0x1bfe16e830c829f 0x128a380c5c11811))))) (q (q (q (q (w 0x1fa23abc41d0d06 0x34b41ba822918e2 0x5140a183f11b42 0x51400988ea8ec7) (w 0x11fc6ad47698292 0xe7c1cd4777882e 0x16a43088b9c8ef7 0x1e8e35387568f37)) (q (w 0x30723e0c8f709bd 0x161c40247db89da 0x1f7e3568f808fbb 0x177a3f8c2e316b5) (w 0x385a3fdc4410932 0x1fea3ffc1490286 0xdba3fdc3290a82 0xe52407cc73069a))) (q (q (w 0x1a64251481989fe 0x21562e6855e9043 0x218e35387131509 0x50c34085c10abd) (w 0xf0449148658292 0x206627c881890cf 0x1c3c32f85f50755 0xf341b243ab8e1a)) (q (w 0x22ae4ee843090e3 0x23560a481431455 0x19b42548bbf09c5 0xee43b98d810f42) (w 0xe8c2c387c70c06 0x11fc69686130fd2 0x3400b899f193e 0x20343f981d90026)))) (q (q (q (w 0x204c1f885390bb2 0x157c340881689c7 0x5240a185a70d7e 0x1c3c5cf871e91b3) (w 0x1764378881b11bb 0x2882470c2f3099a 0x1f72475c80d0fe6 0xf04301876313ca)) (q (w 0x1c443fc88eb0772 0x182440d86a70f46 0x327c23f84cd03b2 0xe8c69687e905e6) (w 0x1f144cf83f10c26 0x4c00b800d0a52 0x1d8e61681be83b3 0x1ffa3eec80d0fe6))) (q (q (w 0x1c3c3d6880509c6 0x205c38f84a90b52 0xe8c3ee881b03b2 0x3684309823b0b4e) (w 0x141430482f311c2 0x267c64f84cd07e2 0x7660098017001a 0x12b435f8b4f1245)) (q (w 0xc3c40687f31d6e 0xc4c118823b08fe 0x20343f987d889c7 0x1eac4f287f88fbb) (w 0x206c19488d90f46 0xf0426b85a10c26 0x4c0068017078e 0x12bc3ee47f387e2)))))) (q (q (q (q (q (w 0x205c29487c50fe6 0x11fc189823109c6 0x5c1878c9f133e 0x138e1f88013001a) (w 0xbcc0a281471789 0x7660ec84e28fbb 0x1f7a271c4b1132d 0x235a3efc38f0712)) (q (w 0x177a3f9c32b0b5e 0x1274624480d8962 0x236633689d891af 0x29f2406c2cd1019) (w 0xea429348e189da 0x330404988de91d7 0x6bc40d40938986 0x39423a84c30f46))) (q (q (w 0x51c18a82cd052a 0x1a140ec88010286 0x5c00685290f8a 0xff429241af8026) (w 0x24c2ea8ce309de 0x39423a84c31966 0x51c00b81d3052a 0x237e3428143001a)) (q (w 0x14a43e287dd061d 0x23b60098017001a 0xaac14948f7859a 0x23dc46f48fb81ca) (w 0x18240d782410036 0x14a43e281d91002 0x6be00680170026 0x153c671835b0afd)))) (q (q (q (w 0x11d465980930baa 0x23b4166829501ca 0x74c30481af1012 0x5240a28143028e) (w 0x1f1434281d91002 0x4c00b800d0a52 0x2c0415587e88127 0x51c47a82950186)) (q (w 0x6be342826d0286 0x3429487570f89 0x1fa447d8013002e 0xb343668315047e) (w 0x51c3428093035e 0x24e00680170286 0x6be33680d11155 0x149a0ecc4b7059a))) (q (q (w 0x24c17845278976 0x1eb20e9c1d303be 0x30c06882950d16 0x4c0068147002e) (w 0x36ec3f441df8286 0x77c0a1868b1602 0x277451f454f83a6 0x1fe4455c4b71013)) (q (w 0x74c17181df0a9e 0x351a049c093102e 0x51411741d381f2 0x3404987d30ce6) (w 0x1eb2049c013002e 0x35f411080e7163e 0x24c192832309da 0xc8c537847283bf))))) (q (q (q (q (w 0x35aa2a7c093064a 0x1fca46fc2610d0a 0x153c6d147f38966 0xe4c07c847309de) (w 0xc941c3838d0646 0xf943e0454f8126 0x35439648ed87da 0x1a6c50548f58192)) (q (w 0x23ee345843e91ef 0x3a7a48bc47b08e1 0x19f416482e502ae 0x11e4265843e82af) (w 0x2043d683250642 0xe342a783df0a52 0x132e0498393070e 0x304c33ec64b1e65))) (q (q (w 0x126417380cf123f 0x9b4496cf871257 0x2043d683250642 0x153c1ef85290f62) (w 0x24c1c98387071a 0xbcc15582a6925f 0x15b468c80e702f2 0x176c51e8c7b150e)) (q (w 0x1ec434d8691069e 0xe342a783df0a52 0x24de0498393070e 0xb5c1748ee11245) (w 0xb5e43484b9094a 0x3ae43d58a0b0b52 0x1a6c1e589370f8e 0x1ec419083170f4a)))) (q (q (q (w 0x153c1ef86910a52 0x24c1c98387071a 0x24ee1718868926f 0x153c1ef85290f62) (w 0x1eac1c98387071a 0x24fe04983211d72 0x1f1c49f86990fdd 0x1ea40498325064e)) (q (w 0xf7c75d831c8fdf 0xe4c1c3838d0a9e 0x98415587b90126 0x24bc3e989370fde) (w 0xc7626585050f52 0x5e418289a70551 0x98403a823f146e 0x24b43e944cb863a))) (q (q (w 0x1eb419283210996 0xf7c29487b10102 0xe4c1c3838d0a9e 0x2abc22344cb8126) (w 0x1eb4192832117d2 0x132c3dc831d0102 0x153c1ef85290f62 0x24c1c98387071a)) (q (w 0x6c46eb8246863b 0x14c4139832d0472 0xd3c0da8bb91ace 0x164a0dac5a9105e) (w 0x132e2c1857b031a 0x8c4491869d190d 0x184c30a83ed07ca 0x6d43e384cb0bb2))))))) (q (q (q (q (q (q (w 0x1eac2d48157105e 0xc7434586870fa6 0xc5c3d283270c12 0x2043d6866d0646) (w 0xf7c34885290f62 0xe4c1c3838d0a9e 0x139468141578126 0x1904324845a836b)) (q (w 0x19a424a8018863b 0x34a23f7c53506b6 0x49c5b6855d0b0a 0x24b629a834102e2) (w 0x24be1418a090abd 0x24de6298421058d 0x47a49fc6ad1e99 0x38740af411f8e2a))) (q (q (w 0x1c8439687490eb2 0x40c024802701d2 0x1d451b81a5020a 0x39a43614027847e) (w 0xb5a11ac2e9046a 0x16a434d89971b62 0x336c06d894a85af 0x14c44618c649297)) (q (w 0x254e17185de92a3 0x8e24abc9511245 0x8e603680650d2e 0x256e1f584ad0a1d) (w 0x111215ec35b0579 0xf47b249659702 0x260e2e1855692fb 0x2d1a4e4c0f116a5)))) (q (q (q (w 0x13ac2728ce30c56 0x20d2315c687083a 0x272e06181691602 0x52c4e58e391099) (w 0xf5467149cb8186 0x10743e8846f0912 0x277664f88ca93b3 0x1074222803d1391)) (q (w 0x27ae44386871396 0x18c403a82511069 0x11c41a483d706e6 0x267c1f084cd1196) (w 0x12fc671850f0a16 0xca45ef87e50932 0x18b638d862c93e7 0x1c6e1eb83db08e1))) (q (q (w 0xffe3f283ff0c59 0x28161b78bf50a11 0x36b404280530141 0x12240e88249044a) (w 0x18b438d8c050c0e 0x28141f083f11196 0x14145ef87e513e6 0x12642aa83291a02)) (q (w 0xf44f589d912ca 0x272c20e84450886 0x14e40d88870d0e 0x14c452862b14f9) (w 0x1c9a029c88713d6 0x216032806d0152 0xfac23e80a91b49 0x1ee4032806d07c6))))) (q (q (q (q (w 0xd841b9836f180a 0x2314239834906b6 0x92601e832910e6 0x10741948c3f06e5) (w 0x11f471f4607910e 0x15b460282070302 0x18c42ec83d7129a 0xfc41f588cb04a2)) (q (w 0xd241b783e107c6 0xca443988c508e6 0x1d403288351176 0x2f7c3f285550c0e) (w 0xcec1248da90652 0x10740298475114a 0x19cc13b4249910e 0x19a412c827f109a))) (q (q (w 0x8a41f086370d9a 0xb3418a89dd0a1a 0x13fc67142778296 0x107413b86e50d52) (w 0x153423a88a50d0e 0x133444384390aaa 0xf6c1ff427780a6 0x9fc27c8c0484ff)) (q (w 0xca45ef855513ba 0x92413b88a5099a 0x14c443833b08ea 0x30633080c08493) (w 0x169c2e089531199 0x272c3438bd50932 0x40a13bc8870492 0x2b8c13fc0650092)))) (q (q (q (w 0x8442f587c30eb6 0x11cc1a4856b0ace 0x66428584cd16ca 0xffe3048499083a) (w 0xa94730816d0559 0x1d40d081790552 0x22ec6d483ff106a 0x155c73a86650a5e)) (q (w 0x2f540a5881b04ee 0x229412489cb0d0e 0x9de443805308ea 0x126413b899f1195) (w 0x272c343824917aa 0x221c0298475114a 0xa40558df68493 0x2c0460b83730206))) (q (q (w 0x11cc41a834900ea 0xfac46584cd0b16 0x21cc287899f0a16 0x229429c841d0296) (w 0x2f5424c805308ea 0x221c34382490aa6 0x133453342779396 0x232c4ee883507e2)) (q (w 0x22ea1ffc5850b0e 0x107412483ff04ee 0x221c0298475114a 0x2d4441a405381f2) (w 0xd6c522424981ce 0x130425d800e84ef 0xb9c75643ff92fa 0x154e49e88ba8a9b)))))) (q (q (q (q (q (w 0x20d46b68f8b1099 0x13ac236455580a6 0xffe23a841d07fe 0x2d1c3dc84eb1a09) (w 0x111426084bb01be 0xffc0bb868b11f6 0x154a0bbc475083a 0x52c277881b0fa2)) (q (w 0xca423a88b10cde 0x15544528177007a 0x5de44380530492 0x92620e84e508d9) (w 0x29a1ffc4cd1845 0x154a094c0a10252 0x8bc42645538cde 0x181e0c680990aab))) (q (q (w 0x22c4337814b0aa6 0x18ae01e89c90652 0x5da2a9c5531161 0x9d2315c0530c56) (w 0x1ee2316c0c305ce 0x37c1438281124e 0x52c01c862d109a 0x2132140c88702ee)) (q (w 0x111424c868b0a9a 0x10740a582810882 0x14c458862b0cde 0x39c6824281910e) (w 0x2ac407f84cd0f72 0x2d1c71c884d0a16 0x30c01c8499098e 0x3a84222843f114a)))) (q (q (q (w 0xa0446686831966 0x14c315841d0296 0x181c6d44281910e 0x1d6c4c5454d81f2) (w 0xda4287850d15c6 0x2c2a303cc6d06da 0x181c08281030156 0x14c45d980450666)) (q (w 0x22c443988bb0aa6 0xd9c499840c8aa7 0x272404c460786d2 0x154c0c6855502ce) (w 0x22940cc844b0296 0x19bc140854d08ea 0x221c02981771162 0x7d40f5831480a7))) (q (q (w 0x7d629a857e82ef 0x262a140c1791775 0xb8c466454d8ece 0x206c06f838a8aa7) (w 0x1db44c3438b8556 0x1a2c1c582ab1036 0x21340b08167109a 0x3ac03082428aab)) (q (w 0x1d943ae872d0ed6 0x34c18a830f0416 0xb7412e825b04ea 0x21cc46288350aaa) (w 0x225c00388cd0296 0xb7442c8b3a80c3 0x18ae5cd830e8aab 0x1d431580e90205))))) (q (q (q (q (w 0x15544628b3b0456 0x225c4438007119a 0xb8c439814b00a6 0x23342d485b700c2) (w 0x14c44b8887000e 0xad41078b3480c3 0x52c462819f0626 0xb4c15a830e8aab)) (q (w 0x23142dd87af0e56 0x225c4438007119a 0x2ce2315c06100a6 0x8ac31583a1073a) (w 0x2cea2aac555047e 0x15560a585550466 0xc54187820b1669 0x213416e825b02ee))) (q (q (w 0x22c42aa883502d2 0x1c46688c500c2 0xb0c0298897110e 0x1c466866d0c96) (w 0x1860298897110e 0x14c44b80070aa5 0x37ea161c315110e 0x1e5c39285bb1e92)) (q (w 0x14c402f8df08aa7 0x3d2401a8653014e 0x2d043da85bb0a72 0x52c06185530ea6) (w 0xd639387371cda 0x3a420c80c50165 0x4d4203890b006a 0x12641d184b1114a)))) (q (q (q (w 0x2d7c34f8e0f056e 0x2cbc3f288cb166a 0x20d411e823f0466 0x8a43458873118a) (w 0x19b4171830f0416 0x23340a586d9109a 0x1baa01ac0070d22 0xe2c3b687b90216)) (q (w 0xaac0b0816715a6 0xb8c18782f3006a 0x1b64426868b0586 0x1c466814b00c2) (w 0xd64438053112e 0x308c5af83bd1245 0x12c42878d53161a 0xe6419c40538cda))) (q (q (w 0x2ce11e8a3080c3 0x23ba085c67f0b45 0x19fc21984310652 0xe2e2728d3a8587) (w 0x110a2a9c4f919c5 0x1556345842101be 0x168e01c80b70645 0x922315c717176d)) (q (w 0x11d42218cd11a42 0x92621186870976 0x18b62548bd70a1d 0x12241e783a91d0d) (w 0x100c1fe8e86879f 0x18de48485828807 0x1f4407b80f10cad 0x1b3600480e28caf))))))))) (q (q (q (q (q (q (q (q (w 0x1b661fd84011d0d 0x1bae07d80f30fa5 0x2ec239bc3d91901 0x19bc2d68aa703ce) (w 0x1db6280884c8b5b 0x18be343862f1d0d 0x2dc23684910cd1 0x2ec33440b7816a)) (q (w 0x110c222848d13b2 0x14d4343841d016e 0x4340608496816f 0x10ec21c8ce309f2) (w 0x169c27140bb883a 0x1a1c47885571096 0x10e64ea8f0c8183 0x6d42218cd112dd))) (q (q (w 0x9dc31784bb0716 0x2da0dac687083a 0xd8465642778016 0xe468e8f788877) (w 0x1f4c1a084450186 0x10743f682770876 0x161c7bc443b8d0e 0x10fc06183b30aae)) (q (w 0x10ec7438ce31a02 0x10ee29a8687083a 0x107421d835b1899 0x273c3038af28877) (w 0x20fc20e881d00ea 0x138e424843b08ea 0x6241ed85010c09 0x14d422f857f0af6)))) (q (q (q (w 0x258474341898b0e 0x27c5ce826b072e 0x1764390857d0efe 0xdd4309806d00ca) (w 0xfc429c8429106e 0x5941a480a91092 0x2ec2ab85a71a3a 0x3c420e847306b6)) (q (w 0x1f4c23a883f0312 0x14d421d818f1dae 0x27e27185870d0e 0x30405dc0f10175) (w 0x158c29c8475107e 0x10e442682bd0c12 0x63c76b87d3083a 0x27c34385851d26))) (q (q (w 0x302078c7ed0a6a 0x6d405b883f19c6 0x18242b1853901e2 0x107421c884d057a) (w 0x3a4c0c78ed70fa6 0x14d404f86870b0a 0x2ec13b40b78fda 0x170c2ae8e870177)) (q (w 0x1a1c3f6899d02e6 0x27c2c282bd0a6a 0x338a060c00b016e 0x3042e285570176) (w 0xaf429a86870fda 0xdca05dc09f0b0a 0xd2403a81a113a2 0x213473b8e5702f2))))) (q (q (q (q (w 0x182429a85630a72 0xe422340c18b0a 0x17144cb81730932 0x39d42ae884b0b4e) (w 0x158c343853911e2 0x3c62c286090a6a 0x1f4c1b081951525 0x2ec20e80f10682)) (q (w 0x27c05b881d0182 0x34ac1b2409f8d0e 0x244c37240b79906 0x30607c84728177) (w 0x1b4078c0650e4d 0x26aa0c4c40d02e7 0x3444de41b58932 0x130c238883b04d7))) (q (q (w 0xf3c0da883f0a2e 0x20fa13bc6fb079a 0x9dc77381b5836a 0x10e635d840884ef) (w 0x11b221dc2770752 0xf3470a44e381f2 0x145c27184231d0e 0x10ee1d483cf0876)) (q (w 0x39c09882f315a9 0x100c1e987cf1a22 0xf3c28e84bb1d0e 0x20f4040883b0752) (w 0xea421c88490876 0xd246a1427784ee 0x20ec040883d08d6 0x1b643e784bb0916)))) (q (q (q (w 0xf3c1f08517080e 0x39ea0dac1b504ee 0x8ec63042778b52 0x9dc30c802b0706) (w 0x2ec45dc8c671942 0x20fa13bc5310b52 0xb8c0d743cf8962 0x186c37041af896e)) (q (w 0x13fc74343d38dca 0x103c060440389f2 0x10ee2668e148873 0x145e20780d10e45) (w 0x14762fa84fd1711 0x27da2facb7d1c61 0x161415e46078656 0x17a62f486f6857b))) (q (q (w 0xf8c37983c306dd 0x1b64292462f89ae 0x1e5e02581028d77 0xdbc1bb804706b1) (w 0x135c1f18508808f 0x5dc757854a8f6b 0x14d42c3818e8fa3 0x9a407982a4831f)) (q (w 0xca46dc846e8fcb 0x1b8242cc41d0882 0x162c31848ef8986 0x24262668c368c63) (w 0x13ac493c4c11d0d 0x24262448909107e 0x20741f882511091 0x17c03a836f0252)))))) (q (q (q (q (q (w 0x1bac23788590692 0xec419e8bdf0f9e 0x20fc2208329074e 0x24242778403083a) (w 0x216420e84e290b3 0x142c26684e290b3 0x107424c84c1107e 0x84c72a8e1a89c7)) (q (w 0x1bde34d86f7120a 0x20fc20e83ff08d9 0x9444f4812887ff 0x20742668c9f1092) (w 0x38c0088b011b5a 0xe9c1d88bdf0f9e 0x1a0c21f8cd10652 0x1fb441f83ff1096))) (q (q (w 0xe1442c80c3083a 0x27fc20e890709c6 0x44366412990b2 0x3fc0738a1e874f) (w 0x4a420188590186 0xdbc1a480c08253 0xb3449843ff883a 0x30ec4fd8981014e)) (q (w 0x1fb442288490e3a 0x6340de44e38dd2 0x29c43886cd8b12 0x30ea271c4e304a2) (w 0x48412280a10d9a 0xd6c7438947021e 0xe42718ea91086 0x2f541d380e30066)))) (q (q (q (w 0xce405486830182 0x1e0439387cf1096 0xda424c84b10eaa 0x30b402f807300da) (w 0x143440e8043185e 0x3fc6a981050a1e 0x1fb442288371602 0x20fc346841d0852)) (q (w 0xffc194812908ea 0x16246898efe8073 0x1f4c1b283ff831a 0x138e3f68089011e) (w 0x25540df8b670625 0x46408b850705be 0x30427180a100fe 0x94439380a9015e))) (q (q (w 0x39c021805f00da 0x4143c8878d103a 0x20dc5928b0101fe 0xf84346841d108a) (w 0xfc442483e307d6 0x20fc01c83f30f9e 0x1e4201cc12908ea 0x314592810301e2)) (q (w 0x211441b83eb07c6 0x624617407f803a 0x1fc0628d530a1a 0x39c20e8845106e) (w 0x11d441f80390dd6 0x30bc5de407f8252 0x3146a98727015f 0x20dc5d2810300ca))))) (q (q (q (q (w 0x11d441f8039108a 0x43458b40f18252 0x8545ea410d84d2 0x15044cb884b0d06) (w 0x1f4c1ff881d0342 0x210c1ad8e87021a 0xca40308849156a 0xdcc06083f10a0e)) (q (w 0x10413f804b06ea 0x20dc61787810e4e 0x107421487ed108a 0x2654055807f0186) (w 0x20fc01c80f101fa 0x2f5203fc12908ea 0x1c9c341804b183e 0x308c5de84991096))) (q (q (w 0x20fc42288370a16 0x3c02086c12908ea 0x1fc39387cf0096 0x20dc066810d185e) (w 0x265405580c3108a 0x20fc01c80f101fa 0x14ea01cc12908ea 0x1a6c5af899704be)) (q (w 0x2f5203fc66f0d1a 0x1fc4258683098e 0xdcc28383290672 0x4340258c2d06ea) (w 0x106c39380650206 0x33459280af0f02 0x211441b80c3018a 0x11d441f84290896)))) (q (q (q (w 0x1fe01c83970252 0x20dc61781730209 0x4a423a883f108a 0x2ef2078c039072e) (w 0x211441b80f102e6 0x4a423a883f020a 0x20dc05740f180fe 0x20fc01c8397108a)) (q (w 0x2f52057c12908ea 0x27c19d8365074e 0x4362638683070a 0x4345ea8aaf1095) (w 0xe9c42086870676 0x1a3442183651d52 0x802086c349070a 0x1cec4aa82f3010e))) (q (q (w 0x1a0c3b989fb1406 0x212c26b8c2d0932 0x1c7416b8c9f133e 0x21043e983ff1092) (w 0x27c1b0818d0306 0x2c94060810d0ac6 0x2bc3aa80ff01ce 0x41403280f10152)) (q (w 0x211441b8b01103a 0x1a34374841d0fda 0xe5c0948475107e 0xe603f80970072) (w 0x1f3c03983f30819 0x11d441f841d0072 0x2dac5ea40398252 0x26ba03fc32906da))))))) (q (q (q (q (q (q (w 0x2504189830f0f1a 0x19b40eb40878d1a 0x156c3108556812f 0x1f4204fc58b19c6) (w 0x27c4208adf00fe 0x25c42586830b8e 0xc540f58bd9103a 0x13e43c6873f0fb2)) (q (w 0xfc424c884909fe 0x21c17b82f316fa 0x1184201839707c6 0x11d441f8039099a) (w 0x2c9441b88450252 0x142c0948475107e 0x13340948475107e 0xe4266850d0072))) (q (q (w 0xe60948475107e 0x1fe343834117a9 0x1db2043cbe112ad 0x1c4c62b409f8072) (w 0x31f4111896c815f 0x24e2078c6a70e1a 0xc3c16686e50ba6 0x1a9c24c87ed05e6)) (q (w 0x168c0de410d9096 0x180c64485770af2 0x39c2398db5074e 0xca45ea80c301fe) (w 0x8a419b87430b42 0x176430986170b4e 0x1d440e810d0e22 0xfc464f840d00be)))) (q (q (q (w 0x1fb442288370a0a 0x27c24c841d0896 0x1a9c3418397070a 0xe442680af1092) (w 0x3c438a883f1096 0x21343f6884b0d06 0x43604f84990072 0x2d40ef4117879e)) (q (w 0x2a846818cd10886 0x212408b841d08ea 0x126404f8039109a 0x11d438b86ba822f) (w 0x27c24c8039109a 0xe2408b83cf0253 0x27f42204117821a 0x21242d489db0652))) (q (q (w 0x11d4550812901ce 0x107417184b1107e 0x12641c48039109a 0x45c3438841021a) (w 0x24e41f782a2821b 0x1a0c38980f0822f 0x60e4928dc28253 0x288207bc0f71a29)) (q (w 0x48405341898896 0xcdc17782030142 0x8a424b85a7021e 0x2a8c74384090c26) (w 0x17c0c483b9078e 0x327c1fb840d0f9e 0x1a9c094884907e2 0x127c257884b0d06))))) (q (q (q (q (w 0x211441b883f0962 0x27c01c884d083a 0x43e08687ed0932 0x276c51886111091) (w 0x1c34194871706de 0x33a44fe82f30882 0x47c420884b05c6 0x39c24c82490d5a)) (q (w 0xd2423a841d1542 0x213404f810f0442 0x5cc3c8411f8072 0x40c25c84a5018a) (w 0xf5c3ed884b01fe 0x20dc08f8e870772 0x27c110810d108a 0xe44268aa101ce))) (q (q (w 0x27e0878475083a 0x1812086c4bb124d 0xec41a1410f8446 0x19841504037806e) (w 0xeec1c8411f8e22 0xaec0fc8f828243 0x160423482a88313 0x75e2c4818d0ac2)) (q (w 0x16042c185350b25 0x183c1a481a302f2 0x1d40cc8b3906e6 0x68c2ec8dd083bf) (w 0x166a100c23f1a5a 0x31bc03042158d22 0xac0f8854106e2 0x97e2b18b028493)))) (q (q (q (w 0x2f1216bc67511ad 0x11c433383490e52 0x2eaa16fc0f908da 0xbbe22b84550c9a) (w 0xe461b183d51871 0x20e19e8083076d 0xcf64378007109d 0x984148829d0e65)) (q (w 0x14d40b68ede874f 0x88c15443b18d12 0xede0c981410447 0x4429a88e50afd) (w 0xa6414843cf884a 0x3b7a14cc2610576 0x14d416582970506 0x108432f800b0d12))) (q (q (w 0x15f205ec0bd084a 0x2e405e8299079e 0xd8a05ec6890a6a 0x15f415483d701e6) (w 0x19a416280110afe 0x1a2429a8261017a 0xa5c14388068533 0xa641d380df016a)) (q (w 0x19a416382c1058a 0x1a241308535017a 0xa5406f83b0817b 0x78c0b68559040a) (w 0x1a2413085350326 0xa6605e80170016 0x1c142ac85c5021d 0xa9433481e3050e)))))) (q (q (q (q (q (w 0x2d405c83b70552 0x2f400b868904c2 0xa642be857f07ae 0x81414a40b98a6a) (w 0xa66344816d0ab2 0xa640f180ef076d 0x14d400b80bd0172 0x109c55640b984c2)) (q (w 0x17141c7829503c6 0x5c42ac8363100e 0x155a05ec6890012 0x170478e83d31dba) (w 0xd7c1db860512ea 0x6542bf857d00b2 0x14d417e868904c2 0xb2e04087c48577))) (q (q (w 0x2e415d835f8f5a 0x24c38088128577 0x246444343a78286 0xf3e04088788763) (w 0x18b449143d39022 0x3ccc26884d705c2 0x12a460582f505ee 0x21dc42988891232)) (q (w 0xf4e34d83d3111e 0xf5644b8081110d 0xe9c40b43d387a6 0x17fc1b1857e874f) (w 0xa544ba81930282 0xaec0048171100e 0xaee34482610a6a 0x135446084b50821)))) (q (q (q (w 0x233444288951146 0xf4e1e983a70576 0xa542eb82eb03c5 0x1564403833f0532) (w 0xc8c0b880bd0aba 0x15ec0a08145032a 0x1a2413085350afa 0x25d45fc40bd8172)) (q (w 0x1a9c2fe8939017e 0x14d417e82bb1ad6 0x2fe05e868904c2 0x25cc2ac81710685) (w 0x19a421383890bae 0x1a2413085351346 0x2f42f780bf0172 0x5b440382988577))) (q (q (w 0xbf634482610a6a 0x155c30d861d0a49 0x123c24583890686 0xf4c1628669084e) (w 0x16452782a908ee 0x98429a81950afe 0x2f42ec80b90d12 0xaec0f180b906be)) (q (w 0x122c292435f85fa 0x1874334800f091e 0x175c16085f10c36 0xcfc14a83d308ee) (w 0x5c42ae8559100e 0x14d40f182bb06be 0x2f42ec868904c2 0x15fa05fc2fd017e))))) (q (q (q (q (w 0x64c2ff83b713ea 0x2f41308535017e 0x24647128976817f 0x1fe437783a70692) (w 0x5140498e830ffa 0x14e405e85d9017e 0x329205ec2610ac6 0x260c00a40bf8d12)) (q (w 0xb14334841f19c6 0x15e41b180590552 0x2fc0f1868904c2 0x2f43b48535181e) (w 0x2eec3d442bb8be2 0x5e41afc14b02e2 0x281c19043a7832a 0x2c6c1d343d38aba))) (q (q (w 0xaec2bf819507a6 0x1da429a86890172 0x5c41e942bb817a 0x15f42bd81950646) (w 0x1da405c86890a6a 0x55c3df43a7817a 0xf4c1f9c17107df 0x10dc2ae43f78d12)) (q (w 0x24e4334816d0532 0xedc1548a4f0e0a 0xfdc0ca857f00b2 0x2e434482610a6a) (w 0xaec1d380bd0ed2 0xa0454940bd874e 0x5a40b887a90646 0x2e41e983f70296)))) (q (q (q (w 0x1ea2140c6890a6a 0xd2419489b30246 0x1bbc2ae857d0c3e 0x51404988130ffe) (w 0x2e4140800d0286 0x3912091c6890a6a 0x17c42eb428186c2 0xa542ac800f05d6)) (q (w 0xc8401d8bdd067e 0x157214cc6890a6a 0x78c4b0829906be 0x1bbc0bc819305fa) (w 0x9842bf8b1b0af6 0xa0409180b90d12 0x175a14cc535017a 0x19a40c98ec90da2))) (q (q (w 0x3c4b0842303c6 0x1564403833f052a 0xbf419181710aba 0x48c05c868904c2) (w 0xa641ad85350502 0x235468540b9817a 0x48c05c800d0286 0x1a2429a80bd0502)) (q (w 0x2f604988128173 0x169c46484b711b1 0x18f42af86a90186 0xd6c3f78343188a) (w 0xc8c21286691106 0x2e42c280bd06c2 0x48e344853504c2 0x17442e689390d65)))))))) (q (q (q (q (q (w 0x398214cc389058a 0xa6415dc55f02da 0x1a2405e86a90032 0xa1e143863c85fb) (w 0x1f941c484950246 0xc8c21286690aea 0x2e42c280bd06c2 0x48e344853504c2)) (q (w 0xc0c4d1816d0abd 0x48c00c86b30532 0xb144d9832905fa 0x3cc21282a90cd2) (w 0x1a2413085350646 0xd842ba8349017a 0x16142c3883106b6 0x108c00741238172))) (q (q (w 0x24e45c985d10cd2 0xca42af8bc50606 0x1a2413085351366 0xd6c2ba8349017a) (w 0x161c2c2883102e2 0x12dc4cb42fd8172 0xca42af85a706bf 0x232417e88cb1366)) (q (w 0x5c41a486890a6a 0x2e42c385851062 0xe9e211899885fb 0xede007833f10a9) (w 0x48c0b882fd074e 0x1a2413085351106 0x48e1ad80b90b0a 0xbf63448171076d)))) (q (q (q (w 0x5cc3a08cf50f21 0xf944d9881f106a 0xede338837306de 0x1a6415d80a90652) (w 0x35ac1cb85cd05e6 0x109400c82a90cd2 0xe9c17e854f01e6 0x161c34482610a6a)) (q (w 0x15d41a48585017a 0x4ac1ad83610172 0xa5215dc1230896 0x5c419f892f13fa) (w 0x3cc23383230cd2 0x14d415082a901ce 0x161405e868904c2 0xf4e1b080b90aea))) (q (q (w 0x161405e85d11cc1 0x157a1fbc3d30172 0xcfe3448171067e 0x1f94130829b1a8d) (w 0x109433482c50d66 0x14d41fb833f0a9e 0x2e42ba868904c2 0x48c15d838906c2)) (q (w 0x34a42af433f87a6 0x5c454c8aef0076 0x98429a87e51dde 0x15d42c280bd0d12) (w 0xbcc48943d38172 0x157c01d8295178a 0x1a24130853502e2 0x157a1fbc0b90aea))))) (q (q (q (q (w 0xd0c21287ef050e 0x98429a83f70a9e 0xf4c09183610d12 0x10d2143c2bb067e) (w 0x20ca1cdc3b70736 0x31e439e43b79422 0x1ab433883b70736 0xaa433482f30d32)) (q (w 0x2a407984250032 0x30c225812b04c2 0x1a6458083b68737 0x3c21186690ce2) (w 0xa54061839b0646 0xa1c2d385511a52 0x1a241308535067e 0xd242c280bd0b0e))) (q (q (w 0xd6c1b080b90aea 0x182143c2bb0246 0xac0f6815f1cd6 0x26cc1868b3b0e7a) (w 0x3cc15482f3047e 0x221215dc26104da 0x57c17e81ed012e 0x1dc43a78d7708fa)) (q (w 0xf943bf87850f2a 0x1cf430a806107da 0x157c2d38a371676 0x14e411f89b30652) (w 0x1a2413685350ac6 0xc8c0b8801d109e 0x48c14388230576 0x112c1b0835b0256)))) (w 0x161405e85870a72 0x48e05c85750692 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,16980287575),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,4026744837),(16,277330607474187983474303238160),(17,508962289739964424),(19,34155917990312106856448041),(22,8892267504412428337297),(26,139649050722388),(27,14228693133),(28,968391029953650740),(34,531481387657347079),(35,12027736550504988786756),(41,37782843009597785174818860),(46,69823804943402543954854023),(48,11953940565911451246596),(49,127006345150599),(51,26391030841351),(53,3557105669),(55,77380661434357071499534433),(56,2751627281),(63,8449599695888791535749),(64,712789),(65,71334740884036637108084869),(66,218262923657225),(67,170160791723597523404680198670272283754545),(73,1335409),(74,77380661375799829842083990),(75,69827377856572),(76,127005741097110),(77,498194322906789185868531540253608380055622),(79,968391029953372212),(87,1148557009375371469),(89,8388943889),(91,77077507502626044578029774),(92,127558852845749),(93,9335178535360133824574),(94,1966243),(95,8892375604550803300525),(96,122060220809414),(101,1148557009375518889),(108,8456593494),(120,77380661434358720095813794),(123,999917328870793351),(133,633901772789227628772026916884),(134,8302030245798761365556),(135,1144046262788145343),(137,2393604139720036491444663470964740),(138,5213205739551393018564695593222312),(139,77075588816034906202456214),(142,9003056068993060839629),(143,9408911456361728376998),(144,531481386717683791),(145,8523427204580209385653),(147,73753182891143744342892677),(148,77078356138423477673304226),(149,876630),(150,139103724535895),(156,19275956037725488262696618093675855876),(157,69825498636367),(158,64877494984723),(159,9261364524271848161428),(160,1071984270167023791),(167,4280108551390592573478),(169,563017030140862524),(171,80273342496881),(172,9335137994716412027049),(173,10773132750418941878276),(174,10773348923201055662084),(175,10773348927599370608644),(185,218257487446025),(186,4280059002999605207060),(187,892973),(192,1324083581899038726),(193,77078245457959033133957282),(194,1324114368627269638),(196,105016045478050),(199,1040457422433755271),(203,1035923583082487942),(205,16107004001),(206,1026920227353051177),(211,68725986992181),(213,531481385106825263),(215,1024085),(216,279808000370424893023302664236),(218,121510062096436),(223,1819524075560099884),(225,77380587633858429484122274),(226,2576173062949718056368412178268207),(227,101166815166614),(230,810746348211044404),(231,1806001728584532012),(233,140202162405542),(235,8892402627247877898409),(236,12684599381),(238,4686004481607575584830),(239,72544330867450480008134697),(240,69826908110907),(241,102266259734690),(247,8449568153646822473861),(250,1044962122512515238),(251,9408924972108010037384),(254,118209849475135),(255,222655533957126),(256,69823804902841005551984648),(266,17047404663),(270,101167217893526),(272,1013431976379195590),(273,1076458179221831830),(279,11141021749),(282,37783433390953445378367496),(283,8032148673972105493696688343695401),(284,3800470679780835262473),(290,837766848812695697),(291,56631157776391),(292,4132561611055247695909),(297,69826572460119),(299,4685950424115912867881),(303,2555860939762476901350322098241602),(305,16912310325),(309,1237077),(311,131949919002691),(312,64878367531078),(313,6778568709),(314,32988905898004),(315,170160791926446379753619603969934646329396),(317,722992045481018437799791198212),(318,9445872508951536042172),(319,319495),(320,1044962122311327879),(322,10133774356),(324,696337),(325,571983914862439014447174049814),(326,846777897163456660),(331,104465954152598),(332,9261333004021721981090),(345,1777731),(348,572019281995948094),(350,1085494519158989007),(353,633901773564567340621071032340),(355,1099002567986733211),(356,563017031214342189),(357,963850593599782997),(363,563009333828001883),(367,67103352950430143131533415),(375,88860401637199084299796520),(382,76473007717344430653874309),(383,62129789829217),(387,1153061708514443439),(389,981897982156013608),(392,70126147029208505334013972),(395,80273342496835),(398,67625804152854),(400,887298196832829572),(401,896305396087570564),(402,950348591616016516),(403,124804368744580),(410,3911164657772029132820),(411,76473561182726933536538812),(412,11953940565911115702276),(414,68175560081475),(417,116561924366468),(418,125358017388676),(419,125358554259588),(427,162182394429446),(428,12027736550504854511622),(431,69827377856597),(433,117661570228358),(434,126457663250566),(440,13429734148748914237484),(445,8389484597),(448,38387674926352963211771949),(449,15053020595190753755202),(451,923326993851793540),(453,1013430327178879126),(454,932334193106534532),(456,9408965495159814340742),(457,986377388634980484),(458,119860593524899),(466,1463717712080592900),(467,9335151503865624060082),(469,5192928280801130306443336580513926),(472,9371900821292314165310),(482,38387453479846891496267846),(484,101167016362047),(485,69826572378191),(487,123159530176599),(488,563012083211083824),(490,139652339761278),(494,571996608583544968053508464702),(495,981902380337037398),(500,38387527320871879890714665),(503,131951194325124),(505,8855468579212129091718),(513,1004420928095289396),(517,247614305093047989056840212488),(518,999917328869752840),(531,981902380739747986),(538,50583239688212),(540,122060220710995),(541,118761685827679),(542,4685981960860659916841),(544,990910679573102740),(548,387345855864545300),(551,47283429670965),(555,51682885550102),(558,604184865318429918686031954053),(562,64877494984771),(564,14966907031),(577,1543667719),(578,68915413068377334504390676),(585,13221855373),(593,137455329755299),(613,8855509139100794634438),(624,896320791397974151),(632,11275468820),(633,117661972725812),(649,696361),(650,954843394345042007),(651,14160765013),(654,1148557009375387855),(659,77379554490088964776173728),(660,1139490979067232343),(661,16980295843),(662,77379554481079016473886880),(665,213861857525859),(667,15436906723),(671,36876591452319023630884923),(675,522476937315917909),(678,2211045118801780238390740591689772),(679,968354193227153521),(681,8449613206687674122437),(682,990910679572979859),(685,1062977070777794724),(688,1071984270166614182),(695,4686004479958308077606),(710,77380144848943670346965168),(711,3911007014740023222278),(714,53332018856013),(719,4612235521361185718349),(720,6375989316),(722,13221224527),(725,8781690636507039613100),(726,572019281996062765),(729,981902380739707084),(732,13429788193594314358860),(733,13429734148748914294828),(734,13429788193594314162220),(735,307042076882518952194490089516),(746,9445872500154771898583),(750,14228553845),(751,68726725247036),(756,906210496653208166023113195598),(757,13503584177088541343790),(758,13503584176538181550126),(761,9408884439714182652111),(762,314467903286734918135356833836),(768,968382232652865668),(770,1144046262788145326),(771,522470888793849933),(784,1022421580360491158),(785,14610384320110174896174),(786,16107003952),(787,54981420294184),(788,1148557008301646014),(789,77077913376038260135559344),(790,68725986992205),(791,4686022498754461556804),(792,72846562344935913623519401),(794,9261238420729274294334),(795,69823804902870144825262160),(796,35062759892945772688801812),(798,118207835963539),(799,3318039),(801,572019281391935567),(811,8523395679932774629508),(821,37783470270965980770877486),(830,68725651243059),(856,9408911456361728229526),(857,1144052860663316666),(859,309520677154868823049275588645),(862,2535581007851702181243768159764486),(867,69825901322327),(873,8892168410377017901201),(875,139103254085719),(876,8892344073304956895284),(877,5132046384833039917103665514881186),(881,8412670159699879526452),(883,56631157776406),(885,968372886065676340),(891,21104030026471885215113715747597598781),(892,69826371108926),(893,139102583685172),(894,77682892848727232232439986),(895,68723637919792),(896,1139543212379906212),(909,1076479072627450006),(912,1751936540138848260),(913,53332018872340),(914,1769950938648330244),(915,1787965337157812228),(916,752166016339730502),(917,1751958533056086060),(918,1823994134176776196),(919,139104663273524),(920,1842008532686258180),(922,65894242622850079749456004),(923,15436669071),(924,32988905766917),(926,5369282601),(927,21103766325432849875462237062840041516),(928,69827176415294),(930,1040435979876712617),(933,3252517),(935,3350821),(936,1040443),(938,3252519),(939,1139548159108358307),(941,3350823),(942,1769972931565568044),(943,1787960941393371154),(944,1783483730447679532),(945,314468810091802611547632033836),(946,1819512527466643500),(947,1842030525603495980),(948,127558852722851),(951,631416522428970904949583790150),(952,14352044320389790793794),(953,14499618272979467206722),(954,14794766178158820032578),(955,51133398310982),(957,6241755206),(958,123709958054101),(960,3252549),(961,3318085),(963,563013731606028348),(964,3252551),(965,3318087),(966,14942340130748496445506),(967,9372026980363983503529),(968,14610298737421724516418),(969,262474119626695511910847709250),(970,3187055),(971,4764794887),(972,2271892347914856037619194541916176),(973,802222928558244474498673328177),(974,3318097),(975,1148557009375518910),(977,1148557007630540963),(978,80273342496875),(980,756685010740740136),(981,1026900988382969956),(982,954843394345042004),(984,1134987379439861884),(986,69825498677327),(988,1143994578694602878),(991,1080944183911415920),(992,262472306053458114634320543810),(994,963850593599782998),(995,1035908187637710950),(996,1008886589873487968),(997,950348591951659140),(1001,810728206269186100),(1006,14429741119),(1007,1148552060096651427),(1008,1842020080779714564),(1010,118209849376915),(1011,1040449722765156487),(1013,2271793298505211346592742542278665),(1015,40546139675099903163493854070885802131),(1016,69827377897573),(1017,563013732679721037),(1018,5132046386042113369233624588132512),(1019,59928753053766),(1021,534854477731978009061391564837),(1023,1062977070777933987),(1025,572019281995980887),(1028,563000536660934676),(1029,1130525566757953686),(1030,103912238317665),(1031,531481387455864900),(1034,2751643668),(1036,122609976574115),(1040,134154512785531),(1047,563013732343963701),(1052,1148557009375109293),(1059,8389304373),(1064,4949474988140541070782973543874652),(1070,69825297104947),(1072,19275956037725488262696618095085256710),(1073,1148557009375502524),(1074,1139543212245418147),(1075,2150170653798176453410861072367660),(1076,563017031214735420),(1078,1044962122311188649),(1080,126457864577158),(1082,77380144857964065217847501),(1088,572013783833829438),(1096,554007632735428646),(1103,572019281996005414),(1109,68725181480980),(1114,20771337609745775615891122542405337132),(1119,63778050498645),(1121,531481387455733807),(1123,8264943077023875334207),(1127,572019281996005463),(1128,5704687638),(1129,572025880072405054),(1130,1099005867796832419),(1133,572024230469492798),(1134,9408920472359358152894),(1135,1148557008368713909),(1136,1148541614467752086),(1137,314468809722737116886476046340),(1139,572025879938170940),(1140,4353940564784974585935),(1141,77379554490087315038904480),(1142,279806488954918483400961171522),(1143,77380587633871626576765116),(1144,76471790025011701868167220),(1145,531485236082286662),(1146,1824004582758588422),(1147,572025879736918108),(1148,9408979022454189686972),(1149,8117540287063797563573),(1150,140200081932438),(1151,55531041751060),(1152,140200082030742),(1153,9335137996365948010692),(1154,572025880072536158),(1157,5838807047),(1158,6510256196),(1159,572025880072536126),(1160,9445881522748867313852),(1162,1144046262788145329),(1163,8265141262350884061334),(1164,69827377872958),(1165,8560329705974331154566),(1166,126457663250599),(1167,563000534983155732),(1168,1148555906038276244),(1169,262470492037476332793191841836),(1172,9002970478057333629075),(1173,14832082997),(1174,5111771404683307863318334874484869),(1175,621519652645884097418602422453),(1178,1071984270166769833),(1179,73752813884183233489453203),(1180,140200551743650),(1181,68727664943205),(1182,522474188402360356),(1183,9408938480160462250162),(1184,572022030372397118),(1185,77380587593335931865440464),(1186,999917328065298598),(1188,77380587521269540660576461),(1189,63777379221557),(1190,1144045712428294318),(1191,1153060608667254963),(1192,64878099079215),(1193,8389492828),(1194,222108462850094),(1196,12349366422),(1197,8389402701),(1198,7583793169),(1199,954842291477291049),(1201,563013728652902436),(1203,13540387581146570522690),(1204,2271904730338006202848682145497134),(1205,1819524075560075305),(1208,2150190453584585897409895756611588),(1210,1139514621721690274),(1212,68727664967772),(1213,6510256181),(1215,46733808074805),(1218,486444291267928132),(1220,1126034062429536443),(1221,15053034108739421585474),(1222,1099002568590942395),(1223,9003056068993060020293),(1224,68727060545581),(1225,9408668237791386419350),(1226,6510190600),(1227,69827377856604),(1229,53332018872373),(1230,604186074354943536044875022504),(1231,7584096348),(1232,9445818464106941382829),(1233,1148555905367113890),(1234,563017031416160301),(1235,1237000),(1236,55531511914578),(1238,414377898519330836),(1240,4021845109566949605384),(1241,4698177577),(1242,1026919676791791668),(1243,563000536660877332),(1244,314473646569920896649327657004),(1245,8892402627796626964589),(1247,4612235521359776161861),(1248,1319612968828518444),(1249,81919790981188),(1250,1098981675520925860),(1251,72543998596404359639982132),(1252,1144032512986611838),(1254,1463706163987136516),(1255,62128917102633),(1257,279807395833728110513388732462),(1259,7584096323),(1261,563009333827764284),(1263,7584096341),(1264,1080956276055875593),(1265,563013732344225877),(1266,55531042111558),(1267,17614319690372888063741565640026431525),(1270,4280027468455894876180),(1271,9002839869819446468756),(1272,11275468809),(1276,6510329941),(1277,1819524076030214204),(1278,1220630),(1280,1153061709319880894),(1283,8560320698775009263749),(1286,140204511707358),(1289,53332488593477),(1290,1819524076030214197),(1292,1126034062429560979),(1293,140203706269883),(1294,563017031416061997),(1296,311992929939422362203222278210),(1298,4026867729),(1299,76171329507118304313360532),(1300,2150158270771006118243477641109550),(1303,9002984003701568995476),(1304,1024048),(1306,15302557813),(1307,3221561382),(1309,69825498677335),(1310,572024230469492830),(1312,631419243840446821342454792354),(1313,623995531322313148934646833285),(1315,118761685827731),(1316,1153061709118447806),(1317,531485236082286630),(1318,109413756452999),(1319,1144046262788087982),(1320,314470321470415540720478142508),(1321,56631157776422),(1322,9335137996365679403184),(1323,69521019982594984262156422),(1324,1139534415213011092),(1325,4686027002355162865734),(1326,9445746394417134698656),(1327,77380144799408473029337248),(1330,277332120402588641210264829996),(1331,999917328869752873),(1332,7583858705),(1334,127005942497455),(1336,56631627538470),(1337,1076425189040603206),(1338,69827377725500),(1339,4353895519990527082518),(1341,69827377741886),(1342,1013431976379195542),(1344,9445872508951535780027),(1345,16913170549),(1346,9445872513900143747260),(1347,56630687973398),(1348,1044962122310688903),(1351,572025879736934494),(1353,1085494519158849702),(1354,1040432680938946695),(1356,8449437547608159715461),(1357,131403989008559),(1358,77380661434328480975593634),(1359,76473819184912146277613718),(1360,9408852906269715611798),(1361,62128782958640),(1362,101159297933335),(1363,572019282331623472),(1365,131951059410985),(1370,56631627399206),(1372,62870636653088117823225992),(1373,37480722203630075017445425),(1376,138553900974141),(1378,9445881505701738938530),(1379,1135032458745126981),(1380,56631157776466),(1381,463926291520200745),(1382,1035926876180766772),(1383,60480052510807),(1384,8855473082259450224692),(1388,563017030409003053),(1389,16913301621),(1390,77380144799411771899838671),(1391,15302295669),(1392,631425893449098665299034153170),(1394,522473088689643597),(1395,1148550411634622633),(1396,1148550411634647209),(1398,131398552502359),(1399,9002857885867424759941),(1402,696328),(1403,62128917225549),(1406,76473782561602588071297065),(1408,335892),(1410,314472437570309799925858689074),(1411,1130522268155822230),(1412,9335178535351878426665),(1413,3173137230899041058820),(1414,6510305367),(1415,7583793193),(1417,68726255427661),(1420,17114833121),(1421,127008962560169),(1422,387345855059140616),(1424,307042076661112988414421516332),(1425,522470889196527684),(1426,8523620443),(1427,69825498669141),(1428,9445818463007429754929),(1429,1080994217999442092),(1430,60480052543558),(1431,335877),(1432,1085495069048594558),(1434,4649056922773817245740),(1435,368681),(1436,5369266217),(1437,3221561380),(1438,11073355817),(1439,77380661434362020106969276),(1440,222655533981702),(1442,55531042111529),(1444,62871706577752443080212613),(1446,55531042119757),(1448,335894),(1450,563012082607079492),(1451,68725986992208),(1452,138546250604604),(1454,68727262240860),(1455,68727262117947),(1456,4353940564784772931625),(1457,572024230804594735),(1458,531481387455995983),(1460,5192893616968061177324143782051902),(1462,1098981675319459988),(1463,68727262117933),(1464,5704589329),(1466,140204713058526),(1467,307042983687519092713074475052),(1468,69827377520690),(1469,1148548762098712766),(1470,8523595835),(1473,283753167957860360),(1474,9408979020803646857378),(1475,55528357437445),(1476,1148557009375576286),(1477,22542538678277),(1478,548905),(1482,1148557009375445182),(1483,77078319285472674971369662),(1484,563003285440069692),(1485,32038858743756181790359570),(1486,11953940565911384195142),(1488,1135025313731870844),(1490,180229),(1491,68726255394893),(1492,8523849787),(1493,88860401637201282181955607),(1495,5704589317),(1498,59929893929037),(1500,522476937315917892),(1502,14610393321811267534914),(1504,572024230804987983),(1505,262470492037476332790708486148),(1506,118210252128422),(1509,134702322122836),(1510,37480832969660160073408558),(1511,69826908086366),(1512,531481387656732679),(1514,9003002018100078477460),(1517,53331616120840),(1518,108312969494662),(1519,6510116881),(1521,55528558764037),(1522,508967237274173517),(1524,1220649),(1525,60480052568102),(1526,76170185763930494244798588),(1529,9335137992517187502225),(1531,999917329072046230),(1534,9408681745291330994326),(1535,1148557009375469775),(1536,522468140417458244),(1539,2271899778577775274351287710793772),(1541,68725987065941),(1542,8523218991),(1544,73752592523266991143305224),(1547,56627600588807),(1548,6510313551),(1552,1148550411231920273),(1553,8389402718),(1554,77380144848951916751347888),(1555,604183655986736918782690312340),(1556,9445881516150320627874),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1560,1004420928631717972),(1561,140202162454706),(1569,70126220933327874010955926),(1571,7859209291242790887558),(1573,8389001261),(1575,69521167678161807784345734),(1576,1144052860663341242),(1577,959366236768223379),(1578,140202162454709),(1581,522450546083667988),(1582,6510207044),(1583,1026922432013565992),(1585,712711),(1587,68726255534157),(1590,531481387456012367),(1593,531481387455881295),(1594,13355319364),(1596,5436383252),(1602,722992045518114597826852093956),(1603,68727664902197),(1605,101166210342935),(1607,76473782561672966145056988),(1608,1004367593928802374),(1610,9445872513900143747292),(1611,6789217039383924539477),(1612,55531042029576),(1614,131404995559591),(1615,7584096350),(1616,531486885349703759),(1617,14966071381),(1619,9003096605238333579428),(1620,572025878461734974),(1621,92369111253032),(1623,311992929976338370547801489474),(1625,1139534415213011140),(1626,307042983687519092713074475045),(1627,2393586804932303177377161226502148),(1628,10810269458237556883522),(1629,123616465476733269268643844),(1630,9224471041622993944754),(1631,1035925232349929606),(1632,9445872506202488479932),(1634,53332488708183),(1635,68725987041367),(1636,522469789684899860),(1637,1076465322825850998),(1638,5704802357),(1639,1153060606586691772),(1642,77078356138423477673042082),(1643,44535388880904),(1645,5704687666),(1648,121510263562405),(1649,1031444175731146949),(1650,9445881521099398504670),(1652,1024062),(1653,5839020054),(1654,9445881516150522241214),(1655,563017029805056045),(1656,5839020053),(1659,1153061708514320574),(1660,68727261798450),(1662,77380587633871627650441309),(1663,972895731106570390),(1665,999917878962176135),(1667,72846340682231216505757705),(1668,9335137996365948010660),(1672,180241),(1673,8560068465856640852101),(1675,73752924623204367514050724),(1676,572025879736934462),(1677,77380144857966262831538351),(1678,9003051565391419875492),(1679,64877025083411),(1681,6912925715),(1682,9445881507353825247377),(1683,7584202769),(1684,1135039063399170237),(1686,62129789599785),(1687,563000534513369133),(1688,35667591764660558150385714),(1689,631424986754742959875395158166),(1690,633901773933556344464017268898),(1691,128108541542441),(1692,69521425955105635693084806),(1694,68726725247029),(1695,507957),(1696,8523427187534893187208),(1698,7583735849),(1699,140199679279254),(1701,9335137994716412084412),(1702,60480052543575),(1703,1148557009375502556),(1704,13503584177088541343783),(1705,794701),(1708,563005483322351657),(1710,1031425481885646996),(1712,3557138452),(1713,32040297616812779986280454),(1714,55531041947701),(1715,60480052568151),(1716,563013731203326020),(1720,1324083581899038729),(1722,4686036009552672604239),(1724,10773348927599706152964),(1725,1139536611148849264),(1726,9408852905719624155286),(1727,62127776063527),(1728,2515298598550835422096582739853378),(1730,563017031415988269),(1731,69826371084375),(1732,2576128491667288936085707345477676),(1733,55531042127892),(1735,6510329933),(1739,531481387455528967),(1740,77077839584557265688633541),(1741,130857387729065),(1742,1319590975911280644),(1743,32038674249289998237229062),(1744,62129789739056),(1745,1008926177124515936),(1746,262470492037476332790507159556),(1747,62125158744072),(1748,17047535735),(1749,522473088689184773),(1751,8707908163811694452869),(1752,4686022498755535536207),(1755,125906699329705),(1758,119687567288493311217205314),(1759,572010485097619518),(1760,7423676388583081296061342224465980),(1761,9408965508355497230498),(1762,32039855016569794759639046),(1763,1139534415213011077),(1764,50583239688245),(1765,1148550412104376542),(1766,140203907727585),(1768,1071983720075411495),(1769,140203907670241),(1770,69827377872990),(1771,563013732344258651),(1772,277331515939669825596911108140),(1773,1148550411634647206),(1774,11207573545),(1775,1035941177348726927),(1776,140204713058535),(1777,9335137994716478775460),(1778,563013729055580196),(1779,2150170654704944627616123445100548),(1780,572024229798355023),(1782,68727262249019),(1783,77078245372373043128402000),(1784,10847144905045612494854),(1785,309519165997544756919495245870),(1786,1148557008704381135),(1788,68726255476821),(1790,8191327264456402321558),(1791,269899643983874462136911577092),(1792,589329282504707858800415850583),(1795,9297974255951700541564),(1796,12416606376),(1797,26391030702085),(1798,6778691637),(1799,563013732343971899),(1801,522473088689348653),(1804,1564797),(1807,463926292795170823),(1809,104465551376407),(1810,97867675459607),(1812,118208775635007),(1813,88255274414892394825711620),(1814,140754603163873),(1815,572022029969711174),(1819,810717210481524788),(1821,19949416080169151068422148),(1822,55528357437448),(1828,531488534885449778),(1830,29140078370836),(1831,123315119627687931564097602),(1832,76473561133181838197891236),(1833,7305658333200229924999),(1835,1148550411634647238),(1837,119688268305299409180672066),(1839,43985162919943),(1840,12819202210),(1842,47833319546887),(1843,531476439183843350),(1847,77380587593326032837787810),(1849,92368641335345),(1850,9003096605238333579460),(1851,54407786769205916978675764),(1853,62129655382057),(1855,138546250604636),(1856,10773389486384832880644),(1859,981897982156111924),(1861,166077403523357972735960376847598039908356),(1862,1035947774888738918),(1863,140200082030758),(1864,574474002033188686918801047574),(1866,9003096601389706879145),(1867,1085493417432424617),(1868,1576329145255452749),(1869,123155436830816),(1870,1842018981268070406),(1871,554006529867948068),(1874,1819512527668027438),(1876,88860401637202931449397254),(1877,1837537923642941517),(1878,4612208486565724725284),(1880,1098979476296089748),(1881,1139537711398051893),(1882,4686022498755535159343),(1886,1071983719874216099),(1887,311992929976338372197068931138),(1888,8449419526606472929332),(1890,1085469776657326242),(1892,8892375605650314879142),(1894,572024230804684847),(1897,9335137992517053178016),(1898,626471413245770012427306827944),(1906,9445881516149313994914),(1907,9335065932723052249140),(1908,5838635015),(1910,17614319690375608294463698737041571844),(1912,138548599619708),(1913,2535563671855448907461402672087084),(1914,127005539819670),(1915,76775645023141753129345174),(1919,72846340961457692071968918),(1921,60480052453383),(1922,9408979020803177095330),(1923,1153061709319626942),(1924,1076464776895651990),(1925,851279296895164548),(1926,631419546256495266526410383522),(1929,9335061429123894853728),(1933,314473646016437503046470615084),(1942,138001461198887),(1944,1148545463832322223),(1945,68727664771132),(1948,9335137994716478873769),(1949,163857),(1950,138001461330070),(1951,508967235126427693),(1953,1842034377115516977),(1957,9224371956933029675195),(1961,77077581330112742876848290),(1962,77077581330115491655917730),(1964,56630687858729),(1966,262473816140686350512724017158),(1967,810730955048255540),(1969,9335047913926496157736),(1977,8523210793),(1981,572024230805119023),(1982,8301967182756507205777),(1983,9335083949870810767524),(1989,434217),(1991,77380661420846272550281435),(1994,13221019689),(1996,1153061708514320559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc43f0841708b5 0xfb41f2877f0f0a 0x2cec39e802b00c2 0xa1e348823f1366) (w 0x21dc427887f0692 0x2e42c385391046 0x2c0441242bb8246 0x161c19fc0d10102)) (q (w 0xaee15d81230172 0x224a1cdc9b31049 0x48c15d88830102 0xc8a091c0b90b0a) (w 0x3984154805901de 0xaee130817102da 0x21ac21485390815 0x48c1b9873d0732))) (q (q (w 0x161c41880750692 0x161444980b90b0a 0x33a441943b78172 0xee46ff43d3800e) (w 0x3ccc36180650832 0x40c22d8ba506c6 0x38040738059063a 0xf4c17983090552)) (q (w 0x1c34888330cda 0x98429a823f103e 0x15d42b883490b0e 0xc261db81230172) (w 0xc760038a311065 0x189418e8b8d050d 0x16141a485870a72 0xedc09184290172)))) (q (q (q (w 0x7b44fd42878612 0x18540af82110bda 0x1e0c2d387950e9e 0x1842af877f0f0a) (w 0x1cf40a5802b07ca 0x8fc1948a371676 0xa1c412888f0736 0x9b429a85630a72)) (q (w 0x48c21483490b0e 0xa1e1db86890172 0xce4000802b1be1 0x1dcc3b887530efe) (w 0xaee15d855e8003 0x49c24683b3001d 0xaea184c68900fe 0xaa43f7833b0532))) (q (q (w 0xc2419180f318a6 0xd6c20e8c470cd2 0x15d4091828706c2 0x2f434482610a6a) (w 0x1aca091c0b90b0a 0xcec22384c70a02 0x62143c495083a 0x11cc24a828709fe)) (q (w 0x48c0798c53126e 0x14d4130841d0cd2 0x153c3df42878d12 0x1b3c1d98d288533) (w 0x1fc0b88127052a 0x1c0c08742bb8d12 0x11cc2c182a907b6 0xaea184c0fb032a))))) (q (q (q (q (w 0x37c14342bb81c2 0x19a418482bb0532 0x1a241308535083a 0xa1e09180b90b0a) (w 0x1a240b682ed0529 0x16ac0c982228533 0x161405e826103c6 0xc52111c1230172)) (q (w 0x3ccc46442bb9ce6 0x146c28f80a70576 0x1f8a184c71f0932 0x29c15d8831144a) (w 0xc242aa85210a46 0x17ec281870f0e3e 0x1f42af8ce3060a 0xb3410281f90406))) (q (q (w 0x5b414c82950d66 0x314c49b84950446 0x2e42c3858504c2 0x1a6406f80110016) (w 0x2e29a86891432 0xb040f18a9b0b55 0x2e077800a814f 0x18120fcc6af1481)) (q (w 0x3662101c6b3071e 0x6542c182030d5a 0x81449781270642 0x7440ea816d052a) (w 0x2f434482610a6a 0x2c09180b90b0a 0x24b407a832083ab 0x1acc6288389088e)))) (q (q (q (w 0x19a400580bd0446 0x1614344853504c2 0x3d41c642038172 0x181414a82a902e2) (w 0x80c0ed82c1058a 0x161405e858303f2 0x19a400581230172 0x80e344853504c2)) (q (w 0x16ac16083f30529 0x7541018573032a 0x2c09180b90b0a 0x1a2429a82610cd2) (w 0xf7c263844683ab 0x16ac0f185ff19c6 0x1aa43558299000e 0x2e42c280bd03aa))) (q (q (w 0x98433482870246 0xa420eac6890a6a 0x19a40ea89ef014e 0x2f434482610a6a) (w 0x29e09180b90b0a 0xbc417e8f7f0e69 0x75620f80bd0506 0x75414a81710f95)) (q (w 0x88c0f18a9b0bfe 0x1a2413085350b56 0x48c05c8585017a 0x20ca0eac0a70016) (w 0x2cd2101c8c9004e 0x28c46748b370456 0x8c411d8b348507 0xa0c4188a3119d2)))))) (q (q (q (q (q (w 0x80c336809716b2 0x169c1d984410566 0x14e414a855f059a 0x1a2413685350ac6) (w 0xa0e003833b055e 0xabe4128da71125 0x17c15481790506 0x161c0b883b5007e)) (q (w 0x18c1928127050e 0x2f4053800b04c2 0xcec34485350b0a 0x5b468b42838172) (w 0x24e403142bb8d12 0x6542c182c18c0a 0x2e42c280bd04c2 0x7540ed83850246))) (q (q (w 0xbc629a833b0576 0xfc141805f134d 0x5c409383b51cc2 0x29c0ea82f1064a) (w 0x2e42c280bd0d12 0x14d419d82bb0016 0x9840ed82c0807f 0x3d411140a7817a)) (q (w 0xe1c0ca8583014e 0x161405e803f01c2 0xe1400581230172 0xfe29a833b0576) (w 0x43a053c939021d 0x2332141c015127e 0x232c003823f1462 0x2252160c897106a)))) (q (q (q (w 0xb0448c886f0406 0x1d540c282ae8407 0x224c11b8075038a 0x80c003882510a6) (w 0x78437a859d0d42 0x17ec10a82c11232 0x14e417982830772 0x1a24130826d0ac6)) (q (w 0x10401f85850b0e 0x14d40ca85830bb2 0x18c05c82870246 0x24fc00a404184c2) (w 0xbac0ea41c58bf6 0x49c49682950b9e 0x1041f780e102e2 0x1a241308535007e))) (q (q (w 0x2e00580b90b0a 0xec57782050abd 0xa5c1f78a4302e2 0x98429a80f9152a) (w 0xee05c85850d12 0x2a641f780fb1529 0x2e42c282610076 0x24646a388ca8077)) (q (w 0x160c15485d905e6 0x161409182610a6a 0x12dc5af403f8172 0x7471587490e56) (w 0x28dc1f781e70456 0x9b40bc81950342 0xfa020c075117a 0x14e40208bc50536))))) (q (q (q (q (w 0x204449867104c2 0x161c418800b1106 0x232401d80b90b0a 0x2c44180811126) (w 0x11ea01dc0b90b0a 0x18f416386b309da 0x19a4239849117d2 0xec0798425148e)) (q (w 0x220c41880811126 0x161434482610a6a 0x2c09180b90b0e 0x12546be86b28077) (w 0x18f4334847b058e 0x225201fc425148e 0x204130803f1462 0x1a2429a80ef047e))) (q (q (w 0x10601d800b0246 0x2e42c380f9067d 0xbcc6ee82a8824f 0x98414a82cd061a) (w 0xaa20eac23f0d12 0x5e402e8583014e 0x6940cf83ef00be 0x14d40a5817102da)) (q (w 0x2e42c280bd04c2 0x10409381d50246 0xfa020c03b047e 0x1a24130853501e6) (w 0x1c7a01fc00b0246 0x15cc50d870b09da 0x88c49c86af0552 0x2e42c280bd04c2)))) (q (q (q (w 0x29e06888aa80bb 0x160c154868d1995 0xfbc02e8195106a 0x76414a817102da) (w 0x161434482610a6a 0x209401f88330246 0x3e405c80810b0e 0x161c0408041104a)) (q (w 0x8fc518403f8172 0xfc41188850083 0x2e42c3803b0016 0x176417983b0807f) (w 0x5e42c182a91a8e 0x17611f8885146e 0x381c5908cc90df1 0x185418681f10d7a))) (q (q (w 0x160c15485d905e6 0x1240bc83e507da 0x40451b8b3b0402 0x19c411f826100ea) (w 0xb8c4044127971a 0x49a0eac4b7033f 0x176130805d0186 0x17441181d51065)) (q (w 0x2c09185350a72 0x30c05c85870076 0x3e4412403b807e 0x39c40a88230102) (w 0x161c01f80c30076 0x21da01dc00b0172 0x9e4278883004e 0x9b429c828501a2))))))) (q (q (q (q (q (q (w 0x1760408824807f 0x3e401f81279046 0x2e42c385850ac6 0x158c013403f8016) (w 0x9e093826d067e 0x641768ccf0575 0x1aac28884eb0446 0x291c334847308f6)) (q (w 0xfc01383a7084a 0x16142c381230016 0x1a2401d85390172 0xaa20eac53504c2) (w 0xfbc0ca8583021e 0xfc01383a705fa 0x16142c381230016 0x1a2401d85390172))) (q (q (w 0x43e0ea853504c2 0x5b6344816d1ca1 0x76636f85190dc9 0x25d40ec85cf1cc1) (w 0x9842b985ff0552 0x11c4239865f017a 0xfc013810f09d6 0x1a242c2800b0076)) (q (w 0x2e42c381230a72 0x1d455581a28407 0x23c1fe80a0840b 0x81479d87cc8447) (w 0x30c019802f0446 0x5c42e7829504aa 0x6544ba83ef03b2 0x80c2c181790326)))) (q (q (q (w 0x13ac23984710cbe 0x2c01f8027017a 0x2e42c285870246 0x984344803b0a72) (w 0xbe08781d50a6a 0x160c0c984c90385 0x1c7423d8b070e36 0x2f40878385005e)) (q (w 0x2c01f8027074e 0x2e42c285870246 0x984344803b0a72 0x1c1c154402f8a6a) (w 0xbf41f781950b06 0xfc01383a709fa 0x16142c381230016 0x1a2401d85390172))) (q (q (w 0xbc0ea853504c2 0xbf407282988067 0x11ec3148df51272 0x754017803308e2) (w 0xec01f8027074e 0x161c05e81230016 0x98434480b90b0a 0xaa2005c5350a72)) (q (w 0x78a013c6690e0a 0x3474798816517fa 0x2c156402f8b0e 0xfbc02c819511fa) (w 0x1a1c671802e8067 0x15640b28f0c8077 0xbc01383af04ce 0x9e6cd85870a6a))))) (q (q (q (q (w 0x109c013865b1a8d 0xd8402c80330076 0xfbc00a8195017a 0xbe6eb8922804f) (w 0xa9a019c32f1309 0x25a201dc2a91c12 0x83430683c708fe 0x1a3418687410dea)) (q (w 0x321c1d186b516b2 0x19b416e88e70d36 0x12ec260830a807f 0x82c1ce89228173) (w 0x2d7c18a830f0d92 0x2d5442540e596de 0x1c9a087c8411092 0x5c659781239216))) (q (q (w 0x170473a8ce10e01 0x37041d189668327 0x1a343368a750d86 0x1a6c362847f0d36) (w 0x246453d83c70cda 0x19743578f0c8387 0xd241b3863683ab 0x1514326852f08b6)) (q (w 0x33f421842038a96 0x128c1d3840f072a 0x24c4098149028e 0x3400980810f8a) (w 0x12640854205802e 0x1fb4402832f086a 0x19c410286850d02 0x1e8c28e87f901a2)))) (q (q (q (w 0x1a9c29487130f8a 0x204c009800d002e 0x3544479410b8126 0xa52102c68f156a) (w 0x10ac3f6868910a2 0x50c0a380c301ae 0x205a0a4c3290292 0x88e179810b19d2)) (q (w 0x1c8447a84151b15 0x19403687490e9a 0xd243bd8382846f 0x132c2d0847f1d3a) (w 0x14bc379842f0866 0x8dc64286470c9a 0x20746cd89b51082 0x211403a806d00ca))) (q (q (w 0x1c540784255906e 0x210c29a82008507 0x34b437183490aca 0x28dc03a819906ea) (w 0x15944214201847e 0xa1630485d903be 0x10c43b0817b11e9 0x212c20984a116be)) (q (w 0x1d343a586810ee2 0x7c4740855f0e92 0x52c41b88450b4e 0x14fc186417b9082) (w 0x104c17a86a50d1a 0x14cc3b8872b0bda 0x21140af87490f2a 0x2c3a143c671106e)))))) (q (q (q (q (q (w 0x1854108828703da 0x19c4421853502f6 0x210411f8b3b146e 0xcc419583291932) (w 0x1d41ba83e506e6 0x13b4182811e82f7 0x2a9c30a884d0bb2 0x158c2c8855b0b4e)) (q (w 0x2104194883f02f6 0x182464c8373139e 0x1d40cc842909e6 0x2cec0a58a3702f2) (w 0xd9c142411f847e 0x8020bdc6150c32 0x13bc4a242018c16 0x5ec1008da1107e))) (q (q (w 0x28dc0bc811f0692 0x10a4279823f055a 0x6042b6411f8332 0x191c539871082f7) (w 0xafc0f141818d32 0x3b9c0f2808d0dca 0x3df45908131025e 0xf94277813501f2)) (q (w 0x1f3c41f85a707da 0x349c6d086150c2e 0x1fb418982f30dda 0x1a043508699106e) (w 0x4be34d884b1082 0xde41f285bf0c25 0xfb45f2842e8403 0x271c10089230656)))) (q (q (q (w 0x8fc11d8231103a 0x1a8c34d86a1025e 0x182441b88450c92 0x210401c883b0bba) (w 0xc340f586c2825f 0xccc1b7420185c2 0x1e341e583bf0b76 0xe743fb42858b32)) (q (w 0x1c9a143c77b132e 0x248c14283bf1cbe 0x115c22a84170832 0x1d846c487b7120a) (w 0x35ea142c7650ece 0x2cc405e40938126 0xabe43280bc8537 0x24a215dc4c31e25))) (q (q (w 0x13bc3be42bf8d16 0xb1e09a8f7c8583 0x9c2175c679105d 0x19dc4f142718d1e) (w 0x24e0498d3485e3 0x23a217ec6811da9 0x19ec2a343098d2e 0xcfe2cb85be863b)) (q (w 0x29920fcc65d03f1 0x1b5408a439b8b32 0x48634b8120822b 0x7721d3c6791d59) (w 0x10b40a441dd8d26 0x8e603a82388293 0x188a145c6950515 0x119408943af96ba))))) (q (q (q (q (w 0xc6618c840a8227 0x3921d8cbcf0ded 0x8f418940e596ba 0x1c5c3568f8e876b) (w 0xf4e2d38096876f 0xe0a1edc2231271 0x3a43f08e3b1c92 0x85c2be43f381d6)) (q (w 0x9a1fbc65d1346 0x2c6c48d80110012 0x261c483850a6a 0x4672487930ca5) (w 0x1f0c1c184d90bd1 0xba404b40279c9e 0x25c7bd8df285d3 0x1a4434d84db09b2))) (q (q (w 0x1a7423f86c48713 0xffe040887a87fb 0x1512204c3eb0b29 0x19e467c440b83ce) (w 0x106e2768d028823 0x78a20fc7191981 0x62410c824f1502 0x86638c84070c66)) (q (w 0x108627788eb14b9 0x109e040800710f9 0x2232216c33f0c25 0xf0c6ea4427884e) (w 0xef46ea43c38782 0x3a540f1442f877e 0x208a21bc66504ce 0x15b222dc833000e)))) (q (q (q (w 0xdca230c20f0426 0x2832030c37500c2 0x11962ec856b1e5a 0x313a233c4e90a4d) (w 0xe44520447d949a 0x1ab427d870c8723 0x108c27c80c08917 0x294c5528456891b)) (q (w 0x123e1a784d51102 0x10c420984151b89 0x9841524431886a 0x125625588848923) (w 0x1e6224bc66f1771 0x3a72250c4a10966 0x1e6403881030096 0x37e45a283bb0706))) (q (q (w 0x1d419789b31626 0x19b4169802e80e3 0x2e24124884b0bbe 0x21240d082330456) (w 0x26cc03a8a37132a 0x11cc1a48c9d139e 0x143c28584cd077a 0x107401c809f109a)) (q (w 0x21140bc85131076 0xab447e8199106e 0xe442680e70332 0x8cc625402f9076) (w 0x12d655a88408947 0x12ee2db8e13012d 0x26e34b864d0135 0xe8436086991419)))))))) (q (q (q (q (q (q (q (w 0x1dcc25683eb06de 0x133441b88450f76 0x135442684cf09a6 0xab474a84b48743) (w 0x268c79e890102f2 0x283432a865d0cc2 0x213426687ed060a 0x81c1a7884909aa)) (q (w 0x10da25aca8701ce 0x2104154881d0d0e 0x15b46b3817902fa 0x1fb410384b50bb2) (w 0x13cc1a7868f1092 0x10dc15644b58896 0x210415488fd0d0e 0x17dc2b68d6702f2))) (q (q (w 0x39c27987ed0bb2 0x1a3c1a78305150e 0x130626a884d0896 0x28342f587291e79) (w 0xc1425a84c10742 0x1a3c4248a8701ce 0x112c37d884b0cda 0x213426984cd069e)) (q (w 0xfac1ba43a189aa 0x1eec3de877302e6 0x134c26783a10136 0xd3c41b884509aa) (w 0x2c04177409b9a46 0x32dc1b987550052 0x4841f582390f22 0x2b2432684170a1a)))) (q (q (q (w 0x1a3c41b88450136 0x8d4603409b869e 0xdd413980970f32 0x5cc39383b105de) (w 0x1b9c3c880eb0eaa 0x20dc42282870bca 0x112c37d884b0cda 0x159c20c84170c92)) (q (w 0x3ae326868f069e 0x1dcc0b98cd706e9 0x8d62f587bb0f7a 0x19439287531ae1) (w 0x203c1ba873d004a 0x21140758235077e 0x84420c8417106e 0x1a3c1a7856b0ace))) (q (q (w 0x1e344fd40258c9a 0x3ae25284b905c6 0x2132011c0750045 0x107401c847515c2) (w 0x8c41f811f1076 0x212c37d86090a72 0xbbe06884848047 0x1a7410989e70a89)) (q (w 0x383c434830d0c8e 0x8fc1e883bf0cea 0xb8c2d48e7b174e 0x8e0118837108a) (w 0x1162186c6951ae9 0x192434e869f07e6 0x20dc42280708743 0x2a82038c5050046))))) (q (q (q (q (w 0x107423a884d134e 0x359c42143b18072 0x20f46e685d90bde 0x8c42480750762) (w 0x25c21e8c84d077f 0x348c53882730976 0x21144218acd0a62 0x40a1f9c675106e)) (q (w 0x211414380270fc2 0x3bb220cc691106e 0x1cc4013837d174e 0xcb45d3837688b3) (w 0x1f840628100890b 0xd44199845988b2 0x1214013873d1672 0x106225ac69100ea))) (q (q (w 0x9a1b3c3670666 0x2114348848508b2 0x2b643b34419906e 0x399420c8be316c6) (w 0x158c01384b506ce 0x21141e8869b07e6 0x20f42428691106e 0x8c038883b0762)) (q (w 0x3084426402780ea 0xdd41f3842f0f9e 0x9c1dc834b021a 0x1c441d83b1107a) (w 0x9e03a80231092 0x37c2038c34b17b5 0x1d6432982d70a7a 0x1cb471d8cb70742)))) (q (q (q (w 0x26c33a8837108a 0x1c424286910046 0x1c603a8027107e 0x5542978dd10341) (w 0x114403841559b56 0x5545a880e908a6 0x1d433a834906a2 0x26c42188490bde)) (q (w 0x9e0118027107e 0x1f3c426810d1841 0xf8c1f3842f107e 0x115420b87910772) (w 0x212c3488837108a 0xf42038c44b0df6 0x36f43c8883f09b2 0x20dc4228071077a))) (q (q (w 0xdd427980231092 0x112c4d9832d00ea 0x1a4468f82730246 0x93c3694071906e) (w 0x48e33a8a1c821b 0xbc20aac3e30a19 0xb5e3db83830b76 0x20721b3c177012d)) (q (w 0x158415443a18e7a 0x39c1d08589031a 0x10bc17985d908ae 0x1a3465489050786) (w 0xe8626d812d1096 0x16d41e8c2e3012d 0x21040df878d07cf 0x10dc6c386f503ca)))))) (q (q (q (q (q (w 0x158476485d903c6 0x1fb432d866504ce 0x1a6c3468837108a 0x212c0c685890742) (w 0x18c48d43f3825a 0x15f42ec86f505e6 0x6342c4844b0d1a 0x56c1cf85488833)) (q (w 0x1d2c2da801d0d82 0x1d846c480ef0fa6 0xbd417b82a900c6 0x287441b884505e6) (w 0x14bc674869b0cda 0xfcc0c681990832 0x19b44208a1d1372 0x158c424868d0742))) (q (q (w 0xe86096884b0d36 0x1a6c1d085350831 0x21241f9812d1096 0x211417182568743) (w 0x4b4425881d106e 0x78449142578742 0x176410382871b0e 0x21046cd878f1d82)) (q (w 0x20dc42289a50fe2 0xf2c304869b0cda 0x95c096884b0d1a 0x2b43af43a1909a) (w 0x1e440088101056a 0x1bd42cf844d08a6 0x160c2ec8dd51b0e 0x158c41b88450692)))) (q (q (q (w 0x212c34d866d0d1a 0x464208535025a 0x26cc1438e2f0001 0x38aa000c0750d1a) (w 0x17640ef802b1b3a 0x182441b813d120a 0x212c03a81a10046 0x40a056c68d025a)) (q (w 0x440bc80ad08a6 0x1d4011800106a2 0x21141e583a1103a 0x4b44258563106e) (w 0x642682570102 0x196c134845d0fa5 0x161c0c78ef70436 0x63429a8d9b0f1e))) (q (q (w 0x4d4052401181f2 0xfc402f883f014b 0x326448a822507c2 0xd241ad8a4f13ca) (w 0x212442680391076 0x11ec21d8c9e815b 0x362a080c039107e 0x404277843901a2)) (q (w 0x20ec53487cf015a 0x2124000883d0072 0x198c06040ad909a 0x182c177412d8b06) (w 0xd244f28c9904aa 0x21040c684ef025a 0x1a3401c883b0bba 0xfc463a412d9092))))) (q (q (q (q (w 0x2b4096883f0202 0x21240088841136a 0x441e80391076 0x26ec2a14011909a) (w 0x3bfc126836f07c2 0x14bc2ee87ed01f2 0x26d41a4818d0afa 0x20ec29c8589126a)) (q (w 0x11ec23740ad8072 0x310c331810189de 0x20ec64c83490afe 0x362c47a81be825b) (w 0x77e323864d0dea 0x8dc0ef89b51909 0x794096806d00ca 0x2b42ec80f91dfe))) (q (q (w 0x20dc42287ed0a72 0xe441d85dd0d1a 0x2b62c4818d0332 0x246433486811095) (w 0x9a415482f3058a 0x1f4c0f1842501e6 0x4b63f6816b02ca 0xbcc5e2865b086d)) (q (w 0x4b4380884b1232 0x366c0c78ec90bb2 0x162405688410a6a 0x20f43f6818d0022) (w 0x2462008c84d0002 0xca4478884b1c52 0x7d41a4807506e6 0x1614304881d0ac6)))) (q (q (q (w 0x5bc65340ad9082 0x10942e187d3133a 0x12340608e870cb2 0x14d42c28281057a) (w 0x291a096cdd5099a 0x64c5ee8d4b08f6 0x1a04478870105fa 0x161414086090ac6)) (q (w 0x212a0b7c8410a6a 0x2b42bc816f025a 0x2b62ec88410072 0x2b4096c11f1091) (w 0x441e80391076 0x2b6008881d109a 0xe441d812d1039 0x444268001107a))) (q (q (w 0x1d3c21782d682df 0xcc4380815f1096 0xdcc0a581e70656 0xd240d081a30e7a) (w 0x16142be857b02f2 0x2b403a816f0c12 0x20dc42288410a6a 0x441e80391076)) (q (w 0x2b6008881d109a 0x1e443c4879706b1 0x37e44d983bb02df 0x2c4c1978075168a) (w 0x20ec2b18837108a 0x5ba0c7c83d0072 0x5be5a683bb1646 0x64e350847f1371))))))) (q (q (q (q (q (q (w 0x1e343cc81bf0769 0x30045bb41938326 0x5bc71e81930066 0x1d44d983bb169a) (w 0x8c0c789b50dc6 0x4440e80ad0a72 0x20f401c883b0bba 0x158c41b88450002)) (q (w 0x23f4000c84d0d1a 0xc46d74011831a 0x350412581fb00f6 0x1647aa81650376) (w 0x8e0c68b1b0b0e 0x1e4018cd110f9d 0xc2019c01101ce 0x39c0c681b90496))) (q (q (w 0xcc7af40318022 0xc60088031009e 0x212a019c04f1ebd 0x1bec34882030b52) (w 0x3ec2a74079907a 0x212407380790fca 0x52c0b1803303ee 0x2b7c420818d0062)) (q (w 0x1fb400080110046 0x17f423487108047 0x199413381e31482 0x8c49c87450cc2) (w 0x440c680010fda 0x8e0778d468023 0x1fb449c8f531789 0x2cd2018c18d0002)))) (q (q (q (w 0x257418982130562 0x344c3e782411a4e 0x1ba4422803103ca 0x2cd2018c18d0002) (w 0xc4c10982b103e6 0x904693895d013a 0x1ac2019c3f500e6 0x11ca03cc3050a02)) (q (w 0x351c03c86670ae2 0xc4000818d0a02 0x3212018c0f91092 0x362c03682370c9a) (w 0x7346a34079820a 0x1f3c01886eb0fce 0x1ba442288490066 0x1c42018c18d0002))) (q (q (w 0x212c70c807b83ae 0x2b9c2f780cb0cba 0x6f2018c0010062 0x3d4c3e7824502ca) (w 0x2a240e28d2704ce 0x1a1c73b891b0bb2 0x2ba46cd85870012 0x158c3f685390a6a)) (q (w 0x63401884f30dd2 0xf8455c40098002 0x2a2402b8613037a 0x158448d886d0bb2) (w 0x276125818d0cca 0x246c43680591a8d 0x1ba401987cf013a 0x2442085a9108a))))) (q (q (q (q (w 0x63401886fb1096 0x8c3e940ad8002 0x15140a581bd00ee 0x92c04e80ad0a5e) (w 0x212c2d4866d1a26 0x1f3c0c680310df6 0x1ba400488410066 0x32ba011c8450002)) (q (w 0x2e5c6f7850507ca 0xccc08984cd1bae 0x20dc4228c67021e 0x16a433686910dd2) (w 0x1de42588411092 0x1dc326852f1d21 0x24e47a982a901ce 0x1bec3f6802303aa))) (q (q (w 0x634018883d0d22 0x8e42480090002 0xd8a04ec6471275 0x15c402c82270122) (w 0x1da048c1f91346 0xaa40738091013a 0xc437d884b107a 0x212401987cf031a)) (q (w 0x211437480091082 0x24e40088023036e 0x89a03bc0010fda 0xe440f1808b0bfa) (w 0x1dc330866504ce 0x63401887ed1272 0x1ba442480330f9e 0x8c0db88450002)))) (q (q (q (w 0xbe467440118022 0x185411881cf0ef2 0x79437488450bb2 0x1c2c27a871e8047) (w 0x37b400880230e22 0x2442085a90cda 0xc437d884b1092 0x1a6449d40118002)) (q (w 0x212400488410022 0xc1401886fb1096 0xc1403d40098002 0x2457385ef0cba) (w 0x14c41f40098002 0x38f401381cb077e 0x20dc422807500e2 0x20f437d884b09e6))) (q (q (w 0x46004881d0002 0x197c2078c910e21 0x78c4d189888047 0x17147ca8e74804f) (w 0x5041a48023004e 0x1fb42f785851cae 0x1a4429a881d0002 0x13cc3438009107a)) (q (w 0x2122008c0111082 0x2440e80110082 0x2d42008c6fb1096 0x10a41d8883f005e) (w 0x20ea011c81d00ea 0x20740088023025a 0x3e404a40278012 0x11cc2bc8710805f)))))) (q (q (q (q (q (w 0x12a42ee89788063 0x20ec3878717107e 0x1a6400480110046 0x1e7c42585ef0e22) (w 0x42808001004e 0x600083050022 0x2652580451b3d 0x18b45b78c07132d)) (q (w 0x19c42548b271bd2 0x196c2ab40118d36 0x156c74b8621022e 0x11474540238b16) (w 0x210c34788370a62 0x57c60b40278002 0x1d3c74e881d0067 0x9c42082d70046))) (q (q (w 0xbc459185a70652 0x354064869d0826 0xef45af86391442 0x2d5c254862d16de) (w 0x20dc42287ed1816 0x182433880011086 0x2e5442580f90102 0x13cc4268501060a)) (q (w 0x247423940238852 0x292467b865f1e7a 0x1404011883f0e2e 0x3e4000884d060a) (w 0x3a1a011c42909e6 0x1f3c16381351692 0x6b40d987d30512 0xa8c36c82ad0316)))) (q (q (q (w 0x199c21284230552 0x9e21484f301f2 0xb1c029c2890f9d 0x4c409a805280e3) (w 0x11cc038836500ae 0x13bc07c8001004e 0x2072013c42909e6 0x8f419489b51d2e)) (q (w 0x14e039831306e6 0x321202bc5c50c61 0x14c41398c99046e 0x66402b8841136a) (w 0x1d9a02bc671106e 0x179c25082d716be 0x8644258919085e 0x32641cc89b50b8a))) (q (q (w 0x207403a873d1366 0x1f3c203824f00ae 0x11cc1a4894d00a6 0x210c41b88450fda) (w 0x10a427986090ce2 0x794179883f0dd2 0x199c156847c80a7 0x1c4762805680e3)) (q (w 0x210c3f68349129a 0x13cc21186d90002 0x396c42540778852 0x12640ad8c8f0e96) (w 0x24f440785a701aa 0x14c418e8d8b1352 0x66474a8841136a 0x19c43478837108a))))) (q (q (q (q (w 0x2943e7407b83ca 0x5e451b8229047a 0x295c4a2805100aa 0x1dc03d881d055a) (w 0x103c33184230db2 0x3984029865f0cb2 0x13bc01382fb0602 0x442187ed107e)) (q (w 0x1ba421484f301f2 0x13342fa40278046 0x20dc23d840908da 0x14659385050852) (w 0x2c4c5d48de9010d 0x1a3c593869b0022 0x253402b80708023 0x1b9421d81b50692))) (q (q (w 0x102431a86590bea 0x212c2e4847b00a2 0x79411482cd0022 0xc047308313061e) (w 0x20dc42287ed05e6 0x10a427980f90c12 0x9c59385050dd2 0x14e01180011086)) (q (w 0xc3c0f4851700a1 0x10a427980f90626 0x8c0008843004e 0xab40d48de280a3) (w 0x199c33182a90546 0x15c651846c80af 0x2f3423d831d1082 0x20dc42280111096)))) (q (q (q (w 0x3e430480011086 0x9c282842909e6 0x14417b82f500a6 0x196c37240118046) (w 0x171c1548f3d0932 0x1334201891d0a16 0x4236846f19fe 0x212c23d851701f2)) (q (w 0x9c282842909e6 0x1d8a029c2cd00a6 0xc540298c0b05c2 0x8c41b88450022) (w 0x9c2048051004e 0x444ef88488023 0xaa41b487288047 0x3441798af50866))) (q (q (w 0x103c568812f11b6 0x10a427980f90cce 0x8c71b80111092 0x19c400088430d1e) (w 0x4c41638dde804f 0x4d41a481dd05e6 0x14c44a8800880a3 0x47c42280270b5a)) (q (w 0x1f3c02880c103c2 0x13bc07c8ad11a4e 0x8c71b8849107e 0x4427988430d1e) (w 0x260d784290002 0x233c1c482f50571 0x212c41e883705c6 0x210c41d80390df6))))))))) (q (q (q (q (q (q (q (q (w 0x7ac51840119092 0xa1c6c482e90047 0x241437a82f7159a 0x1a3c41b884503c2) (w 0x212c34d883d1086 0x2441d80390df6 0x9456440278002 0x943788ce8804b)) (q (w 0x1bec42585050c12 0x2441d8039107a 0x4401380011086 0x308a008c0010012) (w 0x212c41e802589aa 0x2441d80390df6 0x9c008883e804f 0x33141f180e48023))) (q (q (w 0x39428740278a1e 0x14625882e30073 0x327c04f809b1079 0xb8c79940538a16) (w 0x28845ca84871096 0x213441b8845060a 0x212402984cd0022 0x143c1f183eb133e)) (q (w 0x2441d883d013e 0x15e41f80011086 0x12b41ba81731b79 0x212c038c99f07e2) (w 0x1c1a7809b1a46 0x211441f805300ae 0x20ec0008843106e 0x27345ce40538012)))) (q (q (q (w 0xdd413b806d00ca 0x19b43478837108a 0x212461087ce80af 0x4841ba805700e6) (w 0x20dc4228d231d7e 0x14c2828011109a 0x1bec425847f0932 0x27c41e834f0ef6)) (q (w 0x442180091076 0x1cbc261828280af 0x191c650866a80ef 0xc5436285df0462) (w 0x248c3b38eaa80f7 0xfb40d840878462 0x328404386190c2a 0x21e323869d0d72))) (q (q (w 0x20f2045c8451669 0x22c2308acd0582 0x19b45b78b5f0d1e 0x14c26680771096) (w 0x2441d8011109a 0x15c00088430fda 0x2b34110883c8117 0x1e041d740918692)) (q (w 0x22c18982310f36 0x1ec04386c10b5e 0x14143478837108a 0x212c3368b6f16be) (w 0x15c42187ed00ee 0x213402984cd0122 0x4004883b0022 0x824106856c80f7))))) (q (q (q (q (w 0x14c45b28204810f 0xef4657408b8d1e 0x1edc2dd8b9d1bae 0x2dbc3b387c30116) (w 0x19b41d7878116be 0x21143b387a71d32 0x2dbc5af8505106e 0x21c189408b8cda)) (q (w 0x22c04ac68f08c2 0x1fb403b884b00f6 0x133404880571086 0x20ec008884d00a6) (w 0x20ea02bc0010012 0x2602980090582 0x39c18284651a99 0xd3c56486e70c9a))) (q (q (w 0x213400088430d1e 0x2441e80570022 0x14c008884d09ea 0x143c1de80508003) (w 0x46171800987fa 0xdda029c2fd04f9 0x7a430a405780da 0x1c644a140778d86)) (q (w 0x12f426283de80f7 0x2461cf89be8117 0x2fb204dc51310ed 0x17bc6e5409d81be) (w 0x29638c8948813f 0x28f2056c00707fd 0x248400040cb94b6 0x2254040888481cb)))) (q (q (q (w 0x1c0408882821f 0x45e60c83348227 0x104417384b10cf9 0x4b607388d0823f) (w 0x302089c1131191 0x3cc1f7412f89fe 0x1a3c446415b81f6 0x2dc43eb41638d22)) (q (w 0x21f20b7c877104a 0x248a0c7c88d0102 0x7c413a419385d6 0x22220d4c2e5012e) (w 0x1b5c44441ad879e 0x45e25581168363 0x25aa0d9c0ad1115 0x220a0dacf731d4a))) (q (q (w 0x321a0d3c8c9034e 0x30b450a41b78c96 0x7167748f5c8377 0x9e20e5c2e10ecd) (w 0x13fc23941b7836e 0x67400041cd86b6 0x26e41a58284833b 0x7561fe8050839f)) (q (w 0x64a0ebc4cf1ccd 0x2e2c39641938592 0x77e197882283bb 0x37ca0fac2e31065) (w 0xca418841f78bc2 0x108c27c8f4a83f3 0x80e27b830a83f7 0x49a109cce3087d)))))) (q (q (q (q (q (w 0x208a10cc825000e 0x211c41142258956 0x8de5778000844f 0x8f632a865f0889) (w 0x18e209fc655027d 0x34448684ab1426 0x21c4aa4241905a 0x442043c30f0626)) (q (w 0x2ad40ed8061010a 0x5e40cb8107003e 0xbdc01d813312aa 0x1e443bf808705e6) (w 0x354c59287710f1a 0xee41c7882d103e 0xf64083c82b0d1a 0x3041a4835b06ba))) (q (q (w 0x107421484ff01f2 0x92e1b381be848b 0x4126c2db0891 0x3212127c0c3188e) (w 0x191c03f8829049a 0x1a342f487a90c76 0x1cc43dd88350152 0x1dcc5e181290e9e)) (q (w 0xfc44f085070706 0xdbc62e806d00ca 0x110c194845f06e6 0x20b440f824f17aa) (w 0x1dec24c85630fd2 0x10741b0844b0692 0x12c44198683093e 0x12c422d407f844a)))) (q (q (q (w 0x1fe03f88250102 0x902112c2db089d 0x152c41442418ce2 0x2c1948abb03ce) (w 0x2f542688c2d037e 0x20cc7828f63106a 0x207c18a830f03aa 0x75634587e9105a)) (q (w 0xca45ee808506e5 0x3d8c41a8bd5185e 0xb340fa8b6d1e0a 0xd243f4882d103e) (w 0xfac4cf88310a16 0x208c345836106b6 0x1fc28783e30482 0x19bc0058828810b))) (q (q (w 0x4127808503aa 0x112c1ad8361044a 0x20c428587e9103e 0x90441183eb133e) (w 0x21603f850f07c6 0x116c267866d00a1 0x207c1208085104a 0x1fc28783e30a16)) (q (w 0x4a4057820280ff 0x21a042c7e90a3a 0x354c3c68a210de2 0x80e040845a83ab) (w 0x3444868c790a1d 0x30b404342418956 0xec18282f3106a 0x2f542318c4700b6))))) (q (q (q (q (w 0xdb4287849911f6 0x20ac34787e9105a 0x1a146a9834900fe 0x20cc40f82250002) (w 0x20941208823083a 0x41a126c3290406 0x3c147b1883506ba 0x30c073883117aa)) (q (w 0xdd4082810307e2 0xd243f48329049a 0x1334412807f0e6e 0x80c11280010d0a) (w 0x9044118833103e 0x1d6404a817a820f 0x20d42688c2d03aa 0x317403289e11e0a))) (q (q (w 0x4083837306de 0x20b440f8d53044a 0x1fc415868f0fd2 0x80c41288330692) (w 0xec122891c820f 0x3fc41a82f301ce 0x1e345e18085010e 0x207c4fc849f1046)) (q (w 0x20ac3478349105a 0x80c412883300fe 0x126464f88311b1e 0x41c28683e30a16) (w 0x2f5201dc06500da 0x30c21588230d06 0xec1b981050652 0x2094083850b0932)))) (q (q (q (w 0xee1a488330406 0x1cc43bf8bd10671 0x302c24e83830ee2 0xdc2083c68f0a16) (w 0x1c9c6eb87b717a2 0x2dbc1d789230ece 0x2ac083850716be 0x26541f883e30052)) (q (w 0xdcc1ba81050206 0x41e33680950d1e 0x16ea126c4b10075 0x1d546eb87b71d52) (w 0xf8c1f589230ece 0x143c5af8b6f075e 0x254347824d133e 0xec08380650cda))) (q (q (w 0x20b41a4807f1056 0xee01d8c23103e 0x1c2a03fc4010149 0x552052c5f71a36) (w 0x13dc05b410789a6 0x13fc18540b7871e 0x93e1328000849b 0x122a12ac49d0a15)) (q (w 0x2d8c30b4257860a 0x1c43f42658bc6 0x33c6b042699182 0x321c0f38e9e84ef) (w 0xb643398177062a 0x5860b0800083cf 0x2140c28f0001 0xa5c00042838526))))))) (q (q (q (q (q (q (w 0xa3e14880008513 0x2148c2950001 0x9b4071428d851a 0x37e06f800081c7) (w 0x2070c0e10001 0x1a2c00042938d0a 0xa5e3448000852b 0x20b3c1670001)) (q (w 0x98400042ab8556 0x5a60b4800084c3 0x2156c26d0559 0x271400042b985da) (w 0xb1e7588000858b 0x2164ca270001 0x2a7400042d792ea 0x87610e800085d3))) (q (q (w 0x2175cbcb0001 0x20e400042ed970a 0xbe6782800085df 0x217dcc5f0001) (w 0x3574000430198aa 0xcce64b80008623 0x219acc470001 0x33540004351953e)) (q (w 0x26604c800086b3 0x21aecdb70001 0x3ce400043638db6 0xdc61368eb286cf) (w 0x45217ec26d05f9 0x39bc000411584da 0xe261368f0a86ef 0x215fc2bf0001)))) (q (q (q (w 0x2fc000438f91be 0xa6614c8000817f 0x20f7c1ef0001 0x2c000416d82da) (w 0x14e13680528017 0x2136c4910001 0x52c4b14001813a 0x2762ab855b052e)) (q (w 0x1bd446983c70f81 0xf0c1ba43918d36 0x36c40c943a1885e 0x9d20c9c69b05e2) (w 0x3bc3e2414d829a 0x159403040ef81ea 0xac45b18a288763 0x25c6d886151bae))) (q (q (w 0x1a342cf89051232 0x84a1dac69b0cda 0x84e23a841d0d0e 0x72a1dfc6411121) (w 0x270474041cb85a6 0x6da169c5a90b62 0x12e44cb41b78cf2 0xfce0f5840a87b3)) (q (w 0xfd635684f70e11 0xffe45182c11129 0xe2c6714403910a 0x107423a8cb319fe) (w 0x103e005819c8817 0x137220cc8470015 0x5d2211c7730f42 0xe8c2dd41758cfe))))) (q (q (q (q (w 0xb7433c86c5190e 0x10de4cf88928857 0x209441381f5004d 0x193c5b040278cda) (w 0x10e6726827910c2 0x1b0202cc05909c1 0x9c419443b8cda 0x141441984b1103e)) (q (w 0x3c0c1ab817a804f 0x13c404a80c502f7 0x208c05c8c21069e 0x1c3c34b85d90102) (w 0x27c38b882b19ee 0x13d44128305103e 0x27e10c8027104e 0xd3c69189cd0f35))) (q (q (w 0x20a4005882b1e06 0x12e4434860d003e 0x2d7c34f8e0f056e 0x8ec118830f166a) (w 0x207c41682ad062a 0x19b416088250852 0x7bc655401f85c6 0x104441482610512)) (q (w 0x2cd434f82b510d2 0xc5411d8231061e 0xc1441682e3003e 0x2c6441988310dd2) (w 0x2e6005882a803f 0x7e160809f003d 0xe8c40f80231e35 0x8e34d8f33012e)))) (q (q (q (w 0x3ccc04b81770a99 0x1ad440f882d03ea 0x27e17a82f70d36 0x8661018dd509b6) (w 0x8c1708d9f0ad5 0x91c22a864d082e 0xbd410c86f1069e 0x80c34a882d05ee)) (q (w 0xc3a011c20319d2 0x1ad426d81f5013e 0x92c187409f8406 0x86400f88348433) (w 0x20b41718c6303fe 0x308c413813d103e 0x33b20ffc6910406 0x3ac53a42198e2e))) (q (q (w 0x20c400f88350796 0x2094101881f105a 0x348c0bd401f8582 0x17642f7882b069e) (w 0x27c41a87170e1e 0x82c00f81ff099a 0x7d4518830f05e6 0x80c3488007103e)) (q (w 0x73a00fc2c1104a 0x112c013409f8d36 0x9e00f8827000e 0x932075c4d104a9) (w 0xef4611417b89f2 0x1b1434e850f00a2 0x209c40f81f50962 0x7fe33686b5003e)))))) (q (q (q (q (q (w 0x216042851d1ec5 0x80e013881f0449 0x30c5e185a5088d 0x39c036806501fe) (w 0x127c2668bf7081a 0x327c01d8499095e 0x21441883f1133e 0x209420e881f105a)) (q (w 0x7fc4198683004e 0x302042c01f104e 0x8ee64f803b099a 0x3040b984cd1779) (w 0x207c416803b0206 0x2c2c0258c10848f 0x334062824701fa 0x9147b186830186))) (q (q (w 0x20d40138825083a 0x207c00f8827010a 0x78a123c1ff1066 0x1b940df86ab03ca) (w 0x64441582d7010e 0x1e343d48e53032a 0x2a41f1836b0106 0x2c2c28684050b8e)) (q (w 0x27c403284cd02f6 0x3e407f805f00da 0x91c0828d530182 0xec1228b251ec6) (w 0x20d4346823b1062 0x1fa44168203010a 0x9c412841d103e 0x209c0ff88330d06)))) (q (q (q (w 0xe04130401f803e 0xbcc0268bc51b3e 0x32c0bc820f0c96 0x227c5be8a3d0df2) (w 0x7c411882d0ce2 0x367a013c5db0d26 0x9c4124083809a 0x9e00f88230102)) (q (w 0x21600f89f91045 0x239a011c0231049 0x207c4168ef303ea 0x20cc00f88230cee) (w 0x21c25b8d84810f 0xbdc419869b0cee 0x179400f882305ea 0x1a4c41988d3120a))) (q (q (w 0x21c465f8632810f 0x3e4154847300b6 0x1bcc17985d909de 0x253c32f86990e82) (w 0x2144138719191e 0x8c04386810b82 0x9c41886930ac6 0x1c5427680f08047)) (q (w 0x7c3f481270d02 0x208c0fa80a6804f 0x9c043c833003e 0x209c0118835004f) (w 0x7c1134023810a 0x35c0fc897e810b 0x2172054c2dd0cee 0xb6c13c825903fa))))) (q (q (q (q (w 0x19c400580d7055a 0x20ac00f8823024e 0x32e0118027106a 0x20c40658c9f104d) (w 0x14c10d83768197 0x47438c8a5500f6 0x14e34085350b0a 0xd0c0298241104d)) (q (w 0x17043808e75007a 0x7c41187e90d02 0x14e011882b0196 0x7c41180a90015) (w 0x1c5c43a830a80f7 0xaf42c285ef076e 0x7c4118081104a 0x14c03d8832823b))) (q (q (w 0x8c41580cb0b0a 0x7c20c88228047 0x36842dc40539066 0x1dc459087af03d6) (w 0x156401e8343072e 0x1ee29c85a70aae 0xf4282847b0cad 0x20c42e085570e02)) (q (w 0x1ad4268807b05fe 0x14d400f882d103e 0x133426b80530d02 0xf62ec87e90046) (w 0x169c19b811505ad 0x3c441883f10c26 0xf441a85ef0bfa 0x8c26687e90bb2)))) (q (q (q (w 0x14c34085050a6a 0x10d406d800a807b 0x1a042ab83290956 0x7c41180530a6a) (w 0x7ec0a081e280f7 0x173c2e6830b0d52 0xf42bd835b00f6 0xf629a87e900a6)) (q (w 0xa1c1da85e30325 0x263418540538d1a 0x1fa42e785cd03c6 0xf94309407b8a6a) (w 0x1fcc0298423078e 0x50403d883305e2 0x207c41688310016 0x208c338844b0046))) (q (q (w 0xd6c1a4803d003e 0x14e2d385350af6 0x474419835f1069 0x208c2d380530b82) (w 0x14e01e8827003e 0x52c00580d713d9 0x14c2ab85590652 0x14d400f88230ce2)) (q (w 0x1a04423883280a7 0x208c02980cb852e 0x32c4114053803e 0xbf46a540cb803e) (w 0xca40a589ec822b 0x47606b85570ab2 0x4742d388ed0c25 0x207c41680d71992)))))))) (q (q (q (q (q (w 0x20c400f88230ce2 0x8c0428833022a 0xf441385350896 0x2c06580530bb2) (w 0x11ec1358470807b 0x15c4013801f1046 0x20d401e8023099a 0x11c414f858280a7)) (q (w 0x209c46e847b0076 0x8c266801f004e 0x20d401e85850a6a 0x15d46fe405380a6) (w 0x81c03d408588e2 0xb3c3a481d90e56 0x9ec41982cd05b2 0x196c00e803f04f2))) (q (q (w 0x1ea417982590cc2 0x15d43f282a7054a 0x207c416836106b6 0x208c33885630a72) (w 0x34fa01fc00b003e 0x11cc33382a305e6 0x14c06b8085007e 0xf4011800b099a)) (q (w 0xab407c801f1046 0x25ec413403d8016 0x2c00f8823007a 0x37cc2048d80807b) (w 0xfc426884d705fe 0x176c00f8823103e 0x7ac3ae403f9056 0xfb43d086170c26)))) (q (q (q (w 0x207c41687c109be 0x22fa029c5db0896 0x7c41180230ce2 0x8c01f805300f7) (w 0xfe01e882b0a72 0x7ac2d3809d067d 0xca4327852f0c26 0x16845b283e51546)) (q (w 0x1644338803f06f2 0x8c29c801f1046 0x20ac2ed86090d26 0x1a4c0f0403f807a) (w 0x14e41585db1056 0x2161328d7f077d 0x20ac2ed869307e2 0x176c3498084813b))) (q (q (w 0xfb403d87c0810b 0x207c4168085077a 0xfc04e882b0896 0xfe011803d00a6) (w 0x2ea029c47b05bd 0x14a03dc6f50d32 0x20ac349807b05e6 0x11aa029c505003e)) (q (w 0x141400f847b0076 0x1bc405d84cd0cbe 0xf401184cd00a6 0xfc41885c10d02) (w 0x336c32882c28077 0x2fcc278405381b6 0x133401d882701a2 0x208c01f88310046))))) (q (q (w 0xefa01dc087003e 0xfe3498b630412 0x1ee24d84a71441 0x20b451081f507f9) (w 0x208c4198677103e 0xdf40284085803e 0x207c41980850cee 0x208c01d844b0046)) (q (w 0x267c4184051803e 0xec41a80511a9e 0x8c40f882d00f6 0x7c411803b0896) (w 0xa3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9298118361792853803060),(3,16980287575),(4,37783211944483659157356604),(5,15504023604),(7,119860593524869),(8,4612208489316852924482),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,14295564328),(16,277330607474187983474303238160),(17,1031445272221958184),(18,69827377766487),(19,9408870925616362618920),(22,8892267504412428337297),(23,9445881515600565166270),(24,5172633488774476053746941877870742),(25,722988116472100183356878151684),(26,139649050722388),(27,14228693133),(28,309520072249196623919476916284),(29,8449599695885771464744),(30,8523427207329189527592),(31,572017632728195119),(32,8389533737),(34,531481387657347079),(35,12027736550504988786756),(40,69219120708696237826228264),(41,9445872508951534936117),(43,5369266181),(44,109414159106183),(46,117659019157544),(48,11953940565910712549380),(49,127006345150599),(51,26391030841351),(53,3557105669),(55,77380661434357071499534433),(56,2535581006945450614963304449720338),(59,37783433390990833404969005),(60,287232617627406266755916824596),(63,9335137992517187469517),(64,712789),(65,32039153918680209994088487),(69,9335065932723589333078),(72,563017031415865413),(73,77380587638373577205080233),(74,6912786479),(75,69827377856572),(76,127004935634996),(77,117661971955753),(79,95044101763242710358893845188184979375189335560536108),(82,77380661420846272885686447),(83,8389304380),(84,1044961016020639797),(86,139103522553943),(87,1148557009375371469),(89,8388943889),(91,1148544363515281623),(92,1031416680490106920),(94,1966243),(95,8892375604550803234868),(96,122060220809414),(108,8456593494),(111,117107988783156),(112,117107988668468),(113,81923415244853),(114,1148555906038005812),(117,69827377766491),(119,117657878691926),(120,77380661434358720095813794),(123,999917328870793351),(128,8228216247356671705238),(131,6510272591),(133,17114833059),(134,1085469776657268881),(135,138552828133500),(137,131949717749847),(139,477437092348731412),(143,8389402677),(144,56630687965263),(145,68727664844845),(148,77078356138423477673304226),(149,876630),(150,10134134837),(151,118211594543302),(156,19275956037725488262696618093675855876),(157,69825498636367),(158,64877494984723),(159,1130524467044843668),(164,8449342941223417585685),(166,270245117720600596),(167,4280108551390592573478),(169,563017030140862524),(170,6510329935),(171,80273342496881),(172,9335137994716412027049),(173,131955824976004),(174,10773348923201055662084),(175,10773348927599370608644),(176,95119098552372),(177,15436791927),(179,92919806599220),(180,125905424130100),(182,9335083949869669654580),(183,963886879765299286),(184,1787976885251416082),(185,218257487446025),(186,414377898989232148),(187,892973),(192,77077212210552894013628486),(193,77078245457959033133957282),(194,1324114368627269638),(196,105016045478050),(199,126458200227942),(203,1035923583082487942),(205,16107004001),(206,1026874047126208553),(207,68725651447828),(211,9298239993615932465205),(212,572025875709927444),(213,531481385106825263),(214,123159665344608),(215,1024085),(216,139103255052384),(217,139103523487844),(218,1819524075560017961),(219,563009331076177940),(221,314470926044037348120746016821),(223,1819524075560099884),(225,314474553042897657137050665020),(226,262473816915476627055050080276),(227,101166815166614),(229,1842040974185308206),(230,1040449725517127830),(231,778601282009926598912266645901085642649579469544419082284),(233,140202162405542),(234,160631722375314933417575620705806841331778),(235,531478088451285014),(238,122406174390867410452365318),(239,954855486757838888),(240,69826908110907),(241,102266259734690),(243,8389042221),(247,8449568153646620778548),(251,2576175538829833561149505236582446),(256,563017031415742509),(258,110621361578704934185582662),(265,69219305198682468769243342),(266,17047404663),(268,1148550411231813822),(270,101166815035444),(272,1013431976379195590),(273,17114325155),(274,5771903029),(279,11141021749),(282,20937612838342762561661904518285475858),(283,9002857885867223064628),(284,463924643527933961),(286,1130522268021588116),(292,4132561611055247695909),(295,12013690932),(297,69826572460119),(299,17181958363),(303,2555860939762476901350322098241602),(304,1466420),(305,16912310325),(306,4686022498755535306799),(308,68176902283348),(310,101166211055668),(311,131949919002691),(312,7181492294),(313,6778568709),(314,32988905898004),(315,434221),(317,722992045481018437799791198212),(318,9445872508951536042172),(319,319495),(320,9002857885867223318580),(321,9002839868169239298100),(322,1416267480898479021663142224321875157969125420),(324,104465953898548),(325,69822255232231323395088406),(326,846777896022474804),(327,9002857885867223187508),(328,9002857882567748780084),(329,16980549684),(330,16443416628),(331,16443547700),(332,9335083923479846879284),(333,127558852305022),(341,12416524340),(342,12416516149),(343,139103590449315),(345,1777731),(348,139100905906228),(349,1139532216055480416),(351,959370087072161844),(352,15101255893),(354,1098981675520786484),(355,1098979474215698484),(356,76171329507118304111788084),(357,963850593599782997),(361,2535581007852476854415173825634308),(363,1139514621251829812),(372,77380661434328480975437876),(373,134698496589876),(374,9408979020803646701620),(375,1148557009375043636),(380,9408979020803176939572),(381,1026922426577354792),(384,140202162454580),(387,1153061708514443439),(388,508963389520404559),(389,981897982156013608),(390,572025877991931983),(392,1031425480744665140),(395,80273342496835),(396,30226355602178709601460232),(398,59380540940373),(400,887298196832829572),(401,896305396087570564),(402,950348591616016516),(403,124804368744580),(409,6788964824610048221236),(410,7859209280796557885492),(412,11953940565911115702276),(414,68175560081475),(415,37480722248663321169739820),(417,116561924366468),(418,125358017388676),(419,125358554259588),(424,76473819184907197804101684),(427,162182394429446),(428,77078356138423477672886324),(430,125906699231284),(433,5132046384833039917103664709517364),(434,126457663250566),(435,9335137994716478775348),(440,139103723774005),(443,77380587593326032367927348),(445,8389484597),(449,15053020595190753755202),(451,923326993851793540),(452,851272699623800885),(453,1013430327178879126),(454,932334193106534532),(455,1148557008368713780),(456,21104030026471885288900696440482316350),(457,986377388634980484),(458,119860593524899),(461,33854018585804027250196524),(464,69827377618952),(466,1463717712080592900),(467,563000534983155748),(469,5192928280801130306443336580513926),(471,1783494179700834350),(472,802218696948900409423240953860),(475,1148550411634614491),(479,67627347927078),(481,69827377619015),(482,38387453479846891496267846),(484,101167016362047),(487,123159530176599),(488,8523849836),(489,130300651741244),(490,139652339761278),(492,69827377856589),(493,17114325164),(494,571996608583544968053508464702),(495,981902380337037398),(499,69827377799245),(500,38387527320871879890714665),(503,131951194325124),(505,522473088689250349),(506,1153061708313092311),(507,631425288912419899384035377314),(511,1135024212408008790),(513,1134975282261442644),(516,6510256205),(517,9335083949321189236886),(519,1040384846008320041),(525,9408852906269715611783),(527,9335137998564702724284),(528,9445746394417134674080),(531,139103657705574),(533,110016861820450416187842604),(534,2515298598550835377058386100469804),(535,69827377635407),(536,35062759892945772688343046),(538,50583239688212),(539,1080981564823404630),(540,160632553284796595668112273974035031949318),(541,68727664902236),(542,4685981960860659916841),(544,990910679573102740),(548,387345855864545300),(563,9445746396066469290144),(577,1543667719),(578,68726255362056),(581,140754602909886),(583,828732157337542743),(585,13221855373),(586,1135023662652203101),(587,59380540940356),(593,8388976681),(649,696361),(650,954843394345042007),(654,1148557009375387855),(660,1139490979067232343),(661,16980295843),(662,77379554481079016473886880),(667,15436906723),(681,8449613206687674122437),(688,1071984270166614182),(695,4686004479958308077606),(710,77380144848943670346965168),(711,3911007014740023222278),(719,4612235521361185718349),(720,6375989316),(726,572019281996062765),(729,981902380739707084),(733,13429734148748914294828),(734,13429788193594314162220),(746,9445872500154771898583),(756,906210496653208166023113195598),(757,13503584177088541343790),(761,9408884439714182652111),(768,968382232652865668),(771,522470888793849933),(787,54981420294184),(789,77077913376038260135559344),(791,4686022498754461556804),(796,35062759892945772688801812),(799,3318039),(801,572019281391935567),(859,309520677154868823049275588645),(867,69825901322327),(875,139103254085719),(894,77682892848727232232439986),(895,68723637919792),(896,1139543212379906212),(912,1751936540138848260),(913,53332018872340),(915,1787965337157812228),(917,1751958533056086060),(918,1823994134176776196),(920,1842008532686258180),(923,15436669071),(924,32988905766917),(926,5369282601),(927,21103766325432849875462237062840041516),(933,3252517),(935,3350821),(936,1040443),(939,1139548159108358307),(941,3350823),(942,1769972931565568044),(944,1783483730447679532),(946,1819512527466643500),(947,1842030525603495980),(948,127558852722851),(951,631416522428970904949583790150),(952,14352044320389790793794),(953,14499618272979467206722),(954,14794766178158820032578),(955,51133398310982),(960,3252549),(961,3318085),(963,563013731606028348),(965,3318087),(966,14942340130748496445506),(968,14610298737421724516418),(972,2271892347914856037619194541916176),(974,3318097),(977,1148557007630540963),(978,80273342496875),(981,1026900988382969956),(982,954843394345042004),(984,1134987379439861884),(986,69825498677327),(988,1143994578694602878),(994,963850593599782998),(995,1035908187637710950),(996,1008886589873487968),(1006,14429741119),(1007,1148552060096651427),(1008,1842020080779714564),(1010,118209849376915),(1013,2271793298505211346592742542278665),(1016,69827377897573),(1018,5132046386042113369233624588132512),(1021,534854477731978009061391564837),(1023,1062977070777933987),(1025,572019281995980887),(1029,1130525566757953686),(1030,103912238317665),(1031,531481387455864900),(1036,122609976574115),(1040,134154512785531),(1059,8389304373),(1073,1148557009375502524),(1075,2150170653798176453410861072367660),(1076,563017031214735420),(1080,126457864577158),(1114,20771337609745775615891122542405337132),(1121,531481387455733807),(1123,8264943077023875334207),(1129,572025880072405054),(1130,1099005867796832419),(1133,572024230469492798),(1136,1148541614467752086),(1137,314468809722737116886476046340),(1139,572025879938170940),(1143,77380587633871626576765116),(1145,531485236082286662),(1146,1824004582758588422),(1147,572025879736918108),(1148,9408979022454189686972),(1150,140200081932438),(1151,55531041751060),(1152,140200082030742),(1153,9335137996365948010692),(1154,572025880072536158),(1157,5838807047),(1159,572025880072536126),(1160,9445881522748867313852),(1163,8265141262350884061334),(1166,126457663250599),(1167,563000534983155732),(1169,262470492037476332793191841836),(1173,14832082997),(1180,140200551743650),(1182,522474188402360356),(1184,572022030372397118),(1189,63777379221557),(1192,64878099079215),(1193,8389492828),(1194,222108462850094),(1196,12349366422),(1197,8389402701),(1198,7583793169),(1199,954842291477291049),(1204,2271904730338006202848682145497134),(1208,2150190453584585897409895756611588),(1213,6510256181),(1221,15053034108739421585474),(1223,9003056068993060020293),(1224,68727060545581),(1225,9408668237791386419350),(1226,6510190600),(1227,69827377856604),(1229,53332018872373),(1231,7584096348),(1232,9445818464106941382829),(1233,1148555905367113890),(1234,563017031416160301),(1235,1237000),(1238,414377898519330836),(1240,4021845109566949605384),(1241,4698177577),(1243,563000536660877332),(1244,314473646569920896649327657004),(1249,81919790981188),(1252,1144032512986611838),(1255,62128917102633),(1257,279807395833728110513388732462),(1259,7584096323),(1261,563009333827764284),(1278,1220630),(1280,1153061709319880894),(1283,8560320698775009263749),(1286,140204511707358),(1290,1819524076030214197),(1292,1126034062429560979),(1294,563017031416061997),(1296,311992929939422362203222278210),(1298,4026867729),(1303,9002984003701568995476),(1304,1024048),(1306,15302557813),(1307,3221561382),(1309,69825498677335),(1320,314470321470415540720478142508),(1322,9335137996365679403184),(1324,1139534415213011092),(1327,77380144799408473029337248),(1331,999917328869752873),(1334,127005942497455),(1338,69827377725500),(1339,4353895519990527082518),(1342,1013431976379195542),(1344,9445872508951535780027),(1345,16913170549),(1346,9445872513900143747260),(1351,572025879736934494),(1353,1085494519158849702),(1361,62128782958640),(1363,572019282331623472),(1370,56631627399206),(1376,138553900974141),(1378,9445881505701738938530),(1379,1135032458745126981),(1381,463926291520200745),(1383,60480052510807),(1389,16913301621),(1390,77380144799411771899838671),(1394,522473088689643597),(1398,131398552502359),(1403,62128917225549),(1406,76473782561602588071297065),(1408,335892),(1410,314472437570309799925858689074),(1412,9335178535351878426665),(1413,3173137230899041058820),(1414,6510305367),(1415,7583793193),(1417,68726255427661),(1420,17114833121),(1422,387345855059140616),(1425,522470889196527684),(1426,8523620443),(1427,69825498669141),(1428,9445818463007429754929),(1429,1080994217999442092),(1430,60480052543558),(1431,335877),(1434,4649056922773817245740),(1435,368681),(1436,5369266217),(1437,3221561380),(1438,11073355817),(1439,77380661434362020106969276),(1440,222655533981702),(1448,335894),(1451,68725986992208),(1452,138546250604604),(1455,68727262117947),(1457,572024230804594735),(1460,5192893616968061177324143782051902),(1466,140204713058526),(1467,307042983687519092713074475052),(1468,69827377520690),(1469,1148548762098712766),(1470,8523595835),(1473,283753167957860360),(1475,55528357437445),(1477,22542538678277),(1478,548905),(1484,563003285440069692),(1485,32038858743756181790359570),(1486,11953940565911384195142),(1488,1135025313731870844),(1492,8523849787),(1493,88860401637201282181955607),(1495,5704589317),(1498,59929893929037),(1500,522476937315917892),(1504,572024230804987983),(1506,118210252128422),(1514,9003002018100078477460),(1518,108312969494662),(1519,6510116881),(1524,1220649),(1525,60480052568102),(1531,999917329072046230),(1535,1148557009375469775),(1541,68725987065941),(1542,8523218991),(1547,56627600588807),(1552,1148550411231920273),(1553,8389402718),(1554,77380144848951916751347888),(1555,604183655986736918782690312340),(1556,9445881516150320627874),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1560,1004420928631717972),(1561,140202162454706),(1581,522450546083667988),(1582,6510207044),(1587,68726255534157),(1590,531481387456012367),(1593,531481387455881295),(1602,722992045518114597826852093956),(1605,101166210342935),(1610,9445872513900143747292),(1612,55531042029576),(1615,7584096350),(1616,531486885349703759),(1625,1139534415213011140),(1626,307042983687519092713074475045),(1628,10810269458237556883522),(1629,123616465476733269268643844),(1630,9224471041622993944754),(1634,53332488708183),(1635,68725987041367),(1636,522469789684899860),(1638,5704802357),(1649,1031444175731146949),(1650,9445881521099398504670),(1652,1024062),(1653,5839020054),(1655,563017029805056045),(1656,5839020053),(1663,972895731106570390),(1667,72846340682231216505757705),(1668,9335137996365948010660),(1672,180241),(1676,572025879736934462),(1681,6912925715),(1682,9445881507353825247377),(1687,563000534513369133),(1688,35667591764660558150385714),(1689,631424986754742959875395158166),(1691,128108541542441),(1692,69521425955105635693084806),(1694,68726725247029),(1698,7583735849),(1699,140199679279254),(1701,9335137994716412084412),(1702,60480052543575),(1703,1148557009375502556),(1705,794701),(1708,563005483322351657),(1712,3557138452),(1713,32040297616812779986280454),(1714,55531041947701),(1716,563013731203326020),(1724,10773348927599706152964),(1726,9408852905719624155286),(1731,69826371084375),(1732,2576128491667288936085707345477676),(1733,55531042127892),(1735,6510329933),(1739,531481387455528967),(1743,32038674249289998237229062),(1745,1008926177124515936),(1746,262470492037476332790507159556),(1748,17047535735),(1749,522473088689184773),(1758,119687567288493311217205314),(1759,572010485097619518),(1761,9408965508355497230498),(1763,1139534415213011077),(1764,50583239688245),(1769,140203907670241),(1772,277331515939669825596911108140),(1773,1148550411634647206),(1774,11207573545),(1776,140204713058535),(1777,9335137994716478775460),(1778,563013729055580196),(1779,2150170654704944627616123445100548),(1780,572024229798355023),(1782,68727262249019),(1785,309519165997544756919495245870),(1788,68726255476821),(1797,26391030702085),(1798,6778691637),(1799,563013732343971899),(1804,1564797),(1807,463926292795170823),(1809,104465551376407),(1810,97867675459607),(1813,88255274414892394825711620),(1814,140754603163873),(1822,55528357437448),(1840,12819202210),(1850,9003096605238333579460),(1855,138546250604636),(1862,1035947774888738918),(1863,140200082030758),(1869,123155436830816),(1882,4686022498755535159343),(1886,1071983719874216099),(1890,1085469776657326242),(1894,572024230804684847),(1897,9335137992517053178016),(1906,9445881516149313994914),(1912,138548599619708),(1913,2535563671855448907461402672087084),(1914,127005539819670),(1923,1153061709319626942),(1924,1076464776895651990),(1945,68727664771132),(1949,163857),(1950,138001461330070),(1951,508967235126427693),(1953,1842034377115516977),(1964,56630687858729),(1966,262473816140686350512724017158),(1977,8523210793),(1989,434217),(1994,13221019689),(1996,1153061708514320559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1684309852f131d 0x20c42c8868f1942 0xf441586811a9e 0x8c1e3803b106a) (w 0x20ca011c05107c6 0x1441f1802316ae 0x209a011c01f1046 0xec41a8023004e)) (q (w 0x8e00f882300ba 0x126400f819f1045 0x7c41180d10046 0x4140218430804f) (w 0x20b4068867101fe 0xc2c1dc801f1046 0x9c41984c5097a 0x32e201dc0230932))) (q (q (w 0xac0ae84130656 0x14241188aa28057 0x1dc43db83e30b76 0x5743a4874f0e56) (w 0x1a7c1d386071a7a 0x14e40a986490d3a 0x26dc06e82dd0cee 0xf43258d2e807b)) (q (w 0x2e201ec2dd02a6 0x29416b40518d1e 0x20c43898a850b82 0x1fa428783e107e2) (w 0xec41380230932 0x9e01388330d4e 0x208c06d82db02e9 0x8c24c8027003e)))) (q (q (q (w 0x10d43da802a804f 0x26b40ba81ed1336 0x14e440f882d01b6 0xec41380230932) (w 0x9c41a801f1046 0x25545b183128057 0x46202ec82d037e 0x1740e481f30212)) (q (w 0x1054324802b00a2 0xcac3ba87470f1a 0x20b43918413086a 0x209c01184990f6a) (w 0x20d400f88230076 0x46a015c81f004e 0xc3a028c1c90212 0xac028805d837e))) (q (q (w 0xcac3ba878d0e8e 0x1c8c21a84150826 0x12643da881f105a 0x20d401d88270046) (w 0x34400f8823004e 0x18e2011c01f1046 0xa42013c4350732 0x15041d3402b9386)) (q (w 0x12a416e8d3d1732 0x14606182908077 0xc3c18a820b1eb9 0x21635f843480f7) (w 0x1e633d80d100f1 0x19ec40f81df1296 0x7c41180231052 0x1b7c59586e0803f))))) (q (q (q (q (w 0x1ac39681b48047 0x78417b8d8880d7 0x176c68c8a8f0b3e 0xf12043c69b134a) (w 0x27621785e509b6 0x2e62ed83bf11b5 0x365a05dc35d003d 0x9740a8843912e2)) (q (w 0x9d4322864f04b6 0x12c424a40cb84f2 0x3760258b0a81b7 0x1f5a035cc1700d5) (w 0x9f41668135144a 0x14b2084c7190986 0x1aa476983df0802 0xb5a08ac719192a))) (q (q (w 0x8a431980530bf2 0x1ff404583fb062a 0x45416687190b82 0x1fd409f411590ee) (w 0x7c3548b010186 0x4542618159192a 0x5d41b141158e32 0x1ff409a80d102de)) (q (w 0x21dc0458499059a 0x7a08cc1150986 0xf7a084c1590212 0x24c2c58ec514aa) (w 0x1aac084813502de 0x45408c8c950d52 0x5ba084c7190ffa 0xdc0b64115826a)))) (q (q (q (w 0x23c08681e30146 0x454029816f005a 0x19742628a810ffa 0x352c045809307f6) (w 0x107c43b8719150a 0x7a016c5c10212 0x2884285403782d2 0xe7419f408b8812)) (q (w 0x9dc1058138811f 0x3fc18a8043061e 0x33c16d8673020a 0x12241d983de8127) (w 0x42607c82888147 0x19b42da8091092d 0x244478380a28123 0xf6c47c871305da))) (q (q (w 0x2cfa051c52b0526 0xcbc216410d8d4e 0x2a8c62e83c70462 0x11240dd8a21059e) (w 0x2041f8850d1ac2 0x162c481411581ae 0x139427583948233 0x1ffc2d383d08237)) (q (w 0xa5a08ec3210686 0xcec46a87ad0152 0x47619087b9023a 0x196414b812d08e5) (w 0xcec46a83650f5a 0x49e2768321070a 0x1f7c67182230431 0xc8409383430d0e)))))) (q (q (q (q (q (w 0x4743d8412787de 0x2f7419383ef1a12 0xfbc6ed8126823b 0x47608e8321028a) (w 0x46c4d983490441 0x162c00f83290676 0x46e1f78321023a 0x3cec21984130f31)) (q (w 0x2ce41b983bb01a2 0x1eb41a18671072e 0x162c00f80750236 0x1e940ab83ef023a) (w 0x46e2828329062e 0x46e08d82c1068d 0x2df4142834f013d 0x2ea46c4409f8d2a))) (q (q (w 0x287404b8ecd013e 0x19d434d869505c6 0xe5c18b87a502ae 0xcec00387b10f56) (w 0x6a04fc11b0f8a 0xaa40738d111842 0xeb40a281470446 0xc8404f881b07de)) (q (w 0x7c7ac87c6813f 0xca41f7858b0b0a 0x49e04f8344823b 0xb8c08e83d30ffd) (w 0x1f1419085290f62 0xe5208ec1270236 0x206c11182190fbe 0x27c0938687023a)))) (q (q (q (w 0x1f1428a832107de 0x2b2c0ce409f8236 0x13445be872a8237 0x4762de8b770f5e) (w 0x31b408e839d1769 0x125c49e81f112a2 0x1e940ab87c70a62 0x19bc3468329062e)) (q (w 0xd1c3d187b90f56 0x205c04f87c90f8a 0x2d8c4b441278642 0x1f7418986f51282) (w 0xd1434c862f072e 0x55c09385630eae 0x1a3419483170f4a 0x1f141a387a30f72))) (q (q (w 0xc8440b809f0f92 0x7c6838372824f 0x2f7c1a4801b1366 0xca419383ef0afe) (w 0x1f24190814517ba 0x35640ce412d813e 0xfbc0968589003e 0x1f2409387ab0652)) (q (w 0x1e1c3b9413f813e 0xb8c18a82430ed6 0x55c337868f12a2 0x24f40f883170f4a) (w 0x14c44078bb90b6a 0x1f1c347832917be 0x27c3e487ab0cde 0x49c09f87c70236))))) (q (q (q (q (w 0x1eac04f87c90652 0x2f04075873e8237 0x2d42075c69b09aa 0x5140a38ce91c4a) (w 0xd1c19080070f62 0x51c71141278236 0x203c12f413f828a 0x6f42c487c70a62)) (q (w 0x4fc0eb810300be 0x7ac10585b501d6 0xc544ed82f30452 0x1a443d882e319d2) (w 0x1e940ab83ef000e 0x5145ee8329062e 0x1f241a387ab0642 0x49c00f811b013e))) (q (q (w 0xae166802a81d7 0x2e62028c2cd00a1 0x12a46e484a90056 0x144c00f402b828e) (w 0xc9c1f788171bc6 0x1eb419080eb17ba 0xa5c1738b988237 0xca43d6811b0056)) (q (w 0x3ac04f87c917ba 0x1614096402b8642 0xa4208dc0eb07de 0x51c2d380cf101a) (w 0x3ac01580c30d0e 0x2f74190809f0f92 0x27c25887c8824f 0x4b44108f32825b)))) (q (q (q (w 0x51c5ee8291059a 0x107407583210d0e 0x16ec21d412d8056 0xe0c24e869d19de) (w 0x31c06987310f6e 0xd341a983eb025a 0x3d644d98b390f8a 0x49c3ff858b003e)) (q (w 0xfbc061811b0f8e 0xca418b87a502ae 0x14e404f87c90056 0x254a08dc32101d6) (w 0x1a1c2c585590b4e 0x49c580801e824f 0x2f7419383ef0962 0x27c3e480eb0056))) (q (q (w 0x2064060409f8236 0x7c20e89b30692 0x27c40b8de30a56 0x2f74194832707de) (w 0x3ac190802b0676 0x27e7c5819c8057 0xabc2258cb30f92 0x3ae295801f0056)) (q (w 0x7c07585130f59 0x169c5b440eb8f62 0x6c2a1840704a2 0x362c79d86490c9a) (w 0x1f743d680d1065e 0x1a341f78cb30e32 0x1eac337810b0f72 0x47208dc02b055e))))))) (q (q (q (q (q (q (w 0x13440ea411d82ee 0xdb41b4850d0ace 0x31b4572811d0a86 0x16243e3853112a2) (w 0x6c02f8251037a 0x55c1f78f3b020a 0x1a3422581450286 0x1ee43d2811b0f92)) (q (w 0x19bc18b80eb0216 0x1ec401582af0f56 0x33c15582828217 0x30c06887f90d06) (w 0x3ac0a181470216 0x3ae3d8852b0f62 0x11ca085c0070f61 0x3a3208dc3250646))) (q (q (w 0x1d3c64285310132 0x127c1f1836d0706 0x46c266850b0a1a 0x414073806d1aa6) (w 0xd9c3d5866f01fe 0xc9c3d28b01003e 0xe1c1c9838d062e 0x32cc3e483ef01d6)) (q (w 0x42c3e287b10056 0x30bc17c87b88133 0x46c073810302e6 0x143c1f5850b099a) (w 0x1f241f783170f4a 0x42c3e280c51966 0x26406184470932 0x3ac19287b10d06)))) (q (q (q (w 0x1ac3dc40998056 0x2c043e38863018e 0x7c73a814b0712 0xfbc08c85c10abe) (w 0xac18b83270f4a 0x10c16d807a80d7 0x1ac3d5810501fe 0x33c34183170f4a)) (q (w 0xcf2021c7b10132 0x204134406b8102 0x26600b80ea80f7 0x3792063c0f901dd) (w 0x19dc6b440eb8cf2 0x42e2cb8dd881df 0x7da01fc20d007d 0xb740db41198bc6))) (q (q (w 0x4762cb82d28237 0x3b32093c6410301 0xd5404e412d8d36 0x1162988044813b) (w 0x7a09fc161003d 0x162400f41418b16 0x5460b3801e828f 0x7a0a9c2ab003d)) (q (w 0x63400f4159830e 0x5960b2801e82c3 0x7a0b3c16b003d 0x6e400f41698316) (w 0x7e0e0801e82d7 0x1f20b6c199032d 0x664156407d8332 0x45e068811682df))))) (q (q (q (q (w 0x8d2043c693010d 0x40406041758b32 0x2041928323018e 0xe341c985b30f5a) (w 0x10e04c83870086 0x40614b80370ab9 0x15fa0bdc8470085 0x504080418182c2)) (q (w 0xa6c191857a8203 0x1ee419383ef0bde 0xc740428d64830f 0x10a042c0d7065e) (w 0x24ac220418b823e 0x1f2423a802b01c6 0x10c0bd87ad0316 0x5ee16e891e81c7))) (q (q (w 0x1ee409681c50215 0xe8c00d825b1842 0x3cec13c827503e2 0xc5c16e817b0236) (w 0x19e41f781570f4a 0x38c3e286910086 0x6e021892b019e 0x6e00d818b0f91)) (q (w 0xbcc5808051061d 0x5144ac82a902a6 0x11cc32c83250286 0x14600d826109de) (w 0x1eac0a981491365 0xc8c3d68c9912b2 0x13bc0288a7d0692 0x10c082810301ce)))) (q (q (q (w 0x2d8c01040518036 0xc4c17981088043 0x1a6c5d481230042 0x10c0ab87a50d1a) (w 0xac19381010f56 0x38e00d815307de 0x54c0718c330f71 0x1d400d807304c2)) (q (w 0x44285405180a2 0x12c433683170023 0x14602887c90086 0x1da419140e38596) (w 0x51c02883270302 0x32ec3e1410987de 0xd3c12f8205082e 0x1f8468841439a46))) (q (q (w 0x123c36387990706 0x54c1ba8c730286 0xd3c63382730472 0x6c0ab87a5062e) (w 0x10c08487c70a62 0x51602887c50d22 0x36ac39e8c730285 0x1f1c298834f18ce)) (q (w 0x19b40ab8317030e 0x1443e286910086 0x28320a4c7ab028a 0x111411e83251d7a) (w 0x17bc6e9847917d2 0xa5401583ef1a6e 0x14400d80e30f5a 0x5243dc87ab028a)))))) (q (q (q (q (q (w 0x358c0ee87648293 0x3a47b98ba90246 0xc5c4858b010206 0x1a6c02887c50f4a) (w 0x158c0a280750086 0x1b1c6d58da482af 0x14c470f8d23013a 0x1d424281570f8e)) (q (w 0x19b43d283170292 0x51402887c50086 0x1d418c40438f56 0x3d641ba8399013b) (w 0x14e400587c7069e 0x10c08080e300ea 0xfbc01583270036 0x349200dc0510f8a))) (q (q (w 0x21e43ea8717080e 0xa42015c477110e 0x1ce40494051852a 0x2304049c0cf05b6) (w 0x994491410190de 0x1a6c25684d70a0e 0x5262f288f2828b 0x5b20abc4ef10ed)) (q (w 0xdc421340898112 0x19941ee417b8896 0x39c15382a505e6 0x281a0c0c1610516) (w 0x1b5c451416782ce 0xa9c0ac81e2830f 0x62e4c9893904ce 0x7a0c6c0370621)))) (q (q (q (w 0x316a00fc161028e 0x179c487419185aa 0x230c433419385ee 0x294437a88f3120a) (w 0x65634d86930a62 0x16320cbc4f71b45 0x30942394199879a 0xb5c1d480a4833f)) (q (w 0x1a9c2e3810d0dba 0x65c07840a58526 0x200434180af0576 0x383444c40f18a3a) (w 0x228c0d880f110f2 0x6c4078887900a6 0x4c04c40539146 0x2fdc48b4099801a))) (q (q (w 0x203c65a40f186ca 0x436298831d127a 0x2b720cbc199033d 0x106c69c419989d6) (w 0x4840a1419f89da 0x8e4633827306ea 0xfda090c531069e 0x50e2f7862b1342)) (q (w 0x88438783d7033d 0x67e276841d08ea 0x6400a800f0035 0x3a00ac3fb001f) (w 0x66210846714be 0x62044c08d0111 0x5942ac401988ea 0x59609f82c4811b))))) (q (q (q (q (w 0xc3a0dac1510505 0x332408a41b78792 0xf5c02c80f0822b 0x11b450684710cce) (w 0x1a9c078c501060a 0x6e638f80f908f6 0x327c57b80d70229 0x19cc449885310ee)) (q (w 0x35c035809281af 0x6c406bc19b0d6a 0x9b208ac71f0372 0x3ee0a9816901f6) (w 0xa4c0a982b902c9 0xa3c05a804282cb 0xb5c0b480bb046e 0x62c1ed82a102b2))) (q (q (w 0x54c130829302ca 0x10e05e871f022a 0x12a401d803d1115 0x2ec011403b8102) (w 0x10da011c2e902ca 0xba01ec0810952 0x10c017c501060a 0x214c01d8876816b)) (q (w 0x327c69180708077 0x204427887d069e 0x35c0d3810f0076 0x1c605a81ad0336) (w 0x2f435382930045 0x3d0c1c1402382a6 0x4560a9830081af 0xd3c0c5c17914ed)))) (q (q (q (w 0x21f443b82a101ce 0x58c01e83051202 0x8c05a810f035a 0x10c038815304c2) (w 0x10e591810c807b 0x1eca038c2e90145 0x1ba051c15d0e96 0x10a037c7130282)) (q (w 0x2940074043865e 0x1c4c28e80b7016b 0x1c205bc6b50132 0x1ad404c871302a6) (w 0x10c0d9407185de 0x2234429806f0812 0x1ad44bd80b702c6 0x11ec338803d0c12))) (q (q (w 0x202c07840438102 0x43a04cc0f90a02 0x11ec13180990076 0x222a01dc0430102) (w 0x22c16680bb1bf2 0x2d5c25483bd0012 0x43c44788531816 0x204021803b022a)) (q (w 0x34c2004c6710dd2 0x12c4008403b8902 0x3312021c84f0023 0x14c4572825f0eee) (w 0x1bc0838a35015a 0x1be1a786090dd2 0x213c43f8093016d 0x2a0c02188848117)))))))) (q (q (q (q (q (q (q (w 0x11ec01e808b0087 0x141c5ce408b8012 0x72c3c08acf0072 0x97c1c1879102ea) (w 0x221404a895b198e 0x348c03781071506 0x21f40458877069e 0x1ba4004887f109e)) (q (w 0x14a004c03d0c12 0x2a201cc8a30e26 0xe404288990282 0x20408a88888073) (w 0x21e444d803910f2 0x402004c03d0012 0xe642380091632 0x43c011c7150045))) (q (q (w 0xf601c8009022a 0x4c432f87371af9 0xf2029c4ed1a66 0x3e4029403d835e) (w 0x25743ea82f3026a 0x45416d830f1106 0x189a029c009007a 0x13d4182812710d2)) (q (w 0x21dc1a78b19110a 0x2212037c88310fa 0x1bc16e80859632 0xa84073818a80df) (w 0x98418782f30512 0x21f41a7868f02a6 0x14c43b800900de 0x8c44282e3007a)))) (q (q (q (w 0x2401e805300de 0xf6051842a8047 0x1c5c10c848b001d 0x1be01c811480a7) (w 0x222c18e86bf0665 0x29c0a982cd0176 0x63c0408071021e 0xe6011803900de)) (q (w 0x38b41d581691e79 0x13b438b830501f2 0x2fa037c0090046 0x2b1479d865d019e) (w 0xac27a8e2d060e 0x2214090887b0282 0x21f403788771632 0x1ba401c87f9109e))) (q (q (w 0x8c38b86090a0a 0x1c7c01740098012 0xae01e80ea8047 0x64413c81ab1669) (w 0x8dc0ac82d6805f 0x264c1ed815b0542 0xa4c130815302ca 0x3400980e28073)) (q (w 0x6240b5403d802e 0xf43fc406f853e 0x5842b081d2807b 0x3a038c1470bde) (w 0x19740a185f30802 0xedc38b84ed19ca 0x2941fa800e8117 0x3a3a04cc51d0e26))))) (q (q (q (q (w 0x24130815302c2 0x1c5c5ff80b48147 0x29e0b0822e814b 0x2605186730012) (w 0x7441818f091b85 0x19e0bf80668147 0xc2054c21f02d9 0x3e433088fd0cce)) (q (w 0x144c00440319866 0x2d647a8b00815b 0x240568b0f1105 0xbac57e40b785b6) (w 0x220c11f8879016e 0x2b444286a70012 0x2b400488830082 0x2de05688851632))) (q (q (w 0x2da02ac0550151 0x24441823f1462 0x3140b840a9815a 0x1b0c259810a816f) (w 0x17dc16b40bf8d8a 0x10a04cc8630132 0x2b443c80a916ea 0x2b43748c3101c7)) (q (w 0x13345768a0081d7 0x2a405688850e26 0x308c056887d060a 0x21dc43c80e3099a) (w 0x10a071c0eb015a 0x2a407188791bc2 0x2b40424043815a 0x30844af40858086)))) (q (q (q (w 0x38e3628499062a 0x21416e8e2d0d32 0x2a402187170ce6 0xbb2042c0ad0012) (w 0x38a052c0a509ce 0x1c5c716869905c6 0x2944428a830012 0xf40548043010a)) (q (w 0x269c5fb4009815a 0x1faa01ec34906d6 0x2474117404380e6 0x10740608a0d07ae) (w 0xe433980090d4e 0x21ac0494039817a 0x140401c802280e7 0xe625f800e8047))) (q (q (w 0x216057851d0252 0x5c00680130035 0x9840a981b4801b 0xb04004401382b6) (w 0x19cc11740178046 0x5aa011c01702c2 0x42052c22900be 0x38400940ad8cda)) (q (w 0x3ec3f2826d0212 0x8c14a816102a6 0x2e82009c009002e 0x60c5bd8f3d02ce) (w 0x2140ed85f702b2 0x159a00bc00d0282 0x99c2ec86fd0a5e 0x5c4d181e30e22)))))) (q (q (q (q (q (w 0x4c20e83db1852 0x3400486870d1e 0x5c2e2808c802f 0x14c445786870282) (w 0x22e4347876f0a5e 0xd241828013010a 0x2420e80f90182 0x1a3c3b74017801a)) (q (w 0x23608f80168047 0x8c59a85310055 0x112406981e7024e 0x226c16e8095061e) (w 0xd241598017011a 0xc1407c80c108da 0x4c304841d0dd2 0x1c4225812b0012))) (q (q (w 0x5445d040178026 0xa5400082c70506 0xae07d815304c2 0x1074163833508e5) (w 0x6d2038c00d052a 0x1c4079801b01c2 0xa54130815301f6 0x67a00bc009002e)) (q (w 0x51c0454071824a 0x238400c8071001a 0x2400980170e2e 0x5e1f88a668027) (w 0x198402d80a302d9 0x3e40608c3311fa 0x24009816f083a 0xc140184019801a)))) (q (q (q (w 0x66009816f0032 0x39c14c83db0045 0x299c08180c3007a 0x22dc1c7852f1602) (w 0x1d420780171192 0x2420e844b033a 0x305a00bc01304c2 0x1c843a780671af2)) (q (w 0xa419c877f0f0a 0x40c01e80ab1366 0x22e45808a6707d6 0x67403a840f0a72) (w 0x112c00b808510de 0x4c004841d0852 0x2b200bc019001a 0x5e00b8013171a))) (q (q (w 0x2c72011c27f1615 0x215c17688a1047e 0x682018c00d00ea 0x26cc0248e0f0492) (w 0x2ac01e8b0b166a 0x40c5978b0f0456 0x28c459b8b0114ce 0x10a437482e319d2)) (q (w 0x1d442b889d083a 0x2401888a30cda 0x5c22580130032 0xd247ca8a2e802f) (w 0x106c00c8335052a 0x2420e84750442 0x14040068013002e 0x83c4b88d628027))))) (q (q (q (q (w 0xc4c70582b103da 0x8fc5878a371676 0x191c59640179602 0x666f485e5069a) (w 0x39840f182670545 0x13fc2a94031801a 0x17540cc800e807b 0x53202dc71900fe)) (q (w 0x13ac109407185ca 0xcc402b407f89ca 0x199c02a82a880af 0xb5a02ac7370182) (w 0x341a84085801a 0x23600683588117 0xdda04ac00d1cc1 0x3430040a3801a))) (q (q (w 0x2f60068c28815b 0x1ba069c00d1dc9 0x3404c406f801a 0x130c03f805a801b) (w 0x154098405b88ea 0xb0444d407f81f2 0x38e67f8c268133 0x22614e80890261)) (q (w 0x22d2034c0690e59 0x7a479f40eb895a 0x178426b86f281e3 0x1e2c1cf80468213) (w 0x327c50a81bb09ae 0x275c1f8899f04a6 0x22ea023c19b00e6 0x11e3398047014e)))) (q (q (q (w 0x4361a9806506e9 0x66c08ac26f0125 0x49643980928243 0x11e023819b0242) (w 0x48642b889d0125 0x3ad2023cf8b008e 0x22e2093c22d1706 0x66c0494129884e)) (q (w 0x1c464413193ae 0x4c05481311126 0x11e090811f008e 0x24c054c0a710bd) (w 0x47e0958d450ce6 0x414032806d0271 0x45408f41218ce6 0x159c0418568822b))) (q (q (w 0x45608a81248107 0x1c603882dd0195 0x2252065c12b0229 0x20a08ac0131632) (w 0xbc37f82310c1a 0x46c13c85b10c9e 0x4c44786e905ba 0x19cc34781150322)) (q (w 0x11c339811500e2 0x32c0098853111e 0x402017c0cf023e 0x1c466404782f6) (w 0x189a038c44b07aa 0x182065c11b0b52 0x1ec0494101874a 0xba08ac02f00d6))))))) (q (q (q (q (q (q (w 0x3e2c06781150196 0x32e07e8100805f 0xbe01788bd00e5 0x32cc6e380ad0815) (w 0x40c06e837280e7 0x29c42f8224815b 0x4c44a40a78ce6 0x11c05340fd919a)) (q (w 0x5e41a48a92808f 0x52c19481a11366 0x1a042e087011cea 0x3e2c02340a780ea) (w 0x1ef461785e8808f 0x4561bd80928203 0x2292054c6730152 0x11a08dc8890026))) (q (q (w 0x2e3408a40a98152 0x52023c0470152 0x2c1418940158802 0x9ec121853117d6) (w 0x1d746cf874b0ed6 0x2a634786730ec2 0x2a201fc03f1819 0x2c2c167825d0162)) (q (w 0x3fc79d812b0242 0x41403680651ac2 0x13345be406d807e 0x15ac20e846d1b3e) (w 0xacc6668853109e 0xfc036831b063e 0x4146b080e700ca 0x1824095868f01fe)))) (q (q (q (w 0x18201fc047005e 0x1cb40b98353008a 0xfe2036c7610f06 0xdcc030832d0292) (w 0x1e743968353021a 0x1b43b240a98f06 0x33c01f406d8d1e 0x214c0098872807f)) (q (w 0xfe01f80d90126 0x24e1a782710125 0x1c843c1806500c1 0x17aa030c7490e9a) (w 0x1d6c6cf87c30352 0x15ac5d581910422 0x1ac6758cf11a9a 0x24c1bf8003063e))) (q (q (w 0x19cc01f834f04e2 0x11c347802f0c12 0x5543c640039f16 0xbe6a98b25185a) (w 0x1a6c3488d89039d 0xe62638038807f 0x4b417a83a3007d 0x1a440e1809714ea)) (q (w 0x11e24180fe807f 0x19644980131195 0x4aa049c0951789 0x1ec44740b180f6) (w 0x5f417b856e819f 0x1a206cc68f0bce 0x3fc082804701d2 0xb60168892808f))))) (q (q (q (q (w 0x250408c8145132d 0x1a6346890f11a6 0x21f2086c009110d 0xc3208ac88d0132) (w 0xdba08cc4db0c86 0xe208fc3c3085e 0x218c6a780851f32 0xca090c8970e26)) (q (w 0x2cdc0178b0b0e9a 0x2c0408180ab165e 0x2c45c802b00ea 0x3f4460886f0a72) (w 0x272015c003112a 0x123c0a98f591b1e 0xc225812909aa 0xac21485390016))) (q (q (w 0x7bc77840338006 0x49600182611202 0x1d44d989950139 0x4a41a7812502a6) (w 0x112c21485390016 0xc01988cd0056 0x5a4645402b87fe 0x30c000830f01fe)) (q (w 0x54c05d818d059a 0xa406540338006 0x3d64580834f0206 0x4a4019802980ea) (w 0x14e4015844b0016 0xae001886f0852 0x5641878c8b01fd 0x63416680850186)))) (q (q (q (w 0xc01581530176 0x124c05081368067 0x21c403e816d042e 0x30403f805500b2) (w 0x3e420e8341007a 0xc1308093012a 0x65c3658a18807b 0x76c10b852f0222)) (q (w 0x1cdc0b6856b0266 0x13fc07b83e10692 0x12fc01c850f025e 0x5e401e8bd50932) (w 0xa5c14c80950126 0x3e42e08261083a 0x29c6d485050006 0x2c0406180130056))) (q (q (w 0x255402e403d8066 0x3dcc5c6802f166e 0x16601980b100ab 0x29c02c803d1175) (w 0xf601980130056 0x1d3405580231c55 0x2cbc0178b0116a2 0x2e3403a80070a72)) (q (w 0x379a011c0030336 0x327c4cf804b0782 0x2cbc6a98b0116a2 0x66c0118065139e) (w 0x2e340158007007a 0x1d4403640238066 0x40c0558b2f166e 0x2e3403a84291602)))))) (q (q (q (q (q (w 0x29c44d8013114a 0x229444d80d900b6 0x8c095805b014e 0xac00380130066) (w 0x1b41688b0e805f 0x2cbc44d88a10156 0x1cc58081031ee6 0x1d42148b370016)) (q (w 0x8c0958003171a 0xbc01580070066 0xbc039811a805f 0x8e01580070046) (w 0x1c01180590241 0x2c22017c0030056 0x1c44b86a7052e 0xbc44980590006))) (q (q (w 0x8c01580070066 0x3140338016805f 0x4a411f88531602 0xbc444802d0016) (w 0x1c0198023019e 0xa0a00bc0030056 0x8e001824f01be 0x38aa015c5af07b1)) (q (w 0x5dc085402f8e9a 0xce53a80970972 0x29d404b84b90215 0x12e05b8b00807b) (w 0x16607a8e19054d 0x54c51880a50209 0x5a402c405b8006 0xa5c011801b002e)))) (q (q (q (w 0xdc130815303de 0x18471540238006 0x454585827f06a6 0x40c0558011165e) (w 0x2e3403a866d1602 0x10a429c80378006 0xc011800b002e 0x8ac0c2802e80b3)) (q (w 0xc541ab8b2f1682 0x40c01480e91582 0x1d435a8b011216 0x36f2017c003171a) (w 0x308c0258d531cfe 0x2e3433686b50962 0x14e4017805880bb 0x8c00580170852))) (q (q (w 0xc14040178006 0xbe00182828047 0xa3a02cc0030511 0xc14840618006) (w 0x1ce001828c80cf 0x38203ec00301bd 0xc149407f8006 0x2860018294813b)) (q (w 0x982052c003052d 0xc0af40a78006 0x2de00182b88163 0xb1a060c0030589) (w 0xc16440cb8006 0x2160018084819f 0x39206cc0030439 0xc17540df8006))))) (q (q (q (q (w 0x39600182ee81c3 0xbea07ac0031735 0xc11b40f78006 0x22e001808a8217) (w 0x232088c0031c55 0xc051408d8006 0x45600182be8147 0x9b2005c0030015)) (q (w 0xc00041218006 0x476001811c8003 0x54a092c00302a1 0xc09f412f8006) (w 0x1e600180788263 0x63205dc0030175 0xc0b241338006 0x1460018050826f))) (q (q (w 0x3207dc00301f5 0x52c03340038006 0x1cc40bf8110801b 0x35406481118e9e) (w 0x3bcc6f980768273 0x10d407783e50cee 0x15e19880d500ae 0x47203bc009112d)) (q (w 0x49c0f08aa700ae 0x176c3498075034a 0x6da02bc69b047e 0xb3405380ff01ce) (w 0x4bc09980c30176 0x4ac02a88788177 0x2ec00188870896 0xec40f04055802e)))) (q (q (q (w 0x52c03687850342 0x19c7b98b370222 0x2c0406180cd018a 0x29c052853900ea) (w 0x1a4c427844b0256 0x21f405d8003110e 0x222001c0170016 0x24c3ea80d9026a)) (q (w 0xbcc0ab8a2501f2 0xb3405b8085061e 0x2ec05380550006 0x2214441800b0896) (w 0x3c40474003802e 0x3dcc0f08617154e 0x36a411f8539161e 0x2ec00b80090016))) (q (q (w 0xc08680558bb6 0xe005801710fa 0x14e425182e30079 0xc0868ba91ee6) (w 0x2ec02080170176 0x4e41c140038006 0x1d458080190812 0xc6c18f856a8033)) (q (w 0x2ec29c8018807b 0x2ec28980028033 0xbcc6ee8bc48007 0xb8c05f40898626) (w 0x2ea047cf730946 0x2c9c00c40a5816a 0x2c44688530256 0xc00b887700ee))))))))) (q (q (q (q (q (q (q (w 0x5c087802d035a 0x305c05240198006 0x1d843b2874b0162 0x2ebc00c84a31752) (w 0x21dc29c80771ee6 0x2234429812b002e 0x6605d80030016 0x21f429c884f0051)) (q (w 0x2ec00c80170016 0x15200cc0190102 0x214c446807700ae 0x2c00b88770256) (w 0xe05d80190006 0x6402a866d010d 0x21fc427887d021a 0x204001800b002e))) (q (q (w 0x42c00d40038006 0x6a005c0a1022a 0x32c00bc07d00fe 0x28404f812f01f6) (w 0x221200cc00301f2 0x36401881370022 0x213c51a809f025e 0x6600180f90032)) (q (w 0x28403f8125005d 0x5a4042800a8053 0x4dc04a82a702b2 0x2252005c12f014e) (w 0xa4063800b0022 0x222c337809f025e 0x29c00c887710a6 0x3cc06540198006)))) (q (q (q (w 0x3ec014801b00fa 0xb605080a7025e 0x52c0d080490b1d 0x1d442b82cd00a2) (w 0x3bd404240318186 0x1140a5809900a2 0x18fc0bc80ed0342 0xc418781bf118e)) (q (w 0x30c7b9812b014e 0x40c05580e71c7a 0x22643468b0100ea 0xaea018c0031112) (w 0x1145ea8099039a 0x740568b0b0652 0x107405088570062 0x40c05580e70186))) (q (q (w 0x22643468b0100ea 0x26e200ec0031112 0x29d404b80319316 0x2cc1718b2f0152) (w 0x2ea41d087650ece 0x2ac00e84030d36 0x1d47b981031c7a 0x215c346802d1602)) (q (w 0x6444c88791112 0x1a200cc0030256 0x19bc2d489911bda 0xb40538088803b) (w 0x15600c802d047e 0x5e40b080b910f9 0x3e415182a505e6 0x15443c809f025e))))) (q (q (q (q (w 0x15600180a70032 0x2ea408482f701d5 0x1a6c00e88f7134a 0xa4063800b112a) (w 0x854337809f025e 0x21dc429888b1112 0x64053812b00aa 0xe42005c0030dd2)) (q (w 0x9a00ccdf91626 0x30c285850f09ae 0x4dc166807301b6 0xbcc04a830f0262) (w 0x27c09780f90546 0x19c409580a70852 0x1e200ec0030016 0x58444d8ab506d2))) (q (q (w 0x414073812102f2 0x226409780d101fe 0x74289800310ae 0x45c444401d8016) (w 0x2c00e888b111e 0x494039400b8006 0x7608a801b00fe 0x9e0978159038d)) (q (w 0x4a202ac12f091d 0x112c09780550302 0x7202ac4d50d2a 0x4bc0ac8169010a) (w 0x15602a800a803b 0x154012c0250015 0x15940a780f480ab 0x36fc6c3803b08aa)))) (q (q (q (w 0x14c426a8695082e 0x363c0b887908077 0xe6c5c3872680af 0x1a846c3803b0202) (w 0x4ec51d8d8f00ae 0x3dcc485813d16fa 0x22bc460886f15b6 0x1c00184d50d2a)) (q (w 0xfa201dc0550016 0x20401d887f109e 0x96012800b00aa 0xee00181b3115d) (w 0x9600582530049 0x15601281870015 0xb8c18782f300b1 0x4bc0148e9b00af))) (q (q (w 0x1660128055014e 0x1d82034c0e916a1 0x2ea402c8f730096 0x227442b88990246) (w 0x2c01280550d36 0x9400583cf0006 0x39c04a82a28017 0x3dc09b80d101fe)) (q (w 0x222c160887b014e 0x144c00188af0016 0x222c00582c110f6 0x112c01d40258006) (w 0x6bc43d4025804a 0x21ec01b802c8097 0x940d780031116 0xb0400540378ac6)))))) (q (q (q (q (q (w 0xc4c100802080ab 0xa8407382f31a22 0x22a407b81610242 0x229c34680a70d36) (w 0x943368ba9006e 0x15443d808f0006 0x19b4445869b1752 0xca010c003004a)) (q (w 0x4b40128ba905c6 0x94010869505c6 0x22c0b08cbc8043 0x6c21280f30fca) (w 0x4bc07d81370216 0x96001809d014e 0x21bc2018ac700f1 0x56404240338006))) (q (q (w 0x29c09b80250126 0x2c2828033004b 0x32405640378042 0x2b1c5d780751602) (w 0x156001886f0806 0x3bd40a5808500cd 0x11413f887d0342 0x40c06180c51616)) (q (w 0x213c03a8b01165e 0x27405382c101f2 0xdc289850500aa 0xde010868d0016) (w 0x15609780f900ad 0x15e17b811f1245 0xc202ac055006d 0x31453a809700da)))) (q (q (q (w 0x2c041d082e3165e 0x1d9c160884f00ea 0x48c0058ba91ee6 0x4ac010869b0d1a) (w 0xc601b8055035e 0x39c43b808b11dd 0x52c06180ff11fe 0x27405380c100c2)) (q (w 0x10a01bc12f026e 0x3fc08183f3018a 0x9c44680e70a62 0x21418a820714da) (w 0x214c0978037059a 0x2c44a8719014e 0x9e010866f0062 0x2c2c77a80451119))) (q (q (w 0x33406280a301ce 0x1d458084c30206 0x225438c80270136 0x214c010868d0016) (w 0x7a013c031014e 0x40c189805f0452 0xa8417982a501ce 0x7e053812f02c2)) (q (w 0x65417184a514e9 0x214c00f888d0122 0x1a6c0918ba9111e 0x2b44d88096806f) (w 0x3141718b410092 0x2c040818765019a 0x48c01b80751ee6 0x84013869b1752))))) (q (q (q (q (w 0x9e018888f10a6 0x9c46480251125 0xcbc5d780ac8063 0x30c0558a591106) (w 0xc403a8b010206 0x21ac449800b1192 0x15a018c021004e 0x646fc832f1626)) (q (w 0x48c1608ba91106 0x2c28280310d36 0x9c45e886b1126 0x90a00cc68d0042) (w 0x1d943b58b41008e 0xc5417a83f30eba 0x843378019061e 0x163c11c8104804f))) (q (q (w 0x25440228531004e 0xc601080190d2a 0x1ec035801f0252 0xf201bc0190896) (w 0xb8c5ac80271b3e 0x1a542988193008a 0x2ea434d81230d6a 0x9e010866f0032)) (q (w 0x2b04459885f007d 0x48c35a801f004e 0xdc01080190d36 0x2554034872c803f) (w 0x1ac03d8b2f11c6 0x64013cf731216 0x1407a8b78806f 0x33a45978b5911c6)))) (q (q (q (w 0x3dcc48586b505c6 0x19bc002c69b0246 0xda01ec0190042 0x84337801f000a) (w 0x36240c040058032 0xb8c1f388b7025a 0x4bc5d481230062 0x22f44358695007a)) (q (w 0x64089869b0042 0x7840414005800a 0x176c29889510b5a 0x22ba00cc0050d1a) (w 0x2c28280250066 0x8fc044400b8006 0x2e05380050016 0x1fc4001802d0095))) (q (q (w 0x14020800b000a 0x27f4030400b8016 0xbcc073830f059a 0x7e0b082a1054a) (w 0x225404e8019111a 0x29c005888f1116 0x143f88003025e 0x86001800b1116)) (q (w 0x1340df8b411601 0x14c459685ad17d6 0xc4c44788530bb6 0x8411f800b1116) (w 0x19a018c003000a 0x26c04e8017167a 0xbcc018888d00c6 0x225418a82cd0626))))))) (q (q (q (q (q (w 0x2c0538005047e 0x104010400b8042 0x10f2005c00b000a 0xc2440181e113a6) (w 0x1ac34a89510032 0x142ed803b00f6 0x7a00cc00b0896 0x29c04080e1025e)) (q (w 0x2c22580190252 0x64013800a8033 0x239c25280d68033 0x4641718a310056) (w 0x1442d88a91752 0xc00c866d0016 0x1600c80050fe2 0xe400784fb0119))) (q (q (w 0x2bc38980e501a6 0x6c06f8a188017 0x741ed82a0801f 0x29c07e8897026e) (w 0x200cc005025e 0x29c15280cb02d2 0x1c77880a1025e 0x4bc014802d0032)) (q (w 0x5c0074001814e 0x5c0b4805a801f 0x29c01a802f0186 0x140508429025e) (w 0x3e050800e8033 0xa8407389fd019d 0x640078169054a 0x28401480010d6a)))) (q (q (q (w 0x4bc05385630a6e 0x6bc46640018006 0x240408897004a 0x60028001021a) (w 0xf6c098806f0181 0x5a415282a1009e 0x29c0508029001e 0x14dc45d8009025e)) (q (w 0x1ca007c003000a 0xc3c09280c3059a 0x4bc44b89c901fe 0x14200cc00501ce) (w 0x43401a80c3059a 0x6404080ff061e 0xa9415082f301ce 0x3c09780a702c2))) (q (q (w 0x5a00cc0050002 0x8c017806f009e 0x241ed80a10262 0x58415282a10032) (w 0x4bc0538001001e 0x3e00881128003 0x27c003805d1199 0x22940018001000a)) (q (w 0x2c341c14011800a 0x27c08389950fc2 0x2e2c03a8103171a 0x5e00180011602) (w 0x2d7c4d984510d6d 0x228c3fd86911bda 0x3d400b88990236 0xb341878b59166a))))) (q (q (q (q (w 0x8cc115814b00ce 0x2b6c0bc8a370342 0x39c055800b1a8e 0x11e458080c30206) (w 0x1d400880a10026 0xc0028001014e 0x192005c005021a 0x19bc0074011800a)) (q (w 0x228400888ad10d6 0x38a005c0030016 0x28420e84750716 0x11444d9400f8006) (w 0x5e40d086b70a82 0x2cd46f68b5f0552 0x3c44b821500e2 0x2ac179822b01ea))) (q (q (w 0x38f4187831501ce 0x30c03382cd0206 0x231403a866f020a 0x405380a11162) (w 0x221c01a8003000a 0x68a007c0050016 0x540bc85cb1652 0x95c6a380bd00a6)) (q (w 0x1c5c69b84f5060a 0x1d408180e7014e 0x3c6e980030002 0xd2c4d9400b8016) (w 0x12946f683830a82 0x5c43f083af0ec2 0x68c0d08b8b0456 0x2ac0738d4702f2)))) (q (q (q (w 0x1d40828103090a 0x22f443580a70946 0x44c0038adb115a 0x2c465888300ca) (w 0x1e00180050002 0x69406182cd0019 0x403a8b01062a 0x405380a1047e)) (q (w 0x1e0028007021a 0x32406e400b8852 0x1d45808c990206 0x21cc4588081175e) (w 0xc00280070002 0xb0012 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h52 h60 h64 h79 h91 h96 h100 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u16 := (R u32 (R u14 (R u12 Z789 12) 14) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),Z2051,Z2852⟩,⟨⟨(R Z270 u5 5),Z4119,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1322,(R u37 Z2281 37),(R u121 Z2977 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u91 (R u79 Z1596 79) 91),(R u79 Z2427 79),Z3247⟩,⟨(R Z957 u27 27),(R u37 Z1885 37),(R Z2645 u123 123),Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4021,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),(R u121 Z2100 121),Z2896⟩,⟨⟨Z402,Z4137,Z402,Z402⟩,(R (R u91 Z1389 91) u123 123),Z2335,(R u57 Z3117 57)⟩,⟨(R u79 Z752 79),(R u101 (R u65 Z1692 65) 101),Z2478,Z3317⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R u101 (R u85 Z2742 85) 101),Z3752⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u32 Z1202 32),Z2165,(R u57 Z2919 57)⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,(R u85 Z1482 85),Z2366,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1758,Z2560,Z3428⟩,⟨Z1040,(R u37 Z1969 37),Z2790,Z3824⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4090,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u121 (R u91 Z1265 91) 121),Z2203,(R u121 Z2941 121)⟩,⟨Z505,(R u32 Z1515 32),(R Z2406 u15 15),Z3207⟩,⟨Z920,Z1811,Z2593,Z3521⟩,⟨(R u85 Z1073 85),Z2011,Z2814,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R Z2058 u100 100),Z2859⟩,⟨⟨(R u79 Z331 79),Z4124,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1331,(R u101 Z2304 101),(R u121 Z2981 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1608 32),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3258 u123 123)⟩,⟨Z969,(R u101 Z1891 101),Z2680,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2117,Z2903⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,(R (R u91 Z1393 91) u123 123),Z2341,(R u121 Z3137 121)⟩,⟨(R u79 Z759 79),Z1712,Z2485,Z3322⟩,⟨Z1017,(R u101 Z1933 101),Z2764,Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1218,Z2169,(R u57 Z2924 57)⟩,⟨⟨(R u12 Z463 12),Z4163,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u85 Z1493 85),(R Z2377 u78 78),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1765,(R Z2566 u178 178),Z3488⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),Z2794,Z3868⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4094,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u121 (R u91 Z1277 91) 121),Z2214,(R (R u121 Z2945 121) u123 123)⟩,⟨(R u12 Z516 12),(R u14 Z1520 14),(R u79 Z2412 79),Z3211⟩,⟨Z924,(R u36 Z1822 36),(R (R Z2616 u52 52) u179 179),Z3545⟩,⟨(R u21 Z1078 21),Z2019,Z2829,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1142 21),(R u57 Z2067 57),Z2875⟩,⟨⟨Z336,Z4128,Z336,Z336⟩,Z1337,(R u101 Z2316 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2467,(R Z3263 u123 123)⟩,⟨(R u91 Z979 91),(R u101 Z1896 101),(R (R Z2698 u100 100) u124 124),Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1191 32),(R (R Z2140 u44 44) u170 170),Z2908⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1449 21),(R u14 Z2345 14),(R u121 Z3150 121)⟩,⟨(R u79 Z775 79),(R u36 Z1727 36),(R u57 Z2490 57),Z3327⟩,⟨Z1022,(R u101 Z1938 101),Z2768,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4082,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,Z2185,(R u57 Z2928 57)⟩,⟨(R u14 (R u12 Z472 12) 14),(R u32 (R u14 Z1503 14) 32),Z2385,Z3193⟩,⟨Z897,(R u36 Z1774 36),Z2580,Z3498⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),Z2798,Z3904⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4100,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1296,(R Z2221 u123 123),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u79 Z551 79),(R (R Z1550 u78 78) u96 96),Z2416,Z3231⟩,⟨Z929,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2626,Z3557⟩,⟨(R u21 Z1083 21),(R u36 Z2028 36),Z2838,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),(R u57 Z2080 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z365,Z4133,Z365,Z365⟩,(R u91 Z1372 91),Z2329,Z3105⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),(R u37 (R u1 Z1666 1) 37),Z2473,Z3304⟩,⟨Z989,(R u37 Z1906 37),(R u37 (R u21 Z2716 21) 37),Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1196 32),Z2154,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1462 21),(R u14 Z2349 14),Z3167⟩,⟨Z830,Z1737,Z2541,Z3380⟩,⟨Z1036,Z1958,Z2774,Z3818⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4086,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1235,(R (R Z2193 u44 44) u171 171),(R u121 Z2933 121)⟩,⟨(R u14 Z477 14),(R u32 Z1511 32),Z2394,Z3199⟩,⟨Z903,Z1791,Z2589,Z3505⟩,⟨(R u85 Z1065 85),(R u101 Z1997 101),Z2806,Z3909⟩⟩,⟨⟨⟨Z179,Z4115,Z179,Z179⟩,(R (R Z1311 u28 28) u154 154),(R (R (R Z2274 u76 76) u100 100) u124 124),(R u57 Z2953 57)⟩,⟨(R u91 (R u79 Z557 79) 91),(R (R Z1579 u15 15) u27 27),(R u79 Z2421 79),(R (R Z3235 u64 64) u191 191)⟩,⟨Z936,(R u37 Z1873 37),Z2639,Z3610⟩,⟨(R u85 Z1104 85),Z2035,Z2842,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4001,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1110 85),Z2052,Z2855⟩,⟨⟨Z286,Z4120,Z286,Z286⟩,Z1325,(R u37 Z2284 37),(R u121 Z2978 121)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u91 Z1597 91),(R u79 Z2428 79),Z3251⟩,⟨(R Z960 u27 27),(R u37 (R Z1888 u5 5) 37),(R Z2646 u123 123),Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4023,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1170 85),(R u121 Z2102 121),Z2897⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,(R (R u91 Z1390 91) u123 123),(R u14 Z2336 14),(R u57 Z3118 57)⟩,⟨(R u79 Z755 79),(R u101 (R u65 Z1698 65) 101),Z2480,Z3318⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u101 (R u85 Z2745 85) 101),Z3754⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1205,Z2166,(R u57 Z2921 57)⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,(R u85 Z1487 85),Z2367,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1760 u100 100),(R (R Z2562 u52 52) u178 178),Z3430⟩,⟨Z1041,(R u37 Z1970 37),Z2791,Z3825⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4091,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u121 Z1268 121),Z2205,(R u121 Z2942 121)⟩,⟨(R (R Z506 u76 76) u78 78),(R u32 (R u14 Z1516 14) 32),(R Z2408 u15 15),Z3208⟩,⟨Z921,(R Z1813 u100 100),Z2594,Z3522⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2016 36),Z2815,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R Z2059 u100 100),Z2862⟩,⟨⟨Z332,Z4125,Z332,Z332⟩,Z1334,(R u101 Z2307 101),(R u121 Z2982 121)⟩,⟨(R u79 Z656 79),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R Z3259 u123 123)⟩,⟨(R u91 Z970 91),(R u101 Z1892 101),Z2686,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1187 32),Z2135,Z2904⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u91 Z1422 91),(R u14 Z2342 14),(R u121 Z3138 121)⟩,⟨(R u79 Z768 79),(R u36 Z1723 36),Z2486,Z3323⟩,⟨Z1019,(R u101 Z1934 101),Z2765,Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1220,Z2170,(R u57 Z2925 57)⟩,⟨⟨(R u14 Z466 14),Z4164,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1496,(R Z2379 u78 78),Z3187⟩,⟨Z883,(R u36 Z1770 36),(R (R Z2567 u52 52) u178 178),Z3491⟩,⟨(R u21 Z1050 21),(R Z1983 u167 167),Z2795,Z3899⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4095,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u121 Z1280 121),(R Z2217 u123 123),Z2946⟩,⟨(R u12 Z521 12),Z1533,Z2413,Z3225⟩,⟨Z925,(R u36 Z1825 36),(R (R Z2618 u52 52) u179 179),Z3546⟩,⟨(R u21 Z1080 21),(R u36 Z2022 36),Z2830,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1144 21),(R u57 Z2070 57),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 Z343 79),Z4129,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1338,(R u101 Z2320 101),(R u57 Z3010 57)⟩,⟨(R u14 Z688 14),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2469,Z3292⟩,⟨(R u91 Z980 91),(R u101 Z1898 101),(R (R Z2699 u100 100) u124 124),Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4032,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z1193 32),(R (R Z2141 u44 44) u170 170),Z2909⟩,⟨⟨(R Z429 u137 137),Z4148,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1452 21),Z2346,Z3155⟩,⟨(R u79 Z776 79),(R u36 Z1728 36),Z2511,Z3328⟩,⟨Z1023,(R u101 Z1939 101),Z2769,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1229 u96 96),Z2188,(R (R u57 Z2929 57) u185 185)⟩,⟨(R u12 Z473 12),(R u32 Z1504 32),Z2387,Z3194⟩,⟨Z898,(R u36 Z1775 36),Z2583,Z3500⟩,⟨(R u85 Z1061 85),(R u101 Z1988 101),Z2799,Z3905⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4101,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1305,(R Z2222 u123 123),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u91 Z554 91),Z1553,(R u79 Z2417 79),(R (R Z3232 u64 64) u191 191)⟩,⟨Z930,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2627,Z3559⟩,⟨(R u21 Z1084 21),(R u36 Z2029 36),Z2839,Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1159 85),Z2086,Z2887⟩,⟨⟨Z372,Z4134,Z372,Z372⟩,(R u91 Z1373 91),Z2330,(R u57 Z3106 57)⟩,⟨(R (R (R u14 Z694 14) u16 16) u142 142),(R u37 (R u1 Z1672 1) 37),Z2475,(R (R Z3313 u96 96) u124 124)⟩,⟨Z990,(R u37 Z1907 37),(R u37 (R u21 Z2719 21) 37),Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1197 32),Z2158,(R u57 Z2915 57)⟩,⟨⟨(R u65 Z446 65),Z4153,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1475 85),Z2356,Z3175⟩,⟨(R u21 (R u1 Z836 1) 21),Z1755,Z2547,Z3384⟩,⟨Z1037,(R u37 Z1959 37),Z2776,Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4087,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),(R (R Z2194 u44 44) u171 171),(R u121 Z2934 121)⟩,⟨(R u14 Z478 14),(R u32 (R u14 Z1512 14) 32),Z2399,Z3204⟩,⟨Z904,Z1808,Z2590,Z3506⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),Z2811,Z3910⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4116,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R (R Z1312 u28 28) u154 154),(R (R (R Z2275 u76 76) u100 100) u124 124),(R u57 Z2954 57)⟩,⟨(R u91 Z558 91),(R u91 (R u79 Z1591 79) 91),(R u79 Z2424 79),(R (R Z3236 u64 64) u191 191)⟩,⟨Z942,(R u37 Z1874 37),(R Z2641 u123 123),Z3612⟩,⟨(R u85 Z1106 85),Z2045,Z2849,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1111 85),Z2053,Z2856⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4122,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1326,(R u37 Z2287 37),(R u121 Z2979 121)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u91 (R u79 Z1598 79) 91),Z2435,Z3252⟩,⟨(R Z962 u27 27),(R u101 Z1889 101),Z2674,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4024,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1171 85),(R u121 Z2106 121),Z2898⟩,⟨⟨Z404,Z4140,Z404,Z404⟩,(R (R u91 Z1391 91) u123 123),(R u14 Z2339 14),(R u57 Z3124 57)⟩,⟨(R u79 Z756 79),(R u101 (R u65 Z1703 65) 101),Z2482,Z3319⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1931 u166 166),(R u101 (R u85 Z2746 85) 101),Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1214,Z2167,(R u57 Z2922 57)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4160,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,(R u85 Z1488 85),Z2369,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1761 u100 100),(R (R Z2563 u52 52) u178 178),Z3445⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),Z2792,Z3854⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4092,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u121 Z1271 121),Z2207,(R u121 Z2943 121)⟩,⟨(R (R Z507 u76 76) u78 78),Z1518,Z2409,Z3209⟩,⟨Z922,(R Z1814 u100 100),Z2613,Z3524⟩,⟨Z1076,(R u36 Z2017 36),Z2823,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),(R Z2060 u100 100),Z2863⟩,⟨⟨(R u79 Z334 79),Z4126,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1335,(R u101 Z2310 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u79 Z657 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3260 u123 123)⟩,⟨(R u91 Z971 91),(R u101 Z1894 101),(R (R Z2694 u100 100) u124 124),Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1189,Z2137,Z2906⟩,⟨⟨(R u1 Z414 1),Z4144,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1446 u76 76) u96 96) u124 124),Z2343,(R u121 Z3143 121)⟩,⟨(R u79 Z771 79),(R u36 Z1724 36),Z2487,Z3325⟩,⟨Z1020,(R u101 Z1936 101),Z2766,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1221,Z2181,(R u57 Z2926 57)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4167,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,Z1500,Z2382,Z3188⟩,⟨Z894,(R u36 Z1771 36),Z2577,Z3495⟩,⟨(R u21 Z1057 21),(R u101 Z1985 101),Z2796,Z3900⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4096,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1288,(R Z2219 u123 123),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R (R Z538 u15 15) u27 27),Z1544,Z2414,Z3226⟩,⟨Z927,(R u36 Z1831 36),(R (R Z2619 u52 52) u179 179),Z3547⟩,⟨(R u21 Z1081 21),(R u36 Z2023 36),Z2832,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1154 u151 151),(R u57 Z2074 57),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 Z346 79),Z4131,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1339,(R u101 Z2322 101),(R u57 Z3011 57)⟩,⟨(R u14 Z690 14),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2471,Z3293⟩,⟨(R u91 Z982 91),(R u101 (R Z1904 u69 69) 101),Z2700,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4033,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1194,(R (R Z2143 u44 44) u170 170),Z2910⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1458 21),(R u14 Z2347 14),Z3158⟩,⟨(R u79 Z812 79),Z1729,(R u121 Z2516 121),Z3372⟩,⟨Z1032,(R u101 Z1941 101),Z2770,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1230 u96 96),(R (R Z2191 u44 44) u171 171),(R u121 Z2931 121)⟩,⟨(R u12 Z474 12),Z1507,Z2388,Z3197⟩,⟨Z899,Z1782,Z2586,Z3501⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),Z2802,Z3907⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4102,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R (R Z1309 u28 28) u154 154),Z2250,(R u57 Z2951 57)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u32 Z1557 32),(R u79 Z2418 79),(R (R Z3233 u64 64) u191 191)⟩,⟨Z932,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2630,Z3560⟩,⟨(R u21 Z1085 21),(R u36 Z2030 36),Z2840,Z3992⟩⟩⟩,⟨⟨⟨⟨Z35,Z4017,Z35,Z35⟩,(R u85 Z1166 85),(R u121 Z2093 121),Z2888⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4135,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,(R u91 Z1375 91),Z2332,(R u57 Z3111 57)⟩,⟨(R (R (R u14 Z695 14) u16 16) u142 142),(R u37 (R u1 Z1677 1) 37),Z2476,(R (R Z3315 u96 96) u124 124)⟩,⟨Z1001,(R u37 Z1908 37),(R u37 (R u21 Z2720 21) 37),Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1199 32),Z2161,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z447 65),Z4154,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1478 85),Z2358,Z3176⟩,⟨(R u21 (R u1 Z842 1) 21),Z1756,Z2548,Z3422⟩,⟨Z1038,(R u37 Z1960 37),Z2777,Z3821⟩⟩,⟨⟨⟨Z139,Z4088,Z139,Z139⟩,(R u57 Z1245 57),(R (R Z2195 u44 44) u171 171),(R u121 Z2939 121)⟩,⟨Z479,(R u32 Z1513 32),Z2403,Z3205⟩,⟨Z906,Z1809,Z2591,Z3517⟩,⟨(R u85 Z1068 85),(R u101 Z2000 101),Z2812,Z3911⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4117,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R (R Z1314 u28 28) u154 154),Z2276,(R u57 Z2955 57)⟩,⟨(R u12 Z567 12),(R u91 Z1592 91),Z2425,Z3239⟩,⟨Z943,(R u37 Z1875 37),(R Z2642 u123 123),Z3613⟩,⟨(R u85 Z1107 85),Z2046,Z2850,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z2057,Z2858⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4123,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1328,(R u37 Z2290 37),(R u121 Z2980 121)⟩,⟨Z618,(R u79 Z1599 79),Z2437,Z3257⟩,⟨(R u91 Z967 91),(R u101 Z1890 101),Z2677,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1180,Z2112,Z2900⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,(R (R u91 Z1392 91) u123 123),Z2340,(R u121 Z3132 121)⟩,⟨(R u79 Z757 79),(R u101 (R u65 Z1704 65) 101),Z2484,Z3321⟩,⟨Z1016,(R u101 Z1932 101),Z2753,Z3757⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1215,Z2168,(R u57 Z2923 57)⟩,⟨⟨(R u12 Z462 12),Z4161,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u85 Z1490 85),Z2372,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1762 u100 100),(R (R Z2565 u52 52) u178 178),Z3446⟩,⟨(R u21 Z1045 21),(R u37 Z1972 37),Z2793,Z3866⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4093,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u121 (R u91 Z1274 91) 121),Z2211,(R u121 Z2944 121)⟩,⟨Z512,(R u14 Z1519 14),Z2411,Z3210⟩,⟨Z923,(R u36 Z1819 36),(R (R Z2615 u52 52) u179 179),Z3525⟩,⟨(R u21 Z1077 21),(R u36 Z2018 36),Z2824,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),Z2064,Z2869⟩,⟨⟨(R u79 Z335 79),Z4127,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1336,(R u101 Z2313 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u79 Z660 79),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R Z3262 u123 123)⟩,⟨Z972,(R u101 Z1895 101),(R (R Z2697 u100 100) u124 124),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1190 32),(R (R Z2138 u44 44) u170 170),Z2907⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1447,(R u14 Z2344 14),(R u121 Z3144 121)⟩,⟨(R u79 Z773 79),(R u36 Z1726 36),Z2488,Z3326⟩,⟨Z1021,(R u101 Z1937 101),Z2767,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4081,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1224,Z2183,(R u57 Z2927 57)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u32 Z1501 32),Z2383,Z3192⟩,⟨Z896,(R u36 Z1773 36),Z2579,Z3496⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),Z2797,Z3901⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4099,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1293,(R Z2220 u123 123),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u91 (R u79 Z550 79) 91),(R (R Z1547 u78 78) u96 96),(R u79 Z2415 79),Z3227⟩,⟨Z928,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2620 u179 179),Z3555⟩,⟨(R u21 Z1082 21),Z2025,Z2837,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),(R u57 Z2076 57),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z353,Z4132,Z353,Z353⟩,Z1340,Z2325,(R u57 Z3013 57)⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),Z1659,Z2472,Z3298⟩,⟨Z985,Z1905,(R u37 (R u21 Z2710 21) 37),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1195,Z2152,Z2911⟩,⟨⟨(R u65 Z440 65),Z4150,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1461 21),(R u14 Z2348 14),Z3166⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),Z1732,Z2537,Z3375⟩,⟨Z1033,Z1957,Z2771,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1232 u96 96),(R (R Z2192 u44 44) u171 171),(R u121 Z2932 121)⟩,⟨(R u12 Z475 12),(R u14 Z1510 14),Z2390,Z3198⟩,⟨Z901,Z1785,Z2588,Z3503⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),Z2803,Z3908⟩⟩,⟨⟨⟨Z173,Z4114,Z173,Z173⟩,(R (R Z1310 u28 28) u154 154),(R (R (R Z2273 u76 76) u100 100) u124 124),(R u57 Z2952 57)⟩,⟨(R u79 Z556 79),(R u32 Z1562 32),Z2420,(R (R Z3234 u64 64) u191 191)⟩,⟨Z933,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2632,Z3608⟩,⟨(R u85 Z1103 85),Z2031,Z2841,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4020,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1167 85),(R u121 Z2096 121),Z2889⟩,⟨⟨Z401,Z4136,Z401,Z401⟩,(R u91 Z1384 91),(R u14 Z2333 14),(R u57 Z3112 57)⟩,⟨(R u79 Z751 79),(R u37 (R u1 Z1678 1) 37),Z2477,(R (R Z3316 u96 96) u124 124)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R u101 (R u85 Z2736 85) 101),Z3701⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,(R u32 Z1200 32),Z2164,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1481 85),Z2361,Z3178⟩,⟨(R u21 (R u1 Z847 1) 21),Z1757,Z2551,Z3427⟩,⟨Z1039,(R u37 Z1961 37),Z2778,Z3823⟩⟩,⟨⟨⟨Z141,Z4089,Z141,Z141⟩,(R Z1256 u27 27),Z2201,(R u121 Z2940 121)⟩,⟨Z495,(R u32 (R u14 Z1514 14) 32),(R Z2404 u15 15),Z3206⟩,⟨Z908,Z1810,Z2592,Z3519⟩,⟨(R u85 Z1069 85),Z2009,Z2813,Z3912⟩⟩,⟨⟨⟨Z247,Z4118,Z247,Z247⟩,Z1319,(R u37 Z2278 37),(R u57 Z2956 57)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u79 Z1595 79),(R u79 Z2426 79),Z3245⟩,⟨Z946,(R u37 Z1878 37),(R Z2644 u123 123),Z3632⟩,⟨(R u85 Z1108 85),Z2047,Z2851,Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
