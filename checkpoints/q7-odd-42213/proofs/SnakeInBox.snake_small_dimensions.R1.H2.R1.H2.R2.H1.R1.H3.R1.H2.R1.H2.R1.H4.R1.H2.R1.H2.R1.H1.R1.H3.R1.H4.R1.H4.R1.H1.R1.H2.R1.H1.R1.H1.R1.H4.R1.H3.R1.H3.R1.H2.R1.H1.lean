import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s2753777 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953575611) (lf 811059) (lf 57349)) (node (lf 3556941843) (lf 15906480325) (lf 9445881521099734106302) (lf 3556941843)) (node (lf 125905424130181) (lf 123709622509781) (lf 3244397) (lf 125905424130181)) (node (lf 106114751783057) (lf 8302034753247350751392) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 13221568645) (lf 1613893) (lf 9224480056518695862450) (lf 13221568645)) (node (lf 5838659591) (lf 16040845519) (lf 3260675) (lf 5838659591)) (node (lf 22542605918217) (lf 68725987057741) (lf 125355600674856) (lf 22542605918217)) (node (lf 522446697188851732) (lf 1892455) (lf 522446697188851732) (lf 522446697188851732))) (node (node (lf 1122313) (lf 15503843527) (lf 17114783975) (lf 1122313)) (node (lf 270233571573268492) (lf 14430150867) (lf 3260715) (lf 270233571573268492)) (node (lf 3288703013) (lf 53332690001999) (lf 123159530176596) (lf 3288703013)) (node (lf 12886417576) (lf 7047258153) (lf 12886417576) (lf 12886417576))) (node (node (lf 1187857) (lf 745549) (lf 563017030879117372) (lf 1187857)) (node (lf 6509830161) (lf 9003002018649834406036) (lf 3195211) (lf 6509830161)) (node (lf 4228243471) (lf 14967070935) (lf 2080894) (lf 4228243471)) (node (lf 106115557187765) (lf 1648386740300070990) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 1204357) (lf 17114341567) (lf 2056437) (lf 1204357)) (node (lf 3556941829) (lf 1695823) (lf 9408965512754617893054) (lf 3556941829)) (node (lf 1026915284316102788) (lf 6376104027) (lf 3211631) (lf 1026915284316102788)) (node (lf 434227) (lf 6913040483) (lf 434227) (lf 434227))) (node (node (lf 13221798021) (lf 1459221259950268420) (lf 958517) (lf 13221798021)) (node (lf 14429642899) (lf 53331750395921) (lf 3178761) (lf 14429642899)) (node (lf 468396903785332744) (lf 123709890978005) (lf 125356405981236) (lf 468396903785332744)) (node (lf 9002857885867424759956) (lf 495453140528414758) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 2751602697) (lf 15503777927) (lf 8389615707) (lf 2751602697)) (node (lf 12819112087) (lf 14430134419) (lf 3211569) (lf 12819112087)) (node (lf 7315234853) (lf 69825364418639) (lf 123159664394326) (lf 7315234853)) (node (lf 4362575931) (lf 128108541542568) (lf 4362575931) (lf 4362575931))) (node (node (lf 7674638256168252850316) (lf 1679437) (lf 9445872513900345131196) (lf 7674638256168252850316)) (node (lf 15100813457) (lf 1761367) (lf 3342667) (lf 15100813457)) (node (lf 16040452263) (lf 17114587351) (lf 16040452263) (lf 16040452263)) (node (lf 139101174472877) (lf 131407143362735) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 1409359877) (lf 35738289143840) (lf 2023651) (lf 1409359877)) (node (lf 117110136283283) (lf 6375989319) (lf 141304224555201) (lf 117110136283283)) (node (lf 6912598055) (lf 14832853147) (lf 3342703) (lf 6912598055)) (node (lf 417811) (lf 59930162274341) (lf 417811) (lf 417811))) (node (node (lf 4764803079) (lf 125908377247941) (lf 7852564533) (lf 4764803079)) (node (lf 1476558856) (lf 15101206673) (lf 3211535) (lf 1476558856)) (node (lf 6789194545579406164104) (lf 139103322218709) (lf 116561118134336) (lf 6789194545579406164104)) (node (lf 4228177943) (lf 8781695141208057757862) (lf 4228177943) (lf 4228177943))) (node (node (lf 9887797121270329483268) (lf 14027382981) (lf 17114833147) (lf 9887797121270329483268)) (node (lf 999903581619568782) (lf 522468140014780484) (lf 3350935) (lf 999903581619568782)) (node (lf 15906218149) (lf 15101321435) (lf 138553498501216) (lf 15906218149)) (node (lf 35738221977645) (lf 1639370194458083372) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 3422724115) (lf 5436448781) (lf 9445872510601273245884) (lf 3422724115)) (node (lf 55528357437477) (lf 47834259308566) (lf 3293521) (lf 55528357437477)) (node (lf 35737416622121) (lf 53332690051105) (lf 35737416622121) (lf 35737416622121)) (node (lf 4362592315) (lf 139654017433774) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 4630814725) (lf 7121298999747529801888) (lf 2056403) (lf 4630814725)) (node (lf 1237015) (lf 14966989007) (lf 3187075) (lf 1237015)) (node (lf 127005338427527) (lf 68725987057755) (lf 92368640737296) (lf 127005338427527)) (node (lf 33538661720085) (lf 4280131071041755185188) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 11208302727) (lf 1630279) (lf 16980549813) (lf 11208302727)) (node (lf 14698111123) (lf 5704933395) (lf 3309863) (lf 14698111123)) (node (lf 163831125229612) (lf 1135028616763703500) (lf 126456722931776) (lf 163831125229612)) (node (lf 4161060886) (lf 1908841) (lf 4161060886) (lf 4161060886))) (node (node (lf 113811198713999) (lf 972891882010476680) (lf 17114816699) (lf 113811198713999)) (node (lf 532513) (lf 121510599237781) (lf 3342661) (lf 532513)) (node (lf 4228259887) (lf 140202833862863) (lf 1884262) (lf 4228259887)) (node (lf 8389140541) (lf 138554371768492) (lf 8389140541) (lf 8389140541))) (node (node (lf 7748434236364146507923) (lf 14027432133) (lf 69827176546366) (lf 7748434236364146507923)) (node (lf 10773348923201055662084) (lf 9076798002144061571222) (lf 3277151) (lf 10773348923201055662084)) (node (lf 35737416572945) (lf 436900847076114464) (lf 35737416572945) (lf 35737416572945)) (node (lf 69823350956079) (lf 1007715) (lf 69823350956079) (lf 69823350956079))))) (node (node (node (node (lf 155655) (lf 140200686117051) (lf 679987) (lf 155655)) (node (lf 172037) (lf 15906611405) (lf 9445881521099733975230) (lf 172037)) (node (lf 125906229502117) (lf 14564384981) (lf 3309933) (lf 125906229502117)) (node (lf 106114751766697) (lf 9445746397716005191840) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 10000375941) (lf 55531042086981) (lf 1024117) (lf 10000375941)) (node (lf 712727) (lf 8781650092566125265038) (lf 3293443) (lf 712727)) (node (lf 26940786663433) (lf 6510321741) (lf 1376296) (lf 26940786663433)) (node (lf 522450545680875540) (lf 57731273252903) (lf 522450545680875540) (lf 522450545680875540))) (node (node (lf 2751537159) (lf 13893165191) (lf 17114783959) (lf 2751537159)) (node (lf 414348759649124364) (lf 14698586323) (lf 3309867) (lf 414348759649124364)) (node (lf 4094042157) (lf 69825498701911) (lf 1736788) (lf 4094042157)) (node (lf 4228358203) (lf 15638257893) (lf 4228358203) (lf 4228358203))) (node (node (lf 44533509398541) (lf 181425459019852) (lf 563013732344234044) (lf 44533509398541)) (node (lf 6510092321) (lf 9002984002601856041108) (lf 3244363) (lf 6510092321)) (node (lf 7449600047) (lf 17114587355) (lf 139654889193596) (lf 7449600047)) (node (lf 139101174472891) (lf 1648378493358686254) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1204359) (lf 17114325179) (lf 2007251) (lf 1204359)) (node (lf 5704425477) (lf 5436465223) (lf 141304359002337) (lf 5704425477)) (node (lf 3154452519) (lf 6376087635) (lf 3244399) (lf 3154452519)) (node (lf 3959857203) (lf 15504023779) (lf 3959857203) (lf 3959857203))) (node (node (lf 1105927) (lf 14295867589) (lf 8389566565) (lf 1105927)) (node (lf 14429642887) (lf 1513254010252525584) (lf 3211529) (lf 14429642887)) (node (lf 468400752277372936) (lf 139103322218715) (lf 126455917625396) (lf 468400752277372936)) (node (lf 9002839869819446395028) (lf 468430992672604198) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 9740061023700435124228) (lf 127007486173319) (lf 8389615675) (lf 9740061023700435124228)) (node (lf 12819062935) (lf 14698569875) (lf 3260721) (lf 12819062935)) (node (lf 7315365933) (lf 12913288357382577635406) (lf 1753174) (lf 7315365933)) (node (lf 68723839311931) (lf 1941613) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 7674638256168252850312) (lf 5436448837) (lf 9445872513900345000124) (lf 7674638256168252850312)) (node (lf 15101075617) (lf 52232641372183) (lf 3178833) (lf 15101075617)) (node (lf 12819226767) (lf 17114587343) (lf 12819226767) (lf 12819226767)) (node (lf 139100905971885) (lf 140203773255855) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 2483101701) (lf 292768064666468384) (lf 2023635) (lf 2483101701)) (node (lf 117110136283269) (lf 7449731143) (lf 141304291885248) (lf 117110136283269)) (node (lf 6912532487) (lf 14967070875) (lf 3252619) (lf 6912532487)) (node (lf 12550840499) (lf 4280131071041755430980) (lf 12550840499) (lf 12550840499))) (node (node (lf 2617434119) (lf 117111747289221) (lf 7852433461) (lf 2617434119)) (node (lf 2147663880) (lf 1728595) (lf 3293467) (lf 2147663880)) (node (lf 8560118005452542083208) (lf 139103322218701) (lf 117660629778496) (lf 8560118005452542083208)) (node (lf 4161159206) (lf 9076843046387410583718) (lf 4161159206) (lf 4161159206))) (node (node (lf 112161729912964) (lf 14564253893) (lf 16980599003) (lf 112161729912964)) (node (lf 999903581619536014) (lf 522468140014780436) (lf 3178821) (lf 999903581619536014)) (node (lf 15906349229) (lf 123710025162959) (lf 126459138850916) (lf 15906349229)) (node (lf 4362575925) (lf 1639378441399271468) (lf 4362575925) (lf 4362575925))) (node (node (lf 10134659219) (lf 6241755205) (lf 2089087) (lf 10134659219)) (node (lf 29139809902597) (lf 51682885550102) (lf 3342673) (lf 29139809902597)) (node (lf 26941189333009) (lf 53332622934096) (lf 26941189333009) (lf 26941189333009)) (node (lf 69823350956091) (lf 1007733) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 9463472261) (lf 9445602264933595545776) (lf 2056371) (lf 9463472261)) (node (lf 188435) (lf 16040730831) (lf 3195139) (lf 188435)) (node (lf 126455515504774) (lf 6510321755) (lf 1179664) (lf 126455515504774)) (node (lf 270245118056103956) (lf 9003074085041039229124) (lf 270245118056103956) (lf 270245118056103956))) (node (node (lf 13355786375) (lf 56630687883271) (lf 16443547861) (lf 13355786375)) (node (lf 14698373275) (lf 6107619411) (lf 3162411) (lf 14698373275)) (node (lf 1433773) (lf 1826911) (lf 1572928) (lf 1433773)) (node (lf 106115288703145) (lf 7047274597) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 13892706439) (lf 1044953874094915720) (lf 2072701) (lf 13892706439)) (node (lf 794657) (lf 121510330671253) (lf 3227975) (lf 794657)) (node (lf 7449485359) (lf 15101321423) (lf 138553901154406) (lf 7449485359)) (node (lf 4094074925) (lf 130307430383788) (lf 4094074925) (lf 4094074925))) (node (node (lf 1220629) (lf 14832771277) (lf 69827176415294) (lf 1220629)) (node (lf 99517413531813) (lf 9076770979996205891734) (lf 3318163) (lf 99517413531813)) (node (lf 11215841098488869093392) (lf 53332622835744) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8523341883) (lf 1007699) (lf 8523341883) (lf 8523341883))))) (node (node (node (node (lf 141838207991812) (lf 12953575599) (lf 549502932790951986) (lf 141838207991812)) (node (lf 434197) (lf 15906480269) (lf 9445881521099197104318) (lf 434197)) (node (lf 125906229436549) (lf 15101272279) (lf 3342701) (lf 125906229436549)) (node (lf 106114751766673) (lf 9445746397715736690848) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 11074183301) (lf 55531042021381) (lf 958565) (lf 11074183301)) (node (lf 5838659603) (lf 1712209) (lf 3326211) (lf 5838659603)) (node (lf 26940786647049) (lf 8389402717) (lf 139649252048936) (lf 26940786647049)) (node (lf 6936804533563976614036) (lf 61029808136231) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 1140924421) (lf 15503909063) (lf 16577781975) (lf 1140924421)) (node (lf 414364153214615564) (lf 14295916691) (lf 3326251) (lf 414364153214615564)) (node (lf 7315267629) (lf 69825498701903) (lf 138552693194836) (lf 7315267629)) (node (lf 12819341499) (lf 15638257833) (lf 12819341499) (lf 12819341499))) (node (node (lf 2951623176328392572936) (lf 1794255) (lf 141304224653533) (lf 2951623176328392572936)) (node (lf 53330676293649) (lf 9003002017000365523092) (lf 3260747) (lf 53330676293649)) (node (lf 4058562945784431820814) (lf 140202699579599) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 139100906021045) (lf 140203773452495) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 9798992004) (lf 17114325167) (lf 2007219) (lf 9798992004)) (node (lf 5704687637) (lf 6376005711) (lf 141304359002305) (lf 5704687637)) (node (lf 6912548903) (lf 6376087579) (lf 3285391) (lf 6912548903)) (node (lf 3557187603) (lf 15436906723) (lf 3557187603) (lf 3557187603))) (node (node (lf 1543577607) (lf 15369674949) (lf 8389566517) (lf 1543577607)) (node (lf 1543675913) (lf 15101206735) (lf 3227913) (lf 1543675913)) (node (lf 468400752277356552) (lf 139103053766869) (lf 1474612) (lf 468400752277356552)) (node (lf 9002857884217955877012) (lf 495453140528185382) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 11342520455) (lf 127008023044231) (lf 8523833435) (lf 11342520455)) (node (lf 999887088542466190) (lf 1744981) (lf 3326257) (lf 999887088542466190)) (node (lf 11879686309) (lf 123710025195735) (lf 126458870415456) (lf 11879686309)) (node (lf 4094124085) (lf 68726792429645) (lf 4094124085) (lf 4094124085))) (node (node (lf 1204243) (lf 6241787981) (lf 9445872513899808129212) (lf 1204243)) (node (lf 1351717) (lf 51682885648454) (lf 3211601) (lf 1351717)) (node (lf 16040583343) (lf 1843297) (lf 16040583343) (lf 16040583343)) (node (lf 864795044787683500) (lf 139654017630414) (lf 864795044787683500) (lf 864795044787683500)))) (node (node (node (lf 4630585349) (lf 35738289045536) (lf 2023603) (lf 4630585349)) (node (lf 98966046916740) (lf 7449862223) (lf 141304291655872) (lf 98966046916740)) (node (lf 10847144907794660253702) (lf 9224371956933029675162) (lf 3187075) (lf 10847144907794660253702)) (node (lf 12148170899) (lf 4280131071041755430948) (lf 12148170899) (lf 12148170899))) (node (node (lf 4765048839) (lf 125908377182341) (lf 16980549861) (lf 4765048839)) (node (lf 2147647496) (lf 5839167571) (lf 3178789) (lf 2147647496)) (node (lf 8560118009301034107016) (lf 139103053717709) (lf 123158187999296) (lf 8560118009301034107016)) (node (lf 4161159190) (lf 9076870068535266164902) (lf 4161159190) (lf 4161159190))) (node (node (lf 1216014783430647814) (lf 15638077639) (lf 16980598971) (lf 1216014783430647814)) (node (lf 1318945) (lf 522464291522641940) (lf 3195205) (lf 1318945)) (node (lf 1433647) (lf 140202833862871) (lf 1867876) (lf 1433647)) (node (lf 4362575917) (lf 139104127590605) (lf 4362575917) (lf 4362575917))) (node (node (lf 10403094675) (lf 7315497029) (lf 69826438225983) (lf 10403094675)) (node (lf 55528894308389) (lf 9076798002144061571270) (lf 3277139) (lf 55528894308389)) (node (lf 35737416605737) (lf 436900847076114464) (lf 35737416605737) (lf 35737416605737)) (node (lf 4362592303) (lf 958547) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 10000343173) (lf 9445602264933595480224) (lf 1859795) (lf 10000343173)) (node (lf 5838659603) (lf 14966972615) (lf 3227907) (lf 5838659603)) (node (lf 1384489) (lf 53332555767885) (lf 105564391079976) (lf 1384489)) (node (lf 522450545680990244) (lf 9003056068993060733092) (lf 522450545680990244) (lf 522450545680990244))) (node (node (lf 11208417415) (lf 1468229558850871302) (lf 16443547829) (lf 11208417415)) (node (lf 119859250946194) (lf 5839151123) (lf 3195179) (lf 119859250946194)) (node (lf 12483674284) (lf 53332690034775) (lf 138551351017536) (lf 12483674284)) (node (lf 12886417588) (lf 57731273498665) (lf 12886417588) (lf 12886417588))) (node (node (lf 13892968591) (lf 1044953874766020744) (lf 563017031416119388) (lf 13892968591)) (node (lf 6509830161) (lf 9003002018649834406084) (lf 3342663) (lf 6509830161)) (node (lf 4228243495) (lf 17114603743) (lf 139653412798566) (lf 4228243495)) (node (lf 8389107765) (lf 1957999) (lf 8389107765) (lf 8389107765))) (node (node (lf 172051) (lf 15906513101) (lf 69826371108926) (lf 172051)) (node (lf 99517145063557) (lf 9076798002144061472918) (lf 3178861) (lf 99517145063557)) (node (lf 11215908654132681342992) (lf 53332488618016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8523341871) (lf 1007667) (lf 8523341871) (lf 8523341871))))) (node (node (node (node (lf 1106053) (lf 140200686117039) (lf 2023669) (lf 1106053)) (node (lf 696341) (lf 8707854109071898083468) (lf 9445881518900173848766) (lf 696341)) (node (lf 810742502202318980) (lf 15101272277) (lf 3162479) (lf 810742502202318980)) (node (lf 1466419) (lf 9445746396616225063072) (lf 1466419) (lf 1466419))) (node (node (lf 13221666949) (lf 1459212463857246212) (lf 958549) (lf 13221666949)) (node (lf 5838659591) (lf 53331750412305) (lf 3350935) (lf 5838659591)) (node (lf 468400752277372964) (lf 8389369941) (lf 105565196386356) (lf 468400752277372964)) (node (lf 9002857885867424759972) (lf 495453140528414790) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 2751537157) (lf 14430036103) (lf 8523849851) (lf 2751537157)) (node (lf 10805797015) (lf 14698602707) (lf 3178801) (lf 10805797015)) (node (lf 4094009381) (lf 69825364451415) (lf 139652204838996) (lf 4094009381)) (node (lf 1548349) (lf 15638241449) (lf 1548349) (lf 1548349))) (node (node (lf 7674638247921714299016) (lf 14631420108) (lf 9445872513900345131228) (lf 7674638247921714299016)) (node (lf 12953329809) (lf 9003002018649834291348) (lf 3293515) (lf 12953329809)) (node (lf 11879702695) (lf 14967038159) (lf 11879702695) (lf 11879702695)) (node (lf 139101174472885) (lf 140203773452463) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 1089541) (lf 1581121) (lf 2056439) (lf 1089541)) (node (lf 5704687637) (lf 7449747535) (lf 141304358772929) (lf 5704687637)) (node (lf 56627600613383) (lf 16846135515) (lf 3309935) (lf 56627600613383)) (node (lf 483379) (lf 1876069) (lf 483379) (lf 483379))) (node (node (lf 2617319431) (lf 14295801989) (lf 7852564565) (lf 2617319431)) (node (lf 2147663892) (lf 15101206733) (lf 3195149) (lf 2147663892)) (node (lf 128104984289445) (lf 123709890928845) (lf 139650057355316) (lf 128104984289445)) (node (lf 9002857885867424645268) (lf 9076870068535266394310) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 11342520453) (lf 1035945575865442438) (lf 8523833403) (lf 11342520453)) (node (lf 999903581619568790) (lf 51132995510293) (lf 3277119) (lf 999903581619568790)) (node (lf 15906250925) (lf 140202833862875) (lf 1835104) (lf 15906250925)) (node (lf 8389107771) (lf 68726792429613) (lf 8389107771) (lf 8389107771))) (node (node (lf 1543675923) (lf 7315529805) (lf 9335178535360133824700) (lf 1543675923)) (node (lf 29140078370853) (lf 51682885648406) (lf 3244369) (lf 29140078370853)) (node (lf 1450033) (lf 53332690051153) (lf 1450033) (lf 1450033)) (node (lf 1564735) (lf 131407076245678) (lf 1564735) (lf 1564735)))) (node (node (node (lf 4630683653) (lf 35738154827808) (lf 2056419) (lf 4630683653)) (node (lf 116558232961156) (lf 14027448519) (lf 3162371) (lf 116558232961156)) (node (lf 127004935774343) (lf 1810525) (lf 3219847) (lf 127004935774343)) (node (lf 1482805) (lf 4280113054993776934948) (lf 1482805) (lf 1482805))) (node (node (lf 10134560903) (lf 1026937276964839556) (lf 16980549845) (lf 10134560903)) (node (lf 1270064576834265106) (lf 6107603027) (lf 3211559) (lf 1270064576834265106)) (node (lf 483373) (lf 1135030266232520908) (lf 125357211287616) (lf 483373)) (node (lf 3355754518) (lf 9076870067985174806694) (lf 3355754518) (lf 3355754518))) (node (node (lf 11745239183) (lf 1044953874766020804) (lf 17114816731) (lf 11745239183)) (node (lf 270353) (lf 522468140014665748) (lf 3227973) (lf 270353)) (node (lf 3288719399) (lf 15101321431) (lf 139653278580836) (lf 3288719399)) (node (lf 68723839311917) (lf 139104127590573) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 10403111059) (lf 7315628109) (lf 69827176546398) (lf 10403111059)) (node (lf 55528088969221) (lf 8191327264458147414166) (lf 3211615) (lf 55528088969221)) (node (lf 26941055115281) (lf 53332622934048) (lf 26941055115281) (lf 26941055115281)) (node (lf 8523358271) (lf 958515) (lf 8523358271) (lf 8523358271)))) (node (node (node (lf 11074084997) (lf 9445602263833815416992) (lf 1728691) (lf 11074084997)) (node (lf 188423) (lf 16040714439) (lf 3252619) (lf 188423)) (node (lf 26940786663461) (lf 6510321749) (lf 117659019165736) (lf 26940786663461)) (node (lf 522450545680990228) (lf 9003074083391570215076) (lf 522450545680990228) (lf 522450545680990228))) (node (node (lf 13355901063) (lf 14430101703) (lf 16443416757) (lf 13355901063)) (node (lf 6241296397) (lf 12470404365078758055954) (lf 3244331) (lf 6241296397)) (node (lf 1417261) (lf 69825498701915) (lf 139650862661696) (lf 1417261)) (node (lf 12416614568) (lf 7047274537) (lf 12416614568) (lf 12416614568))) (node (node (lf 927837190414786694) (lf 1044953874766004360) (lf 563017031415988284) (lf 927837190414786694)) (node (lf 6510092321) (lf 8117540287063797563540) (lf 3162443) (lf 6510092321)) (node (lf 3154436111) (lf 140202699612375) (lf 2064508) (lf 3154436111)) (node (lf 8389107757) (lf 69826438291503) (lf 8389107757) (lf 8389107757))) (node (node (lf 5704425491) (lf 14832738501) (lf 9445881521099734106334) (lf 5704425491)) (node (lf 125906229469349) (lf 9076798001593970114710) (lf 3195245) (lf 125906229469349)) (node (lf 106114751783081) (lf 9445746397716005191888) (lf 106114751783081) (lf 106114751783081)) (node (lf 11732696719620923932718) (lf 811091) (lf 11732696719620923932718) (lf 11732696719620923932718))))))
set_option maxRecDepth 65536 in
private def p2753777 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6960d2840d035d 0xbba0d7c44708f5 0x81c09e440d856a 0xfec23d42038406) (w 0x11c4204846c8acb 0x10cc046819e88db 0xd9417a408d8312 0x10040db44718886)) (q (w 0x11c00245678756 0x42c0d945698086 0x12fc07c813903fa 0x127424c849f096a) (w 0x2ba2b5c005092e 0x106423f456d8146 0xff40da456f8826 0x15ce20182ee8ae3))) (q (q (w 0xb7e173840b05bd 0x10dc233841905c1 0x10dc228846685cf 0x15de22182f88aeb) (w 0xbf22bcc44708bd 0x8fc17bc2f70826 0x8bc17142fd86a6 0x2140cf457b8126)) (q (w 0x4f22bfc1d30afb 0xe9a100c201040a 0x123423542058712 0x145c270458188a2) (w 0x1616228846a8b07 0x161e0f384390b01 0x3ac1ae848f0705 0x162e10484828b13)))) (q (q (q (w 0x11da2c6c24505f5 0x6240d0458f888e 0x164e1fd84768b23 0xc7c16bc42705ad) (w 0x165e11582dc8b2b 0xbda2ccc45108d1 0x7dc23d459b848e 0x161624585848b3b)) (q (w 0x4f22cfc4150351 0x10a42c841838306 0x5840af81b28b23 0x58611582de82bf) (w 0x66e0d183f70335 0x139a0d1c33b06f1 0x4e413184c309f6 0x2440ca81a886f3))) (q (q (w 0x168e123800c8b43 0x10e42d2c1e708d5 0xc5c0e3846a8b4f 0x1312060c0c30182) (w 0xe5a262c139094e 0x115409e45a98802 0x96c13c825c8b57 0x16be0fb82148b5b)) (q (w 0x11b22d8c389072d 0x113423d45b38796 0x16de22983148b6b 0xe0a261c4c30271) (w 0xc3c21043118622 0x10860fb81b2861f 0x14222dcc22d0739 0x16ee1f182630b06))))) (q (q (q (q (w 0x12722dec45108fd 0x1425f85bf8a26 0x7940f5813c8b83 0x142df84e283cb) (w 0x144c27145bf84c6 0x17161a182ec8b87 0x1e2252c4a70949 0xffc1c94079832a)) (q (w 0x111c22e44a785a2 0x17261ff82d48b8f 0x10cc18f808f05a5 0x116622c813c8867) (w 0x122e5c0a305e5 0x2ca2e6c49f093a 0x131428845cf8092 0x174e04c80ae8ba3))) (q (q (w 0x4e213ac27508b9 0x12fc09c45c18b82 0x175620081b2897f 0x175e16983fb08b9) (w 0x98a2ecc3f90725 0xfec22f44e389c6 0x127c24e85688bb7 0x127e1fe847a893b)) (q (w 0x125e24c84970009 0xdda24cc31f05a5 0x36c1bb4569863e 0x177e1b184888bbb) (w 0x12022f0c09f0165 0x7cc2e845e388a2 0x11dc23d816307c6 0xbc420181b68bcb)))) (q (q (q (w 0x17a611a839c8bcf 0xbe22f5c0890169 0xd0c29245ed8676 0x61c0d5451f8a3e) (w 0x149616082f8830f 0xd2c131858309ed 0x17be1ab83808b07 0x17c60ec80d9042d)) (q (w 0x6842f9c4010729 0xbc41ff83a68343 0x106c0a681a68beb 0xbd20a6c14f08d2) (w 0x120a2fbc2c7069a 0xe241d4435d86ba 0x135628b84d48bf3 0xffc1d545fb89da))) (q (q (w 0x17fe15783868bfb 0xd5c1c246018666 0x15e621185788c07 0x14922fec5fd05e1) (w 0xec1d945258602 0x181e13e83868c0b 0xbda252c4a50009 0xf042aa460986aa)) (q (w 0x1836124825c8c17 0x146a2bbc3550aed 0xe241d5460f82f2 0x42611681088c23) (w 0x1e0058007012d 0x4f2309c33105c1 0x96230ac1e903c6 0x170c26b46178472)))))) (q (q (q (q (q (w 0x120a2e1c22904c6 0x82e22c813d0416 0x1166242840f090d 0x16e217ec30505f9) (w 0x10ec2f444858876 0x5360f5814c890f 0x120f5c4a30009 0x1284002449b8936)) (q (w 0x128625d8138800b 0x4e2251c4bd0271 0x137c13141398982 0x12f627082628977) (w 0x98a260c4e504c5 0x13a413144df89ce 0xafe27a82be84c7 0x1282270c5150a0d))) (q (q (w 0x145425d44a18a2a 0x12be28b84ae8977 0x126a272c51709fd 0x145c251449b8a2e) (w 0x12f628b84bc8947 0x135a256c5130959 0x144c26d44d78a26 0x132e28684ca89b7)) (q (w 0x4e2002c50d0009 0x143426041398a1a 0x12ce27d84b28983 0x7aa273c4fb09e1) (w 0x13ec26f41eb89f6 0x133626884cc89bf 0x6820a6c4390299 0x3d41cc41a181ea)))) (q (q (q (w 0x3d42d4819c89a3 0x13c6117800c89d3 0xcc417082df058a 0x62c2e044f5886e) (w 0x66c0cf80f3031a 0x13a621884e881e7 0x11aa27dc1d3042d 0x106427fc3db02a6)) (q (w 0x10dc17082df0502 0x67a173c33105ce 0x6540d545078312 0xeec2ac41ab81fe) (w 0x13fe27f84668a1b 0x144e21284290a51 0x67607a84310339 0xbea28ac22105c9))) (q (q (w 0x940d345178132 0xae415b85be8a53 0x16e604380b48b53 0xa0c2f4c15107b5) (w 0x1054234846b034e 0x53c2d54619881e 0x120a2d5c46d08d6 0x60409e461b88a2)) (q (w 0x26c2e64181830a 0x49c07884c2830b 0x49e0fe81b103f6 0x2d22dac33f0b69) (w 0x4342fc461d8106 0x2cc0d8812a8c3f 0x188e04d85be8c43 0x10c04d81eb024d))))) (q (q (q (q (w 0x49e31080af008e 0x1fc312c09f0949 0x189e05a80b30116 0x18a604d807f015d) (w 0x189c02380430949 0x6440da46278c52 0x12fa315c09b0c53 0x3542e9462d8216)) (q (w 0x18be19f83768ba7 0x6d2318c4430c35 0x82431846338806 0x18de24683690c6b) (w 0x89a317c31b0c5d 0x10941c9839501ee 0x30e03e80c28c73 0x18ee04d807d015d))) (q (q (w 0x7d4310849d097d 0x85c0ea821503e2 0x4341d5449d8c76 0x2ba31fc3890c7b) (w 0x8fc23845178a2e 0x190e19a85968c83 0x6ca322c07d03d5 0x123430d464787fa)) (q (w 0x157429c84430c93 0x91431f855d06d2 0x27c0c2463f8472 0xb0418182f8830b) (w 0x914104855c8c97 0xb0418182f50c7e 0x9141f7463f8c3e 0xc0c10382f50c82)))) (q (q (q (w 0x155c24685bd0c36 0x145a31fc2c10c7e 0x1574170824500f6 0x16042ab861f0606) (w 0x18fc19d8377062e 0x157228bc2c10872 0x110c22285570c3e 0x2ac2cd45178a2e)) (q (w 0x2cc04186248b37 0x2ca312c0b50c76 0x4e4267463f8246 0xb8209cc1c303fe) (w 0x11242c1464d8606 0x11e2327c57908be 0x137c2c184c30386 0x112e225845e8ca3))) (q (q (w 0x110c2444653839e 0x15ee21f857a8cab 0x195e0ac815b08f1 0x125a32cc48d0b31) (w 0xe4405981290066 0xb44024808b00fe 0x139c15b82ab05a6 0xf4c27e85030976)) (q (w 0xdf41bb826f051a 0x1fe212814501b6 0x13ca168c07b0169 0x7040d243918c4e) (w 0x2cc019812889e7 0x1242dc45038086 0xddc14683910556 0x129c11180db06fa))))))) (q (q (q (q (q (q (w 0x132203fc42500fe 0x9bc0be83d309ca 0x13f41e94391828a 0x51413785b98976) (w 0x197602381288cb7 0x195a32fc1450b71 0x191e0ac81570c8e 0xfe41c483e308ed)) (q (w 0x5f425084c68cc3 0x199600b83988cc7 0x12ee15584bb09d5 0x47c33181fb0365) (w 0xe4c1cc84010282 0x6ca333c4bb04d6 0xe4c1cc8401023e 0x191c1c886668cd3))) (q (q (w 0x198a335c20f084a 0x91417a466d83f6 0xcfc335466f888a 0x5141e9466b851a) (w 0x83c28b85428ce3 0x18e41c483e103ce 0x135427284e10ce2 0xf8615584ed09d6)) (q (w 0x5040ac84cb02f9 0xd2c1cc866909f2 0xf84130826b04de 0x19ac107828d084a) (w 0x89c25284d887c3 0x3dc2df44cb802e 0x27c2dc84cb0732 0x1412270c33f00de)))) (q (q (q (w 0x312275c3d30c4a 0x19a409c8583061a 0x27c27084eb0996 0xaa405a80b300de) (w 0x124031817702e6 0xa34212820f07c2 0x19a2031c37d06ee 0x47c32b84210cda)) (q (w 0xe6420083f90282 0x12ec135826f0726 0x138405940c5884a 0x1240bb82a9016a) (w 0x109419f80c502ef 0x48c0db40c5851a 0x5c05a43e18166 0x3dc023839909c3))) (q (q (w 0xf8404d809f0936 0x139433886390802 0x109415584ed09aa 0x126c27b834a89ab) (w 0xf8404d809f0697 0xe4c1cc840101ee 0x1354130826b04de 0x192a272c28d084a)) (q (w 0x14c429f80990886 0x139402481790166 0xdf403f8063018a 0x18e06d83770676) (w 0x10940bb84250ccd 0x83c323833f051a 0x316146833f0cb6 0x113c0bbc3e308f1))))) (q (q (q (q (w 0x19a413584d489cb 0x31429e817903ee 0xa34212833f0cb6 0xeae20083aa818b) (w 0x2cc1f0855b0246 0xbd404c8239048a 0x110c16083030c96 0x18c2a280c50ac6)) (q (w 0x36c1be83770676 0x1334131406380fe 0x195c0a183cd02fa 0x15e419f834508ba) (w 0x6e203fc425088e 0x98a062c15902ae 0xcfc1be828d0c4e 0x1094223845d079a))) (q (q (w 0x195c0e58378899b 0x101226ac143088e 0x19440c783e30712 0xafc26f850f06f2) (w 0x2d4059806f0982 0x133426a807f0092 0x117432b8143079a 0x10942238579067e)) (q (w 0x118a03fc37d051a 0xf3e1e782bf8286 0x130c202c4e70555 0x112e0e5844a8983) (w 0x10941e786530cc5 0x126c02880c2899b 0x10c15584ed095e 0x13bc1554051808e)))) (q (q (q (w 0x3dc04f80c38b9a 0x14405981290136 0xdf41468583061a 0x9ac2ec845c895f) (w 0x55c25744d5879a 0xdf426a83cf099a 0x1302257c42501b6 0x112c1be84d5051a)) (q (w 0x17ec15544c1884a 0x12bc0b884c0899b 0x12be21280db079e 0x13062ae84450c95) (w 0x1732273c4250ca5 0x139c25f8083013e 0x5cc05a80b300de 0x36c03f84af0092))) (q (q (w 0x18e2128063079e 0x177203fc0ed09e5 0x55c2fc406380c6 0x27c1f0415782b6) (w 0x198c264818f0936 0x22c05a417382fa 0xe241ca43cf808e 0x16a2273c425095f)) (q (w 0x88e16982d70446 0xa561488295074d 0x1292270c04709c1 0x3dc05a80b300de) (w 0x13042a344eb824a 0x10041c883948983 0x2cc1f080c5024a 0x13e6135822689ef)))))) (q (q (q (q (q (w 0x158a287c26f0ce1 0x7bc0d9451786d2 0x15e607b86648a8f 0x141424b84eb0cb9) (w 0x9dc1cc44fd89fa 0x1f42e6458384e6 0x2fc03245a989c6 0x2fe160864c80cb)) (q (w 0x27c2dcc09b0935 0x3dc0be80b30992 0xf820bec141024a 0xe6420084e10c46) (w 0x140c2c1865f072a 0x12c402a80648bb3 0x2d404f809b0936 0x49407b817d0166))) (q (q (w 0xdbc18483450bb2 0xa3c1f1405586e2 0x13842e684770a16 0xe64281809b07f2) (w 0x5f427b84e7072a 0x19632384250722 0x109431c82cf0725 0x1444287866102fb)) (q (w 0x47c27584fd09b2 0x6c42da436f84da 0x26c1b781290bb2 0xa9c05980b5013e) (w 0x36c1bd80650092 0x18c212864700aa 0x6b420d846a80ab 0x6c621c81e700cb)))) (q (q (q (w 0x5da13bc2770cbd 0xde425e81f30a12 0x160c1ca84e707f2 0x7040c34177884a) (w 0x47c05a842100f6 0x9dc0bb80ed024a 0x18c08e8309068a 0x5d40b880e3041e)) (q (w 0x14120c3c43900aa 0x11da1b7c671098a 0xde4147817d07f2 0xdbc26284d90636) (w 0x13cc0e3821103e6 0x3b409280b500f6 0x5d40b8820f023a 0xdc6071837b04da))) (q (q (w 0xdbc13b81f30b69 0x139c1fc85e48723 0xe462128391072a 0x7cc1fc836f0729) (w 0xe44147847d08ee 0xdec1b8826d084a 0x38c031818706df 0x61e02a817502e2)) (q (w 0x11e41f1838902f9 0x142426b81f3089e 0x5f625e84e306f2 0xc742a2843f017d) (w 0x49405a807b02fa 0xc241a2827702ee 0x5d40b880e3062e 0x7cc227847a82ef))))) (q (q (q (q (w 0x61c0bb836e82fb 0x5d40b880e300c6 0x123429d405580aa 0xb3c26541778ac2) (w 0x9de0bb855e830f 0x157a032c43900c9 0x2d403d853b0362 0x9dc18b80ed024a)) (q (w 0xc7621f8544859f 0xe5a1b7c07d030d 0x2bc2008191030e 0xdc62c1850307c2) (w 0x140433881870731 0x26c2c185030b9a 0x2d404180b506e2 0x4dc0b94187884a))) (q (q (w 0x10040d9815903fe 0x13f42678671072a 0x11c0248123000a 0x160c1b8809b030e) (w 0x109406d82cf0a06 0xeba002c06300aa 0x1f427e4055848a 0x48c1b783990ce2)) (q (w 0x160c28180b3015e 0x7c425f4123884a 0x17340d281c70422 0x2d404d809f00f6) (w 0x3b409280f70166 0x842092c17502e2 0x7ac26181f10392 0x187209bc17502e2)))) (q (q (q (w 0x26c09b8173808e 0x70409285030246 0x38c1078063023a 0xa3c23b4005800a) (w 0x12091c34506f6 0x1782002c063064a 0x142aa40638086 0x4960a282be800b)) (q (w 0x4de07b80470259 0x61e16083030b19 0x12720ffc121036d 0x10e418e42bf800a) (w 0x2641b082f6859f 0x34057824704ce 0x190c170807b0122 0xa2416083030af6))) (q (q (w 0x14f429885cd09c6 0x193218ec2cf00c6 0x99a1a2c2c1059e 0x114c17d864b053a) (w 0xa7618182c1081e 0xe4c27183f90245 0x11ac23781770796 0xc0c16e822b053a)) (q (w 0x264167855f0582 0x10941a2807b015e 0x5dc0f3855e82ef 0x173424b84d3044e) (w 0x18ec18e80630a86 0x4dc192831b0646 0x5de15f8317000a 0x2d4096807b00fd)))))))) (q (q (q (q (q (q (q (w 0x36c18f817680ff 0x26419d82f682ef 0x1fa113c0af06ee 0x3b41cc407f823a) (w 0xc0c2d18226853b 0x2fc03d80930122 0x4ac0ef862c844f 0x13bc15580490c9e)) (q (w 0xa34031863b0b9a 0xafe329837d06ee 0x89e0bb82270a85 0x4dc1be84d5057d) (w 0x1411382cf057f 0x193a113c177084a 0x129a03fc07f038e 0x30a18ec26b04de))) (q (q (w 0x2d415c80430092 0xa3418e808705a6 0x10941e7837d06ee 0x89e11380c382ee) (w 0xc762b185170b15 0x142113c0db044d 0x193c25e81df061a 0x135402482ab09da)) (q (w 0xdf41bb828d084a 0xa3403f405182ee 0x10941be84d506ee 0x1460bb800500a2) (w 0x1fe27c826b0999 0xbdc05480ab0019 0xc0c133857b047e 0x14f41608335065a)))) (q (q (q (w 0xddc19d849d0a62 0x1440bb8227000a 0x2ae21282be80a3 0x7bc2b086310abd) (w 0x2bc13b8071036a 0x126c25e85b9067e 0xa3415584ed0676 0x26c093834a80e3)) (q (w 0x4840db81b3015a 0x9bc1c983990802 0x10c212807104c2 0x4dc146804900fe) (w 0x18d418e4071841e 0x1fe10782770982 0x173428884e5097d 0x2cc05a806f0c4a))) (q (q (w 0x1884086810b00fe 0xb3c0d684150836 0x2cc0198099026e 0x3b405a807b0256) (w 0x156a037c12d01e2 0x1514325810d088a 0x4ac04c806f03ce 0xa3419d80710166)) (q (w 0x1441be83770156 0xcda002c177000a 0x12028c2e304fe 0x182c2aa80db0186) (w 0x5c40ba84c2800b 0x1c60fc821480df 0x1672002c0050a95 0x19ba03fc1b507fa))))) (q (q (q (q (w 0xdda055c3030582 0xaa41be40ad864a 0x3c611f82668187 0x15ea085c0910019) (w 0x75c10b41218582 0x16b411b825a824f 0x1fe0fb807e8257 0x8612e802104ad)) (q (w 0x6a2096c09105c5 0x5b41f741778a52 0x89e31885bd0353 0x6e211bc03704b1) (w 0x32130c2f70132 0x31410a42ab8592 0xa5614a837a818b 0x7ac0c28113036d))) (q (q (w 0xe9a15fc4c3097e 0xa54167c28f0516 0x89404582d6852b 0x1ac00d80528117) (w 0x7dc108401b80d2 0x1a6156838480a7 0x33c066816b00bd 0x1ae19882de80bf)) (q (w 0x42201cc0390c09 0x134c11440cd845e 0xb0417d40cf892e 0x5ae06682de8213) (w 0xb72085c0930215 0x8b416e42298582 0xc1c0b542fb860e 0xc36198846c82d7)))) (q (q (q (w 0xc6618c833d06ed 0x4960eb8125042d 0x75e184830b05a5 0xb82184c0a305e1) (w 0x2ba185c2dd004e 0x214057431d81b6 0x165219fc0db066f 0x74c0cf4345810e)) (q (w 0xf9412083ae8697 0x23c1a542418882 0xb8a1a5c4270312 0x10f40d5436f845a) (w 0xdbe21d836e8357 0x96a1b8c4450b19 0xdac22c4391848a 0x11440f48468874f))) (q (q (w 0x67a1d7c3d7086a 0x15fa1f0c08503ba 0x10dc30943ef8312 0xfbe21483ee87f3) (w 0x852028c05105c1 0xfc17c443582f2 0x6a4241403f85ea 0x10dc32141a988fe)) (q (w 0x166a23ec2c10606 0xc5c2ee447f86ce 0x129e303846c893b 0x764258c0d90421) (w 0xd5c2cd44bd83ee 0xc4618983108983 0xdba189c22d05bd 0xd6c1c044cb858a)))))) (q (q (q (q (q (w 0x133e1a685b6899b 0xc52269c4910b49 0x1356161834f08ae 0x135e0c481f70369) (w 0x13860c484290af9 0xbe2114c22d0451 0x122c2ba44e5858e 0x15cc0db44eb8662)) (q (w 0xbe412682aa89db 0x69a126c44505ee 0x60a0c9c0ff0326 0xec127418382fe) (w 0x93e12b825f053e 0xde20c3c445030d 0x133a0fdc1fb03fa 0xd72155c32b058e))) (q (q (w 0x133e20c84130916 0x13be15682af04cd 0x119c0a981c50279 0x7409841c588d6) (w 0x10ec1144131804a 0x13de19785968453 0x29c0db803505e1 0x486181812089fb)) (q (w 0x2ba056c0df0159 0x164c177450181b2 0xccc1ed84688a07 0xb04181836e88d3) (w 0x1561c580548a13 0x142e223834308ed 0x6ec21e81e10325 0x78606b80b48327)))) (q (q (q (w 0x45e08b82490765 0xe1a21ec1c70b65 0xfec2e242998532 0x1842091c1230516) (w 0xccc25343878776 0x130618284c0894f 0x8a21d7c48d075d 0xeec2fc42298606)) (q (w 0xbee21d82fa8a1f 0x13d221dc43909a5 0x10c426844d3860e 0x139e1dd84e689a3) (w 0x176a27ac4070c31 0x110c113451187ea 0x68621881a0844f 0xec61d884110769))) (q (q (w 0x141a1dac3bd0c3d 0x20c32244318852 0x145e24585bc8a0f 0x11b2294c10d036d) (w 0x27417842818502 0x17541d44545857a 0x2c20adc15b02b2 0x94c17045638146)) (q (w 0x6da129c10b05ca 0x12220c8c0a50322 0x5241e9448987ce 0xffc1fa83970726) (w 0xa6614c83828293 0xbda1aec20906b9 0x9321e9c0370076 0x2600483570152))))) (q (q (q (q (w 0x93622282450bed 0xfd6226834708ed 0x8f2226c57108f1 0x9b41bb44dd89ba) (w 0x12e408a426d86f6 0xf0c02a44b983d6 0x12c24b84a880ab 0x85c0f8806e8953)) (q (w 0x10041d445738422 0x15fe086857d836e 0x87213fc27f0501 0x138a10ec153029e) (w 0x962140c341067a 0x160e11782df003a 0x162e0c480a30369 0x163627184db0479))) (q (q (w 0x5de203841502ed 0x2f606880770179 0x179a068c4a509b9 0x1d400644dd8146) (w 0x28c03f4027804e 0xa342df407f8686 0x6ce24f81b28b27 0x127e05186330611)) (q (w 0xcc421b82c10615 0x4341d584208b2b 0x8ec05385fc8757 0x6ce19d81b2814f) (w 0x41a210c35705e9 0xd0c2e54107804a 0x27c04d856a8b2f 0xd5c18083808ad7)))) (q (q (q (w 0x3dc11283968b3b 0x43c11d83868b4b 0x2fe21b80be821f 0x1521c3c3050bdd) (w 0x4341d64055888a 0x2d402381ea8b5b 0x27405084a4808f 0x16d619285dc8b67)) (q (w 0x138c25680d70095 0xc401785e6895b 0xc8c1be44e38146 0xcde05183368b6f) (w 0x7e60fc81f30985 0x3be0cd80ef01e5 0x29a061c3210185 0x58c1d440a78226))) (q (q (w 0xa9412c40f382ba 0x39607284348753 0x10d602180a10161 0x16e610b81d503f1) (w 0x16fa2e2c48b0c35 0x138c2c6810d0322 0x158c0eb8273044a 0xa4421382d305aa)) (q (w 0x28c20682b50612 0x175602180b08b7f 0x16fa01ac0350251 0x138c25645bf810e) (w 0x158c0eb8273044a 0x109c16982d50ada 0x103415a83090522 0x12b62df80870146))))))) (q (q (q (q (q (q (w 0x2c414880150b85 0x9cc20681d705e2 0x28c15a82d305aa 0x6e2058c4ad084e) (w 0x2c20ebc44d074a 0x16e410a40b1810e 0x109c24c42b580de 0xf9c10685e285ab)) (q (w 0x124410f43e78882 0xf2c14e421f83ce 0x11ea032c46d00ca 0x117214ec44f0386) (w 0x122c2a743fd87fa 0xc60188034881b 0xbc4019802d0251 0x122c29a40318062))) (q (q (w 0x2943144033891a 0x6400a8128806b 0x8f200cc191094a 0x123c2a740a5821a) (w 0x64c22a84688253 0x5fc0a681830b56 0x53621c81e7043e 0x11620bfc4070b3d)) (q (w 0x834244421f841a 0x72c108423d8882 0xea602083a88397 0xd8e1b1836b04cd) (w 0x5320abc1570425 0x60c09a414d8922 0x60e07f8193078e 0xa02109c141042d)))) (q (q (q (w 0x46c098444d8b9a 0xf9422085168263 0xcac199826687cb 0x101c208839c8667) (w 0x4cc0b3811a873b 0x71c046411b826a 0x4ce1eb8598811b 0x186a09ac0130335)) (q (w 0x59e22884810542 0x682208c0e10b9d 0x82a21ec19b087a 0x186c10681e50266) (w 0x82e30585228267 0xdfa1dec3bd095d 0x2ca227c2ad06b6 0x9f427f44558086))) (q (q (w 0xc14126427d88ce 0x11a61808594849b 0x171a1aec48f06b9 0x10bc2d244818846) (w 0x60e0dd81828913 0x94a0a6c1bb0299 0x108c22f4253887e 0x56e088815a891b)) (q (w 0x148a111c42f0445 0xab42664499877e 0x33e13580ce895b 0x15b2257c0bb0629) (w 0x14342aa44cd81b2 0xd261a480d08b2b 0x12ea1a7c34f04cd 0x9b41bd862f0516))))) (q (q (q (q (w 0x10f607a843c8b3f 0x99a2d2c09d015d 0xb7a2d5c32d066a 0x8d42438025804a) (w 0x16e614980d0846b 0x682038c17100e1 0xa4406841a18782 0xe2c1e1848481a3)) (q (w 0x170e1a1849c8b7f 0x171e0e481d50985 0x70c08a84a3096d 0x10c40ae84e3028e) (w 0x16442c581b70ac6 0x25208ac0a30312 0xcc417d82df058a 0x4520e1c22d060e))) (q (q (w 0x28c0c4859103fe 0x7fe1d085630a5a 0x7460e882130335 0x99a109c3070625) (w 0x2140ff42318462 0x140c02185b88627 0x115225bc0b305e6 0x21429644558142)) (q (w 0xa6c13341ff83fe 0x17cc0ce427984f2 0x1ec28a456381ea 0x10dc21e84e90b17) (w 0x173e0c4819c8b73 0x10dc19682c305b9 0xcde06d83368bb3 0x15b2294c1890a51)))) (q (q (q (w 0x28c29445db81b6 0x162e2c584d08a53 0x136422c84f90345 0x29c1da801907ba) (w 0x43427380f70726 0x661c483bb084a 0x8740dd80d50a46 0x2c41c783db09ea)) (q (w 0xf2c2c3831703ce 0x15f2053c4410ab2 0x148c24c810d0146 0x15541d7813d0326) (w 0xf741f58559014e 0xdac0b384590882 0x1964196833504ce 0x82429681e70b0e))) (q (q (w 0x8340e240a7886e 0x114c133416788a2 0x3be21a80ee8327 0x71c30a8155010a) (w 0xe7c08382e486d7 0x10dc28a8064820f 0x1962d3841903ce 0x10041c484b9036d)) (q (w 0x138c17282210726 0x2cc03d808300fa 0xe7e21280a3015e 0xebe1988307089d) (w 0x13fa1dac10d09b9 0x21421e41938326 0xc1c16e44e78aaa 0x79c2d3827f0832)))))) (q (q (q (q (q (w 0x148c0c984e70a5a 0x9fe1058331086e 0x554042842901dd 0x10ec0e386150a5a) (w 0xcc421b845308d6 0x106408340ef8a46 0x119c0f481e7082e 0x99c11883d5061a)) (q (w 0x3be198843701de 0x80402e80bd01a5 0x78c30a80eb06b6 0xeda02ec26503d2) (w 0x2f61f481190496 0x174235841905f5 0x69a02ec331086e 0x6ec2d380ff0836))) (q (q (w 0xc1c173410783ce 0x14ec06c80af00f6 0xab41bf41198146 0x8c60398094834f) (w 0x7aa125c35907c9 0x63400b806f0062 0x13a40cd84030316 0x5e1e080f5033a)) (q (w 0x62e06f81d309f6 0x15ca0cec083015d 0x5c410a430d8b8e 0xad2186c30d03ea) (w 0x85a15ac62f09be 0x167c2cb43b78b8e 0xf9605183430822 0x10941de811f0a1d)))) (q (q (q (w 0x85c07985c6823f 0x137c25d817901ca 0x9bc1c940e581be 0x10941c480e504d6) (w 0x169402340e58782 0x1bc1db40478a0e 0x43c05084b68727 0xe4c02380030002)) (q (w 0xbac057400182fa 0xe08782050a0e 0x158c023c36b0a6d 0x148c296820b038e) (w 0x11a1b5c3cb0a26 0x148c29681c70b72 0x144c1b584670832 0x16a2023c20b086e))) (q (q (w 0x28c03180af0106 0x11c0f3853a8107 0xdae06d83e4808f 0x81e10383eb074d) (w 0x14640c080590035 0xdcc06a80dd054a 0x1854103851f06ee 0x14742d581e303d2)) (q (w 0x6e19a831705d2 0x80c02cc3eb08b1 0x99c2b081e90c2a 0x14dc2e7852681bb) (w 0x71c19d834301ba 0xd8c10f40dd8bba 0xd0c2ee418187d6 0x99c0f281810a7e))))) (q (q (q (q (w 0xcd400d80dd03ce 0x6e0238317065a 0x11e21b858b0879 0x19406ec07b0bb5) (w 0x106421280470a5e 0x11b423585570796 0x8720c0c4370b02 0x20425241e38412)) (q (w 0x9ac1ff82630062 0x68426883950af2 0xc619e834101ea 0x53c10481bf0435) (w 0x10dc2b0859907b6 0x82c2918181066a 0xb6416d824e8103 0x105422081ad0792))) (q (q (w 0x54417484590c92 0xcd421b859907b6 0xc5c1be82a50412 0x3540f140f58676) (w 0x10dc2cc83db01ea 0x604040849d066a 0x14ec2b0820b0a46 0x1554023852c8103)) (q (w 0x82c20c846d0796 0x332023c43708d6 0x10dc0d882e502a2 0x11ac20c804701ba) (w 0x6c291843708da 0x14ec00d80810b86 0x155400b852c8037 0x11e10b8523002f)))) (q (q (q (w 0x2d414780f70b51 0x10408f810f077a 0x15c1f380670ab2 0xc6c27f83cb050a) (w 0x79421284510aea 0x148c30785550ac2 0xddc1bd826d054a 0x11c10b816f086e)) (q (w 0x156202bc01b038e 0xf9c1e583dd023e 0x15840f2857508b2 0x15c19d85230aaa) (w 0x85c10881ef008e 0x6c06f81c70036 0x99c02c81e4808f 0xcec29180170ac2))) (q (q (w 0x85c108837703de 0xcb419a80df038e 0x5e00d8047062e 0x9b409182b50a45) (w 0x11e1a1817d06f6 0x5e00d801701be 0x120c00c84410ab1 0x30403d84f28033)) (q (w 0xde42598271016e 0xd40b881c90b8e 0x640f782150422 0xcec19e80310a5a) (w 0xdf409f81510512 0xcb41ed826706ee 0x11ac1e58283062e 0x158421284510b32))))))))) (q (q (q (q (q (q (q (q (w 0x83c21b80b10aaa 0x11c06f85230416 0x5e00d801701be 0x158419b80a70a75) (w 0x641b585228033 0x6e03d856c8033 0x85a018c0bd04cd 0x148c05184ed0c7e)) (q (w 0xd600c81c701be 0x14b40ff85290ab1 0xf7424c857e80af 0x8341f384590ab2) (w 0xcec051805703ca 0xd62918561006a 0x9b40fc81230809 0x5d40bc821106f6))) (q (q (w 0x148c0e38343042e 0xd600c803501be 0x176c099807b02fd 0xddc19d81c100ae) (w 0x37c18b8523041e 0x10dc2b0845108d6 0x6400b8035008e 0x5e2a7801901be)) (q (w 0x16a200cc36b04ed 0x16cc05780b30086 0x148c22d8018806b 0x98a00cc36d002e) (w 0x13e40a44035806a 0xbcc2d984d90a0a 0x5cc01a828b05da 0xdec18d826d0782)))) (q (q (q (w 0x37c058845b06ee 0xd0406f8082806b 0x13ca021c035067a 0x8f407681e501ba) (w 0x9bc13585590732 0x62c1be80e50a5a 0xd0419e80430646 0x125422880350676)) (q (w 0x83c1b6801701be 0x148c1e084250032 0x58c1f140358aaa 0xc6c1bb404388ee) (w 0x16cc2084047867a 0x172a02bc2630976 0x148c0b980570516 0x15e136837b008e))) (q (q (w 0x8ec28085070619 0xed4291801905d6 0x12ba02cc0570a46 0x99c09e84650586) (w 0x8f412081030736 0xe2c2df83c303fe 0x20c13480590ab2 0x8b424a852308a2)) (q (w 0x10dc02b833b0682 0x83c01a836d002e 0x6406f8019008e 0xa2c18d85a8802f) (w 0xdec1bb826d05e6 0xa0415485b68033 0x126c255804b0032 0x138c008807d0b9a))))) (q (q (q (q (w 0x28c08e80af0166 0x3200bc01701b6 0x121200cc04d009e 0x21408a4035878e) (w 0x13b41d182f2808f 0x3e424b84b48097 0x7440cd818d0142 0x74c042819f015e)) (q (w 0x4d405a404d8852 0x1360e98085009a 0x13e2df80ff03fd 0x1bc28385a503d5) (w 0x364108821703e6 0x1660f585c680af 0x171a02ec05d01dd 0x59c26740678a0e))) (q (q (w 0x5c2a7406f8916 0x14ec1d7827e8103 0x124429d40838102 0x20e04080830143) (w 0x3412f803b04ad 0x24404982af0456 0x10f4227852d0326 0x1ec19884370aaa)) (q (w 0xa053c30705ce 0x410a85c708ea 0x4dc06c805700e2 0xe24c8555021e) (w 0xe0419d80d90001 0x183c0b882b101d2 0xcc42aa85610006 0x20c053848b060e)))) (q (q (q (w 0x20424c85230792 0x28402e853a8003 0xf5422782668007 0x8b42ec843708ce) (w 0xcc417d8419060e 0x15a02ec0810002 0x5cc038809d00b2 0x10d42b080d90a02)) (q (w 0x1ec001805d0916 0x20419880010426 0x64a000c5590a46 0x10dc07586010532) (w 0x20424883070662 0x75c24f40038a76 0x46202bc0a303ee 0x83c00b8561081a))) (q (q (w 0x13202cc0030102 0x162026c11d01b2 0x25202bc00300ae 0x84c20e82c5046a) (w 0xcc418383c705f6 0x176248810680b3 0xd617d841d0069 0xe3c026407181fe)) (q (w 0x70c0808034809b 0x2040cb8058806b 0x276038852680b3 0x127c2fa847505e5) (w 0x17401a40a18146 0xcc421b8059013a 0xd600080570102 0x15a02cc359069d)))))) (q (q (q (q (q (w 0xd601a8001009a 0x20419880710a59 0xd60008057006a 0xb1400c84ef04bd) (w 0xc1c11682fb0bb2 0x11e08e804680af 0x53403280d50035 0x424880470a56)) (q (w 0x109400b854d0662 0x200dc0350aa6 0xe7a032c035008e 0x79406c815500de) (w 0x16141e580650a56 0x47421b855d09d6 0x5c2a683310002 0xd400d85390aa6))) (q (q (w 0xbc41a482ee80cb 0x134c1fc802b0566 0x2cc03d801100fa 0x28c18380d90a02) (w 0x153400d853900ca 0x14aa008c017006a 0xcc421b805d008e 0x5c01a854d0022)) (q (w 0x134000401b8002 0xd4008801b0a72 0x6c038852a8037 0x153419880010022) (w 0x1654008c017006a 0xcc400883b900ae 0x5c00080350a9a 0x45a008c1ff0003)))) (q (q (q (w 0x5e20e8413078a 0x6e23785e90359 0x6c269803103c9 0x107c20e82c30456) (w 0xfe403584130832 0x6e1838331086e 0x6c015c07b0999 0x20c04080110002)) (q (w 0xfe400b84d28037 0x6c001802b060e 0x95a001c0810002 0x24400684ef0492) (w 0xcc4183816b0bb2 0xf5c00881050102 0x8b41e1839b009e 0x4001838b0b7e))) (q (q (w 0xc1417a4001886e 0xc0417a400386aa 0x102c17a40118582 0xd441948380802f) (w 0xae24582268037 0xc605880010a85 0xe7401ac1050019 0xbdc128825509ca)) (q (w 0xc413e854b0982 0x7b406380b906fe 0x54c1c180eb0176 0x114c195846b08ce) (w 0x11c155854a808f 0xbe42a540478062 0x101c2058315018e 0xe0c2298031008e))))) (q (q (q (q (w 0x429940478656 0x8fc17a404d8a62 0x11a404a83f8809f 0x69a02bc2c10602) (w 0xc14027405d86a6 0xd4c034404f86a6 0x110c28b4065860a 0x11e1a6804680d7)) (q (w 0xa00bc407002d 0x111421040038886 0x174c17e406f860a 0xfdc1fe407180ca) (w 0x7640ef81388103 0x11841f984628107 0x44c11d84dc813b 0x110c1aa85c4814f))) (q (q (w 0x2d40168222816f 0x1702016c08b015e 0x674059818f005e 0x18ac06281b50372) (w 0x1ae1aa806a805f 0xb4a05dc32f0bfd 0x108c2eb40bd8a22 0x33607586028183)) (q (w 0x2f206ec27b0705 0x1ba05ec423010e 0xac41c3406f848a 0x3be21f82dc81cb) (w 0xfa04ac1970129 0xd3401f40f586a6 0xe24079815681ef 0x96014802481e7)))) (q (q (q (w 0xbda014c0850b21 0x4b207cc29f0542 0x163207fc2c5087e 0x40617782f10522) (w 0x10fc162809105c1 0x14e0ec80528207 0x17b2064c0c90709 0x35c05741058566)) (q (w 0xa5c2b7847081af 0xc9c05e41078536 0x99a087c1d9017b 0xeca089c36106ce) (w 0x9141c583c302d2 0x4561f683f1088a 0xaa08bc5070985 0x10c23d402b86aa))) (q (q (w 0xb7401383148087 0x4662048314804f 0x16f208ec4570351 0x114424181c502da) (w 0x2240098590823f 0x58c2e840138bd6 0xfd40d78043053a 0xc3a021c447068e)) (q (w 0x121c00640898596 0x9bc1bc4035806a 0x85c108846302b2 0x163a091c1250896) (w 0x1682092c1af02c6 0xc1c27b412d887e 0x176182805c8267 0x39207bc2c701ed))))))) (q (q (q (q (q (q (w 0xd9408340e581d2 0x3160fa80c481d3 0x93418284ef0199 0x41e0a08394819b) (w 0x40209ac42d07c1 0x37430141018146 0x4342b340dd86ae 0xca417d4137877e)) (q (w 0xe9428141398586 0x28605180a10686 0x4f61d5823904c1 0xb1403c80b900a1) (w 0x1140bd4079887e 0x49a09fc0b50173 0xd0c092412782ea 0x50605182ee824b))) (q (q (w 0xdf20a4c23305bd 0x48e19281d90246 0xc841b9826f08b9 0x12c05084ec829b) (w 0x28606f81228097 0x7dc08683bf0279 0x4f604381e08247 0x7ea08ec2650239)) (q (w 0x159423b81db051e 0xfec15b826b0862 0xdcc047843305ae 0x9cc13a408f863e) (w 0x54e000855e82a3 0x99a0aac3570a49 0x1207ac0f701ea 0x52207bc2e90a12)))) (q (q (q (w 0xc2c0064149865e 0x164034826682af 0x1a61af811c80b3 0x3208ec1350abd) (w 0x17413341358982 0x1244023833108fa 0x5660c4811c80bb 0xf7c088815b02c9)) (q (w 0x150a0adc1fd02be 0x4c0c241638162 0x99a0b3c0db067e 0x11c075860100e2) (w 0x12fa038c3050922 0x1c42a781cd02ce 0x51c0cc80310a96 0x6240ad802909c2))) (q (q (w 0x15ac05740718ab2 0x6240e680db0026 0x592009c199028e 0x57c1ef81110c8e) (w 0x4c270411183fa 0x129c13340138052 0x11e182804700ca 0x150a032c49101d6)) (q (w 0xc1402e8065011a 0x4c2a780310a96 0x15840ac80710a1a 0xc431b854a8027) (w 0x4e009806582b2 0x65c189805d0a95 0x152a02ec189023a 0x1742a180b1019a))))) (q (q (q (q (w 0xc1c0b1854a80bb 0x17602e8071860a 0x62402e84910239 0xbfc19d808e80bb) (w 0x61c2a184330566 0x1114122831d0132 0xa4270854b0332 0x1742a781970626)) (q (w 0x4e00980650ac2 0xa61dc83910b29 0x153c09480bb00b1 0x176197816080b3) (w 0x6b4184801f0c2d 0x1584223848d038e 0x99c02c8317055a 0x107c15982c305be))) (q (q (w 0x24c2bd822f0292 0x10fc018855f06da 0x40200fc0b10a86 0x10c20083ff09fa) (w 0xf3410585b1072e 0x6b424081bb01da 0x12340e381df025a 0x99c2b08289088e)) (q (w 0xcbc110855500b2 0x3fc26583170652 0x3404881950206 0x150c211843f003e) (w 0x14b401880b10abe 0xbf200fc01306da 0x10e19482670152 0xb2421f81030266)))) (q (q (q (w 0x79c248804680cb 0x22c28283d0808f 0x100c08882bf098a 0x73c16b82d302a2) (w 0x111c06080bd0296 0x15dc0438561064e 0x109c00480a90ab2 0x1b416480650a86)) (q (w 0xafa032c0470abe 0xae403785590222 0x73c16984030566 0x108c06080bd0296) (w 0xc9c043800d001e 0x334034833880db 0x4a4221858901ba 0x157c1b6806d0ac2))) (q (q (w 0x3409080470a86 0x14b400f854b00ca 0xca426a401f8026 0xdb409480590622) (w 0x15541168258808f 0x7ec06983cd006e 0x77c23c83f503de 0xa8c246848107ba)) (q (w 0x12b41ad805b062e 0x99c27782890486 0x157c22380b10a86 0x35c28d40598062) (w 0x6c17082b100f6 0x28c09980590652 0x6e0588543087e 0x16419d832f0701)))))) (q (q (q (q (q (w 0xacc16182ef09de 0x150c02385610036 0x13042a580a30162 0x3ac009852d003e) (w 0x574041401b80e2 0x20404e8571036e 0xd0c25d826f08ba 0x16d41be83190682)) (q (w 0x28c211832501b6 0x153c2a580310abe 0x1f4226401f8036 0x2bc0ce84e30b6a) (w 0x7c07080c30166 0x152c018855f0146 0x157a00fc01b0a9e 0xd84133847d0b6a))) (q (q (w 0x342cd833b06ce 0x1e2023c52d0242 0x24409680a903ce 0x11e296854f008e) (w 0x16541c482950059 0x2a42aa83710ab2 0x36c04382c90356 0x4bc0954059863e)) (q (w 0x3410082470432 0x60c0d280fd01f6 0x79c05e855e80b7 0x6402d8065838e) (w 0xdd200cc54300b2 0x88c15382d5020a 0x26404d809f0952 0x3c0bb80af016a)))) (q (q (q (w 0x1ec06d831f012e 0xb3c0d1805e801f 0x3c01680750512 0x12a42aa855900c2) (w 0x540c183710052 0x10415983ff0442 0xb541a2809b013e 0x1c03d80af016a)) (q (w 0x148c00c831f01b6 0x150c2a7852d00ca 0x4c00d801f008e 0x1ec06d80af0132) (w 0x7c02385230032 0x6c2a780130a5a 0xdf415c80ce800f 0xb541a2806302e6))) (q (q (w 0x3e06d831f010e 0x1c00cc005071e 0x7c17480470a86 0x6c2a780130a5a) (w 0x6ec00c8522800f 0x153c009852d000e 0x6600f82e90036 0x91c05a83a906f9)) (q (w 0x24418b800d01b6 0x3dc116822900f6 0x1400c85430242 0xba400381bb0a46) (w 0x153c00f80130a5a 0xb4407b40078036 0x1241c7800f0a86 0x164a007c2e9000a))))) (q (q (q (q (w 0x27c02282b704d6 0xd142b4837d0136 0x21c05780b505aa 0x6ec0238543063e) (w 0x39c28d800f0a46 0x4c296800701aa 0x1e00d854f003e 0x54135809f0b25)) (q (w 0xdf405a82b9056e 0xb541a28569015e 0x3e06d831f010e 0x153c00383030a86) (w 0x157a003c01f0036 0xf2412f40138062 0x5242c1801d048a 0x8bc18282af065e))) (q (q (w 0x66183805c802b 0x14b200dc01d0019 0x7c40e54005800a 0xec413c825c803f) (w 0xe4306402984b6 0xc62778020805b 0xa601b803d0051 0x3e201cc0d105dd)) (q (w 0xac03580e90192 0x9c170402b86aa 0xf6229832d086e 0x102432083550351) (w 0xa7c2de40418816 0x116221836508e2 0x14b2023c0a905ed 0x2442964059832a)))) (q (q (q (w 0x17621c852c80b7 0x6f202fc43f0a59 0x4842964061832e 0x1a6129852c80cb) (w 0x8c2035c10b0a59 0x65c02b406d832e 0x1be081852c80af 0x14b2038c0ef0a59)) (q (w 0xd4296407581fe 0x1e604f85d4806b 0xaa040c09b03d5 0xae05b848b060a) (w 0x1ac01a841d06dd 0x1d412b825f0076 0x160c2fb84ee806b 0x9342ac403b860a))) (q (q (w 0xb84039813480eb 0x13c11f8583080e 0xb0418282fd055a 0x14e4075859c8107) (w 0x2640aa408b89ae 0x8ac03882af0116 0xb040998407060a 0x10c40ec85388117)) (q (w 0x22c2ae8041091e 0x156c038807b080e 0x11f411580190266 0x99a020c2c1060a) (w 0x10403ac08300ea 0x96401b800c8083 0x61c122803b00e6 0x6409984070082)))))))) (q (q (q (q (q (q (w 0xc1403a82af0456 0x8dc08440378582 0x184098403b848e 0xf64075813b029e) (w 0x8c00a82870b3a 0xe841148073001a 0x1c400c847d006e 0xb0409984070076)) (q (w 0x55418282af0456 0x561608133080e 0x31c185811904cd 0xc14027852500da) (w 0x99a00cc0150582 0xc2c03682fd004e 0xb041828407081e 0x4342904023802a))) (q (q (w 0xf7408d8205075a 0xe841ae85df00c2 0xd3401184e4804f 0x1bc03982fd04ce) (w 0x2e00a83050016 0xb04182840702ad 0x32011c00b0982 0x124a01dc4c100ca)) (q (w 0x32c2ca8027000e 0xe0c204831504aa 0x94133801d0702 0x25402b80190616) (w 0x149400882390076 0x13041ab8023009e 0x8a416083050016 0x2e00a80370742)))) (q (q (q (w 0x101c07a84f105bd 0x54160800b05c2 0x1dc18a4011860a 0x44133834d09ca) (w 0xb842038409009e 0xb0418280150016 0x2c19780428017 0x9641e9801a8023)) (q (w 0x1c29d401585b6 0xb8c11781348033 0x3c41a98017002a 0xb04182826709de) (w 0x44005832f0652 0x460a281068017 0x1424032805b0019 0x16ec15d8140802b))) (q (q (w 0x28414680ac802f 0xc9422f844906fa 0x762cd800c8037 0xa011c0b10a95) (w 0xf40784025848a 0x9e12382c108fa 0xde1af836504cd 0x148a01dc3c70a45)) (q (w 0xa4c00b403d878a 0x4942858597029a 0x3200bc4470686 0x45414d802d0042) (w 0x111402a83c30716 0x1142d54021848a 0x14d421b80330b02 0x71c0ee81d30aa2))))) (q (q (q (q (w 0x151c32a402d8582 0x16b431e83dd0802 0xb42184033821a 0x6cc091402d810a) (w 0xa441774041821a 0x12409e404385e2 0x126199811e808b 0x153a027c3dd0ca9)) (q (w 0x3c29a4055801e 0x186087855e80af 0x152c02a802b0a76 0xae00385430162) (w 0xc416480290019 0x93412280250c12 0x122012c03d060a 0x1104245805d0496))) (q (q (w 0x94015402986aa 0x150c058854b00aa 0x106411c8032804b 0xae22182f905ee) (w 0x13a018c34b0031 0x4340dc857f03de 0x8e420c80028067 0x2641aa81370066)) (q (w 0xefc18283550056 0xa403040038ab2 0x94018853b0006 0x150c011800700aa) (w 0xdc01382f48007 0xc0c160844308fa 0x6e0ec801a804b 0x264181833f0059)))) (q (q (q (w 0xc00584430c96 0x6e06f801a804f 0x1641c6808900a1 0x168c00a806b00d2) (w 0x2ac032803f05ea 0x17c16084430606 0xa401280028053 0xc00580270006)) (q (w 0xd0c025402586d2 0xa6026853c804f 0x1582015c3ef0031 0x150a012c54b004a) (w 0x24010400b8016 0x11fc023800c8013 0x16ac11780f106ce 0xc0c05f82e3065a))) (q (q (w 0x22006c4370582 0x11f40064009860a 0xbf419980e4801b 0xb60fb80408043) (w 0x54181847f0b55 0x152c015855f0452 0xd2000c55f0002 0xec09c830709de)) (q (w 0x6a00ac02b045a 0xc6000801b8846 0x28c2118027002d 0x153c0188018802f) (w 0x2e005854a804f 0x9200ac015004d 0x9e06c800100a6 0x6442a280430149)))))) (q (q (q (q (w 0x28c26d85cd057a 0x115409384bf0063 0x28c062801f033a 0x5401380d90002) (w 0x3c2a180018032 0x56015805a801f 0x192002c02b0009 0x3c2a740278056)) (q (w 0x7ac26480b8801f 0x27c32384c30946 0x85405a81d50392 0x21c06c84b10a02) (w 0x42a1802d0c56 0xae007830503ee 0x3c01580090ab1 0xba4012801908e6))) (q (q (w 0x600085430046 0x44c01383030039 0x26006847d002a 0x6142638067027d) (w 0xbc25f84a1013e 0x84432381430392 0x14006c1f70b5e 0x1629d800101c6)) (q (w 0x7642a080090aa1 0x14d406c81f70422 0x32002c0050a92 0x7ac186400981b2) (w 0x2406c83cf00c6 0x15c00281f70c56 0x1222002c007000a 0xa2006c2250b92)))) (q (q (q (w 0x5c05882e900fe 0x162a78007000a 0x28c031819d0061 0x3e0008554800f) (w 0x82004c0090031 0x114057851b0132 0x157c004808701b2 0x1400580190a96)) (q (w 0x140058019021e 0x1425e8012800b 0x2601280058032 0xc2b0401582a6) (w 0x45a00ac005002a 0x1404079801f0022 0xe240ec80d90be2 0x28c05383bb0856))) (q (q (w 0x3e004800f002a 0x6dc20180390611 0x67403e84e30972 0x36428080b3018a) (w 0x64004800f0146 0x9400d80128013 0x3e002854f0032 0x5c400f8007097d)) (q (w 0x4c2f880d902ea 0x64007800b0012 0xc32005c2cd000f 0x140403c80d90102) (w 0xf042178087001a 0x1400380090aae 0xc002853f0002 0xc820f0016))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2753777 : (runProg 5 (evenMask 217) (s2753777,get4 s2753777 0) p2753777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h44 h56 h60 h64 h76 h79 h91 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753777 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u79 Z1582 79),(R u57 Z2927 57),(R u1 Z3 1)⟩,⟨(R u14 Z465 14),(R u101 Z1937 101),Z3259,(R u14 Z465 14)⟩,⟨Z925,Z2250,Z3813,Z925⟩,⟨Z1216,Z2483,Z1216,Z1216⟩⟩,⟨⟨(R u65 Z65 65),Z1712,(R u121 Z2945 121),(R u65 Z65 65)⟩,⟨(R u12 Z521 12),(R u101 Z1998 101),Z3323,(R u12 Z521 12)⟩,⟨Z992,Z2343,Z4026,Z992⟩,⟨(R (R Z1312 u28 28) u154 154),Z2594,(R (R Z1312 u28 28) u154 154),(R (R Z1312 u28 28) u154 154)⟩⟩,⟨⟨Z141,(R u100 Z1797 100),(R u121 Z3036 121),Z141⟩,⟨(R (R u14 Z692 14) u142 142),(R u121 Z2093 121),Z3522,(R (R u14 Z692 14) u142 142)⟩,⟨(R u21 Z1077 21),Z2387,Z4115,(R u21 Z1077 21)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u124 124),(R u60 Z2662 60),(R (R (R Z1445 u76 76) u91 91) u124 124),(R (R (R Z1445 u76 76) u91 91) u124 124)⟩⟩,⟨⟨Z353,(R u37 Z1875 37),(R (R Z3182 u64 64) u190 190),Z353⟩,⟨(R u12 Z795 12),Z2166,Z3663,(R u12 Z795 12)⟩,⟨(R u21 Z1143 21),(R u79 Z2421 79),(R (R Z4164 u56 56) u120 120),(R u21 Z1143 21)⟩,⟨Z1527,(R (R Z2827 u53 53) u56 56),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u79 Z1589 79),(R u121 Z2931 121),(R u65 Z21 65)⟩,⟨(R u12 Z473 12),Z1958,Z3263,(R u12 Z473 12)⟩,⟨(R Z932 u81 81),(R u37 Z2278 37),Z3820,(R Z932 u81 81)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u57 Z2490 57),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1735 u33 33) u36 36),(R u60 (R u57 Z2950 57) 60),(R u65 Z71 65)⟩,⟨(R u79 Z551 79),Z2026,Z3351,(R u79 Z551 79)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2356,Z4042,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1337,(R (R Z2616 u59 59) u179 179),Z1337,Z1337⟩⟩,⟨⟨(R u12 Z158 12),(R u100 Z1801 100),(R u57 Z3111 57),(R u12 Z158 12)⟩,⟨(R u79 Z756 79),(R u121 Z2106 121),Z3546,(R u79 Z756 79)⟩,⟨(R u21 Z1083 21),Z2399,Z4124,(R u21 Z1083 21)⟩,⟨(R u14 Z1503 14),(R (R Z2695 u120 120) u124 124),(R u14 Z1503 14),(R u14 Z1503 14)⟩⟩,⟨⟨Z403,Z1905,Z3206,Z403⟩,⟨(R u79 Z812 79),Z2170,Z3670,(R u79 Z812 79)⟩,⟨(R u85 Z1168 85),(R u79 Z2427 79),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1541,Z2851,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2936 121),(R u1 Z37 1)⟩,⟨Z495,(R u37 Z1969 37),Z3306,Z495⟩,⟨(R u27 Z954 27),(R u101 Z2311 101),Z3825,(R u27 Z954 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2560,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u1 Z92 1),Z1755,(R u57 Z2955 57),(R u1 Z92 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u100 Z2055 100),Z3384,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1036,Z2367,Z4068,Z1036⟩,⟨(R u27 Z1358 27),Z2643,(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z1845 100),(R u121 Z3132 121),(R Z270 u5 5)⟩,⟨(R u79 Z774 79),(R (R Z2138 u44 44) u170 170),Z3613,(R u79 Z774 79)⟩,⟨(R u85 Z1109 85),(R u79 Z2412 79),Z4139,(R u85 Z1109 85)⟩,⟨Z1511,(R (R Z2776 u53 53) u56 56),Z1511,Z1511⟩⟩,⟨⟨(R u1 Z414 1),(R u37 Z1909 37),Z3210,(R u1 Z414 1)⟩,⟨Z896,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3694,Z896⟩,⟨Z1187,Z2439,Z1187,Z1187⟩,⟨(R u27 Z1554 27),(R (R Z2856 u117 117) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1653,(R u121 Z2940 121),(R u1 Z45 1)⟩,⟨Z512,(R u101 Z1986 101),Z3318,Z512⟩,⟨Z981,Z2332,Z3900,Z981⟩,⟨Z1305,(R Z2567 u178 178),Z1305,Z1305⟩⟩,⟨⟨(R u65 Z117 65),Z1765,(R u121 Z2979 121),(R u65 Z117 65)⟩,⟨(R u79 Z657 79),(R u57 Z2074 57),Z3505,(R u79 Z657 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2380 u78 78),Z4072,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2647,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z336,(R u100 Z1866 100),(R u121 Z3144 121),Z336⟩,⟨(R u14 (R u12 Z789 12) 14),Z2156,Z3641,(R u14 (R u12 Z789 12) 14)⟩,⟨(R u21 Z1131 21),Z2416,(R (R Z4150 u56 56) u120 120),(R u21 Z1131 21)⟩,⟨(R u14 Z1516 14),(R (R Z2801 u117 117) u120 120),(R u14 Z1516 14),(R u14 Z1516 14)⟩⟩,⟨⟨Z455,(R u101 Z1932 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z455⟩,⟨(R Z906 u17 17),Z2219,Z3754,(R Z906 u17 17)⟩,⟨Z1199,(R (R Z2459 u64 64) u176 176),Z1199,Z1199⟩,⟨Z1562,(R u57 Z2923 57),Z1562,Z1562⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1583,(R u57 Z2928 57),(R u1 Z9 1)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u101 Z1939 101),Z3260,(R u14 (R u12 Z470 12) 14)⟩,⟨Z927,(R u100 Z2251 100),Z3816,Z927⟩,⟨Z1219,Z2484,Z1219,Z1219⟩⟩,⟨⟨(R u65 Z66 65),Z1729,(R u60 (R u57 Z2947 57) 60),(R u65 Z66 65)⟩,⟨(R u27 (R u12 Z522 12) 27),Z2009,Z3325,(R u27 (R u12 Z522 12) 27)⟩,⟨Z995,(R u14 Z2344 14),(R (R Z4030 u56 56) u120 120),Z995⟩,⟨(R (R Z1314 u28 28) u154 154),Z2604,(R (R Z1314 u28 28) u154 154),(R (R Z1314 u28 28) u154 154)⟩⟩,⟨⟨(R u12 Z149 12),(R u100 Z1798 100),(R u121 Z3037 121),(R u12 Z149 12)⟩,⟨(R (R u14 Z693 14) u142 142),(R u121 Z2096 121),Z3524,(R (R u14 Z693 14) u142 142)⟩,⟨(R u21 Z1078 21),Z2388,(R (R Z4120 u56 56) u120 120),(R u21 Z1078 21)⟩,⟨(R u21 Z1449 21),(R u100 Z2676 100),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z369,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3184 u64 64) u190 190),Z369⟩,⟨(R u12 Z796 12),Z2167,Z3665,(R u12 Z796 12)⟩,⟨(R u21 Z1144 21),(R u79 Z2424 79),Z4167,(R u21 Z1144 21)⟩,⟨Z1530,(R (R Z2829 u53 53) u56 56),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u79 Z1595 79),(R u121 Z2933 121),(R u65 Z25 65)⟩,⟨(R u12 Z474 12),(R u37 Z1959 37),Z3293,(R u12 Z474 12)⟩,⟨(R u27 Z941 27),(R u37 Z2287 37),Z3821,(R u27 Z941 27)⟩,⟨(R u57 Z1242 57),(R u121 Z2516 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z88,(R u100 Z1749 100),(R u57 Z2951 57),Z88⟩,⟨(R u79 Z556 79),(R (R Z2034 u36 36) u56 56),Z3352,(R u79 Z556 79)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2358,Z4043,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1338,(R (R Z2618 u59 59) u179 179),Z1338,Z1338⟩⟩,⟨⟨(R Z164 u36 36),Z1810,(R u57 Z3112 57),(R Z164 u36 36)⟩,⟨(R u79 Z762 79),(R u121 Z2109 121),Z3548,(R u79 Z762 79)⟩,⟨(R u21 Z1085 21),(R Z2408 u15 15),(R (R Z4129 u56 56) u120 120),(R u21 Z1085 21)⟩,⟨Z1504,Z2753,Z1504,Z1504⟩⟩,⟨⟨Z404,(R u37 Z1906 37),Z3207,Z404⟩,⟨(R u79 Z813 79),Z2188,Z3689,(R u79 Z813 79)⟩,⟨(R u85 Z1169 85),(R u79 Z2428 79),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1544,Z2852,Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1630 u64 64) u160 160),(R u121 Z2937 121),(R u1 Z38 1)⟩,⟨Z505,(R u37 Z1970 37),(R (R Z3312 u120 120) u124 124),Z505⟩,⟨(R u27 Z956 27),(R u101 Z2317 101),Z3854,(R u27 Z956 27)⟩,⟨(R u121 Z1268 121),(R Z2562 u178 178),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z102 1),Z1756,(R u57 Z2956 57),(R u1 Z102 1)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2064,Z3447,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z1039,Z2369,Z4069,Z1039⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2644,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u100 Z1846 100),(R u121 Z3137 121),(R (R Z298 u69 69) u78 78)⟩,⟨(R u79 Z775 79),(R (R Z2140 u44 44) u170 170),Z3632,(R u79 Z775 79)⟩,⟨(R u85 Z1111 85),Z2413,Z4141,(R u85 Z1111 85)⟩,⟨(R u14 Z1512 14),(R (R Z2777 u53 53) u56 56),(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1910 37),Z3211,(R u65 Z434 65)⟩,⟨Z897,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3696,Z897⟩,⟨Z1188,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1188,Z1188⟩,⟨Z1557,(R u57 Z2915 57),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1654,(R u121 Z2941 121),(R u65 Z62 65)⟩,⟨(R u27 (R u12 Z515 12) 27),(R u101 Z1987 101),Z3319,(R u27 (R u12 Z515 12) 27)⟩,⟨(R (R Z988 u81 81) u91 91),(R u14 Z2333 14),(R (R Z3914 u56 56) u120 120),(R (R Z988 u81 81) u91 91)⟩,⟨(R (R Z1309 u28 28) u154 154),Z2588,(R (R Z1309 u28 28) u154 154),(R (R Z1309 u28 28) u154 154)⟩⟩,⟨⟨(R u65 Z118 65),Z1785,(R u121 Z2980 121),(R u65 Z118 65)⟩,⟨(R u79 Z660 79),(R u57 Z2076 57),Z3517,(R u79 Z660 79)⟩,⟨(R u85 Z1060 85),Z2382,(R (R Z4075 u56 56) u120 120),(R u85 Z1060 85)⟩,⟨Z1431,(R u60 Z2649 60),Z1431,Z1431⟩⟩,⟨⟨(R u79 Z344 79),(R u100 Z1868 100),Z3158,(R u79 Z344 79)⟩,⟨(R u14 (R u12 Z790 12) 14),Z2161,Z3645,(R u14 (R u12 Z790 12) 14)⟩,⟨(R u21 Z1133 21),(R u79 Z2417 79),Z4152,(R u21 Z1133 21)⟩,⟨(R u14 Z1517 14),(R (R Z2802 u117 117) u120 120),(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩,⟨⟨Z459,(R u101 Z1933 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z459⟩,⟨Z920,Z2220,Z3756,Z920⟩,⟨(R Z1205 u56 56),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u27 Z1566 27),(R u57 Z2924 57),(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u79 Z1587 79),(R (R (R u57 Z2929 57) u59 59) u185 185),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u101 Z1941 101),Z3261,(R u14 (R u12 Z471 12) 14)⟩,⟨Z929,(R u100 Z2254 100),Z3817,Z929⟩,⟨Z1222,Z2486,Z1222,Z1222⟩⟩,⟨⟨(R u65 Z69 65),Z1732,(R u60 (R u57 Z2948 57) 60),(R u65 Z69 65)⟩,⟨(R u27 Z528 27),Z2011,Z3327,(R u27 Z528 27)⟩,⟨Z1001,(R u14 Z2345 14),Z4033,Z1001⟩,⟨Z1335,Z2613,Z1335,Z1335⟩⟩,⟨⟨(R u12 Z152 12),(R u100 Z1799 100),(R u121 Z3039 121),(R u12 Z152 12)⟩,⟨(R (R u14 Z695 14) u142 142),(R u121 Z2100 121),Z3525,(R (R u14 Z695 14) u142 142)⟩,⟨(R u21 Z1080 21),Z2390,Z4122,(R u21 Z1080 21)⟩,⟨(R u85 Z1475 85),(R u100 Z2683 100),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R Z375 u136 136),(R u101 Z1895 101),Z3198,(R Z375 u136 136)⟩,⟨Z797,Z2168,Z3666,Z797⟩,⟨(R Z1154 u151 151),Z2425,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1533,Z2849,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u79 Z1599 79),(R u121 Z2934 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 Z475 12),(R u37 Z1960 37),Z3294,(R u12 Z475 12)⟩,⟨(R u27 Z945 27),(R u37 Z2291 37),Z3823,(R u27 Z945 27)⟩,⟨(R u57 Z1245 57),(R (R (R Z2537 u81 81) u97 97) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z90 1),(R u100 Z1752 100),(R u57 Z2953 57),(R u1 Z90 1)⟩,⟨(R u12 Z567 12),(R u100 Z2042 100),Z3353,(R u12 Z567 12)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2361,(R (R Z4046 u56 56) u120 120),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1339,(R (R Z2619 u59 59) u179 179),Z1339,Z1339⟩⟩,⟨⟨(R u100 Z177 100),Z1811,(R u57 Z3117 57),(R u100 Z177 100)⟩,⟨(R u79 Z772 79),Z2117,Z3551,(R u79 Z772 79)⟩,⟨(R u85 Z1103 85),Z2409,Z4134,(R u85 Z1103 85)⟩,⟨(R u14 Z1506 14),Z2770,(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩,⟨⟨Z406,(R u37 Z1907 37),Z3208,Z406⟩,⟨Z883,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3690,Z883⟩,⟨(R u85 Z1170 85),Z2435,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R Z1547 u78 78),(R (R Z2853 u117 117) u120 120),(R Z1547 u78 78),(R Z1547 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2938 121),(R u1 Z39 1)⟩,⟨(R (R Z506 u76 76) u78 78),(R u37 Z1972 37),(R (R Z3315 u120 120) u124 124),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z959 u17 17),Z2325,Z3866,(R Z959 u17 17)⟩,⟨(R u121 Z1271 121),(R Z2563 u178 178),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z104 1),Z1758,(R u121 Z2977 121),(R u1 Z104 1)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u57 Z2067 57),Z3488,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1041,Z2372,Z4070,Z1041⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2645,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u100 Z1850 100),(R u121 Z3138 121),(R (R Z326 u5 5) u15 15)⟩,⟨Z777,(R (R Z2141 u44 44) u170 170),Z3633,Z777⟩,⟨Z1129,Z2414,(R (R Z4144 u56 56) u120 120),Z1129⟩,⟨(R u14 Z1514 14),Z2796,(R u14 Z1514 14),(R u14 Z1514 14)⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z1911 37),Z3231,(R u65 Z437 65)⟩,⟨Z898,Z2217,Z3703,Z898⟩,⟨Z1193,(R (R Z2457 u44 44) u176 176),Z1193,Z1193⟩,⟨(R u27 Z1558 27),(R u57 Z2917 57),(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1656,(R u121 Z2942 121),(R u65 Z63 65)⟩,⟨(R u12 Z516 12),(R u101 Z1995 101),Z3321,(R u12 Z516 12)⟩,⟨Z989,Z2340,Z4019,Z989⟩,⟨(R (R Z1310 u28 28) u154 154),Z2591,(R (R Z1310 u28 28) u154 154),(R (R Z1310 u28 28) u154 154)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1788 u33 33) u36 36),(R u121 Z2981 121),(R u65 Z128 65)⟩,⟨(R (R Z669 u69 69) u78 78),(R u57 Z2080 57),Z3519,(R (R Z669 u69 69) u78 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2383,Z4077,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),Z2651,(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩⟩,⟨⟨(R u79 Z346 79),(R u100 Z1869 100),(R (R Z3179 u64 64) u190 190),(R u79 Z346 79)⟩,⟨(R u14 Z792 14),Z2164,Z3651,(R u14 Z792 14)⟩,⟨(R u21 Z1140 21),(R u79 Z2418 79),Z4153,(R u21 Z1140 21)⟩,⟨(R u14 Z1519 14),Z2806,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u101 Z1934 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u14 (R u12 Z460 12) 14)⟩,⟨Z923,Z2221,Z3810,Z923⟩,⟨(R Z1206 u56 56),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u27 Z1571 27),(R u57 Z2925 57),(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1588,(R u121 Z2930 121),(R u65 Z19 65)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1957,Z3262,(R u14 (R u12 Z472 12) 14)⟩,⟨(R Z930 u81 81),(R u100 Z2260 100),Z3818,(R Z930 u81 81)⟩,⟨Z1235,Z2487,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1734 u33 33) u36 36),(R u60 (R u57 Z2949 57) 60),(R u65 Z70 65)⟩,⟨(R u27 Z532 27),Z2020,Z3328,(R u27 Z532 27)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u14 Z2348 14),Z4035,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1336,(R (R Z2615 u59 59) u179 179),Z1336,Z1336⟩⟩,⟨⟨(R u12 Z155 12),(R u100 Z1800 100),(R u57 Z3106 57),(R u12 Z155 12)⟩,⟨(R u79 Z751 79),(R u121 Z2102 121),Z3545,(R u79 Z751 79)⟩,⟨(R u21 Z1081 21),Z2394,Z4123,(R u21 Z1081 21)⟩,⟨Z1500,(R u100 Z2689 100),Z1500,Z1500⟩⟩,⟨⟨Z402,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3205,Z402⟩,⟨(R u79 Z811 79),Z2169,Z3668,(R u79 Z811 79)⟩,⟨(R u85 Z1156 85),(R u79 Z2426 79),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1539,Z2850,Z1539,Z1539⟩⟩⟩,⟨⟨⟨Z35,Z1606,(R u121 Z2935 121),Z35⟩,⟨(R u14 Z478 14),(R u37 Z1961 37),Z3300,(R u14 Z478 14)⟩,⟨Z946,(R u101 Z2310 101),Z3824,Z946⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2541,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u1 Z91 1),(R u100 Z1753 100),(R u57 Z2954 57),(R u1 Z91 1)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u100 Z2048 100),Z3373,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z1028,Z2366,Z4049,Z1028⟩,⟨Z1340,Z2641,Z1340,Z1340⟩⟩,⟨⟨(R u100 Z183 100),(R Z1817 u97 97),(R u57 Z3118 57),(R u100 Z183 100)⟩,⟨(R u79 Z773 79),Z2135,Z3610,(R u79 Z773 79)⟩,⟨(R u85 Z1106 85),Z2411,(R (R Z4137 u56 56) u120 120),(R u85 Z1106 85)⟩,⟨(R u14 Z1510 14),Z2771,(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1908 37),Z3209,(R u1 Z408 1)⟩,⟨Z894,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3691,Z894⟩,⟨Z1182,Z2437,Z1182,Z1182⟩,⟨Z1553,(R (R Z2855 u117 117) u120 120),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2939 121),(R u1 Z44 1)⟩,⟨(R (R Z507 u76 76) u78 78),(R u101 Z1985 101),Z3317,(R (R Z507 u76 76) u78 78)⟩,⟨Z972,Z2329,Z3868,Z972⟩,⟨Z1288,(R Z2565 u178 178),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z116 65),(R Z1763 u97 97),(R u121 Z2978 121),(R u65 Z116 65)⟩,⟨(R (R Z644 u5 5) u15 15),(R u57 Z2070 57),Z3500,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1046 21),(R Z2379 u78 78),Z4071,(R u21 Z1046 21)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2646,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z334 79),(R u100 Z1865 100),(R u121 Z3143 121),(R u79 Z334 79)⟩,⟨(R u14 (R u12 Z788 12) 14),(R (R Z2143 u44 44) u170 170),Z3635,(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 Z1130 21),(R u79 Z2415 79),Z4147,(R u21 Z1130 21)⟩,⟨Z1515,Z2797,Z1515,Z1515⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1913 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z443 65)⟩,⟨Z899,Z2218,Z3752,Z899⟩,⟨Z1194,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1194,Z1194⟩,⟨(R u27 Z1560 27),(R u57 Z2918 57),(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1658,(R u121 Z2944 121),(R u65 Z64 65)⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 Z1996 101),Z3322,(R u27 (R u12 Z520 12) 27)⟩,⟨Z990,(R u14 Z2342 14),Z4024,Z990⟩,⟨(R (R Z1311 u28 28) u154 154),Z2592,(R (R Z1311 u28 28) u154 154),(R (R Z1311 u28 28) u154 154)⟩⟩,⟨⟨(R u65 Z129 65),(R u100 Z1796 100),(R u121 Z2982 121),(R u65 Z129 65)⟩,⟨(R u14 Z689 14),(R Z2086 u33 33),Z3521,(R u14 Z689 14)⟩,⟨Z1076,Z2385,Z4078,Z1076⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),(R u60 Z2656 60),(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩⟩,⟨⟨(R Z349 u69 69),(R u100 Z1870 100),(R (R Z3181 u64 64) u190 190),(R Z349 u69 69)⟩,⟨(R u14 Z793 14),Z2165,Z3661,(R u14 Z793 14)⟩,⟨(R u21 Z1141 21),Z2420,(R (R Z4163 u56 56) u120 120),(R u21 Z1141 21)⟩,⟨(R u14 Z1520 14),Z2824,(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩,⟨⟨(R u12 Z463 12),(R u101 Z1936 101),Z3258,(R u12 Z463 12)⟩,⟨Z924,Z2222,Z3811,Z924⟩,⟨Z1213,Z2482,Z1213,Z1213⟩,⟨(R Z1577 u15 15),(R u57 Z2926 57),(R Z1577 u15 15),(R Z1577 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2753777 ok2753777)
