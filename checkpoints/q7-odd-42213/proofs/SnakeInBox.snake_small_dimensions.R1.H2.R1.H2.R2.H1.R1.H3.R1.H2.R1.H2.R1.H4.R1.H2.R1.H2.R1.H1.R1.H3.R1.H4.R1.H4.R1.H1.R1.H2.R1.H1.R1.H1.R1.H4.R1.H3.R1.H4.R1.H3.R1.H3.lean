import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s2653411 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1728707) (lf 3293515) (lf 9518817198302440767492)) (node (lf 1237127) (lf 121510599237781) (lf 15033172035) (lf 1237127)) (node (lf 6789194545579406164104) (lf 9445746397716005126304) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12416508055) (lf 2056439) (lf 12416508055) (lf 12416508055))) (node (node (lf 10134560903) (lf 15503909063) (lf 1474595) (lf 10134560903)) (node (lf 999887088542466190) (lf 9076798002144061472918) (lf 2064596) (lf 999887088542466190)) (node (lf 15906218149) (lf 131407277777063) (lf 15906218149) (lf 15906218149)) (node (lf 16845873339) (lf 17114833147) (lf 16845873339) (lf 16845873339))) (node (node (lf 112161729912964) (lf 1053962173398220994) (lf 14228455464) (lf 112161729912964)) (node (lf 15101075617) (lf 123709890978005) (lf 2064612) (lf 15101075617)) (node (lf 1450033) (lf 909419) (lf 1450033) (lf 1450033)) (node (lf 69823350956091) (lf 8523726942) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 14161207443) (lf 15101206735) (lf 1925300) (lf 14161207443)) (node (lf 1026919682631049348) (lf 15101321423) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11879653521) (lf 16040911023) (lf 11879653521) (lf 11879653521)) (node (lf 2089151) (lf 141304224555201) (lf 2089151) (lf 2089151)))) (node (node (node (lf 106662426886276) (lf 15369674949) (lf 3285391) (lf 106662426886276)) (node (lf 2147663892) (lf 972894631594852500) (lf 15435874371) (lf 2147663892)) (node (lf 8560118009301034123400) (lf 1053968771944571074) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1107989974287270054) (lf 2056419) (lf 1107989974287270054) (lf 1107989974287270054))) (node (node (lf 11208417415) (lf 14564253893) (lf 1736739) (lf 11208417415)) (node (lf 1318945) (lf 15101272279) (lf 126458199326806) (lf 1318945)) (node (lf 4228259887) (lf 9076870068535266164902) (lf 4228259887) (lf 4228259887)) (node (lf 9224227824150620029082) (lf 17114816699) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 11745222791) (lf 15906611405) (lf 11275165736) (lf 11745222791)) (node (lf 319523) (lf 139103322218701) (lf 139653412798566) (lf 319523)) (node (lf 35737416572945) (lf 16980484325) (lf 35737416572945) (lf 35737416572945)) (node (lf 140200686117051) (lf 9445881521099734106334) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 172051) (lf 15101206733) (lf 13087801408) (lf 172051)) (node (lf 11745435815) (lf 17114587355) (lf 11745435815) (lf 11745435815)) (node (lf 12148170899) (lf 140203773452463) (lf 12148170899) (lf 12148170899)) (node (lf 35738289045536) (lf 3252619) (lf 35738289045536) (lf 35738289045536)))) (node (node (node (lf 11074084997) (lf 125908377182341) (lf 9663963152) (lf 11074084997)) (node (lf 14698373275) (lf 6308945990) (lf 17046683715) (lf 14698373275)) (node (lf 1532077) (lf 1044961022799544484) (lf 1532077) (lf 1532077)) (node (lf 1107989973884518550) (lf 1859763) (lf 1107989973884518550) (lf 1107989973884518550))) (node (node (lf 1122313) (lf 1044953874094915720) (lf 15435874339) (lf 1122313)) (node (lf 4362346513) (lf 14832853147) (lf 15302656096) (lf 4362346513)) (node (lf 11879702695) (lf 15638257893) (lf 11879702695) (lf 11879702695)) (node (lf 106115557187765) (lf 141304224653501) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 6493974569610265067656) (lf 7449862223) (lf 1474627) (lf 6493974569610265067656)) (node (lf 99517145063557) (lf 53332690034775) (lf 17047576702) (lf 99517145063557)) (node (lf 12953460911) (lf 16980484269) (lf 12953460911) (lf 12953460911)) (node (lf 12953575599) (lf 9445881518900173848766) (lf 12953575599) (lf 12953575599))) (node (node (lf 98966046916740) (lf 14430150867) (lf 15302393920) (lf 98966046916740)) (node (lf 15503581351) (lf 1843297) (lf 15503581351) (lf 15503581351)) (node (lf 101716973625493) (lf 17248919729) (lf 101716973625493) (lf 101716973625493)) (node (lf 9445602264933595545776) (lf 3350935) (lf 9445602264933595545776) (lf 9445602264933595545776)))) (node (node (node (lf 13221798021) (lf 12027736546106338197510) (lf 123154966773776) (lf 13221798021)) (node (lf 10805797015) (lf 9076798002144061571270) (lf 1867988) (lf 10805797015)) (node (lf 12685025453) (lf 60480119693382) (lf 12685025453) (lf 12685025453)) (node (lf 106115288703145) (lf 2089207) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 2751602697) (lf 1679555) (lf 17046683683) (lf 2751602697)) (node (lf 6510092321) (lf 9224371956933029675162) (lf 16913268832) (lf 6510092321)) (node (lf 16040452263) (lf 1908965) (lf 16040452263) (lf 16040452263)) (node (lf 139101174472885) (lf 1153060609606910140) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1204243) (lf 16040845519) (lf 15033860192) (lf 1204243)) (node (lf 125906229436549) (lf 69825498701903) (lf 125906229436549) (lf 125906229436549)) (node (lf 106114751766673) (lf 69826438291535) (lf 106114751766673) (lf 106114751766673)) (node (lf 17114325179) (lf 141304359002305) (lf 17114325179) (lf 17114325179))) (node (node (lf 5838659591) (lf 14698569875) (lf 139650862661696) (lf 5838659591)) (node (lf 468400752277372964) (lf 123710025212065) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 828761849185206420) (lf 1071986469257216176) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9445602263833815416992) (lf 3293511) (lf 9445602263833815416992) (lf 9445602263833815416992))))) (node (node (node (node (lf 1597573) (lf 1859779) (lf 3342667) (lf 1597573)) (node (lf 14429642887) (lf 121510330671253) (lf 15033983072) (lf 14429642887)) (node (lf 8560118009301034123428) (lf 9445746397715736690848) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12819161239) (lf 2023651) (lf 12819161239) (lf 12819161239))) (node (node (lf 11208302727) (lf 14430036103) (lf 12885426211) (lf 11208302727)) (node (lf 999903581619568790) (lf 9076798001593970114710) (lf 17047388286) (lf 999903581619568790)) (node (lf 15906349229) (lf 9076870068535266394310) (lf 15906349229) (lf 15906349229)) (node (lf 16845889723) (lf 16980599003) (lf 16845889723) (lf 16845889723))) (node (node (lf 9731956871) (lf 6241787981) (lf 117659019165736) (lf 9731956871)) (node (lf 123708011454609) (lf 139103322218715) (lf 17047519358) (lf 123708011454609)) (node (lf 35737416622121) (lf 1941739) (lf 35737416622121) (lf 35737416622121)) (node (lf 69823350956079) (lf 8523726910) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 14161240211) (lf 1712335) (lf 2064564) (lf 14161240211)) (node (lf 1368103) (lf 17114603743) (lf 1368103) (lf 1368103)) (node (lf 12953460881) (lf 17114718415) (lf 12953460881) (lf 12953460881)) (node (lf 17114325167) (lf 1157564759124213952) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 1409359877) (lf 14295801989) (lf 3342703) (lf 1409359877)) (node (lf 1476558856) (lf 990909030104334484) (lf 1597547) (lf 1476558856)) (node (lf 8560118009301034107016) (lf 130307497435301) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1107989974287270038) (lf 2056403) (lf 1107989974287270038) (lf 1107989974287270038))) (node (node (lf 13355901063) (lf 1044953874766020804) (lf 14362001443) (lf 13355901063)) (node (lf 270353) (lf 15101272277) (lf 14362173526) (lf 270353)) (node (lf 7449485359) (lf 1908841) (lf 7449485359) (lf 7449485359)) (node (lf 1548349) (lf 16846119099) (lf 1548349) (lf 1548349))) (node (node (lf 13892968591) (lf 5436465223) (lf 16912810024) (lf 13892968591)) (node (lf 1351717) (lf 139103053717709) (lf 2064491) (lf 1351717)) (node (lf 106114751783081) (lf 15906676941) (lf 106114751783081) (lf 106114751783081)) (node (lf 12953575599) (lf 9445881521099734106302) (lf 12953575599) (lf 12953575599))) (node (node (lf 172037) (lf 1712333) (lf 14228652096) (lf 172037)) (node (lf 11342766215) (lf 140202699579599) (lf 11342766215) (lf 11342766215)) (node (lf 1532083) (lf 17248936173) (lf 1532083) (lf 1532083)) (node (lf 35738154827808) (lf 3260675) (lf 35738154827808) (lf 35738154827808)))) (node (node (node (lf 11074117765) (lf 1630279) (lf 12080775184) (lf 11074117765)) (node (lf 119859250946194) (lf 6308945942) (lf 17047249022) (lf 119859250946194)) (node (lf 128655344124076) (lf 1062975421309026468) (lf 128655344124076) (lf 128655344124076)) (node (lf 12953526453) (lf 1126035161941164210) (lf 12953526453) (lf 12953526453))) (node (node (lf 2751537159) (lf 1044953874766020744) (lf 876579) (lf 2751537159)) (node (lf 6510092321) (lf 16846151899) (lf 126458870415456) (lf 6510092321)) (node (lf 12819243183) (lf 1908967) (lf 12819243183) (lf 12819243183)) (node (lf 139101174472891) (lf 141304224522429) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 7674638247921714299016) (lf 14966989007) (lf 1597620) (lf 7674638247921714299016)) (node (lf 125906229469349) (lf 69825498701915) (lf 17047715966) (lf 125906229469349)) (node (lf 11879702673) (lf 139104127590605) (lf 11879702673) (lf 11879702673)) (node (lf 140200686117039) (lf 9408965512754617893054) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 116558232961156) (lf 14698586323) (lf 12885778496) (lf 116558232961156)) (node (lf 15503515783) (lf 53332622934048) (lf 15503515783) (lf 15503515783)) (node (lf 103915996881045) (lf 15906513073) (lf 103915996881045) (lf 103915996881045)) (node (lf 9445602264933595545760) (lf 3211529) (lf 9445602264933595545760) (lf 9445602264933595545760)))) (node (node (node (lf 1543577607) (lf 14430101703) (lf 16912613392) (lf 1543577607)) (node (lf 14966595735) (lf 8191327264458147414166) (lf 15436775526) (lf 14966595735)) (node (lf 15906250925) (lf 60480119693350) (lf 15906250925) (lf 15906250925)) (node (lf 105565532881064) (lf 16577781975) (lf 105565532881064) (lf 105565532881064))) (node (node (lf 9740061023700435124228) (lf 1695939) (lf 12080971816) (lf 9740061023700435124228)) (node (lf 53330676293649) (lf 1810525) (lf 139653010145376) (lf 53330676293649)) (node (lf 12819226767) (lf 15638241449) (lf 12819226767) (lf 12819226767)) (node (lf 139101174472877) (lf 1153060609606779068) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 10134659219) (lf 1712209) (lf 1867956) (lf 10134659219)) (node (lf 810742502202318980) (lf 15101321435) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12953460909) (lf 13503584176538449985582) (lf 12953460909) (lf 12953460909)) (node (lf 17114325179) (lf 17249067201) (lf 17114325179) (lf 17114325179))) (node (node (lf 1252047976952643590) (lf 8043744303020015894674) (lf 1736771) (lf 1252047976952643590)) (node (lf 468396903785332744) (lf 123709890961569) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 846776247694688404) (lf 1153052362329948336) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 581699) (lf 3342663) (lf 581699) (lf 581699))))) (node (node (node (node (lf 1597575) (lf 14295867589) (lf 3178833) (lf 1597575)) (node (lf 1761431) (lf 990910679573217476) (lf 1867843) (lf 1761431)) (node (lf 8560081976655523119240) (lf 9445746396616225063072) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16577257623) (lf 2023635) (lf 16577257623) (lf 16577257623))) (node (node (lf 13355786375) (lf 15503777927) (lf 548899) (lf 13355786375)) (node (lf 999903581619536014) (lf 123709622509781) (lf 123159664394326) (lf 999903581619536014)) (node (lf 8707709976289488437388) (lf 9076870068535266394278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12550824091) (lf 16980598971) (lf 12550824091) (lf 12550824091))) (node (node (lf 11745239183) (lf 14832771277) (lf 123156577386536) (lf 11745239183)) (node (lf 123158188531856) (lf 139103053766869) (lf 15435915366) (lf 123158188531856)) (node (lf 35737416605737) (lf 1925347) (lf 35737416605737) (lf 35737416605737)) (node (lf 12953575611) (lf 8523595838) (lf 12953575611) (lf 12953575611))) (node (node (lf 7748434236364146507923) (lf 15101206735) (lf 17047126142) (lf 7748434236364146507923)) (node (lf 56628003282983) (lf 140202699612375) (lf 56628003282983) (lf 56628003282983)) (node (lf 1482931) (lf 17114718383) (lf 1482931) (lf 1482931)) (node (lf 1581121) (lf 3195139) (lf 1581121) (lf 1581121)))) (node (node (node (lf 9463472261) (lf 15369543813) (lf 3187075) (lf 9463472261)) (node (lf 2147663880) (lf 1761367) (lf 2064451) (lf 2147663880)) (node (lf 10994736881380318609442) (lf 1062977070778040516) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1107986675349635222) (lf 2056371) (lf 1107986675349635222) (lf 1107986675349635222))) (node (node (lf 13356032135) (lf 972891882010476680) (lf 15033172003) (lf 13356032135)) (node (lf 532513) (lf 14967087323) (lf 15772336214) (lf 532513)) (node (lf 4228243495) (lf 7047274537) (lf 4228243495) (lf 4228243495)) (node (lf 4362575931) (lf 141304224768221) (lf 4362575931) (lf 4362575931))) (node (node (lf 88520417992845) (lf 7449747535) (lf 139649252048936) (lf 88520417992845)) (node (lf 99517413531813) (lf 1135030266232520908) (lf 2064619) (lf 99517413531813)) (node (lf 11879702697) (lf 15906676909) (lf 11879702697) (lf 11879702697)) (node (lf 1581247) (lf 9445881521099733975230) (lf 1581247) (lf 1581247))) (node (node (lf 117110136283283) (lf 1843409) (lf 117660629778496) (lf 117110136283283)) (node (lf 15503532199) (lf 17114587343) (lf 15503532199) (lf 15503532199)) (node (lf 1466515) (lf 17248919785) (lf 1466515) (lf 1466515)) (node (lf 106115557105825) (lf 3293443) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 11074183301) (lf 56630687883271) (lf 14228258832) (lf 11074183301)) (node (lf 6241394709) (lf 5839044630) (lf 14363033686) (lf 6241394709)) (node (lf 1417261) (lf 1062977070777794724) (lf 1417261) (lf 1417261)) (node (lf 12416622761) (lf 17114783975) (lf 12416622761) (lf 12416622761))) (node (node (lf 1140924421) (lf 1044953874766004360) (lf 1925155) (lf 1140924421)) (node (lf 4362346513) (lf 14967070875) (lf 15033262176) (lf 4362346513)) (node (lf 12819226791) (lf 15638257833) (lf 12819226791) (lf 12819226791)) (node (lf 139100906021045) (lf 139104127525053) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 7674638256168252850316) (lf 16040730831) (lf 1736884) (lf 7674638256168252850316)) (node (lf 125905424130181) (lf 53332690001999) (lf 125905424130181) (lf 125905424130181)) (node (lf 106114751766697) (lf 139104127590573) (lf 106114751766697) (lf 106114751766697)) (node (lf 17114341567) (lf 17249067261) (lf 17114341567) (lf 17114341567))) (node (node (lf 1237015) (lf 14295916691) (lf 15772155968) (lf 1237015)) (node (lf 1035923583082487942) (lf 53332622835744) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 846777897163571364) (lf 1153052362330144976) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9445602264933595480224) (lf 3277079) (lf 9445602264933595480224) (lf 9445602264933595480224)))) (node (node (node (lf 4764803079) (lf 15503843527) (lf 139647641436176) (lf 4764803079)) (node (lf 14966841499) (lf 9076798002144061571222) (lf 1736811) (lf 14966841499)) (node (lf 12684992677) (lf 57181517430822) (lf 12684992677) (lf 12684992677)) (node (lf 12819341499) (lf 2023655) (lf 12819341499) (lf 12819341499))) (node (node (lf 11342520455) (lf 1794255) (lf 105564391079976) (lf 11342520455)) (node (lf 12953329809) (lf 6510321755) (lf 1867883) (lf 12953329809)) (node (lf 16040583343) (lf 15638241449) (lf 16040583343) (lf 16040583343)) (node (lf 139100905971885) (lf 1139548160517701820) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 10403094675) (lf 53331750395921) (lf 15436513382) (lf 10403094675)) (node (lf 1026915284316102788) (lf 123710025162959) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11879686289) (lf 17114718439) (lf 11879686289) (lf 11879686289)) (node (lf 1564847) (lf 17249050849) (lf 1564847) (lf 1564847))) (node (node (lf 1237139) (lf 121510599237843) (lf 1736899) (lf 1237139)) (node (lf 468400752277356552) (lf 9445746397716005191888) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 846777897163456660) (lf 1153052362061512880) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1614019) (lf 3162443) (lf 1614019) (lf 1614019))))) (node (node (node (node (lf 1597587) (lf 15369609413) (lf 3318163) (lf 1597587)) (node (lf 14429642887) (lf 990910679573217428) (lf 1867971) (lf 14429642887)) (node (lf 8560118005452542083208) (lf 15504023779) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 855785096216887446) (lf 2023603) (lf 855785096216887446) (lf 855785096216887446))) (node (node (lf 13355835527) (lf 8486466157489704943750) (lf 1597475) (lf 13355835527)) (node (lf 999903581216882830) (lf 14564384981) (lf 15302574166) (lf 999903581216882830)) (node (lf 1433647) (lf 9076843046387410583718) (lf 1433647) (lf 1433647)) (node (lf 16845856923) (lf 17114816731) (lf 16845856923) (lf 16845856923))) (node (node (lf 13892722831) (lf 15906480325) (lf 15302197288) (lf 13892722831)) (node (lf 303139) (lf 139103322218709) (lf 16913317990) (lf 303139)) (node (lf 35737416605713) (lf 2056427) (lf 35737416605713) (lf 35737416605713)) (node (lf 12953575611) (lf 69826371108926) (lf 12953575611) (lf 12953575611))) (node (node (lf 1220629) (lf 14027448465) (lf 12885450816) (lf 1220629)) (node (lf 56627600613383) (lf 14967070935) (lf 56627600613383) (lf 56627600613383)) (node (lf 12550840499) (lf 16040714415) (lf 12550840499) (lf 12550840499)) (node (lf 35738289143840) (lf 3227907) (lf 35738289143840) (lf 35738289143840)))) (node (node (node (lf 10000343173) (lf 125908377247941) (lf 3219847) (lf 10000343173)) (node (lf 2147647496) (lf 52232641372183) (lf 2064579) (lf 2147647496)) (node (lf 1433773) (lf 1062977070778040484) (lf 1433773) (lf 1433773)) (node (lf 1107989974287171734) (lf 1859795) (lf 1107989974287171734) (lf 1107989974287171734))) (node (node (lf 7305658333200028598407) (lf 1044949476048404616) (lf 1867811) (lf 7305658333200028598407)) (node (lf 794657) (lf 16846135515) (lf 16913186902) (lf 794657)) (node (lf 7449600047) (lf 15638257893) (lf 7449600047) (lf 7449600047)) (node (lf 4362575917) (lf 141304224653533) (lf 4362575917) (lf 4362575917))) (node (node (lf 97317584773263) (lf 6375989319) (lf 12886376512) (lf 97317584773263)) (node (lf 125905692598437) (lf 1826911) (lf 17046683755) (lf 125905692598437)) (node (lf 106114751783057) (lf 16980484301) (lf 106114751783057) (lf 106114751783057)) (node (lf 17114341567) (lf 9445881521099197104318) (lf 17114341567) (lf 17114341567))) (node (node (lf 117110136283269) (lf 1712273) (lf 123158187999296) (lf 117110136283269)) (node (lf 11745419399) (lf 9371954918371161194702) (lf 11745419399) (lf 11745419399)) (node (lf 103916265447589) (lf 17248919761) (lf 103916265447589) (lf 103916265447589)) (node (lf 7121298999747529801888) (lf 3326211) (lf 7121298999747529801888) (lf 7121298999747529801888)))) (node (node (node (lf 13221666949) (lf 12027664488512300269574) (lf 117657408552976) (lf 13221666949)) (node (lf 6241624085) (lf 51682885550102) (lf 15034122336) (lf 6241624085)) (node (lf 11879686309) (lf 1892455) (lf 11879686309) (lf 11879686309)) (node (lf 12953526441) (lf 17114783959) (lf 12953526441) (lf 12953526441))) (node (node (lf 2751537157) (lf 12175328519692063703106) (lf 2064419) (lf 2751537157)) (node (lf 6509830161) (lf 14698569883) (lf 15772418144) (lf 6509830161)) (node (lf 11745419407) (lf 15638257833) (lf 11745419407) (lf 11745419407)) (node (lf 106115557138605) (lf 1153060609606910172) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 7674638256168252850312) (lf 16040714439) (lf 14362771542) (lf 7674638256168252850312)) (node (lf 125906229502117) (lf 69825498701911) (lf 125906229502117) (lf 125906229502117)) (node (lf 11879686313) (lf 1957999) (lf 11879686313) (lf 11879686313)) (node (lf 1564859) (lf 141304359002337) (lf 1564859) (lf 1564859))) (node (node (lf 5838659603) (lf 14430134419) (lf 16913006656) (lf 5838659603)) (node (lf 1384489) (lf 53332488618016) (lf 1384489) (lf 1384489)) (node (lf 846777897163571348) (lf 1153052362330144944) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9445602264933327044768) (lf 3309867) (lf 9445602264933327044768) (lf 9445602264933327044768)))) (node (node (node (lf 9597689991) (lf 13893165191) (lf 11274616867) (lf 9597689991)) (node (lf 855771900466610318) (lf 9076770979996205891734) (lf 1925332) (lf 855771900466610318)) (node (lf 11611185293) (lf 495453140528185382) (lf 11611185293) (lf 11611185293)) (node (lf 12685107379) (lf 2023639) (lf 12685107379) (lf 12685107379))) (node (node (lf 11342585993) (lf 1794243) (lf 11274838056) (lf 11342585993)) (node (lf 15100813457) (lf 6510321741) (lf 1925348) (lf 15100813457)) (node (lf 8781505959783715618958) (lf 1908905) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1564735) (lf 1153060608667254972) (lf 1564735) (lf 1564735))) (node (node (lf 14161191059) (lf 1513254010252525584) (lf 1474667) (lf 14161191059)) (node (lf 1026919682362613892) (lf 15101321431) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12953460905) (lf 16040911055) (lf 12953460905) (lf 12953460905)) (node (lf 17114325167) (lf 17249050817) (lf 17114325167) (lf 17114325167))) (node (node (lf 14429642899) (lf 121510330785941) (lf 14362894422) (lf 14429642899)) (node (lf 101716168335525) (lf 9445746397716005191840) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819308711) (lf 1153051262549885104) (lf 12819308711) (lf 12819308711)) (node (lf 1630403) (lf 3244363) (lf 1630403) (lf 1630403))))))
set_option maxRecDepth 65536 in
private def p2653411 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61e0c38387031d 0x44a0c7c1650315 0x9020e4c1c903a6 0xeda0e9c2e105b6) (w 0xe1415044d58742 0x82c144429b8536 0x5ac04942a180de 0xd2424c409382da)) (q (w 0x30423b44d78942 0x74408944d98972 0xf641dd41c7838e 0xd2426a41d18742) (w 0x111e226844b088e 0x74226dc3a10775 0x7840c544dd8372 0xd2418644df8732))) (q (q (w 0xa7a271c20909c3 0x81414244e58442 0x13a61d083b889cf 0x7e2275c1550225) (w 0xd241df44ed82be 0xfdc203840089df 0x44a278c10d046e 0x5a40bb44f386ca)) (q (w 0x57c0f844f580da 0x13e60dc83ba89ef 0x61a27dc3990315 0x44a27ec1cd01d6) (w 0x88c14f44ff822e 0xca61ce83288a03 0x44a281c0e9030d 0x7340c541d983b2)))) (q (q (q (w 0x141e1a483748a0b 0xdfa086c3f70219 0xbba1fbc35102ae 0x82418842b5856a) (w 0x14261d5839285df 0x44a285c3a10791 0x29a286c1b5037a 0xf4a053c18b0126)) (q (w 0xb5c148450f871a 0xfbe1f883ee8a23 0x44a1f8c16900c9 0x5e40bb81d7023a) (w 0xe4a289c165031e 0x5ac089451582d6 0x14661d183928a2f 0xbda1d4c3a90225))) (q (q (w 0xf9c000451b84b6 0x1d404443e787d2 0x3c428b818a87d3 0x147e0b281748a3b) (w 0x44a1ffc3ff046d 0x4740bb41b18362 0x148e1aa830e8a43 0xf4a1a3c3470751)) (q (w 0xe841e543a985d2 0x110c16b844c8a4b 0x9d40b683928a4f 0x14ae138829c8a53) (w 0x6960d381a50725 0x6c20d3c14903d5 0x9c414441b1836e 0x14be05681ea8a5b))))) (q (q (q (q (w 0xee41c6811702e9 0xa94296411b8236 0x1fc13b829e8a63 0x13340d84533873e) (w 0x3740ba44cd8372 0xc92088c11102ce 0x9a41824535860e 0x11840e945378592)) (q (w 0x56c0e341d388a6 0x71a230c1f303f2 0x5660f981f902b2 0x62209fc045027d) (w 0x73c0c4453981e2 0xa94295453b8732 0x14f61a483b88a57 0x5f40b3813309fd))) (q (q (w 0x227fc1f902ee 0xe6c19343ef87de 0x6c229fc307065e 0x72c0d8454182a2) (w 0x7622a1c1f903ee 0x3640bc41d983be 0x151e09c81888a8b 0xe641d081df0796)) (q (w 0x63c09a818c83bf 0xe94089813582ca 0xe740c745498702 0x148629081788a97) (w 0x7740c381370149 0x153e0ec818e8a9b 0x153a289c1350a25 0xe640c7454f8732)))) (q (q (q (w 0x82406e4551839e 0x15560bc82890aa7 0xc322abc2c7050d 0x44a2acc34b040e) (w 0x61a2adc1bb0366 0xd941a3455d839a 0x11821a3c3d1079a 0xc4a230c5430a82)) (q (w 0xee22a0c3b70712 0x5dc27f838d0686 0xf4227fc1b903e6 0x3721e7c3cf0702) (w 0x89a08fc013023e 0x80c184422783fe 0x9ee100827a8613 0x85a1e8c1930aa1))) (q (q (w 0x7ec10c421783f6 0xd6e1a0835a8433 0x46a27ec08109f9 0xe7428e411b837a) (w 0xfb61f680008a3b 0x21f2c3e50001 0xff411b400187d6 0xff6200823687d7)) (q (w 0xfaa11bc403046d 0x103c1f243eb881a 0x6204800087cb 0xfb21fcc40707f1) (w 0x101c1fe43ed880e 0x8ee11d800887fb 0x22100c2010011 0x109c00441fd83fa)))))) (q (q (q (q (q (w 0x100e24580088803 0x220ffc1ff0011 0x8e400442038406 0x8fe11f80088473) (w 0x22203c4870011 0x11a4004440988fa 0x103e2478008881b 0x22213c4930011)) (q (w 0x120c004446988fe 0x26229800888fb 0x902003c0070481 0x1412040038006) (w 0x9060cb84fc800b 0xc9a229c51d030d 0x48c1dd447f873a 0x121e0ec84fa8907))) (q (q (w 0x594245c0d102f1 0x124e0e581f6891f 0x53e0ac855b029e 0x59c0acc01502e9) (w 0x4cc08981118222 0x13fc0fc81f30236 0x13ee1d083cc83f3 0x3720fcc1b903f1)) (q (w 0x5d40bb80150242 0x4861df83bb071a 0x4460b3811102ed 0x1ea27ec06b011d) (w 0x3e2000c00107ea 0x141203dc0c9018e 0xe7c0b28193010a 0xb4e16982f287eb)))) (q (q (q (w 0xeea27fc1930a3d 0xaf41694505874a 0x14760d781ea85a7 0x139a124c2490775) (w 0x1a41f644e78596 0x14003840c8a87 0x1421345518006 0x13ea2afc4d10006)) (q (w 0x64c0f7456187b2 0x15960c9818a8ac7 0x158a2b3c3f508e1 0xa9c14e4563839a) (w 0x7340fb456984e2 0x15ae153828683ef 0xf1a041c0830a01 0x23a094c1290256))) (q (q (w 0xfac202412b80ce 0x64c0bb425f84be 0x77409f43eb82ca 0x10161ea850a827f) (w 0xd1a280c1e109f5 0x64c0e781f1036e 0x1fc207456d87b6 0x94418c456f810e)) (q (w 0x6e41f5424f849e 0x64c0dc851e84a3 0xffc03483e68ae3 0x12341ef84668ae7) (w 0xe7c042819088cf 0x15de1a881c68aeb 0xf122bcc3410781 0xf7c23c457b8382))))) (q (q (q (q (w 0xf6c269457d87aa 0xde22bec57d08ee 0x884191457f84de 0x13f22c0c35d0666) (w 0x9341e044fd806e 0x15922c1c2d905ea 0x640fe456582ca 0x161e03684068b0b)) (q (w 0xa7c15082870446 0xe7c03a8271054e 0x224033856a8b13 0x126415d858904e2) (w 0xa9c150456b815e 0x9c4043807f080e 0xb3c24c839f0ad2 0x159e2b380b905e6))) (q (q (w 0xc0038005080d 0x159e2b585668b13 0x139613882a709c9 0x103a2b5c39f0ac9) (w 0x6fc1e2458b80de 0x1d4167829a8b1b 0x154214dc08905e6 0xd44274447588ea)) (q (w 0xf5426d4551837a 0x163e00381fe89b7 0x7d60fa857706fd 0x15de0a181450219) (w 0xc922c8c1c303d1 0x129a2c9c36101e2 0x56c1a345678ace 0xf6c1cc81cf0ada)))) (q (q (q (w 0xc00284688adb 0x7c2256c4ad000e 0x7c22cac1930396 0x15522cbc193039a) (w 0xa840b4806d0a42 0x20e1cf808282d3 0x13c2290c0e301f5 0x2f40fa45558af6)) (q (w 0x7d61ef816304de 0x8ce19982210465 0x97a2ccc3a50771 0xee22cdc2bd057e) (w 0x1676089850d06a2 0x157a2cfc0050b09 0xbca268c4d1000e 0x544089455f8576))) (q (q (w 0x15440e4415b82b6 0x86c111858e8aa3 0x163e13882a08447 0xa22184c3450611) (w 0x5640bb45a180da 0xd3c16584d482b3 0x14e60ee85388b47 0xbd2141c28302f5)) (q (w 0x92c18c424f849e 0x93e127824d849a 0x6220a3c14703d5 0xe5c2c045a581d2) (w 0x15c00680408b03 0x984181400d80aa 0xf741db404185c2 0xc0e1a483b680ab))))))) (q (q (q (q (q (q (w 0x14922d3c02d030d 0x82c2a945a987b2 0x16ae139828a8aa7 0xc3a2b0c3990ac1) (w 0x4f42a345ad860e 0x16be138829e8a8f 0x1422d8c2710509 0x82414240138026)) (q (w 0xb1c1df40518556 0x30e061814e8b67 0x53e1428017050d 0xbca143c0af05ed) (w 0xd941e745b58166 0x87610e83228b6f 0xa22191c0b303cd 0xbb41e742898412))) (q (q (w 0x5240f445b986c6 0xa64015829c8b77 0x16fe014829e8b7b 0x139a2e0c2090619) (w 0xdfa2e1c271054e 0xe404745c582be 0x16661a485988b8f 0x13e22e4c13306f5)) (q (w 0x9541e744f987c2 0x16f40ff45cb84a6 0x173e1c583b68b9b 0x17461bf825506ed) (w 0x98c19c82090455 0xd9c1bb45d38436 0x172e2e5837a8bab 0x6422d8c2090b61)))) (q (q (q (w 0xf7427745d783c2 0xd241ea83b68bb3 0xb1c14245db8742 0x177e076818c8bbb) (w 0x175a2f0c16502f1 0xce428345d78732 0x5da283c26d07ba 0x34c2f045e3832a)) (q (w 0x7342b045e5832a 0xd5c28785d68ac3 0x143e18e831901c6 0x1400180070811) (w 0x52c27545d7893e 0x95c012822689d7 0x13922f3c22b046a 0xe7428a439b8736))) (q (q (w 0x984134800489cb 0x17a62f2842e8a2b 0x10022f5c32d083e 0x4022f6c17700b6) (w 0x1bc24541018232 0x122e153858e8233 0x10ba2c7c1590bd9 0xe407d45ed8672)) (q (w 0x30c20880c70192 0x14e2061c43507c2 0x1b42144539873a 0x100408c84288bdf) (w 0x5940c680eb0bde 0x3c08345ef832a 0x204200410781a2 0x17b40c18107820e))))) (q (q (q (q (w 0x2220c1c05b032a 0x57c21145f1815a 0x344007810b0be2 0x60c0c480290802) (w 0x5942f7807500b6 0x3e03381950bda 0x17b402d8185020d 0x10ba068c00f032a)) (q (w 0x72c281410781a6 0x10d408381750362 0x41e068819502ca 0x23c0a080310215) (w 0x19c2f680ad03d6 0x5d40d581070846 0x40a083c19502ca 0x7740c341838266))) (q (q (w 0x10022f7c0e9030b 0x61c0d480eb00ba 0x3342f7811303ae 0x344083801502e6) (w 0x59421a800f0702 0x10da007c5e9032a 0x4fc20840d184a2 0x5040a4810786ae)) (q (w 0x344211807b0636 0x17ac007841f0192 0x47a09fc39d0862 0x14c1bc822f0616) (w 0xc4109841104de 0x1ec07d831d0292 0x14e20f80c70192 0x17b402980d10845)))) (q (q (q (w 0x4dc09885eb001e 0x10c40b281790272 0x14d2068c13f073a 0x4ec029411f81e2) (w 0x4c402941338266 0x10c40998189026e 0x10bc1288423023e 0x5942a38179086e)) (q (w 0x14e2f6800f01a2 0x10c4099c11f085d 0x3442a38053065a 0x3c20f85ed02ca) (w 0x3460b2853880a7 0xc6c01c8141020d 0x32403a808b00f6 0x10c4196805300ce))) (q (q (w 0x614007841f01a2 0xc4109802e8117 0x1b4200402f863a 0x22c077842900de) (w 0xbc047405380a6 0x32404480750092 0x1b420080ad01de 0x19c0c9842300de)) (q (w 0x3c20f832d00a6 0xd84099402f8852 0xbc024c431073a 0xd2421b402f8bda) (w 0x9bc1bc808b885e 0x5040a483570822 0x346064807b0636 0x3c20f85ed0bd6)))))) (q (q (q (q (q (w 0x14c0c98423005e 0x10a2017c5ed0092 0x1a024c43709c6 0x161410382770a32) (w 0x14e1a4830f061a 0x10bc18385ed0091 0x3c20f832d0862 0x6c4040858e8093)) (q (w 0xbc0b284350326 0x4ce1ee8436820f 0x10e414982d7085a 0x9bc1bc837f06ba) (w 0x41c21180d10862 0x1ec0a085ed00ea 0x32407d80390822 0x3c20f8049018e))) (q (q (w 0x10b416b83c0820f 0xde41ae843906ae 0x3ec01c841104de 0x1ec0a080c70192) (w 0x12421180d10862 0x4cc2f6800f083e 0x5042f6826f06fe 0x3ec01c841100f6)) (q (w 0x107c02480c70192 0x30c21b40d1801e 0xbd42cd82f28187 0xe740548431049e) (w 0xf140df818f03de 0x1ec0a08433084a 0x31c06480fb0072 0x64c007841f0092)))) (q (q (q (w 0x10e401784350362 0x30c21682d707a2 0x3440c983d10872 0x3c20f8049020e) (w 0x21c2c740c38116 0x34608981c50aca 0xaa4079805307c5 0x8cc2c0835f0a7e)) (q (w 0x14e1cf8221060e 0xd5c029831b0861 0x324137837f06f2 0x342029c141086a) (w 0x64c0d884ff01ae 0x17b40b2843500a6 0x10bc1cf8049005e 0x1044061842b0116))) (q (q (w 0x1ec07d80310072 0x3c20f80c70192 0xe54292400f8092 0xb3c1e7402f86ba) (w 0x14e1ca83cc8093 0x23a03dc27502d1 0x824145408b8156 0x30e16b85b48157)) (q (w 0xc12007c00f0841 0x47a063c26d0556 0xf5401740c9873a 0x34615385b0805f) (w 0x174a083c195091d 0x64c230411f854e 0x4ee1ed85508267 0x4fe007806b0a85))))) (q (q (q (q (w 0x3ea0b4c0070b3d 0xdfa073c0e70066 0xc0207dc35102ba 0xe64280418584da) (w 0xe841ec8052831f 0x6c625f858880a7 0xe840e2c3990725 0xd440de83be83df)) (q (w 0x9b415582fc8443 0xc0615d82f68467 0x178a182c2a50bb9 0x2d40a3430b82ca) (w 0x8661fd8218828f 0xa2a1e2c3d7031d 0x90c17943cf871e 0x3c1f2424385ea))) (q (q (w 0xf8e00783ee87af 0xfb21f2c00f07cd 0x3c08643e7801e 0x60078000821b) (w 0x13c21f6c00f0aa9 0x3c2bb43ef801e 0x3e007857287f7 0xe940c680e90225)) (q (w 0x11f2200c381071a 0x12dc0038003000a 0xe7c03f829c8823 0x44081441f84ee) (w 0x65428f40118212 0xb5416883fe8843 0x121c074851687ff 0xe742ef4423830e)))) (q (q (q (w 0x4660ca8118884b 0x127c1a283430b81 0x6221a1c4bf0672 0x5942b2808101ea) (w 0x8661f18218868b 0x7a21cac3950b51 0x9c418244298166 0xb1c138814e860b)) (q (w 0x61c0b2819a829f 0xe1e1c381748857 0x36a216c02d0b7d 0xd641e0442f802a) (w 0x7041e142d985b2 0x1dc03c83e286b3 0x10c615585568787 0xbda0fbc19703ed))) (q (q (w 0x2142954433857e 0x7040864435873e 0x2540f344378386 0x10e60598242812b) (w 0xc6a024c1bf0091 0x16ea096c12d025e 0x9c05040bb8176 0x4be0d78436804f)) (q (w 0xa52171c2e30789 0x8561e183e3042a 0xba1e2c0750be1 0x5403943e383c2) (w 0x48200ac2510ae2 0x14a230c1b907c2 0x64c2ae405383aa 0x127e26f8464891f)))))))) (q (q (q (q (q (q (q (w 0xdfa25bc0ad089d 0x15221bfc3490672 0x3cc19344bf8686 0xe042c6818a89bf) (w 0x7661a181d889e3 0x14061a483390629 0x63a28bc1450a39 0x674279451987aa)) (q (w 0x4741c183470a16 0xd2419c8501061a 0xd1e1a183a10a7a 0x13ce1ee83df08dd) (w 0xc32285c3dd08b1 0xd5406d451d8712 0x25604b809481b7 0x44a04bc3430391))) (q (q (w 0xd0c0e341138686 0x7261a18452838f 0x4ca1aac3430a25 0xd0c2ad41338686) (w 0x14361a1850c88a7 0x121a289c3430a9d 0xd0c00144878686 0x7e61a181f88007)) (q (w 0x1a002c3430009 0xd0c0fa40078686 0x14ae1a1859c83eb 0x4ea0adc34302b5) (w 0xd0c111413b8686 0x13ae1a184ea8447 0x5a228ac3430a29 0xd0c21141698686)))) (q (q (q (w 0xd0e1a184008847 0x113c232805308b9 0x1006001800880a7 0x103a22ec081030d) (w 0x14540018535800e 0x1002134c26904c2 0xc3a200c007000a 0xd3418a4515869a)) (q (w 0x7ca29cc33b019e 0x13aa0f9c1cd0182 0x4ec27b453f8366 0x124a09dc1b907b2) (w 0x13b40d9845309d6 0x13ae0f185b68927 0x2640d444ed8a1a 0x108e211811302d6))) (q (q (w 0x13de00180050a69 0x14d6040807d080d 0x136a1a3c3d5068d 0x422276c3d509da) (w 0x16920b0c161067e 0x55c089454383b2 0x34c210414d829a 0x7740eb81128a8f)) (q (w 0x30429f81f683af 0x55421141f383e6 0x52e0e781f10296 0x55617482ed08e9) (w 0xcd41ae815706ed 0x7de0b2842482af 0x61c040807d0819 0xc2c28680e903ba))))) (q (q (q (q (w 0x3ac22e4107820e 0x7ce1f081f285db 0x3a402e81a90225 0xd0c1768187081a) (w 0x10840ac80cd03ae 0x140a02ec10702ca 0x1740de850d03ae 0x20423e405d80ea)) (q (w 0x3340eb434380fa 0x14721aec50d0842 0x1086181833b0692 0x4600880e10205) (w 0x38c076831b0989 0x4041c340e18682 0x3340ec4101819a 0x33e06785228683))) (q (q (w 0xc9201fc03f02c1 0xd9c1bd416186c2 0x108e1ee8302870f 0x5f40b380cd0225) (w 0xac013416782ee 0xb0c1648400804f 0x354106831482fb 0xe0c18840d5867a)) (q (w 0x1f4040840e884b 0x5ac0b0811288bb 0xe740eb81910722 0xd440e381f082c3) (w 0x124c1d0814a8a3b 0x96427d414b832e 0x482291c3a10796 0x4860dc81f905f6)))) (q (q (q (w 0x25a17dc0b70b8d 0x3c40b0453f86a2 0x147628e83b88a93 0x14fe017853f09d1) (w 0x36e18680db0621 0x83610680d90621 0x56c10385d102d1 0xe24187830d0746)) (q (w 0x81e1a4853d0b32 0x6ec04b83690729 0xe4045409788a6 0x81e19c82068117) (w 0xe640e781df0689 0x7ca0e7c19302ca 0x9b41bf41df832e 0xd1613683f683e7))) (q (q (w 0x460cb80e90021 0x55a1b4c59902b5 0x98c1ba415786a2 0xe561a8811286ff) (w 0xe241d28593077e 0xd7c10e454f8776 0xcbe19785ac843b 0x98613082e105f9)) (q (w 0x63a170c1d70391 0xcc046418f859e 0xbfc29b81d28aa3 0xc4a020c04102fa) (w 0xadc13d417d823a 0x5ac27281a900c6 0x4660b2811880c7 0x7da0a7c2a5029d)))))) (q (q (q (q (q (w 0x66409d416b832a 0x6a61ee81f28277 0x8720e9c39d0b25 0x7ec10c41f38666) (w 0x8660cb849283ef 0x13c2083c251020d 0xf84090421d871a 0x52e1ec814a8243)) (q (w 0x14aa083c195020d 0x78e1d081e303b6 0x94616d82c305f9 0xeec1df83a50729) (w 0xade2f3837484f7 0x138217fc3890779 0x92427443958672 0x1434066851e8493))) (q (q (w 0x234018822e877f 0x124e286816687b3 0x1386222832d0965 0x1396226832d0991) (w 0x62a128c2510361 0x762278c3830722 0x55e1ea802f02ae 0xd5c0c881bf078d)) (q (w 0x1d419383290722 0xe7428882930426 0x204213432785ae 0x143428281128653) (w 0x1c0018202878f 0x60c0c44505800a 0xec41da83c701d2 0x5940698315084a)))) (q (q (q (w 0x60e2a381bd032a 0x221d8c0770111 0x14a004c08100fa 0x149a029c2cf05ae) (w 0xdf21dac2cf0ac2 0x58c229836186c2 0x7b41b0416383ea 0x31c199854f08a6)) (q (w 0xf84163839d04da 0x7d61f184a283db 0xd861ce83330a9d 0xb821bec2d70439) (w 0x104c03a826f01f6 0x3ee19982fb0112 0x30c179818f0899 0xe8424184d4831f))) (q (q (w 0xeec09183b68907 0x120c22684d586fa 0x1d4170818f0576 0x7940cd80fb0112) (w 0x58e199816281f7 0x734017841d04de 0x96c0b18412805f 0xbec01782d705ea)) (q (w 0x114a017c0fb089e 0xccc1b081bb0a92 0xbcc0b1c0750576 0xbc21e83b50112) (w 0xbe05780fb051a 0x3ee23580c303e9 0xb3c0c580930145 0x24e04482f300ea))))) (q (q (q (q (w 0xf4c06f832101b5 0x494268800302d2 0x29c026804f008e 0x24c2788187018a) (w 0x22403a839d05e2 0x1192026c2f3059e 0x1340e4404f83c2 0xb2c16282d7009e)) (q (w 0xeb41d780fb05e6 0x1d40cd82bb0766 0xdf424f404d8112 0xcbc22d404f871a) (w 0x13c1a883bd023a 0x1d4017804d05c2 0xbc1ef819b0112 0x50c2c8402f815e))) (q (q (w 0xf741ea84ba809b 0x2fc2858040809f 0xaac04780390826 0xbc22a843b08b2) (w 0xb242eb4093896e 0x94c02b40a38586 0x1162023c047014a 0xaac020402f805e)) (q (w 0x115401780c107c2 0xd140b0402f8126 0x26c119404181da 0xfa40b04057818e) (w 0xb5c17a825b07ee 0x3b422c84650172 0x1192049c44f02ae 0xf54053c459064e)))) (q (q (q (w 0x24e017809301da 0x113c1e283dd0081 0x432020c093005e 0x102049c1ad035e) (w 0x52a020c02f066e 0x3b405340c7812e 0x10419b80c703be 0xe2c02a402f805e)) (q (w 0x10c2020c34f09ce 0x1c0fe40a78716 0x31e108820f000a 0x36e19a80ed064d) (w 0x154091805702c1 0x3b419a80a70a9e 0x8ca02bc2c7073a 0xd4402a40a7859e))) (q (q (w 0xa4c03a82e1043a 0x19c02b819b014e 0x15622a82c7005e 0x1d415d84d505c1) (w 0x36c0cd82930186 0x113c02a845905ae 0x15e03c855080ab 0xb8409f8115086d)) (q (w 0x30c03a8079012a 0xbc06d819b0526 0x142c16b845108be 0xa4a017c44f00aa) (w 0x7b422a405585ae 0xbcc0b18292812b 0x79402983df015e 0xbc04a8459062e))))))) (q (q (q (q (q (q (w 0x14e0e083fa805f 0xbe01783e308c9 0x25616282cb0801 0xdea04bc0970a7d) (w 0x292053c41d04ce 0x114023809f056a 0x57c0cc81f0808f 0x44c17484ea813f)) (q (w 0x6e40dd81b30802 0x73a06dc1d50b72 0x74416284010276 0x168c04b85b901b6) (w 0x3340ba409783aa 0xa0c18940db8332 0x71c1c680da81bf 0x57c0cc809f0a3a))) (q (q (w 0xda406e409f8372 0x76c2dc40ed8236 0x3b207dc52b08ea 0x15c40b2859702b2) (w 0x3b60dc809f0326 0x1410080710515 0xd4c06380070006 0x10841d180c680e3)) (q (w 0x10bc14541158606 0x56c1c3411b8626 0x106208ec1b308a6 0x5040a4837b04ce) (w 0x4ee229827a824b 0x50e16282cb0821 0x33c0a685d50225 0xcec1a48389074a)))) (q (q (q (w 0xb1c1558260819f 0x33e06781148297 0x17720abc0e908a5 0xb1c06380710b9e) (w 0x58611083c680e3 0x13b208ec2650239 0x16e40d882c505d2 0x11920b1c45b03c6)) (q (w 0x320b4c47901da 0x43e087800d82a6 0x113a035c06b0785 0x13b20b4c169012e) (w 0x5d62d184dd02aa 0xb140aa84eb01f5 0x25c2d183a102ea 0x1ae03582fa812f))) (q (q (w 0x3ee23880ed08b5 0x24a076c0ed08b1 0x52405d81eb025a 0x2ee05983fd04be) (w 0x97c1f781af028d 0x51e2d18162825b 0x90c16985830259 0x4b616b857b05ea)) (q (w 0x121425e8161024e 0xb5c2af845b0166 0x3ec05981470986 0x35c08940fb8962) (w 0x16641b485710b2a 0x5a404b84790372 0x96c19c8374812f 0xd5c05782f5024f))))) (q (q (q (q (w 0x25c16b83490782 0x5041bd409781f6 0x51e17a81eb04b6 0x5562a081730515) (w 0x7ac0a08149014d 0x2cc0aa80c706ce 0xd24223846502c2 0xc0c1d1838b0bb6)) (q (w 0x51a053c4ef0356 0xd241e083570166 0x29c16b84ef0356 0x5040df85ca814f) (w 0x10041b181eb03ce 0x58e0d5834908ca 0xd940f38049028d 0x6ac1a484d10a1a))) (q (q (w 0x51e1b3850c8093 0x7ac0a0851b06f5 0xd240b18049028e 0x6ac16582c50576) (w 0x49c17b4049814e 0x37c06b811306ce 0xe241c684d108ca 0x12429e859909d2)) (q (w 0xb1415d83490166 0xaec06180a70596 0x12607d8097014e 0x54c089409781da) (w 0xd9c092852e814f 0x11642868155018e 0xd24181838b0746 0x25c237844501f6)))) (q (q (q (w 0xdfa076c1ab0092 0x99c08741278656 0x7ac05480b10832 0x14341b381250096) (w 0x3b4165814308b2 0x111407d83490356 0x3b6024809708de 0x43e270835f024d)) (q (w 0x49e0df83430321 0x2c420c82670019 0x12c09381e90152 0xd9c09280f901c6) (w 0x32c06c80d70226 0x50c087845901be 0xe041c4838d0596 0x3b429e859909de))) (q (q (w 0x124222809708de 0xa42006c0fb0692 0x160c1fe404983f6 0x51421b824305a6) (w 0x12e16b81eb03ce 0xbc400683df0879 0x7ac0978428812f 0x4a421440b18166)) (q (w 0x1134293812d0386 0x112421f828d07aa 0xbc400680df8166 0x1ac12f4097812e) (w 0xbd42c1823700aa 0xb5c05782d30486 0xf7c233857d08e6 0x15604b82f1001a)))))) (q (q (q (q (q (w 0xfb2035c579099d 0x160c0d7804d05a6 0x3b605982d70096 0x121425e8055012e) (w 0xbc400683d50986 0x43e16b843881f7 0x341ea84c301f6 0x7da07dc05505e2)) (q (w 0x2340348033042a 0x13f41e182950112 0xd6a092c2370067 0xaf417940e581ca) (w 0x93c05d412785a2 0xc3407683070992 0xd2419c80df00d6 0x90c024820907aa))) (q (q (w 0x3ec178800d05ea 0x49205dc055024e 0xa3c1ec412585aa 0x39418e412f8426) (w 0xcc205812f0632 0x49415f82f704b6 0x133c18683070992 0xd2419c80df0922)) (q (w 0xb5416b812707aa 0xbc400680bb0412 0x154059805501f6 0x131408780ec8067) (w 0xc3418384e50912 0x25c196832b0412 0x341ea803300aa 0xce07d834905e2)))) (q (q (q (w 0x171202ac0050401 0xc0408a409787be 0x25c1bb825b04aa 0xd2419d83df02be) (w 0x92c15e800e812f 0xbd41798243052e 0xffc12e8432801f 0xf5c1f9803b001e)) (q (w 0x2e005806907ca 0x42007c3df013d 0x57c19f813b07ee 0x1432008c09707be) (w 0x5940ca81bd0a86 0xaec008403b8732 0xcc17a82f304b6 0xc02a4011889e))) (q (q (w 0x67c174839300ab 0xf2c29183650226 0xc8c29481bf09f6 0x176c24181ab0612) (w 0xbc1ea85a309b6 0xbcc15d83990742 0x74005402f8022 0x1240468089052e)) (q (w 0xff409480b08017 0x90c0248127025a 0xbc03584650b06 0x146423240118022) (w 0x4600882d7059e 0xeec13f830903dd 0x59401d81770a8e 0x761d083d5032a))))) (q (q (q (q (w 0x65409a83bf0a25 0x3dc00580750732 0x147a017c0330022 0x6540b281890682) (w 0xbc070803b0732 0x172017c0110066 0x440078293032a 0x140c28640498066)) (q (w 0x6540d58323037e 0x3ac2a3840680bb 0xc41b683710212 0x12fc04783bb077a) (w 0x147c033806d019a 0x65408c805d0616 0x2c15d807500d3 0xbc024806b05e6))) (q (q (w 0x2e008803301ee 0x41c120806d084d 0x7600e84790232 0x19c06683e9090d) (w 0x59401d830b0a3e 0xcc008802f832a 0x12603e83288077 0x33411d81d705d9)) (q (w 0xc2c28f84d100da 0x1a402e82c50596 0xec0ca81190092 0xcc00582d7003a) (w 0x5aa00ec3170022 0xb5c01784c90092 0x4401981190016 0x1402005c0af003a)))) (q (q (q (w 0x3c22d40118412 0x81a007c03308e2 0xf7c0e3818902ae 0xe0c1c8844f032e) (w 0x82429c8183061a 0xcac019800f0692 0x2742a6400f8016 0x1f403284930a06)) (q (w 0x760b2819500da 0xbb401e810103ad 0xfc062801d080e 0x761c28119032a) (w 0x3a407585870925 0x632017c119032a 0x654017801d0a6a 0xbc422d81650232))) (q (q (w 0x3e00781e50066 0xe0c27880ff0321 0xc340eb80090722 0x82406a85390a02) (w 0x3c1a4800b0656 0x3a408140098066 0x151c0da850d029a 0x3c004819501a6)) (q (w 0x26005832b0066 0x79c0f5813f00a5 0xf9a005c0ad011e 0xfec007c13f0762) (w 0x2b40f381eb0382 0x12c40658010803b 0x24a008c00901ce 0x13f4026801d001e))))))))) (q (q (q (q (q (q (q (w 0x13cc0278011015a 0x12cc006844509c2 0x360048481096a 0xada007c17d0235) (w 0x461a482090672 0x7615582c70081 0x74017c26104a1 0xf74155826d0022)) (q (w 0x36146800d058e 0x8aa008c13f0125 0x124a019c235004a 0xd0c23e850300da) (w 0xee0ca811905da 0xee01d81dd06b9 0xba01ec0090961 0xb1c155801d04da))) (q (q (w 0x108a00ec03d07ba 0xbe1ee82c7019e 0xbc004803b08b1 0x232004c00d003a) (w 0x2e056800b00f2 0x24183833109c5 0x1bc2a24009803a 0x9c41528298801b)) (q (w 0x1fc0438402803b 0xbc111829e805f 0x122c2e182a7058a 0x12f4138839f01a2) (w 0x117c25584cb093a 0xb0c13682fc805f 0x11ac004846c8077 0xec1558494807b)))) (q (q (q (w 0x1060048454807f 0xe1415c4049807e 0x3a428181890132 0x13e0ca816503ae) (w 0x14340de80390882 0x10541d182c30776 0x1102029c009017e 0xb8c02784a30016)) (q (w 0x12740de81ab00a6 0xeec004850d08f6 0xf40c283a30586 0xe8c161804909f2) (w 0x2e01d82a9007e 0x64200dc01b011d 0xb6c005403b805a 0x64c0fc400b87c2))) (q (q (w 0xfe020803d8432 0xd2408e404987c2 0x12405183e10a7a 0x241f080490606) (w 0xe940ad81a88093 0x3041f0803f0092 0x71c1b481f0807f 0x15c40dc83e101ae)) (q (w 0x107c00a40498326 0x48416382f9092a 0x64c024803d08c2 0xa6200ac03f07c2) (w 0x14cc0fe403d8436 0x53c2e180830446 0x2c13882a5060a 0xfc00a849908ae))))) (q (q (q (q (w 0x13e00a84548093 0xb7400e841f0b99 0x9c4152814f00e2 0xf840a5401d873e) (w 0xe241c5800e80a7 0x12b41a983b70b66 0xb1c00e8053018e 0xf8400a8049009e)) (q (w 0x2e0ef803f0016 0x3e16e82a90079 0x56043807f03f9 0x125a00ec0b5034d) (w 0x13340b3403d8012 0x10422b403f8332 0xe841ea853c8083 0x13e0b281c48093))) (q (q (w 0x64c1e880290a75 0x9d42d0402982ca 0x88c10d800280a7 0x15a4173829f00bb) (w 0x19604282710b86 0x1a60a8845306d1 0x1a2035c14106f1 0x47c04a406987be)) (q (w 0x10622a804101a2 0x116a037c3970809 0xbac03740418082 0x104231406f86c6) (w 0x1c61ea85a28083 0x1d610580150735 0x1e61ce822509bd 0xcc418380d70a29)))) (q (q (q (w 0x44c13c850880ff 0xe740f981d309ee 0x5dc0c083f0811b 0xd2c046409382ca) (w 0x1e4106840f02ca 0x23603f8331060e 0x3c4064813d0321 0x15640034095873a)) (q (w 0xc1c23f809784ae 0x5fc0bb409984f2 0x1a04ec165033a 0xc44187824703e6) (w 0x18c2a5816f013f 0x9d41c58307073a 0x18613c806104ee 0x18404e80990649))) (q (q (w 0x17e183839d00be 0xeac23f80970649 0xc1c0b2805f0726 0x5c404f4061873a) (w 0x184049805b0a96 0x6940d083ab0346 0xc1c1ce805f0726 0x1fc089405f82ca)) (q (w 0x1452030c05f01e2 0x2540c6811302e2 0x18402f816500b6 0x5ea02dc39d060e) (w 0x18606b830f0246 0x184089807d0129 0x594183805f00b6 0x1024183807880b7)))))) (q (q (q (q (q (w 0x16e183820d00b6 0x82418683490119 0x16e198830700b6 0x71c26680d709fd) (w 0x186063830c80bf 0xc3a031c42b0321 0x10d203cc3490672 0x6dc06d407f85be)) (q (w 0x17e0e5805e811b 0x24e25480090935 0x14613982c100a1 0x61a04ac0b70835) (w 0xba41e6409788ba 0x16c2314099874e 0x112c19684c70982 0x27e26684fe813b))) (q (q (w 0x143a051c15d014d 0x4440ad40a78732 0x1a60af81b900d2 0x162a058c4cd0081) (w 0x664266803f09ea 0x2340e38096807f 0x240cc81650232 0x3a4075803e811b)) (q (w 0x8b201fc009011a 0x236155805104d2 0xb4c121824d04bd 0x2bc047803905ea) (w 0x154c04684b905ae 0x27424684cb01ae 0xfac033809f0896 0x8c016802909a6)))) (q (q (q (w 0x56420780f3098e 0x64c26684f502ca 0x136417d841a8053 0x37408b8563017a) (w 0x27c22581e50052 0x5940ac83eb00ce 0x123a014c193099a 0x564014808d88ba)) (q (w 0xa60b28193099a 0x64c260800d0119 0x2f4009408d82ca 0x11a04bc45d0027) (w 0x106c03d80bd0556 0x103c22e844b0072 0x11e01881cb0326 0xe402380130835))) (q (q (w 0x112c06585210062 0x4c409b80ef013a 0x11e036858a8027 0x4dc009809707a1) (w 0xe420d80310262 0x11c0bc80cb0a42 0x64c04e816501de 0xa34014808d0896)) (q (w 0x6429884b88027 0x11c00681790ace 0x12bc0b280870ade 0x10b415284b8801b) (w 0xd5402f80470ace 0xe7c006856b031a 0x59400984af04e2 0xfe410b400d8326))))) (q (q (q (q (w 0x6610f822a8027 0x102014c2a700c9 0x15b4020405f8266 0x128401f800c80cb) (w 0x3602083f5095e 0xf7c0dc80690b2d 0x360208193001a 0xa201ec03d0949)) (q (w 0x159c0204029873e 0x9e0138226807f 0x1a61b285c90795 0x1b608281710211) (w 0x10203dc17b0081 0x654020408782e2 0x25e0b28040811b 0x10204fc1b50081))) (q (q (w 0x35c02040b581a6 0x2f606c80408177 0x102060c1730081 0xf4402040c5837a) (w 0x3262868040818f 0x102066c1350081 0x122c02040cf8542 0x34e2f2804081a3)) (q (w 0x10206ac5e10081 0x83402040d78a8e 0x36e0b0804081b3 0x102027c04f0081) (w 0x16c020405380a6 0x11e023804080b7 0x11a2020c06d0081 0x12a036c08100fa)))) (q (q (q (w 0xb941e4404b8166 0xc5203ec397074e 0x9a059c33d016a 0x182013c2f70152) (w 0x18616685050692 0x6600282630031 0x8ac142826d00c1 0x7fc11c823b0402)) (q (w 0x37610480530672 0x6600c826b0065 0x33e06c838f019d 0x33c104801901b9) (w 0x22c22240198672 0x96c013808b8832 0xa240338051047a 0xcc13782b10576))) (q (q (w 0x8fc1c185bd060e 0xab40298339019e 0x641398209050a 0x2cc1b98040804f) (w 0xcc012802d004e 0xa2402980cf047e 0x82419c801904e6 0x23c05480a0804b)) (q (w 0xa1415682b100ce 0x8401882730512 0x8fc0128231003e 0x14c19c80cf0032) (w 0xa1c045401f8412 0x9bc00f82ef016a 0x19c15d803304b6 0x9cc11f8289050a))))))) (q (q (q (q (q (q (w 0x14c067801900a2 0x112a00cc3390412 0x9ac27b401f8b8e 0x7c20d402584c6) (w 0x2bc01285ab00ce 0x96c10482870576 0x4ac055401f84de 0xe3c01c82c5016e)) (q (w 0xc3422184ad082e 0x82400f83490012 0x9bc00c82a70672 0x18200fc26304d6) (w 0x2dc20b4025858a 0x2ca013c0950012 0x2ca016c2090692 0x24408985b706de))) (q (q (w 0x134c1d381d90572 0xb425784f705ae 0xbdc17a82bb059e 0x14e4131826b04b6) (w 0x9bc0138209003e 0x15200fc019054e 0x12e2013c27504e6 0x7c016c2a7007a)) (q (w 0xaac1358263004e 0xaac016401f8032 0xdac1d440278032 0x840c8402d8132) (w 0xea010c22f0046 0x2ec18a40238056 0x964012402b869a 0xd1c1ea85db06ea)))) (q (q (q (w 0xce4104834900e2 0xb32012c0190556 0x30c23b4033855e 0xee26982bb095e) (w 0xc6c07c835700d5 0x1b40eb806301c6 0x2f42218383065a 0x24049830d0196)) (q (w 0x34c01d83490a02 0x7c153805b001a 0xac00c8281004e 0x13a01dc2090672) (w 0x6413e82ab0066 0xd2c00f803b004a 0xe2401682cc8067 0x7641cc82ab0066))) (q (q (w 0xec00f80250056 0xd2c10483390032 0xb3c09780a6805b 0x131c05c82f308ba) (w 0xc5405e809d08ee 0x76415d84af005a 0x16c10483390056 0x3414080d3054e)) (q (w 0x7c01d8025004e 0x8c01040198032 0x9d410081d70043 0xf3c05580d9070a) (w 0xce40158019003e 0x8ba011c0970412 0x109401880870b4e 0x75c0408021011e))))) (q (q (q (q (w 0x82419c802b003e 0x9c0578067012e 0x7e01180470046 0x140418680c105fd) (w 0x6419c82090692 0x112a00cc01f0046 0xa4225401f8012 0x7e220801f0886)) (q (w 0x42c00f402181ae 0x9605a801e8047 0xfa013c3a10491 0x11f40fe8203072a) (w 0x103c004840f0016 0xa6004840e8017 0xa1403382bb0535 0x80405c81ff0a5a))) (q (q (w 0x2c206830508fa 0xa4234840f03fa 0x2e0148469054e 0x7a014c33f003d) (w 0xcec00f402b82be 0xce046801e805b 0x7a01dc0e9003d 0x3dc07a401f8206)) (q (w 0x8ec11f85d6807b 0x1022005c2390016 0x8a414e404180fe 0xb7c24a40478546) (w 0xf6021803c809f 0x10e068805308f9 0x5b402e82b30725 0x11c23e85af0612)))) (q (q (q (w 0x82c102801500ea 0x10c1388083073e 0x5613880830032 0x1a2021c02501a9) (w 0x9c1db80c9048a 0x102013c3a1069e 0xb0c0018005000e 0xc00540418592)) (q (w 0xf2001c007000a 0xc40114005808a 0x19c0f5808f0282 0x9401080430356) (w 0x1e05680290066 0xf54013807d0005 0xd94064400380de 0xe1cb80490006))) (q (q (w 0x36a005c5190941 0x14941b280ad0abe 0xe6425083d503c2 0x2e24b800b059e) (w 0x2e00582e30941 0x19402f809b018d 0x2e005846b07b6 0x160c080050149)) (q (w 0x222011c03507cd 0x75c2ba401b8036 0x6c03b8022804f 0x128a011c089011e) (w 0x27c2cc400b8016 0xa9c03f80148053 0x2c401d801e802b 0x64235802d0056)))))) (q (q (q (q (w 0x1c0108033004a 0x5c02c8072800f 0x6c01b85010002 0x1ec033808f0112) (w 0x1c23d828d012e 0x4c1fd40018032 0xd5c1ac831f05b2 0x1054137833906f2)) (q (w 0x38c07c81410292 0x32c05d80e7004e 0xcb4146802f012e 0x16c00c849b000e) (w 0x105419c857e8027 0x7401381310272 0x40d580c50192 0x2b404b84970026))) (q (q (w 0x6400380030946 0x1041c5800e8003 0xf741cf85d90772 0x2fc00240038002) (w 0x2140138415019a 0x79c0df804f003a 0xc0d580c50192 0x2b400380970002)) (q (w 0x135c02d839f051a 0x1252000c0190942 0x1052000c0010032 0x50405180fd0072) (w 0xd5c03c83790196 0xef41e08389074a 0xe19c80070032 0x96c00181ab0095)))) (q (q (q (w 0xb5c06182f50576 0xcb4056847b093a 0x1c02d80190936 0x43400880228007) (w 0x145c1ac81eb082a 0xa41ab81410146 0x125c1ee85070352 0x127425084d70006)) (q (w 0x15c005804d08f6 0x1c05680010032 0x400c846a8003 0xe01f8001801a) (w 0xc24b80150949 0x400484c08007 0xc002c0010932 0xc03f84988007))) (w 0x28001094e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2653411 : (runProg 5 (evenMask 217) (s2653411,get4 s2653411 0) p2653411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h44 h58 h60 h64 h76 h79 h81 h91 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2653411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u65 Z1703 65) 101),Z3668,(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 (R u79 Z555 79) 91),Z2156,Z4085,(R u91 (R u79 Z555 79) 91)⟩,⟨Z1036,Z2485,Z1036,Z1036⟩,⟨(R u91 Z1375 91),(R u121 Z2935 121),(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩,⟨⟨(R u65 Z116 65),(R u100 Z1799 100),(R Z3983 u26 26),(R u65 Z116 65)⟩,⟨(R u79 Z772 79),Z2221,(R (R Z4122 u42 42) u62 62),(R u79 Z772 79)⟩,⟨(R u85 Z1109 85),Z2627,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u85 Z1482 85),(R u121 Z3132 121),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u101 (R Z1904 u69 69) 101),(R Z4023 u42 42),(R (R Z298 u69 69) u78 78)⟩,⟨(R u79 Z813 79),Z2356,(R (R Z4146 u50 50) u62 62),(R u79 Z813 79)⟩,⟨Z1182,(R u37 (R u21 Z2716 21) 37),Z1182,Z1182⟩,⟨Z1557,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1557,Z1557⟩⟩,⟨⟨(R u65 Z447 65),(R u100 Z2042 100),(R Z4045 u26 26),(R u65 Z447 65)⟩,⟨(R Z934 u81 81),(R u79 Z2417 79),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u120 Z1227 120),(R u120 Z2839 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z3306,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u100 Z1752 100),Z3823,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z2167 u122 122),Z4089,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z1040,(R Z2537 u81 81),Z1040,Z1040⟩,⟨(R u91 Z1389 91),(R u121 Z2939 121),(R u91 Z1389 91),(R u91 Z1389 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u100 Z1846 100),(R Z3995 u42 42),(R u65 Z128 65)⟩,⟨Z777,(R u100 Z2254 100),Z4126,Z777⟩,⟨(R u21 Z1131 21),Z2645,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1496,(R u121 Z3144 121),Z1496,Z1496⟩⟩,⟨⟨(R u79 Z343 79),(R u101 Z1939 101),Z4028,(R u79 Z343 79)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2369,Z4153,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1199,(R u120 Z2790 120),Z1199,Z1199⟩,⟨Z1583,Z3258,Z1583,Z1583⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u100 Z2048 100),Z4066,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u91 Z967 91),(R u79 Z2424 79),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z1271 121),Z2850,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3322,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1758,Z3898,(R u65 Z64 65)⟩,⟨(R u79 Z660 79),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z4101,(R u79 Z660 79)⟩,⟨(R u85 Z1062 85),(R Z2591 u122 122),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u91 Z1393 91),(R u121 Z2943 121),(R u91 Z1393 91),(R u91 Z1393 91)⟩⟩,⟨⟨Z141,(R u100 Z1868 100),Z4003,Z141⟩,⟨(R u14 Z791 14),(R u101 Z2311 101),(R Z4133 u50 50),(R u14 Z791 14)⟩,⟨(R u85 Z1156 85),(R u100 Z2676 100),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1527,Z3199,Z1527,Z1527⟩⟩,⟨⟨Z400,(R u37 Z1972 37),(R Z4036 u26 26),Z400⟩,⟨Z923,Z2383,Z4161,Z923⟩,⟨(R u120 Z1217 120),(R u120 Z2794 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u79 Z1587 79),Z3262,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R u121 Z2093 121),(R Z4071 u50 50),(R (R Z506 u76 76) u78 78)⟩,⟨(R u91 Z980 91),Z2435,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1328,(R u120 Z2900 120),Z1328,Z1328⟩,⟨Z1654,Z3328,Z1654,Z1654⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1788 u36 36),Z3909,(R u65 Z71 65)⟩,⟨(R u79 Z751 79),Z2217,(R (R Z4116 u42 42) u50 50),(R u79 Z751 79)⟩,⟨(R u85 Z1104 85),(R (R (R Z2615 u49 49) u59 59) u179 179),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1431,(R u121 (R u91 Z3038 91) 121),Z1431,Z1431⟩⟩,⟨⟨(R u12 Z158 12),(R u101 Z1890 101),Z4015,(R u12 Z158 12)⟩,⟨(R u12 Z796 12),Z2325,(R Z4139 u62 62),(R u12 Z796 12)⟩,⟨(R u85 Z1168 85),(R u120 (R u100 Z2685 100) 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1539,(R Z3206 u122 122),Z1539,Z1539⟩⟩,⟨⟨Z406,(R u101 Z1998 101),(R Z4041 u26 26),Z406⟩,⟨Z929,Z2390,Z929,Z929⟩,⟨Z1222,Z2823,Z1222,Z1222⟩,⟨(R u91 Z1592 91),Z3294,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R u12 Z521 12),(R u121 Z2109 121),Z4078,(R u12 Z521 12)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2465,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R Z1338 u122 122),(R u120 Z2908 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z1658,Z3649,Z1658,Z1658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1704 65) 101),Z3670,(R u65 Z23 65)⟩,⟨(R u79 Z556 79),Z2161,Z4086,(R u79 Z556 79)⟩,⟨Z1037,Z2486,Z1037,Z1037⟩,⟨(R u91 Z1384 91),(R u121 Z2936 121),(R u91 Z1384 91),(R u91 Z1384 91)⟩⟩,⟨⟨(R u65 Z117 65),(R u100 Z1800 100),Z3987,(R u65 Z117 65)⟩,⟨(R u79 Z773 79),Z2222,(R Z4123 u42 42),(R u79 Z773 79)⟩,⟨(R u85 Z1111 85),Z2641,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u85 Z1488 85),(R u121 Z3137 121),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1907 37),Z4024,(R u79 Z331 79)⟩,⟨Z823,Z2358,(R Z4147 u50 50),Z823⟩,⟨Z1187,(R u101 (R u85 Z2736 85) 101),Z1187,Z1187⟩,⟨Z1562,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z1562,Z1562⟩⟩,⟨⟨(R u65 Z450 65),(R u120 (R u100 Z2043 100) 120),(R (R Z4048 u26 26) u62 62),(R u65 Z450 65)⟩,⟨Z936,(R u79 Z2418 79),Z936,Z936⟩,⟨(R u120 Z1228 120),(R u120 Z2840 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u79 Z1599 79),(R Z3313 u124 124),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u100 Z1753 100),Z3825,(R u1 Z37 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z2168 u122 122),Z4093,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1041,Z2586,Z1041,Z1041⟩,⟨(R u91 Z1390 91),(R u121 Z2940 121),(R u91 Z1390 91),(R u91 Z1390 91)⟩⟩,⟨⟨(R u65 Z129 65),(R u100 Z1865 100),Z3997,(R u65 Z129 65)⟩,⟨(R u14 (R u12 Z788 12) 14),(R u100 Z2260 100),Z4127,(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 Z1133 21),Z2647,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1500,(R u121 Z3150 121),Z1500,Z1500⟩⟩,⟨⟨(R u79 Z346 79),(R u37 Z1959 37),(R Z4032 u62 62),(R u79 Z346 79)⟩,⟨Z883,Z2372,(R Z4158 u62 62),Z883⟩,⟨Z1213,(R u120 Z2791 120),Z1213,Z1213⟩,⟨(R u91 Z1584 91),Z3259,(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R u120 (R u100 Z2049 100) 120),(R Z4068 u42 42),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u91 Z970 91),Z2425,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u120 Z2887 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3323,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1765,(R Z3901 u26 26),(R u65 Z67 65)⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4102,(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2592 u122 122),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u91 Z1421 91),(R (R u121 Z2945 121) u122 122),(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨(R u12 Z149 12),(R u100 Z1869 100),Z4005,(R u12 Z149 12)⟩,⟨(R u14 Z793 14),(R u101 Z2316 101),Z4134,(R u14 Z793 14)⟩,⟨(R u85 Z1157 85),(R u120 (R u100 Z2679 100) 120),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1530,Z3200,Z1530,Z1530⟩⟩,⟨⟨Z402,(R u101 Z1986 101),(R Z4037 u26 26),Z402⟩,⟨Z924,Z2385,(R Z4167 u62 62),Z924⟩,⟨(R u120 Z1218 120),Z2796,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1588,Z3263,Z1588,Z1588⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R u121 Z2096 121),Z4073,(R (R Z507 u76 76) u78 78)⟩,⟨(R u91 Z982 91),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1331,(R u120 Z2901 120),Z1331,Z1331⟩,⟨Z1655,Z3352,Z1655,Z1655⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u100 Z1796 100),(R Z3916 u62 62),(R u1 Z90 1)⟩,⟨(R u79 Z757 79),Z2218,(R Z4117 u42 42),(R u79 Z757 79)⟩,⟨(R u85 Z1106 85),(R (R (R Z2616 u49 49) u59 59) u179 179),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R Z1446 u76 76) u124 124),(R u121 Z3039 121),(R (R Z1446 u76 76) u124 124),(R (R Z1446 u76 76) u124 124)⟩⟩,⟨⟨(R Z164 u36 36),(R u101 Z1894 101),(R Z4017 u26 26),(R Z164 u36 36)⟩,⟨Z797,Z2329,Z4140,Z797⟩,⟨(R u85 Z1169 85),(R u120 Z2686 120),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1541,(R Z3207 u122 122),Z1541,Z1541⟩⟩,⟨⟨(R u65 Z434 65),Z2011,(R (R Z4042 u26 26) u50 50),(R u65 Z434 65)⟩,⟨(R Z930 u81 81),(R u79 Z2412 79),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u120 Z1223 120),(R Z2830 u56 56),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u79 Z1595 79),(R u120 Z3299 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z2112,(R Z4081 u42 42),(R (R Z538 u15 15) u27 27)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2474,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R Z1339 u122 122),(R u120 Z2909 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3651,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u100 Z1749 100),Z3689,(R u65 Z27 65)⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z2164 u122 122),(R Z4087 u50 50),(R u91 (R u79 Z557 79) 91)⟩,⟨Z1038,Z2487,Z1038,Z1038⟩,⟨(R u91 Z1387 91),(R u121 Z2937 121),(R u91 Z1387 91),(R u91 Z1387 91)⟩⟩,⟨⟨(R u65 Z118 65),(R u100 Z1801 100),Z3989,(R u65 Z118 65)⟩,⟨(R u79 Z775 79),Z2250,Z4124,(R u79 Z775 79)⟩,⟨Z1128,Z2642,Z1128,Z1128⟩,⟨(R u85 Z1490 85),(R u121 Z3138 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1933 101),Z4025,(R u79 Z334 79)⟩,⟨(R (R Z829 u76 76) u78 78),Z2361,Z4148,(R (R Z829 u76 76) u78 78)⟩,⟨Z1193,(R u101 (R u85 Z2745 85) 101),Z1193,Z1193⟩,⟨(R u91 Z1580 91),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨Z455,(R u120 Z2045 120),(R Z4049 u26 26),Z455⟩,⟨Z943,Z2420,Z943,Z943⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u120 Z2841 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1606,Z3319,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u100 Z1754 100),Z3866,(R u65 Z62 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2170,(R Z4099 u62 62),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2588 u122 122),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u91 Z1391 91),(R u121 Z2941 121),(R u91 Z1391 91),(R u91 Z1391 91)⟩⟩,⟨⟨(R u65 Z130 65),(R u100 Z1866 100),Z3999,(R u65 Z130 65)⟩,⟨(R u14 (R u12 Z789 12) 14),(R u101 Z2304 101),Z4128,(R u14 (R u12 Z789 12) 14)⟩,⟨(R u21 Z1140 21),(R u60 Z2656 60),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u14 Z1503 14),Z3187,(R u14 Z1503 14),(R u14 Z1503 14)⟩⟩,⟨⟨Z381,(R u37 Z1961 37),Z4033,Z381⟩,⟨Z920,(R Z2379 u78 78),(R Z4159 u62 62),Z920⟩,⟨(R u120 Z1215 120),(R u120 Z2792 120),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u91 (R u79 Z1585 79) 91),Z3260,(R u91 (R u79 Z1585 79) 91),(R u91 (R u79 Z1585 79) 91)⟩⟩,⟨⟨Z495,(R u120 (R u100 Z2054 100) 120),Z4069,Z495⟩,⟨(R u91 Z971 91),(R u79 Z2428 79),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u120 Z2896 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1646,Z3325,Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1785,(R Z3907 u42 42),(R u65 Z69 65)⟩,⟨(R u14 Z684 14),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R Z4114 u42 42),(R u14 Z684 14)⟩,⟨Z1076,(R Z2593 u122 122),Z1076,Z1076⟩,⟨(R u91 Z1422 91),(R u121 Z3036 121),(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨(R u12 Z152 12),(R u100 Z1870 100),Z4006,(R u12 Z152 12)⟩,⟨(R u12 Z794 12),(R u101 Z2317 101),Z4135,(R u12 Z794 12)⟩,⟨(R u85 Z1166 85),(R u120 Z2680 120),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1533,Z3204,Z1533,Z1533⟩⟩,⟨⟨Z403,(R u101 Z1987 101),(R (R Z4039 u26 26) u42 42),Z403⟩,⟨Z925,Z2387,Z925,Z925⟩,⟨Z1219,Z2797,Z1219,Z1219⟩,⟨(R u79 Z1589 79),(R u120 Z3292 120),(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨Z512,(R u121 Z2100 121),Z4074,Z512⟩,⟨(R Z985 u81 81),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1336 u122 122),(R u120 Z2906 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z1656,Z3427,Z1656,Z1656⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u100 Z1797 100),Z3917,(R u1 Z92 1)⟩,⟨(R u79 Z766 79),Z2219,(R Z4118 u42 42),(R u79 Z766 79)⟩,⟨(R u85 Z1107 85),(R (R (R Z2618 u49 49) u59 59) u179 179),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u85 Z1475 85),(R u121 (R u91 Z3040 91) 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u101 Z1895 101),Z4019,(R u100 Z177 100)⟩,⟨(R u79 Z811 79),(R u14 Z2333 14),(R Z4142 u50 50),(R u79 Z811 79)⟩,⟨(R u85 Z1170 85),(R u100 Z2689 100),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1544,(R Z3209 u122 122),Z1544,Z1544⟩⟩,⟨⟨(R u65 Z437 65),Z2026,(R Z4043 u26 26),(R u65 Z437 65)⟩,⟨(R Z932 u81 81),Z2413,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u120 Z1224 120),(R u120 Z2837 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R u120 Z3304 120),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z2144,(R Z4082 u42 42),(R u91 (R u79 Z550 79) 91)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2482,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R Z1340 u122 122),(R u120 Z2910 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3661,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u100 Z1750 100),Z3756,(R u65 Z32 65)⟩,⟨(R u91 Z558 91),(R Z2166 u122 122),(R Z4088 u50 50),(R u91 Z558 91)⟩,⟨Z1039,(R u121 Z2516 121),Z1039,Z1039⟩,⟨(R u91 Z1388 91),(R u121 Z2938 121),(R u91 Z1388 91),(R u91 Z1388 91)⟩⟩,⟨⟨(R u65 Z127 65),Z1817,Z3990,(R u65 Z127 65)⟩,⟨(R u79 Z776 79),(R u100 Z2251 100),(R Z4125 u50 50),(R u79 Z776 79)⟩,⟨Z1129,Z2644,Z1129,Z1129⟩,⟨(R u85 Z1493 85),(R u121 Z3143 121),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1937 101),(R Z4026 u50 50),(R u79 Z335 79)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2367,(R Z4152 u62 62),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1196,(R u101 (R u85 Z2746 85) 101),Z1196,Z1196⟩,⟨(R u79 Z1582 79),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨Z459,(R u120 Z2047 120),Z4065,Z459⟩,⟨Z946,(R u79 Z2421 79),Z946,Z946⟩,⟨(R u121 Z1268 121),(R u120 Z2842 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3321,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1755,Z3868,(R u65 Z63 65)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2188,(R Z4100 u62 62),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),(R Z2589 u122 122),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u91 Z1392 91),(R u121 Z2942 121),(R u91 Z1392 91),(R u91 Z1392 91)⟩⟩,⟨⟨Z139,(R u100 Z1867 100),(R Z4001 u50 50),Z139⟩,⟨(R u14 (R u12 Z790 12) 14),(R u101 Z2310 101),(R Z4131 u62 62),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u21 Z1144 21),(R u120 Z2674 120),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u14 Z1514 14),Z3198,(R u14 Z1514 14),(R u14 Z1514 14)⟩⟩,⟨⟨Z387,(R u37 Z1969 37),(R Z4035 u26 26),Z387⟩,⟨Z922,Z2382,Z4160,Z922⟩,⟨Z1216,(R u120 Z2793 120),Z1216,Z1216⟩,⟨(R u91 Z1586 91),Z3261,(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨Z505,(R u120 (R u100 Z2056 100) 120),Z4070,Z505⟩,⟨(R u91 Z979 91),Z2429,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1325,(R u120 Z2899 120),Z1325,Z1325⟩,⟨Z1653,Z3327,Z1653,Z1653⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1787 u36 36),Z3908,(R u65 Z70 65)⟩,⟨(R u14 Z690 14),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4115 u42 42),(R u14 Z690 14)⟩,⟨(R u85 Z1103 85),Z2594,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u91 Z1425 91),(R u121 Z3037 121),(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨(R u12 Z155 12),(R u37 (R Z1888 u5 5) 37),(R Z4013 u62 62),(R u12 Z155 12)⟩,⟨(R u12 Z795 12),(R u101 Z2320 101),Z4136,(R u12 Z795 12)⟩,⟨(R u85 Z1167 85),(R u100 Z2683 100),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1537,(R Z3205 u122 122),Z1537,Z1537⟩⟩,⟨⟨Z404,(R u101 Z1996 101),(R Z4040 u26 26),Z404⟩,⟨Z927,Z2388,Z927,Z927⟩,⟨(R u120 Z1221 120),Z2806,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z3293,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩⟩,⟨⟨(R u12 Z516 12),(R u121 Z2106 121),(R Z4077 u62 62),(R u12 Z516 12)⟩,⟨Z989,(R (R (R Z2461 u44 44) u64 64) u176 176),Z989,Z989⟩,⟨(R Z1337 u122 122),(R u120 Z2907 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z1657,Z3524,Z1657,Z1657⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u100 Z1798 100),Z3981,(R u65 Z115 65)⟩,⟨(R u79 Z771 79),Z2220,(R Z4119 u42 42),(R u79 Z771 79)⟩,⟨(R u85 Z1108 85),(R (R Z2619 u59 59) u179 179),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u85 Z1478 85),(R u121 (R u91 Z3041 91) 121),(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u101 Z1898 101),Z4020,(R u100 Z186 100)⟩,⟨(R u79 Z812 79),(R u14 Z2344 14),(R Z4143 u50 50),(R u79 Z812 79)⟩,⟨Z1180,(R u120 (R u100 Z2692 100) 120),Z1180,Z1180⟩,⟨Z1553,(R Z3210 u122 122),Z1553,Z1553⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z2034 u36 36) u56 56),(R Z4044 u26 26),(R u65 Z441 65)⟩,⟨(R Z933 u81 81),(R u79 Z2415 79),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u120 Z1226 120),(R u120 Z2838 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u91 Z1597 91),(R u120 Z3305 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R u91 Z554 91),Z2150,Z4084,(R u91 Z554 91)⟩,⟨Z1017,Z2484,Z1017,Z1017⟩,⟨(R u91 Z1372 91),(R u120 Z2911 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3665,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2653411 ok2653411)
