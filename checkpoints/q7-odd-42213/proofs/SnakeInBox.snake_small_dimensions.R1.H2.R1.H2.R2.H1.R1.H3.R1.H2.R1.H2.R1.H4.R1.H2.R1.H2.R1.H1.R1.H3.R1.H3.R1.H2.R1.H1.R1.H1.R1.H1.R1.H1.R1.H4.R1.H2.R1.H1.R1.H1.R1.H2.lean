import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2614024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349643374616) (lf 57349) (lf 57349)) (lf 106113677893777) (lf 1153027620231151792) (lf 15637979301)) (node (node (lf 756688309946753156) (lf 138553901154406) (lf 756688309946753156) (lf 756688309946753156)) (lf 12483674284) (lf 14966972615) (lf 60480119504944)) (node (lf 46732801122309) (lf 864788446778294416) (lf 136903762043093) (lf 1153061709118554302)) (node (lf 10404369013426366930962) (lf 68723839311917) (lf 139103053652125) (lf 3244349))) (node (node (node (lf 9463472261) (lf 1376296) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 56630687883271) (lf 131407277777095)) (node (lf 9961593105863934074886) (lf 15906218125) (lf 123159329751184) (lf 2039929)) (node (lf 117108525670533) (lf 32988906012708) (lf 6241869907) (lf 1157564759124213952)) (node (lf 3394471143134332141580) (lf 106115557138589) (lf 6376087639) (lf 3244363))) (node (node (node (lf 4764852231) (lf 139650057355316) (lf 4764852231) (lf 4764852231)) (lf 127005338443943) (lf 1794255) (lf 15638257833)) (node (lf 7674638256168252850312) (lf 12819226791) (lf 51132995510293) (lf 17114816731)) (node (lf 5838659591) (lf 12752044182) (lf 53332555816989) (lf 3244303)) (node (lf 6375858209) (lf 69823350956079) (lf 1843297) (lf 3342691))) (node (node (node (lf 22541666164743) (lf 117661971955796) (lf 22541666164743) (lf 22541666164743)) (lf 128104984289447) (lf 13758931085) (lf 7449927727)) (node (lf 1220629) (lf 4362477613) (lf 47834259308566) (lf 1153060609606910172)) (node (lf 17593863929864) (lf 12819325083) (lf 105181121517887267174711324) (lf 3326245)) (node (lf 6509830161) (lf 35738356162593) (lf 141302345474265) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 1153027620096835744) (lf 127558517031076)) (node (node (lf 95117487743109) (lf 139654889193596) (lf 95117487743109) (lf 95117487743109)) (lf 7315267629) (lf 14966972559) (lf 1007667)) (node (lf 99516071190675) (lf 1378133375302656018) (lf 136903762043033) (lf 141304359002361)) (node (lf 102265051635858) (lf 68723570810909) (lf 9298167940976408625308) (lf 3350935))) (node (node (node (lf 10000375941) (lf 126455112319016) (lf 10000375941) (lf 10000375941)) (lf 12148088997) (lf 118211393151111) (lf 131407143297191)) (node (lf 113261375774854) (lf 4228259887) (lf 6107603027) (lf 16712007896)) (node (lf 7822122132367603810436) (lf 103915996881045) (lf 4501428942933745877018) (lf 3187075)) (node (lf 103914654638229) (lf 139101174472861) (lf 8523604055) (lf 3178833))) (node (node (node (lf 9597689991) (lf 123158187999296) (lf 9597689991) (lf 9597689991)) (lf 15503581351) (lf 6241787981) (lf 1941613)) (node (lf 1812127763) (lf 16040452239) (lf 50583239688212) (lf 68727731888189)) (node (lf 118207768879239) (lf 4094124083) (lf 53332555767885) (lf 3293461)) (node (lf 423355958903881742) (lf 11732696719620923932718) (lf 53332622934096) (lf 3342701))) (node (node (node (lf 9740061023700435124228) (lf 138552693194836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1044931881915957412) (lf 1695823) (lf 69826438291503)) (node (lf 29139004465171) (lf 4362477585) (lf 122610110881991) (lf 1153060608667254972)) (node (lf 119307817394325) (lf 9224227824150620029082) (lf 139103053766869) (lf 3309863)) (node (lf 53328528777241) (lf 35738289143840) (lf 141302345441441) (lf 123154966773776)))) (node (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (lf 1008911880453062808) (lf 14295867589) (lf 61029942616135)) (node (lf 112710479093893) (lf 3984766962290204639244) (lf 6510223437) (lf 67076786634802)) (node (lf 117110136283283) (lf 1532083) (lf 136904298930329) (lf 141304358969537)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 6510338139) (lf 3293509))) (node (node (node (lf 13221666949) (lf 105565196386356) (lf 13221666949) (lf 13221666949)) (lf 12148056197) (lf 126457663250566) (lf 1071984270166769830)) (node (lf 44532435656713) (lf 3154436111) (lf 14430150867) (lf 8389615707)) (node (lf 7822230220957885309060) (lf 846776247694688404) (lf 16846151899) (lf 3260675)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 123710025162959) (lf 3178845))) (node (node (node (lf 11208351879) (lf 139650862661696) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 5167947789) (lf 16980484301)) (node (lf 10403094675) (lf 26941189333009) (lf 990910679573217476) (lf 563017030879117372)) (node (lf 963853893275631750) (lf 8254906427) (lf 53332555702301) (lf 3326235)) (node (lf 2214830105) (lf 17114341567) (lf 53332488618016) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 136353804124246) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915941000) (lf 6375989319) (lf 140203773255855)) (node (lf 29139004497941) (lf 106114751766697) (lf 118211661586583) (lf 69827176415294)) (node (lf 7969714099905612644488) (lf 68723839311931) (lf 139103322218709) (lf 3244331)) (node (lf 35736342700049) (lf 106115691421873) (lf 9445746397716005126304) (lf 92369177608216)))) (node (node (node (node (lf 4630618117) (lf 138548935098396) (lf 4630618117) (lf 4630618117)) (lf 29140078370853) (lf 116561924366468) (lf 495453140528414790)) (node (lf 918828892453732493) (lf 12684992677) (lf 123709085573265) (lf 1859795)) (node (lf 99516071190661) (lf 33538661834789) (lf 1117015867454570648) (lf 141304224555201)) (node (lf 51129505521685) (lf 103916399665309) (lf 69825498701903) (lf 3293511))) (node (node (node (lf 1006706695) (lf 123157382692916) (lf 1006706695) (lf 1006706695)) (lf 56627600613383) (lf 745551) (lf 7047274537)) (node (lf 6493974569610265067656) (lf 11879702695) (lf 14430134419) (lf 13946306041455445753914)) (node (lf 1677910023) (lf 12819161239) (lf 9224371956933029675162) (lf 3178761)) (node (lf 6375612443) (lf 1564735) (lf 140202699579599) (lf 3162467))) (node (node (node (lf 13356032135) (lf 1884262) (lf 13356032135) (lf 13356032135)) (lf 468400752277372964) (lf 14832771277) (lf 138554371571884)) (node (lf 14161207443) (lf 35737416605737) (lf 990910679573102740) (lf 139105067180221)) (node (lf 18143619751945) (lf 12819341499) (lf 68725718556701) (lf 3195173)) (node (lf 2214797329) (lf 1144019871287689390) (lf 141302345490649) (lf 83572547584016))) (node (node (node (lf 684626317392527492) (lf 136354475212896) (lf 684626317392527492) (lf 684626317392527492)) (lf 163831125229612) (lf 14027448519) (lf 7449747505)) (node (lf 46732801155093) (lf 864788446912544936) (lf 972895731106496662) (lf 140204578824415)) (node (lf 972865490711117960) (lf 35738221977645) (lf 139103322218653) (lf 3227955)) (node (lf 87046201075363972785569808) (lf 141300197744817) (lf 23757373539) (lf 116558433779736))))) (node (node (node (node (node (lf 155653) (lf 138548666662936) (lf 155653) (lf 155653)) (lf 123705863938193) (lf 1153027620231151776) (lf 15906414757)) (node (node (lf 24740957888517) (lf 139653412798566) (lf 24740957888517) (lf 24740957888517)) (lf 1417261) (lf 16040714439) (lf 59380607877168)) (node (lf 83417800140907063963435012) (lf 1466419) (lf 119311441764505) (lf 1153061709118423230)) (node (lf 102814874558611) (lf 68723839311901) (lf 9298167940976811344076) (lf 3277117))) (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 1468220762757849094) (lf 131407277777063)) (node (lf 113809185431687) (lf 8707709976289488437388) (lf 123159329734800) (lf 140754200363224)) (node (lf 117110136348821) (lf 32988906012692) (lf 8255152219) (lf 1157564758855778496)) (node (lf 88521223397525) (lf 139101174472885) (lf 8523604059) (lf 3260747))) (node (node (node (lf 2617434119) (lf 1572928) (lf 2617434119) (lf 2617434119)) (lf 11342766215) (lf 14631420108) (lf 136904835915945)) (node (lf 7674638256168252833928) (lf 11745419407) (lf 50583239802948) (lf 17114816699)) (node (lf 10268893331) (lf 104465551376534) (lf 68725718605909) (lf 3293455)) (node (lf 4228079639) (lf 8523358271) (lf 53332690051153) (lf 3178861))) (node (node (node (lf 22541666164741) (lf 123159530176596) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402121) (lf 15906611405) (lf 8523735119)) (node (lf 15944596496403) (lf 35737416572945) (lf 51682885550102) (lf 1153060609606910140)) (node (lf 88520954929301) (lf 16845889723) (lf 123709890978005) (lf 3162407)) (node (lf 6510092321) (lf 35738221944865) (lf 123709890961569) (lf 1179664)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 1613893) (lf 129757540286628)) (node (lf 95118293082253) (lf 4094009381) (lf 16040714383) (lf 811091)) (node (lf 117108257235091) (lf 1482931) (lf 136904298930389) (lf 141304359002337)) (node (lf 119857237680274) (lf 68723570745373) (lf 1826911) (lf 3178821))) (node (node (node (lf 11074117765) (lf 136350717116456) (lf 11074117765) (lf 11074117765)) (lf 11342749829) (lf 127007486173319) (lf 1071984270166999238)) (node (lf 26939175854089) (lf 3288719375) (lf 5704933395) (lf 140754200363224)) (node (lf 7822230220957885309074) (lf 103366241173668) (lf 14967087323) (lf 3195139)) (node (lf 121506840682645) (lf 103915996946589) (lf 8523604047) (lf 3211601))) (node (node (node (lf 10134560903) (lf 126456722931776) (lf 10134560903) (lf 10134560903)) (lf 127005338427527) (lf 7315529805) (lf 8389501005)) (node (lf 3422740499) (lf 8781505959783715618958) (lf 121510599237843) (lf 68727664902236)) (node (lf 14429659287) (lf 4094124059) (lf 68725987057749) (lf 3244315)) (node (lf 423372451980984334) (lf 12953575611) (lf 436900847076114464) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 139652204838996) (lf 84122371432583) (lf 84122371432583)) (lf 8560081976655523119240) (lf 5436465223) (lf 140203773452495)) (node (lf 46731190509587) (lf 106114751783081) (lf 122610110881943) (lf 2089087)) (node (lf 119307280490633) (lf 1548349) (lf 121510733455517) (lf 3326247)) (node (lf 35736342732817) (lf 292768064666468384) (lf 9445746397716005191888) (lf 138548129792016)))) (node (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (lf 1008911880453062800) (lf 117111747289221) (lf 61029808365639)) (node (lf 112711552835717) (lf 11879686309) (lf 53331750395921) (lf 2056419)) (node (lf 86321931657349) (lf 1466515) (lf 1117015867454570708) (lf 141304358772929)) (node (lf 33537051025429) (lf 106115557187765) (lf 53332690001999) (lf 3342661))) (node (node (node (lf 13221798021) (lf 1474612) (lf 13221798021) (lf 13221798021)) (lf 810742502202318980) (lf 126458200121478) (lf 1071983720075411622)) (node (lf 2951695233922430500872) (lf 7449468967) (lf 14698586323) (lf 8389615675)) (node (lf 1237015) (lf 103366241058964) (lf 14967070875) (lf 3293443)) (node (lf 8117414157133615939724) (lf 7084401006900703232156) (lf 140202833862871) (lf 3277149))) (node (node (node (lf 13355835527) (lf 1736788) (lf 13355835527) (lf 13355835527)) (lf 26940786663461) (lf 7315628109) (lf 16980484269)) (node (lf 12013707411) (lf 3288719401) (lf 990910679573217428) (lf 68726725247036)) (node (lf 1253401) (lf 3959840795) (lf 68725987057693) (lf 3244321)) (node (lf 2214830097) (lf 140200686117039) (lf 141302345490653) (lf 3277179))) (node (node (node (lf 92918464454789) (lf 138552827412566) (lf 92918464454789) (lf 92918464454789)) (lf 385069) (lf 7449731143) (lf 131407076245678)) (node (lf 46731190542357) (lf 97318390276241) (lf 122609976533143) (lf 69826371108926)) (node (lf 972865490711134356) (lf 33539064504349) (lf 123709890928797) (lf 3260715)) (node (lf 53328528744465) (lf 106115691421857) (lf 9445746397715736690848) (lf 98966247473176)))) (node (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 29139809902597) (lf 1630279) (lf 495453140528414758)) (node (lf 918828892453707908) (lf 11611185293) (lf 123709085556881) (lf 1859763)) (node (lf 117108257235077) (lf 33538661834773) (lf 1117015867454554264) (lf 141303956119745)) (node (lf 51129237020685) (lf 139100906021045) (lf 6510338127) (lf 3342663))) (node (node (node (lf 1543577607) (lf 126455917625396) (lf 1543577607) (lf 1543577607)) (lf 1324083581899038726) (lf 181425459019852) (lf 66527500754985)) (node (lf 7674566190327676371080) (lf 12819243183) (lf 14698569875) (lf 17114833147)) (node (lf 5838675991) (lf 12752142502) (lf 1810525) (lf 3211529)) (node (lf 2214780943) (lf 4362592315) (lf 1008928926708973774) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 2031736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 468396903785332744) (lf 15906513101) (lf 1957999)) (node (lf 12013756563) (lf 26941055115281) (lf 1761367) (lf 141304224653533)) (node (lf 17593863946260) (lf 12685107379) (lf 68725718491165) (lf 3227941)) (node (lf 4362346521) (lf 1581121) (lf 123710025179297) (lf 85771570872336))) (node (node (node (lf 756683911430455428) (lf 138553498501216) (lf 756683911430455428) (lf 756683911430455428)) (lf 1433773) (lf 14966989007) (lf 7047094321)) (node (lf 29139004465157) (lf 797232803100295312) (lf 999917878962077846) (lf 140204578824383)) (node (lf 1946378259) (lf 35738221977629) (lf 139103053717709) (lf 3309875)) (node (lf 88521223381137) (lf 141300197744801) (lf 1892579) (lf 117657945423896))))) (node (node (node (node (node (lf 155655) (lf 139648178307096) (lf 155655) (lf 155655)) (lf 123708011454621) (lf 9445602264933595480224) (lf 129757943185604)) (node (node (lf 9887797121271134789636) (lf 138555109113976) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288703013) (lf 13893165199) (lf 1007715)) (node (lf 83418980840616371454885892) (lf 3959857203) (lf 136904298930391) (lf 1153061708313116862)) (node (lf 120407060603027) (lf 33538661785629) (lf 8265136760400524181660) (lf 3326269))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 11611218085) (lf 1468229558850871302) (lf 128108608413863)) (node (lf 113811198713999) (lf 1433647) (lf 1728595) (lf 17181909224)) (node (lf 117110136283269) (lf 29140413874196) (lf 6241869851) (lf 1157563659344150720)) (node (lf 88521223397517) (lf 106115557073053) (lf 69825364418639) (lf 3293515))) (node (node (node (lf 4764917767) (lf 116561118134336) (lf 4764917767) (lf 4764917767)) (lf 15503532199) (lf 1679437) (lf 16712016041)) (node (lf 1543675923) (lf 16040452263) (lf 50583239802900) (lf 1144052860663316666)) (node (lf 118207768879251) (lf 1531963) (lf 51133398294557) (lf 3178773)) (node (lf 6375530511) (lf 8523341883) (lf 53332690051105) (lf 3195245))) (node (node (node (lf 22541666230281) (lf 126458065109076) (lf 22541666230281) (lf 22541666230281)) (lf 97318121808009) (lf 15906480269) (lf 8523735087)) (node (lf 29138736029715) (lf 4362477609) (lf 119311441748167) (lf 1153060609606779068)) (node (lf 119307817394327) (lf 12550824091) (lf 139103322218715) (lf 3211559)) (node (lf 18143888220177) (lf 292768064666468384) (lf 141302345441489) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 1277980) (lf 1204359) (lf 1204359)) (lf 123708011454609) (lf 46734412128261) (lf 129757942939812)) (node (lf 112710479126669) (lf 7315234853) (lf 1712209) (lf 811059)) (node (lf 99516339626131) (lf 12550840499) (lf 123709622493337) (lf 141304359002305)) (node (lf 119859250954395) (lf 95507501207548606221221916) (lf 53332690034775) (lf 3227973))) (node (node (node (lf 13221601413) (lf 138549740404776) (lf 13221601413) (lf 13221601413)) (lf 12148121765) (lf 127008023044231) (lf 1071984270166999206)) (node (lf 44531361898505) (lf 7449485359) (lf 6107619411) (lf 2056315)) (node (lf 7822230218758660702340) (lf 103366241173652) (lf 16846135515) (lf 3227907)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 123710025195735) (lf 3244369))) (node (node (node (lf 11208302727) (lf 136352327729216) (lf 11208302727) (lf 11208302727)) (lf 15503515783) (lf 6241755205) (lf 8389500973)) (node (lf 3025491222364862709779) (lf 1450033) (lf 117112149942421) (lf 68727664902204)) (node (lf 14429642899) (lf 8254890043) (lf 53332555767837) (lf 3277083)) (node (lf 423372451980951566) (lf 140200686117051) (lf 53332622934048) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 123159664394326) (lf 92918464454791) (lf 92918464454791)) (lf 1044928033423917192) (lf 6376005711) (lf 140203773452463)) (node (lf 46732801122323) (lf 97318524493969) (lf 119311441649815) (lf 69827176546398)) (node (lf 119307817394313) (lf 35738222026805) (lf 139103053766813) (lf 3162411)) (node (lf 53328528777233) (lf 35738289045536) (lf 8302034753247350751392) (lf 139647641436176)))) (node (node (node (node (lf 2483101701) (lf 126454307012636) (lf 2483101701) (lf 2483101701)) (lf 1008911880453030032) (lf 13758931077) (lf 56631493189671)) (node (lf 112711552966797) (lf 12685025453) (lf 6510223377) (lf 2056403)) (node (lf 99516339658901) (lf 12550824083) (lf 1008925627905638552) (lf 141304224751841)) (node (lf 51129237069845) (lf 106115557187741) (lf 69825498701911) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 116560312827956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 647245) (lf 1908841)) (node (lf 2951695242168969052172) (lf 7449600047) (lf 14295916691) (lf 8523833435)) (node (lf 1677910035) (lf 12819259543) (lf 14698569883) (lf 3326211)) (node (lf 8117414155484147122316) (lf 9298023808194401632412) (lf 140202833862863) (lf 3342685))) (node (node (node (lf 11208417415) (lf 1753174) (lf 11208417415) (lf 11208417415)) (lf 22542605918217) (lf 6241755149) (lf 15906480301)) (node (lf 14161191059) (lf 35737416622097) (lf 972894631594852500) (lf 141304224768237)) (node (lf 18143619768341) (lf 8254873627) (lf 68725718556749) (lf 3326241)) (node (lf 4362346525) (lf 17114325179) (lf 123710025212065) (lf 3309947))) (node (node (node (lf 92919001325701) (lf 139652339056726) (lf 92919001325701) (lf 92919001325701)) (lf 483373) (lf 5302181903) (lf 139654017433774)) (node (lf 29138736029701) (lf 106114751766673) (lf 999917878962176198) (lf 141304358887615)) (node (lf 972861642219094152) (lf 68723570860085) (lf 139103322218701) (lf 3309867)) (node (lf 53330676293657) (lf 141300197744829) (lf 9445746396616225063072) (lf 105563317338136)))) (node (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 1315075283132653572) (lf 56630687948871) (lf 468430992672604198)) (node (lf 1171471) (lf 15906218149) (lf 123159329751244) (lf 1728691)) (node (lf 117110136316053) (lf 29140480991253) (lf 1794139) (lf 1157564759124410592)) (node (lf 51131384569877) (lf 139100906021021) (lf 8523620447) (lf 3162443))) (node (node (node (lf 2617319431) (lf 136351522422836) (lf 2617319431) (lf 2617319431)) (lf 1324114368627269638) (lf 1695949) (lf 8121032745)) (node (lf 7674638247921714299016) (lf 11879702671) (lf 981902380739747986) (lf 16980599003)) (node (lf 47830433718279) (lf 12752142486) (lf 53332555817045) (lf 3227913)) (node (lf 4228128791) (lf 69823350956091) (lf 1144037465621479630) (lf 3228003))) (node (node (node (lf 1122313) (lf 2064508) (lf 1122313) (lf 1122313)) (lf 468400752277372936) (lf 14832738501) (lf 8523735143)) (node (lf 14161240211) (lf 3288703017) (lf 51682885648454) (lf 141304224522429)) (node (lf 13745371906056) (lf 12685107355) (lf 105180088500219139439820828) (lf 3260709)) (node (lf 6509830169) (lf 35738356260913) (lf 141302345490641) (lf 92368640737296))) (node (node (node (lf 756688309476966532) (lf 139653010145376) (lf 756688309476966532) (lf 756688309476966532)) (lf 1532077) (lf 16040730831) (lf 60480388137040)) (node (lf 46731190509573) (lf 864788446912544912) (lf 999917328870719638) (lf 140203773386943)) (node (lf 3959660571) (lf 68723839311925) (lf 121510330736797) (lf 3178813)) (node (lf 106113677893785) (lf 141300197728433) (lf 15906709701) (lf 123155503644696))))) (node (node (node (node (node (lf 141838207991812) (lf 92369446043676) (lf 141838207991812) (lf 141838207991812)) (lf 106113677861009) (lf 1153027620231053472) (lf 129757943185572)) (node (node (lf 86321394720901) (lf 139654620758136) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 16040845519) (lf 1007699)) (node (lf 86321931657363) (lf 3557187603) (lf 123709622509721) (lf 1148555359906676926)) (node (lf 120409073868947) (lf 68723570810925) (lf 9298167940976811344028) (lf 3244351))) (node (node (node (lf 13221568645) (lf 123156577386536) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 127008023109831) (lf 127008828350631)) (node (lf 113261375783055) (lf 3288719399) (lf 5839167571) (lf 17181909208)) (node (lf 6641530511650192507012) (lf 32988905898004) (lf 6376087635) (lf 3162371)) (node (lf 103914654638235) (lf 139101174472877) (lf 6376054863) (lf 3342667))) (node (node (node (lf 4765048839) (lf 117660629778496) (lf 4765048839) (lf 4765048839)) (lf 127004935774343) (lf 5436448837) (lf 136355080093864)) (node (lf 3422724115) (lf 16040583343) (lf 46734747664404) (lf 2072701)) (node (lf 10268893319) (lf 4228358203) (lf 68725718605853) (lf 3277077)) (node (lf 279240770828025870) (lf 8523341871) (lf 53332689952801) (lf 3309933))) (node (node (node (lf 9739988966106397196292) (lf 136353669906516) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 792726454291169416) (lf 8707854109071898083468) (lf 69826438291535)) (node (lf 46730922074131) (lf 3288670225) (lf 119311441748119) (lf 1139548160517701820)) (node (lf 119307280507017) (lf 16845856923) (lf 123709890977949) (lf 3227943)) (node (lf 35736342732825) (lf 35738289143856) (lf 123709622460577) (lf 117657408552976)))) (node (node (node (node (lf 9798992004) (lf 116558702215196) (lf 9798992004) (lf 9798992004)) (lf 1008894837687255184) (lf 178125984538628) (lf 1892455)) (node (lf 112711552868493) (lf 7315365933) (lf 6510223439) (lf 679987)) (node (lf 117108525670547) (lf 12148170899) (lf 136903762026649) (lf 141304358969569)) (node (lf 119859250946194) (lf 95509714830349899919622172) (lf 69825498701915) (lf 3260741))) (node (node (node (lf 11074183301) (lf 139649252048936) (lf 11074183301) (lf 11074183301)) (lf 11611185285) (lf 117661570228358) (lf 1044962122311188646)) (node (lf 26940249612297) (lf 4228243495) (lf 5839151123) (lf 8523849851)) (node (lf 7822230220957683957892) (lf 99517749035156) (lf 14832853147) (lf 3252619)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 140202833862875) (lf 3342673))) (node (node (node (lf 13355786375) (lf 138551351017536) (lf 13355786375) (lf 13355786375)) (lf 1035923583082487942) (lf 7315497029) (lf 1639378441399271468)) (node (lf 10134659219) (lf 35737416622121) (lf 121510599237781) (lf 68727664771132)) (node (lf 14429642887) (lf 4228341811) (lf 68725987057741) (lf 3293467)) (node (lf 1318945) (lf 12953575599) (lf 53332622835744) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 126458199326806) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915957384) (lf 7449747535) (lf 131407143362735)) (node (lf 15944596496389) (lf 106114751783057) (lf 122609976631495) (lf 69827176546366)) (node (lf 720660063086346376) (lf 35738222026781) (lf 123709890928845) (lf 3195179)) (node (lf 53330676293661) (lf 35738154827808) (lf 9445746397716005191840) (lf 85772107743256)))) (node (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 14295801989) (lf 61029808136231)) (node (lf 918828891648401540) (lf 15906250925) (lf 12396644407632502292496) (lf 2056371)) (node (lf 117108525703317) (lf 1482805) (lf 1117012018962530456) (lf 141304224751809)) (node (lf 33537319477269) (lf 139101174472891) (lf 6510338135) (lf 3227975))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 745549) (lf 8121032807)) (node (lf 114909770817679) (lf 4058562945784431820814) (lf 14698602707) (lf 8523833403)) (node (lf 47830433718291) (lf 12013854871) (lf 16846119067) (lf 3350935)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 140202699612375) (lf 3318163))) (node (node (node (lf 13355901063) (lf 1835104) (lf 13355901063) (lf 13355901063)) (lf 216195324652584968) (lf 14027432133) (lf 139104127393965)) (node (lf 10403111059) (lf 4362477615) (lf 990909030104334484) (lf 139105067180253)) (node (lf 13745439023113) (lf 4501284810151336230938) (lf 51132995575837) (lf 3178789)) (node (lf 6509830173) (lf 17114325167) (lf 123710025179345) (lf 3342715))) (node (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 483375) (lf 7449862223) (lf 7449976913)) (node (lf 46730922074117) (lf 106114751733905) (lf 999917878962176150) (lf 141304358756543)) (node (lf 972865490711134344) (lf 68723570860061) (lf 123709890863261) (lf 3326251)) (node (lf 53330676293649) (lf 106115691323553) (lf 1859683) (lf 1245208)))) (node (node (node (node (lf 4630814725) (lf 105564391079976) (lf 4630814725) (lf 4630814725)) (lf 1315079681447600132) (lf 56630151012359) (lf 495453140528185382)) (node (lf 3154255887) (lf 15906349229) (lf 114912791199888) (lf 137454121795762)) (node (lf 99516339626117) (lf 33538661720085) (lf 6376104027) (lf 1157564759124410560)) (node (lf 2213753419977885646860) (lf 106115557138605) (lf 69825364451415) (lf 3195211))) (node (node (node (lf 4764803079) (lf 138550545711156) (lf 4764803079) (lf 4764803079)) (lf 11745435815) (lf 1794253) (lf 16712016103)) (node (lf 7674638256168252850316) (lf 16040468655) (lf 1744981) (lf 16980598971)) (node (lf 5838659603) (lf 11946737814) (lf 68725987057755) (lf 3244301)) (node (lf 6375612439) (lf 4362592303) (lf 1144036915530088654) (lf 3309923))) (node (node (node (lf 13745036271623) (lf 2080894) (lf 13745036271623) (lf 13745036271623)) (lf 468400752277356552) (lf 15906480325) (lf 7449927759)) (node (lf 7748434236364146507923) (lf 35737416605713) (lf 51682885648406) (lf 139104127525053)) (node (lf 17593863946248) (lf 16845873339) (lf 105181121531399715726917660) (lf 3309861)) (node (lf 4362346513) (lf 35738356260897) (lf 141302345490593) (lf 98965710602256))) (node (node (node (lf 756688309946753158) (lf 136354877866086) (lf 756688309946753158) (lf 756688309946753158)) (lf 1532079) (lf 14027448463) (lf 60480388137008)) (node (lf 46732801187861) (lf 864788446912512144) (lf 123709622509781) (lf 1153061709118554334)) (node (lf 6107144219) (lf 35738221912093) (lf 139103053717661) (lf 3195197)) (node (lf 123705863938201) (lf 869299194305052832) (lf 15906709669) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x222e20e859309b9 0xcca446c30b0679 0x1bc2447c11f044e 0x129c26f48918d5e) (w 0xa6414d81ac9127 0x1b2c34384c2912b 0xf341e98280912f 0x226634386f0879b)) (q (w 0xc8a44dc59709c5 0xe84196489d81f2 0x22862dc84f4913f 0x228e230845d0369) (w 0x1bba452c69b0c59 0x1a5437f48a78cba 0x68c06881889153 0x6dc1ae818e8347))) (q (q (w 0x1a3c26f41af835e 0x1b8434a84d29157 0x22be35d86e0915b 0x3a458c4a70989) (w 0x1b3a459c1090232 0x3c419148b58d5e 0x226e09d889a916f 0x214a45cc709115d)) (q (w 0x1fdc45dc85b0a1e 0x216c2888856917b 0x1b92460c7f7117f 0x134a461c6bb0e1a) (w 0x1c2442748c5823a 0x1c5c42848c78e22 0x1b92463c8c71112 0xe8c46148c98d76)))) (q (q (q (w 0x233638985ee9197 0x1c2c35d83ad0dc9 0x215c2868852919f 0x234e38486a291a3) (w 0x215246ac6370d01 0x213246bc8570a0e 0x231c44288870e1a 0x236634386ec918f)) (q (w 0x232246dc6bb0dc5 0xbc414048dd8e16 0x238608e883291bf 0x1edc3d248e390a6) (w 0x239613c843b0eea 0x239e088830f0659 0xcca474c111001d 0xee419e48eb8442))) (q (q (w 0x23be1d186e491db 0x1dde13c87370eed 0xd02478c4b109a5 0xebc37248f38486) (w 0x23de35f828091eb 0x134a47cc3b907d9 0xa4c14048fb8afe 0x216c284885491fb)) (q (w 0x24061d7832c91ff 0xa02481c23f0681 0x1c24352490587aa 0x24262a58802920f) (w 0x242e41c820b1061 0x24360ff81fd1091 0x131a487c5df0dc9 0x7fc0b84911894e))))) (q (q (q (q (w 0x245635a86f09227 0x14e248bc69d067d 0x1a3c26349198d7a 0x1dd63ba82789237) (w 0x14e248ec57911e9 0xc920c2c4bb030a 0xc2c48044bb8d12 0x247e0a1800e9203)) (q (w 0xea42044921828e 0x109c42a492383fa 0x23a609288e8924b 0x1b3a493c4110885) (w 0x73c1f749298aa6 0x115c22d86049257 0x1044268492d893a 0xffa498c443125f))) (q (q (w 0x21aa499c2c10572 0x5e249ac8450e22 0x117c32c49378226 0x24ee34783229273) (w 0x3a49ec2e507dd 0x15ec497493f819e 0x25060f185cc925f 0x78c4a1c3c307d9)) (q (w 0x251e35d86fe928b 0x1dc44a4c7cd0e59 0xa7432c494b800e 0xa024a6c6050c12) (w 0x14ec26b494f875a 0x253e1cd894e92a3 0x25243d04953865a 0x1b124a4c43b000e)))) (q (q (q (w 0xc4c34f833d06c6 0x255e20b894c92ab 0x13724acc30b065d 0x16742e7495b8b2a) (w 0x257e328860692bb 0xa024b0c22d0655 0x2a21cec39d0762 0x1cdc39a49638586)) (q (w 0x1cde18780de8e6b 0x9c430482971271 0x1a7a49cc2290c0e 0x1e2c20749658622) (w 0x10ec3ce89678e52 0xee435686f092d3 0x25b6188828092d7 0x1a7a4b7c6af0d95))) (q (q (w 0x3fc26249718d7a 0x194422149738a9a 0x13a627486fe92eb 0x1a924bbc5010d45) (w 0x1b0c14049798c4a 0x25f61be83ee92f7 0x173a4bfc64d0d99 0x3cc4044981892a)) (q (w 0x181c32486ca9307 0x1cbc3968006930b 0xb0415c84008e5b 0xc9434784c48e5f) (w 0xb0415c8404930f 0x262e2ce85cc9313 0x1b3a4c6c06502bd 0x113c365498f86fa)))))) (q (q (q (q (q (w 0x264e4b6833c9323 0x10fc4aa49958492 0x181c019800f0832 0xc2c19549558c0a) (w 0xc441b1869e932f 0x26661248281132a 0xa024cdc30f001d 0x3e441942418482)) (q (w 0x266414e8984933b 0x129435484ed12aa 0x1b1c313862500b2 0x261625f86af0dd6) (w 0x1aa427684e512a9 0x26164c284c292ab 0xa7427684e51331 0x102c30286090d52))) (q (q (w 0x152c3138625130a 0x252e4a58278930b 0xccc19682311335 0x266e11689969333) (w 0x9c4cfc45f0831 0x8a449c86070c12 0x255602c89549273 0x1f8c172806504ad)) (q (w 0xae405e88431042 0x1c4414082578586 0x118434f89550d86 0x1f425c830f08ae) (w 0x8a4116800f0832 0x18143038033042e 0x95a4aac059046a 0x1964140846508b6)))) (q (q (q (w 0x217c11a87110d86 0x1f425c830f0d3e 0x85c1168231001e 0x256212bc6c700b2) (w 0x182422f84190062 0x1b1c4aa893904ae 0x24e6344832284af 0x25564c7837d01f2)) (q (w 0x217c38888331086 0x18944c282570a96 0x25e425f87f70c4e 0x1dc63b8827884af) (w 0x10ea4c2c2451041 0xe4c14047a18f42 0xeac1cc8280931f 0x1b3a4d1c80b1343))) (q (q (w 0x269e26189a58d0e 0x217435d84e90d45 0x1c2442f44e990be 0x1894274885d1353) (w 0xa6411944e98c52 0x26b648d83249357 0xcb24d7c0f31019 0x9403e49b1805e)) (q (w 0x26ce14c832c80fb 0x260a4dac0f90649 0x12543f1498381f2 0x26e604381b6936f) (w 0x25724ddc6530dcd 0x1c5c35249bd83ba 0x27063298606937f 0x210c0fa82e51285))))) (q (q (q (q (w 0x13a43128821137e 0x13a612287f704ae 0x270e0fa81e91015 0x1a4e2c6890de1) (w 0x2172394c7290e4e 0x1aa212bc25709d2 0x18942e084e98a2a 0x259c39349c7897e)) (q (w 0x259e09b8727800e 0x138a4e4c54d0b99 0x95c4e349cb8266 0x271e0ee815e84af) (w 0x256a4e6c6bb0e01 0x4ec0ad49cf894e 0x5824e9c1cf13a3 0x140442a49d581ea))) (q (q (w 0x214a4ecc85313af 0x1b544b2425784ae 0x1c5c42149db8502 0x277e1e183e893bb) (w 0x254a4f0c59710e9 0x105c30449538616 0x27961be893c93c7 0x165c2e749e783ea)) (q (w 0x27ae34486ce93d3 0x226c49249ed8646 0xc0c19e49258836 0x1404492842e93df) (w 0x1fdc31280590d52 0x105c26b425784ae 0x27c620b84d8924b 0x135a4f9c5010d51)))) (q (q (q (w 0x1a7a4fac32301c2 0x1aa24fbc4b50626 0x95c31289f98a1e 0x304046849c93f7) (w 0x12f24fec1fb0172 0xd7c446869f0286 0xcb414c828106b2 0x22cc185824912b2)) (q (w 0x142421784411066 0x189c31280590d52 0x1aa24fdc9fb04ae 0x95c31289ff8a12) (w 0x280e03880ba9403 0x181c4e084bd13b5 0x276e20c80330016 0xc4400584bd0d3d))) (q (q (w 0x1b5432982810466 0x21744ed86050c12 0x110421e8249062e 0x189c5008059085e) (w 0x1a9431289fb048a 0x95c31289f90c4a 0x27ee07f832293b7 0x3842624a018712)) (q (w 0x281e0eb85cc940b 0x1a7a504c4b109ed 0x1b321b2c36706ca 0x214a1b3c64d070e) (w 0x18944fc841b139e 0x18944ff885504ae 0x165c4a049cf84ae 0x273e4e7885e9417))))))) (q (q (q (q (q (q (w 0x273c3888a0b1085 0x273e42a89db0a96 0x1aa24edc3891015 0x95c31286a11176) (w 0x95c31289ff139e 0x263e1cf898e84af 0xcba4e7c2990769 0x19943764a0d8462)) (q (w 0x95e12b8978941f 0x215a508c1db02bd 0x25e442f870f04ae 0x284e25884d492f3) (w 0x28561c181e707dd 0x285e2d483c30de1 0x3fc50cc5591161 0x287634586189437))) (q (q (w 0xbbc4c74a1f89c2 0xf32510c4070806 0x288e201840905ea 0x1312512c5050d4d) (w 0x19743764a278ab2 0x5f40bf88e49453 0x28b628586a69457 0x28be13d827d07b1)) (q (w 0x18fc518c5fb0c5d 0xf2c1e782809467 0x2c0048150946b 0xafc14a82fa946f) (w 0xed251cc4070806 0x16c427a43b586b2 0xa541ca82809477 0x265a51ec4070806)))) (q (q (q (w 0x28fe18589b19362 0x29060a684b909f1 0xcca521c14d001d 0x1c0a522c4090526) (w 0x13e2523c3d10b66 0x1f8a524c4fd0bb6 0x18fc3524a4b80ca 0xe541d28280949b)) (q (w 0x15c02c833e872b 0x33c017800e949f 0x2946185832d132e 0x2392529c4830ce9) (w 0x18b2333c6670cd2 0x1340bb46698bf6 0x5e4012832e94ab 0xf3c1ca4a578232))) (q (q (w 0x186252cc4070812 0x51c1274a5b8d0a 0x297619d833d0572 0xcea52fc60109a9) (w 0x29861e887010c46 0x298e43985a91111 0x299627c8625067d 0x5ca533c133067d)) (q (w 0x1aa2534c1770046 0xd644e74a6b8c7e 0x101a4e7c32f065a 0x1a5c1964a6d8572) (w 0x29c62ac88b494df 0xcea539c3cb0501 0x178c27b4a7587a2 0x29e627f8a0894ef))))) (q (q (q (q (w 0x2162523c713148d 0x19243054a7b8c76 0x29fe32e886494fb 0x18ba47ec2bb11f9) (w 0xc3447e4a81809e 0x2a0e204832d0666 0x1822542c11d09a9 0x62429c4a87804e)) (q (w 0x2a2e2d488929513 0xcba546c69b0655 0xafc2034a8f8d36 0x2a162588a849523) (w 0xf3420382bf0e01 0x2a5622d85f49527 0x1a54bc4650135 0xa5c30547358e6a))) (q (q (w 0xf3c536833a9533 0x2a76126833e9537 0x52c531889310e5 0xd641ec4a638266) (w 0x24161eb8904953f 0x1c04550c2c50675 0xcfa551c6bb07ae 0x2a96185888d0582)) (q (w 0xcba54fc88d153e 0x16cc27b49b39366 0x2aa617283ea954f 0xd021f5c3c307d5) (w 0x2ab611a8aab8772 0x1f82557c65d0cfd 0xe0c5384ab185ce 0x2ad615c83409567)))) (q (q (q (w 0x6da55bc9051119 0x1abc50b4ab98056 0x2af614982f89577 0x2a7e1858a9f0659) (w 0x253a55fc3d11119 0x2e2560c30b1546 0x1f8a561c04d00a2 0x15419d4ac585ce)) (q (w 0x2b262b884d2958f 0x2b2e1d383970501 0xeda566c0ff144d 0x27321dbc27b04fe) (w 0x1c02567cacb057e 0x2ad42034ad18d2e 0x17f43704ab5879e 0x21741c1880c95a7))) (q (q (w 0x2b5e325896895ab 0x1b8456cc6930c15 0xe8c541840295b7 0x2b762d488909507) (w 0x2a124b1c05112c5 0x45444f4a858a06 0x281e2a98a06913f 0x1a567c3fd159d)) (q (w 0x1cac00347338e66 0x1e39880068e57 0x9e2398c76d04f1 0x1dcc13c476d8ede) (w 0x1dbe3bc830884f3 0x10ea184c77b0611 0x1e7c21d47738f3a 0x1dee3d1843a8ef3)))))) (q (q (q (q (q (w 0x10ea3cec7a50875 0x1ef42fc443b8f4e 0x1e8e3e085f88f3f 0x17e23d2c7bb0bf1) (w 0x1ee42fc47a78f7e 0x1ee63e986b88bf3 0x1ae23ddc7d70d71 0x1f3c3b146b98faa)) (q (w 0x1cc63e787308ec7 0x17e23b9c7cf0ee5 0x1f443ac45f98f9e 0x1dfe3e8877e8eb3) (w 0x1caa3dec7d10f89 0x1f443b6472b8fa2 0x1de63e887788edb 0x1cf23d2c7d10f49))) (q (q (w 0x1f343ad473d8f9a 0x1d9e3e687668eb7 0x1e5a3c6c7cd0f19 0x1f343b747978f9a) (w 0x1e7e3e6879e8edf 0x1e3a3aec7cb0eb9 0x1f2c003478f8f96 0x9e63e58278800f)) (q (w 0x1d0a3bdc7cb0ef5 0x1edc3a447438f6e 0x1d3e3db874e8e93 0x1e623c8c7b70f21) (w 0x1edc39947998f6e 0x1e763db879c8e67 0x1d423b0c7890ec1 0x1e243b547518f12)))) (q (q (q (w 0x1e163c487848ed7 0xd023aac7890ea9 0xfc45674789932a 0x1efe34683248f6f) (w 0x1f061bd837d1031 0x1f1618383051295 0x1f2e19383230436 0x1b923e6c2450c5d)) (q (w 0xaec17e47cf853e 0x1f46482833c85fb 0x131a3e9c37b07dd 0x46c00747d581fe) (w 0xdec4ef47d78216 0x169c2d0879c932b 0x2b7e32e883a959f 0xcba570c2e907d9))) (q (q (w 0x2022571c30b044e 0x3a572c37d0706 0x12d40074ae78486 0x1edc1e9840695d3) (w 0xbd453947b79596 0x29ce204840305de 0xbbc575c3cf080d 0x100a576ca731596)) (q (w 0x12a44a447b78f6e 0x3cc0b04aef8956 0x2bce48d832295e3 0x1ba4372829711ed) (w 0x8dc11c894a91ef 0x2bde35d870295eb 0x2be617a82ef0501 0x10ea48ac58f1229))))) (q (q (q (q (w 0x13e257dc48f0922 0x3bc0b04afd8d2a 0x2bfe2c885cc81df 0x2c063ce87c70c9d) (w 0x130a581c4a90989 0x163c2e64b058a7a 0x962584c53d160f 0x14f457f4b0b847a)) (q (w 0x39c09a815a961b 0x2c462db8442961f 0x1e0a589c6bf0dc9 0x2c5e1c88b1584f2) (w 0x2c1a58cc0070e8d 0x162c3784b078a82 0x2c7623186e49637 0x19f258fc70d15ed))) (q (q (w 0x12442e84b218c92 0x2c961e286f09647 0x2c9e030813902bd 0x19f24a8c0e112a1) (w 0x63c0d94b298cba 0x1cc43be838c9657 0x2cb636986cb069a 0xddc597c6b30d9d)) (q (w 0x290e0a78a429663 0x2cce15482ad0ddd 0x2cd615482ad0de5 0xcc259bc70d11b5) (w 0xc2c1964b398616 0x2cf6162894e9677 0x1b4a59fc68d0c39 0xdc45974b41850e)))) (q (q (q (w 0x41658c81049687 0x58258cc0450c39 0x20625a2c06301ee 0x2cea5a3c3a30742) (w 0x10c58c4b498746 0x2d2e0c081ca9633 0x15825a6c3a3132d 0x1cb43d980e701c6)) (q (w 0x1b925a7c7a10ef6 0x2d4e1988b518d2e 0x2d561de86b70de1 0x67a5abc4b109ad) (w 0x19243704b5986de 0x173c23786ec96b7 0xcc0074b5d8b32 0xdc41dd83e896bf))) (q (q (w 0x2d2e1558b4a96c3 0x2d025b1c2490685 0x1c943814b418512 0x12c409184d696cb) (w 0x2da61df83ec96cf 0x225a5b5c6b70ddd 0x13f244bc4470896 0x1dd25b6c7070672)) (q (w 0x1c1a5b7c2cf05b2 0x290c27b4b718d26 0x2dd611a825a96e7 0x2dde2c0856d0885) (w 0x2cea5bcc6bf0dcd 0x13ea5bdc3a10246 0x2d143964b7d8836 0x1b3a593cb27161e)))))))) (q (q (q (q (q (q (q (w 0x1e725bfc5530706 0x1e825c0c5990b1e 0x2c122c7c5990b1e 0x140426944a98952) (w 0x1c2446d45998962 0x2e0e2a585cc960b 0x19ca5c2c38107dd 0x2bdc4a38b87858e)) (q (w 0x2c7658e8b049713 0x1bb25c5c4b9001d 0x2340db4b8d8d5e 0x2e4616a8b68971f) (w 0x1f1a5c9c0470845 0x18623e3c40f0f22 0x2fa5cac46f08d6 0x173a5cbc0c10042))) (q (q (w 0x8fc19d4b998b36 0x2e762db84f49737 0x25e631589790c59 0xdf43664b9f8dd6) (w 0x15bc2b184429743 0x1204279842e8ac7 0x35c0c744f380ae 0x2e9628486a69747)) (q (w 0x161e2c4843f0b0d 0xcb22c4c1ef1391 0x1c543534ba7822a 0x2eae38786a69753) (w 0x1c4c1e6839f1489 0x17562ea890e948b 0x1362487c5111751 0x3403d4bad8ae2)))) (q (q (q (w 0xbea5d7c177025e 0xf443db4bb1852e 0x10245d886e88f6f 0x2ece0a581729763) (w 0x1c4c1e88ab51479 0x2ed60278430947b 0x2ede27b84f90b62 0x2eaa540c04d1501)) (q (w 0x1c443534bb98a22 0xcfc02681749777 0x2efe0a584f6977b 0x1b8a5e0c5530b99) (w 0x194c3744bc38ca6 0x1ede38687b6978b 0x1641628629049d 0x2f2638689cc978f))) (q (q (w 0x13e25e5c7170d4d 0xe525e6c14b122e 0x10c2549c3a51526 0x2f4627b8bcf8902) (w 0x1bca5e9c4b909f2 0x12c0bc4bd58cba 0x1adc4724bd782e6 0x1bcc37884730cca)) (q (w 0xbd41ff4bd989ba 0x2f761d283fe97b7 0x1b8a5efc60309ad 0x44c0074be18bfe) (w 0x95c3164be3820e 0x78c4f44be58c56 0x44c038816e97cf 0x18fc2fd860497d3))))) (q (q (q (q (w 0x2a861638aa097d7 0x13e25f6c1251419 0x9345194bef8962 0xc2c563888c97e3) (w 0x2fce02580bc958f 0x9243368ad114e9 0x2fd602a824e95a3 0x2f925fbc2cd0cfd)) (q (w 0x1bb25fcc63f0bf6 0x2a844bd4bfb8cc6 0x2ff648287050e06 0x25825ffc11f1419) (w 0x13fc4784961873e 0x300e1e588fc9803 0x265a545c13b1515 0x15c43744c039806))) (q (q (w 0x2bb61068aec980b 0x266a603c0e11365 0x53c5f74c098756 0x14fc2c685cc9817) (w 0xe045a083ee981b 0x304635786ee981f 0x149e28f85270989 0x134a609c5fb0d3d)) (q (w 0x10c260ac4d10062 0x7a45784c178bf6 0x306603a893695e3 0xccc196830f16bd) (w 0x3076078815a9837 0x2fe260dcc1b09ad 0x16542c44c1f8cb6 0x30860f089808b13)))) (q (q (q (w 0xcca462c50d1189 0x2440d74c238452 0x30962da87048123 0x1ba2613c29d0465) (w 0xea43724c298752 0x1b9a616c70d1857 0xe9c3714c2f8afe 0x872618c6530d76)) (q (w 0x840b84c338eb6 0x247261ac113036e 0x19143554c378e2a 0x13dc24084f88d57) (w 0x30ee28084f69873 0x30f6269845d09a9 0xfb261fc1dd0b99 0x76c1f64c4185c6))) (q (q (w 0x311610285f09887 0x311e27a805709ed 0x311a214c42909f5 0x13e2624c4b10a02) (w 0x17f43514c4b80aa 0x313e4568bad189b 0x2e1e37f8b870e05 0x23ea628c37b0645)) (q (w 0x12c42818c53822e 0x315e34a86e498ab 0x1b9262cc3a31845 0x1a546234c5b86ba) (w 0x2a5654a86e898bb 0x317e38c820b0bdd 0x308a630c65d1821 0x76c1f44c638742)))))) (q (q (q (q (q (w 0x319e25a84d298cb 0x31a613482c1080d 0x10a62d881490851 0x1822635c2a10cb1) (w 0x16b448c4c6d8bf6 0x31be38c88ee9233 0x31c62d786c10a71 0x31ce23d847d0e09)) (q (w 0x1b8263acc47001d 0x116c2688c778d2a 0xe044bf4c7988ae 0x31ee14f865892ff) (w 0x270263ec4b7188d 0xb943404c7f8526 0x320e08b85989903 0x1732642c1ef07d1))) (q (q (w 0x10c427a4c878b2e 0x47428188f09913 0x322e1dc834291e3 0xcfa646c4b709ed) (w 0x309c3024c8f8626 0x9b2648c6990c12 0x51c5de4c93848a 0x325617283e6977b)) (q (w 0x1a9a64bc3430772 0x143c3534c998e12 0x32761e883409937 0x22ba64fc57109a1) (w 0xcfa650c5710e16 0x4741974ca3848a 0x9c0188174994b 0x1340278bcc994f)))) (q (q (q (w 0x32ae21f85bc9953 0x1b9a4cac1d51329 0x1d9c11e4cad8a76 0x32c614d8232995f) (w 0xfa2659c22912b1 0x10b45c54cb586fa 0x19d25c5c4fb09ee 0xc341954cb7857e)) (q (w 0xbac46f4cb98452 0x32ee25384e091bf 0x32f6229851f0875 0x8ca351c50b0d45) (w 0xacc11d4cbf8066 0x1f32660c6190c3a 0xe745bc4cc38bf6 0x40439a4b798502))) (q (q (w 0x152c4d34cc581da 0x12d40888736934f 0x159425b89188e6f 0x331e48289cc9233) (w 0x1b8414f83590501 0x74460e4cc98dca 0xac01082669997 0x1f163e283228043)) (q (w 0x24a25cec4b71739 0x333635789298712 0x137a667c3870d9d 0x334e2538cd18276) (w 0x13ea66ac51302e5 0x182a66bc14b0a0e 0x19046614cd98caa 0x336e14686d29987))))) (q (q (q (q (w 0x3376164848b0ce5 0x336e1c38cdb0641 0x2a4c66fc6971535 0xf443898403072a) (w 0x338623584249527 0x16a41e1889909bd 0x8c322827099c7 0x301e60384c499cb)) (q (w 0x335a673c9b3156d 0x8a45a64ce98b66 0x2b8e08c8ae299d7 0x542676c13b19c5) (w 0xfa2677c24301ae 0x9243344cf183aa 0x236646c84de8cd3 0xcba679cca902ed))) (q (q (w 0x19143524cf58d3a 0x33e611689c099ef 0x14ec324836b0dcd 0x7dc2e8868307de) (w 0x1c1267dc2e9092a 0x1aa267ec65b0b16 0x1a5427e4cff8c8a 0x14145d54d018e0e)) (q (w 0x341638786a49a07 0x341e35785950dd9 0x10ba684c3931971 0x5ba685c62d0906) (w 0x19f2686c14700de 0x342c3e64d0f8cb6 0x344e188833a9a23 0x1e0a68ac5491645)))) (q (q (q (w 0x345e1c7840f0f1e 0x2b2268cc207080d 0x315e286857118ae 0x158223dc47b0be9) (w 0x1a1c4ad4d1b8892 0x2f225aecb5d08d6 0x15d454a4d1d87a2 0x12c427f8ac8952b)) (q (w 0x348603b816e9a3f 0xfec1a04d2383f6 0x119463543fb82ee 0x30ee2588c3a98d7) (w 0x31e2618c70d1861 0x345e94c7988b2 0x2c7635d8b1c97a7 0x31a25c8c1df1721))) (q (q (w 0x1c645764c6985d6 0x34960fe8a9295db 0x173a51ec2051479 0x240404d278b2a) (w 0x9ec180407f80fe 0x10f4250408185fe 0x2c09842ff8946 0x1c2458e412b8256)) (q (w 0xc061eb8ad08263 0x2d32250c555112d 0x152421d44a38442 0x1a545ef48978a7a) (w 0x2b4637286e916a6 0x2c7609183af0afe 0x96a5a9ca4b0fed 0x251a5efc23900c2))))))) (q (q (q (q (q (q (w 0x15e44054d298e16 0x34b622f86e89a57 0x34be257813709c1 0x1a7a698c1191241) (w 0xf411d4d338d76 0x34de09b84de9a6b 0x34e6037824304d9 0x34ee0068009025d)) (q (w 0x13f269ec41d1291 0x150c2614d3f896e 0x26442614d418876 0x1d1408149918aaa) (w 0xa1410f4d438e52 0x143410581789a8b 0x352663580349a8f 0xd024f0c59d13c1))) (q (q (w 0x7843ed4d4b82ca 0x11ec2f74d4d83ae 0x353e2bc86e688f7 0x2fea6a8c5b309f9) (w 0x13fc64f4bfb8d0e 0x1a041448b009aa7 0x16427d4d558cfa 0x13c27d4d5780aa)) (q (w 0x167c3764d598096 0x16a446c4d5b8d6a 0x168426f4d5d8276 0x1e6c2124d5f8276) (w 0x2276182889c9ac3 0x126c6b1c4990885 0x359e32986e09acb 0x28426b4c69909ad)))) (q (q (q (w 0x11242e64a118276 0xf0c6324d6b8b9e 0x2004281887098cb 0x140428787fa9adb) (w 0x90c1374d6d9ada 0x1dec3d94d6f80de 0x16f268dcd1b1ae3 0x78c1f44d738a56)) (q (w 0x2840e54d758786 0x35e60a084de9aef 0x18b26bdc8a5067d 0x35f62fd82450c82) (w 0x1a46bfc7290e71 0x874399875e9b03 0x1dd43a58b4a9b07 0x8ea5a5c7330e5a))) (q (q (w 0x1bca11dc7710ece 0x14145d44d858b4a 0x163429e85cc9b0f 0x1ee42ca86f29b13) (w 0x121c2214d8b8d22 0x1c345e48af70a56 0xe8c59b88cb08c6 0x363e61883cc9b1b)) (q (w 0x53427b4d8d9b1a 0x11746964d918972 0x29f634d8a7c9a5b 0x203a6c9c6970dc1) (w 0xa7c0db4d9581e2 0x35640b84d978542 0x52c19e4d598292 0x52c5044d998d3a))))) (q (q (q (q (w 0x1dcc3d8855c9413 0x2e2c21884fa9b37 0xc8c00d8d829b3b 0x22405c4d838642) (w 0x18326cfc07115f2 0x11b433e4da1845e 0x27426d1c6630dda 0x9fc1d94da583b6)) (q (w 0x4e43964da784f6 0x36ae0628d429b53 0x36b62c9858d0f41 0xd043e8823f12d9) (w 0x156407f89ec92db 0x36c608c8a0c9b5f 0x27ea6d9c9050e0d 0x152c4a049fb86f6))) (q (q (w 0x33462d48cd09b6b 0x10926dbc04f085d 0xcfa6dcc7a10f2e 0x33c0bc4dbb8296) (w 0x7640af4dbd82ee 0x370607c815c9b7f 0x187a6e1c65d1ab9 0x744b44b7d96fa)) (q (w 0x371e32688e49b8b 0xcf26e4c7110e01 0x351a5fac33b17ea 0x46c0bc4d478236) (w 0x25a400f83269b97 0x373e20d86309b9b 0x35826e8c06504b9 0x106c4e54d618e6a)))) (q (q (q (w 0x374e31989cb8686 0x18126eac0310831 0x5ba65fc607197e 0x15452a4dd78226) (w 0x514085817494ab 0x376e0a581769bb3 0x10ba6eec1db1285 0x12c46a94ddf8a0a)) (q (w 0x15c42588c149aa7 0x378e48b84f69bc3 0x1dda6f2c2b511c9 0x25526f3c36d06f2) (w 0xe044724de98a96 0x37b610d825e9bd7 0xfba6bfcd7f00cd 0x94417c4def8516))) (q (q (w 0x37ce0fa83ec9be3 0x13f26fac14b0681 0xb341f64df7922e 0x13e45da81709bf3) (w 0x37f657a82589bf7 0x10c2625c0591895 0x19844724dff80b2 0x380e18f83ee9c03)) (q (w 0x35d2702c6af0d99 0x1ccc3b44e0786fa 0x382e10b83269c13 0x10c2706c11702e5) (w 0xf0c6304e0f80a6 0x384e01782329c23 0x96a70ac3050641 0x3e45794e178c2e)))))) (q (q (q (q (q (w 0x386e1de8b6a9c33 0x38762358bfb09b9 0x2bea70fcb270f41 0xee46214e218eee) (w 0x1ac428f86ca9887 0x224c0aa88b09c47 0x173c29f8afa9c4b 0x4f439a4e278b9a)) (q (w 0xdd43664e29826e 0xa1c4724e2b8d66 0x38be3578a289c5b 0x19f265ac1f51969) (w 0x17ba718c44908a6 0x11243414e338a2e 0x38de1dc83e89c6b 0x192c36584490cf9))) (q (q (w 0xf041de87749c73 0x38f652d88a69c77 0x10ea71fc4a71321 0x15e46144e4188e6) (w 0x4844f84e438e32 0xd0411a861e93e3 0x391e342861a9c8b 0x2392724c65d1452)) (q (w 0x46c0ba4e4b88de 0x393e0eb89c89c9b 0x3832728c28f0d05 0x1a3c4b94e0d83fa) (w 0x11cc3404e5393f6 0x18409e815c9cab 0x3966023825c9caf 0x1a0272dc425007e)))) (q (q (q (w 0x2b8272ec47708da 0xdfc71d4e5f83e2 0x1146d54e6187de 0x129c44984dd1cc7) (w 0x396c6708e549ccb 0x137402287350f36 0x2bda72ac4a71126 0xa2c3ba4e678e16)) (q (w 0x97c39982af068e 0x4f41f683ef04ba 0x87a734c15502ae 0x97412c81591bde) (w 0x32f439384c282b3 0x185c46a867f0896 0x1ccc39a875f02b2 0x224c2708e5d0842))) (q (q (w 0x39c07b84a71cd2 0x192c3414cbd85ca 0x38ec6c24def8942 0x39a620789690f22) (w 0xc241a7834907cd 0x1e4c2078d409cd7 0x39b629186909a83 0x169426e84731719)) (q (w 0x1dec3d9855e9cdf 0x39ce21c855e9ce3 0x396273acce109b9 0x38a439a84e100c2) (w 0x150c35886ce9cb3 0x11ac29e87a09cef 0x173c26e8d6b0b9a 0x2afc4054e79894e))))) (q (q (q (q (w 0xd3c1844e7b9036 0x97c153823c869f 0x15dc2214e7d84b6 0xbc09445678ace) (w 0x97a73fcb49169a 0x11c12d4e8180ca 0x4f403084e11d07 0x3a1e35686ec9d0b)) (q (w 0x9cc11e4e898dce 0x39f46a2821f04ba 0x3a363b58e7c9d17 0x3a3e30b84730876) (w 0x574238806312d1 0x149c226813b09c2 0x334c25384c5098e 0x3a4e2bc884e9d23))) (q (q (w 0x225c26184470ba1 0x1cd46a28e849d2b 0x237272cc7611cb2 0x21244278851075e) (w 0xd2c0e34e979016 0x2dbc05083bb07d2 0x1ae434840a1859e 0x56473583470c2a)) (q (w 0x1d7c05083ef07da 0x1943a087331ac2 0x76c5088b2700c2 0x3cc21d85551d2e) (w 0x3dc0738e5909c2 0x16a429d84a7062e 0x1384238851f0b2e 0x129c748813b19a6)))) (q (q (q (w 0x1d943af8e8a8d73 0x1c1a74cc72b0e66 0x351472d4d0f9a1e 0x1ca43ae84211d0a) (w 0x39643cd877d0f06 0x202c7498e968f07 0xa1c3414e859092 0x264436986b3071a)) (q (w 0x111c22787831d0a 0xc5c72c84e10876 0x1e0e2538d5f0986 0x2bd43488c0f0f75) (w 0x56473583470c2a 0x357c05083ef07da 0x76c593874100ca 0x3584399875f1cb2))) (q (q (w 0x3dc25384e100c2 0x1e0c508831701ce 0x3cc35c85970b52 0x11c474880e701ee) (w 0x334c253813b09c2 0x5665a38b3a8143 0xc5c72c843b0aaa 0x3cc07084a71abe)) (q (w 0x97235cc0e701ee 0x2cb23c1c25b1a8a 0x2cb634182d31682 0x562735c3a11675) (w 0x113c1ed8317165a 0x39643c9840f088e 0x1ae425384c3062e 0x138423880f301c2))))))))) (q (q (q (q (q (q (q (q (w 0x28425380f701ce 0x2866698e910276 0x25a235cc0170e4d 0x13840ae8471002e) (w 0x3a1600b8160965b 0x113444985271659 0x4ec25384c5098e 0x1a417486829d23)) (q (w 0x1ae439d8447089e 0x3dc508803f0e56 0x4ec2708e9101ce 0x3a4e050881f094e) (w 0x10ec39a803f1421 0x147c40f84e108e2 0x2374676882e9d2f 0x3a5c2aa882d075e))) (q (q (w 0x209c74984c30a76 0x3cc40380e701ee 0x129c09d88931d22 0x10ea749c0a1103e) (w 0x57c01f87351d2a 0x207c74981f50b1a 0x11c474880e701ee 0x4ec44984a709c2)) (q (w 0x39ac4034e938142 0x3a4c74880e101e6 0x39841f640a18142 0xe3a730cb5516de) (w 0x185c3794b15962a 0x3a5630b8e7c9d27 0x3a5e5c6847311c9 0x2cb274dc41d11c9)))) (q (q (q (w 0x11342938e5712ce 0x334c25384c5098e 0x18465e842492cf 0x4ec27084711422) (w 0x129c0738e590f36 0x38fc21d4b2d81f2 0x167e2cf85a50d5e 0x3e46698b2d1061)) (q (w 0x38ca596c9670142 0x32f610287190af2 0x169c6af89910875 0x1c4c1e887030d5a) (w 0x32f441f859f1082 0x12fc26d858b1306 0x334c25380e71cb2 0x20e459686a102a6))) (q (q (w 0x167e050896701f2 0x11dc3b286191cf9 0x97c15388e50eda 0x6fc0ae496784b6) (w 0x167c07b8063168a 0x1dac74a459f99a6 0x2cb612d843b1aaa 0x167e2cf859719a5)) (q (w 0x1bc437985231c81 0xd0a6aac7331c76 0x1c6420288f71312 0x224415a8e969313) (w 0x3e47484e3f971a 0x2842cf881d1c83 0x21444678ab68143 0x2afc4024e59909e))))) (q (q (q (q (w 0x1a4274bc7f31d2b 0x148c6ad84250c26 0xb9412f4e9d8872 0x8f274fc017003e) (w 0x1c9a750c2590c2e 0x3a960228ea3827e 0x3a92753c5af0885 0x113426e88931d3e)) (q (w 0x3aa625384c5098e 0x1bc4755c3b91119 0x36e2756cc6f0d5a 0x25a400b801f1c2e) (w 0x200c2a18b8d08e6 0x113429d81331d5a 0x224c25384dd008a 0x3aa43fa8e950fe6))) (q (q (w 0x224c09987f30ffa 0x3a5625384c5098e 0x202c754c1151201 0x1142268ea29d5b) (w 0x129c26e88931d47 0x3ac6185833e9d5f 0x3ace0998831046a 0x1dbc11e8e9d1d35)) (q (w 0x1e643b687650ee2 0x3acc5aa82d916de 0x7c12f825b054e 0x11347578003002e) (w 0x224c25384dd008a 0x20c472c88488edf 0x3a343d14e9b8266 0x3a6a746c25b0c2a)))) (q (q (q (w 0x5c00f825f05ca 0x137429d88931d46 0x339a74dc76f094e 0x214473d81150616) (w 0x3a7c7514ce79062 0x3a6c50c813319ce 0x137426284c70ede 0x28474a8893094e)) (q (w 0x1d8430a87828edf 0x32c29187930d22 0x11343938969081e 0xb9c24b4e9b808a) (w 0x1ea412f8b2d1d3b 0x96c30b8d5b0ee6 0x1142268e9b003e 0x129c26e841d1126))) (q (q (w 0x1a443098d5a8f53 0x1ae44b480cb0a46 0x113420e87a9002e 0x224c25384dd008a) (w 0x1d8c3b08e8a8197 0x1d86207878b0f26 0x11cc16e864f0cf9 0x1ef43cc842519c2)) (q (w 0x97c73e87650ed2 0x1142268761003e 0x1d8e09f86b88ec3 0x11422680cb0ec2) (w 0x32e44984a709ba 0x1d867588c9d1081 0x35143ab813f0e51 0x11412e825b003e)))))) (q (q (q (q (q (w 0x4cc3b082350ec6 0x10223b1c045089a 0x1d8a3d4c3a30e32 0x224c25384dd0196) (w 0x7c70b84248197 0x11cc3d089690f2e 0x129c26e8045171a 0x45473547639126)) (q (w 0x20223dec3db1cf6 0x1ef441c8841147a 0x11340998763147b 0x1d8e06585431126) (w 0x25a42398b8d1479 0x28642a18763002e 0x28474a876f0196 0x1314263844d0266))) (q (q (w 0x32e44984a709ba 0x213a3b1c7351aa9 0xf846c2476f9d5a 0x239423584730b9e) (w 0x23921f0cb55059e 0xf82596c41d046e 0x3aa440d43e185b2 0x14f41f089449aab)) (q (w 0xf8625384dd089a 0xf846c2c76f1061 0xf863fb854d0a96 0x385e23584731641) (w 0x25a2745c13319cd 0x3a5629e844d1d3e 0x3a5474dc46b17cd 0x2843fb83e11d16)))) (q (q (q (w 0x153444984a709ba 0x3a2e2398db887c3 0x1fcc4018d8d1009 0x3a8e1e8833c9b1b) (w 0x36e2752cea509b9 0xee437984730c2e 0x7c12d82350682 0x1140998ea5002e)) (q (w 0x4cc3de4ea589ba 0x30b23dec54d1126 0x20fc42088090d76 0xf847528d8d0f7a) (w 0x14ec25388930142 0x15342a5853d089a 0x129c26284c70196 0x39245568bd48197))) (q (q (w 0x1dbe3b787f487c3 0x18ba3decabf1111 0x51c0074aad849a 0x1b944b58402985b) (w 0x3a9651a833c92d7 0x3f42a285571291 0x4c00d825e9293 0x4cc0708a9e9d5b)) (q (w 0x3abe37588930196 0x1d9c73e83c31d25 0x96c16782d90ee2 0x114009801b1d5a) (w 0x4c00d8b749d27 0x15641858e65067e 0x224c099853b1cb2 0xb947564b759092))))) (q (q (q (q (w 0x19a759ce651cb3 0x8f45b7825d016a 0x10740e583bf0776 0x1d944a4846b08ea) (w 0x65439587330e76 0x3acc07e81990336 0x129c26e8045018a 0x3abc5ba8eb59126)) (q (w 0x2012757c0cb0142 0x3a3c5c64d559aaa 0x3840ac85550a86 0x4c00d825b008a) (w 0x137418b80cb1cca 0x3abc0508893094e 0x11cc33e4e8f862e 0x385c4a44eb788d6))) (q (q (w 0xe8c19686970dce 0x129c26e853b01c2 0x114747855910ba 0x224c75780c509ba) (w 0x385e18b80cb094e 0x210c730c1d51cc1 0x36ac26e80450e66 0x130c00e84dd008a)) (q (w 0x32c44980c51c2e 0x3a3e25380a1062e 0xe2c757c2b50ee1 0x29c45c688911662) (w 0x3aee16887709d73 0x2d2275ec20b0f51 0x3a3c18b80cb01c2 0x3b0675c88029d7f)))) (q (q (q (w 0x39f430b8b8d10b9 0x5bc02e878304a6 0x137402281330416 0x3aba129c893094e) (w 0x2e344488b311682 0x2562129c25310f6 0x5bc02e825f042e 0x21ea757c1330416)) (q (w 0xc5c1298eaf1d72 0x1ccc3af872b0eca 0x1374022872d1d82 0x3a3c75f8893094e) (w 0x137400e80451b56 0x129c44980c50986 0xc5c06580e10142 0xde419342539c2e))) (q (q (w 0xf744e24e178432 0x7c192832704be 0xacc3b84e8f802e 0x1bcc18f837904b2) (w 0x1ccc5b783c307ce 0x3abe08080ed0e5a 0x385c2268e8f0ec5 0x1ccc7304763898e)) (q (w 0x3140228e931b56 0x284065883116aa 0x224c25384dd04a6 0x86414383269cc3) (w 0x2c9635b8b249d1f 0x3a4e7478b350ee1 0x1bc423986b50875 0x1ae412f4eb98de6))))))) (q (q (q (q (q (q (w 0x3ae41e387710432 0x131c2268b251d26 0x11439a872d098a 0x3a4e44984a709ba) (w 0x1bcc35a84731ce1 0x1e442074ebf8de2 0x3b064fd8ebf1c76 0x3b0e449813f1d25)) (q (w 0x1dc43b38a291cf9 0x1a241828287054e 0xc94193825f04b6 0x131c761821b002e) (w 0x224c25384dd008a 0xf1c33286f29d8b 0xf1c4e24ec78ee2 0x1e041c787710642))) (q (q (w 0x9cc16e8ea09d93 0x356c718855e9d43 0x3aba718cec91d42 0x1374022884316aa) (w 0x39847628893094e 0x94e12988329cc3 0x3a924c4cb511311 0x1ba432986e50d2e)) (q (w 0xc8c5a8c36b0e32 0x224c0998e93060e 0x3a8625384c50a76 0x3a8410d8b51064d) (w 0x131429d88930266 0x2ca46b04b51894e 0x103c21a8447089e 0x33143c980ed0202)))) (q (q (q (w 0x8645928ec69653 0x11407681010e5a 0x3a8644984a709ba 0x129c26e80451651) (w 0x2c947184b299126 0x1b1c7508b290986 0x1ed439680ff07b6 0x4043958765198a)) (q (w 0x224c25384dd008a 0x35fa594cb5101da 0x2ca47304b51816a 0x1a8466a4b2984a6) (w 0x224c09984db097e 0x3fc409890d01c2 0x2ca41ed87fd1d8a 0x2ca60508e6104a6))) (q (q (w 0x113426e8ec1109d 0x38c625384c5098e 0x38c42a183751c7d 0x86474983070646) (w 0x131c22684dd0436 0x38fa718c4a7098a 0x1d8c4278543070e 0xc941938307060a)) (q (w 0x224c26e80451c62 0x129c26284c7089a 0x2e342a2838e9c63 0x1df473e8617165a) (w 0x3a3c3b887310ece 0x96c12f8305054e 0x86c00b8325064e 0x113444984dd008a))))) (q (q (q (q (w 0x38fe25384c5098e 0x38c671883db1d86 0x11cc3d085430a51 0x22445c689910386) (w 0x3b4396885d0d5e 0x13740228e310202 0x2ca41298893094e 0x1dbe3b7883084a7)) (q (w 0x1e724c8cb490fe5 0x2714376834f08e6 0x1d9c73e4b298d12 0x2cb612d8771165a) (w 0x3ae423581bd0b9d 0x2c9416e8b2c9c63 0x130c2548b350a92 0x4c00e801b1d5a))) (q (q (w 0x13740228e4f1cca 0x2840658893094e 0x222c4b44e6184a6 0x1adc1a386f09d43) (w 0x152429e8db89d5f 0x11cc7348d169d83 0xc8c7508eaf1d82 0x86c10c8e93060e)) (q (w 0x25cc44984dd008a 0x152c2a4853d098e 0x3a4a68bc4a7098a 0xc9418387631c7e) (w 0x137402284c51a2e 0x225a3b1c893094e 0x3ae268bc5491c62 0x17342e481bd088e)))) (q (q (q (w 0x1d8c6628d170986 0x224c25384dd008a 0x20fa129c2531cc2 0x86c393415982b2) (w 0x38c60228763889a 0x2dbc5c88d7f04bd 0x11439687330ee2 0x10e42928d769c7f)) (q (w 0xf741f18b2d0e86 0x97c1538b6f05c6 0xc1471f801704b6 0x385c7188325064e) (w 0x1c9a171c045089a 0xf8e26284c7089a 0x224c25384dd008a 0x15142a1838e8873))) (q (q (w 0xa9c3988b2d0efa 0x5c12d825f1d1e 0xc9419383050872 0x131c22682e30ec6) (w 0x129c26e8045098a 0x1e3c20744399126 0x1d0e226855f0f66 0x25a43c5841d0bf1)) (q (w 0x1d0c3648691081e 0x1e9c3484743889a 0x224c09f84388ec7 0xf9221cc0a10196) (w 0x9741df8d7f03be 0x1ccc3968b6f0ee2 0xb4c3b8477d95ea 0x114c3274e3185ba)))))) (q (q (q (q (q (w 0x15542a187a09cc3 0x3a4e48283429cd3 0x203216dc2db1d75 0x1df275cc8570af2) (w 0xc1418d8b6f0522 0x34ac424477d8e66 0x3aee0fc8d769a57 0xb6c1538d7f04b5)) (q (w 0x3852760c72d0ee2 0x35fc73e4e1586ea 0xeec1df87709d87 0xac46bf825c9d8b) (w 0x64c3b881cb013e 0x3b140ea83e506de 0x11d40e543e58e5a 0x6560cc81951292))) (q (q (w 0x20c2763c9050681 0x28f474b4b7596ea 0x1acc1bb86d09d2f 0xc2c560832c86ef) (w 0x39ce21a8e729d93 0x77c348831b07dd 0x97c12c8d7f0c2a 0xdb418283569d97)) (q (w 0x3b2c16c8b6f1d8a 0x1ccc39685230a4a 0xdb45b78dfc9d97 0x114c3be832106f2) (w 0x1ccc765855f08aa 0x32526fece731ac2 0x3b2e10c831f1d8a 0x1cb407f84a71bfa)))) (q (q (q (w 0x1140808cc50f6a 0x11cc6404dfd818a 0x39dc2aa843b08d6 0x1146628dfd06fa) (w 0x3143968eca9bfb 0xde41b68e3e9d97 0x3584765877d0642 0x1c9c21a844f08a2)) (q (w 0x130c02280c50202 0x72a3bec4a71bfa 0x72a157c2af0562 0xabc12c82ab0552) (w 0x37f41e48d769bfb 0xaa40fc81ca9aef 0x19f2155c2db0556 0x1a44309867f1d3a))) (q (q (w 0x35842af864f0a46 0x2d271fc0451ce6 0x35fc04f82b7037a 0x184c155809f84ba) (w 0x2bd43b881810d22 0x1cb43a9874b0f76 0x2d4412e42ab808a 0x7e40dd80b2856f)) (q (w 0xd441738eba8167 0x6ee13b869106aa 0x1a0c0dd86130cf9 0x114c22481bb8556) (w 0xc7471f843708aa 0x1d043e487af0432 0x39cc6b0872d0ea6 0xaae06280450f6a))))) (q (q (q (q (w 0x1ebe57a8ec104b1 0x1a025a8c0b10d01 0x185c5a881cb015a 0x2b612f82591afe) (w 0x2d4616d81f91aed 0x1ebc13983c9015a 0x1d4c3a08787060a 0x72a056cd610e5a)) (q (w 0x2bc05582db068e 0x3a3430a8d7f04b2 0x149405683210d22 0x3584396855f0a46) (w 0x2d4414840ad9ce6 0xc1418d81810f5e 0x1d4c3a587410f0e 0x185412c42918e5a))) (q (q (w 0xe3c3dd82870d22 0x2bc05581ca8a47 0x3a3430a8d7f04b2 0xd341a3834b0d22) (w 0xa441908523015f 0x2b421b845508a6 0x1ed47398d610556 0x114062872d0f02)) (q (w 0x95405982ae815b 0x27e3968753013e 0xb6c15481f91695 0x1acc0c08771013e) (w 0x86418e80850d22 0x1cb43a9874b0e7e 0xb6c72a4085818a 0x1d9473e8d7f0e5a)))) (q (q (q (w 0x129c26e80450e56 0x1e9c0428e151126 0x39a42358473083a 0x331405685550a86) (w 0x31408087330e5a 0x129c26e877d008a 0x6ea042c0ff1126 0x86418e831f0da6)) (q (w 0x358439687530e82 0x148a04fc0c5008a 0x1cb43c087af070e 0x27c1488321015e) (w 0x111c22784511ac2 0x130c3938435086e 0x1140808cc5010a 0x129c26e877d018a))) (q (q (w 0x94c05080ff1126 0x3ad426140858872 0x2dbc1b783e8813f 0x1ccc39683e51d8a) (w 0xdfc1f740ad83aa 0x75405680af85b2 0x137402280c51cca 0x27a056c893094e)) (q (w 0x10e405080ad003a 0x1d8a04fc085094e 0xadc15483c906a2 0x10741a78761046a) (w 0x25240ca846b08ea 0x4cc5ba819b0332 0x399439687870e66 0x31425384dd008a)))))))) (q (q (q (q (q (q (q (w 0x113c34140ad9126 0x1c9c0cac4470167 0x1d7c6a24199808a 0x3a34348419b8e66) (w 0xb6c5a08d7f0f76 0x1cb439a83091d82 0x185c33e41bb8e66 0x1ccc3af8d7f0f06)) (q (w 0x1a440558e8c84ab 0xd1c1a4834d0396 0x5f412a81d30342 0x113c2288d610376) (w 0x1c9c21a8437088e 0x2b426181990336 0x137402280c51cca 0x2dd2055c893094e))) (q (q (w 0x3f400e84c31d2e 0x10e412980a10156 0x21444984a70266 0x1b7c3054085813e) (w 0x2ae22786d2813f 0x21f441c88cb10f5 0xf7c2fc8d8a815b 0x173c3c5878f06da)) (q (w 0x11ac239840f0646 0x3a5400183071116 0x224c25384dd05c6 0x5f626085490a7a) (w 0x66639386b91bd9 0xd343488ea10f4d 0x1e4410c8785071e 0x103c19183250f26)))) (q (q (q (w 0x2cb20cdc003060e 0xc9412d8305054e 0x1ae40cc821b1d1e 0x13040be819b0e4e) (w 0x129c26e804512e6 0x5f62a4853d1126 0x60412c8dfd0479 0x72a0ccc305063a)) (q (w 0x1a443dd835506a2 0x9dc6c541998332 0x97412f823d063a 0x6640de81e11afe) (w 0x1d94396874b000e 0x11d43d380c50e56 0x314399888b08e6 0x3b0a003c4dd008a))) (q (q (w 0x1cb4182831d05b6 0x19f20ccc72b0eca 0x1a443dd82751cc2 0x1ccc3d387c90332) (w 0x11ac2398007018a 0x40466288971116 0x25cc29e817d098e 0x224c25384dd008a)) (q (w 0x1c9c22385c8800f 0x131426180c50202 0x129c26e8045000e 0x28412980851126) (w 0x11ac2238d40800f 0x130c2e48101198a 0x114003854b098a 0x214253889309ba))))) (q (q (q (q (w 0x15340508eb2800f 0x5f600380cb010a 0x3b1a0ccc8cb1aa9 0x5640cc88411862) (w 0x6c12d82350ede 0x224c73281330026 0x1c06580e10142 0x15342a5853b02fa)) (q (w 0x172a0acc253010a 0x31439381d7088e 0x747328045003a 0x129c44984c309ba) (w 0x32c04280a102fb 0x2022003c159000e 0x7473140859cf6 0x129c44984c309ba))) (q (q (w 0x5667058ada8197 0x504270803f1d05 0x168421d8cc50333 0x1fba0cdc4a70b4e) (w 0x7041f341a1997a 0x170c738837b0fa6 0x385c2268b010d06 0x397426284c70a4e)) (q (w 0x6544b441bb85ca 0x74e2d081011cba 0x94e73884531c69 0x129c2d081d30986) (w 0x32c212ac0ff1cba 0x9d6305802b8056 0x94e72e851f04a5 0x2ce57d80b30875)))) (q (q (q (w 0x171c341844f1601 0x66410c831f07de 0xb9472e80b3198a 0x2ce2c684a70376) (w 0x33141f7831f0331 0x2cc26188970b8a 0x129c0dd82e51cba 0x129c17281bb04aa)) (q (w 0xf4458f40b3800e 0xc9c10d89688377 0x96418c869084ab 0x19fc33082b30f4e) (w 0x1ddc3dc8b0105a6 0x39c43bd8373070a 0x169c56782550876 0x21f212ac44d094e))) (q (q (w 0x149c12a42778e32 0x95625384c5098e 0xf444828d2b1acd 0x162c42f86bb15ee) (w 0x349440c429181fe 0x2224427880310f6 0x1c3438588488557 0xacc13b88508567)) (q (w 0x3fc155829104ef 0x1c050859704aa 0xe1419340b38166 0x6843fe42558432) (w 0x1c2d480b28343 0xa462d3843a8167 0x1cd215bc3070e6a 0x13842d3843b027e)))))) (q (q (q (q (q (w 0x2b3415b83230e86 0x149c26285550a96 0x38c215bc4a7098e 0x10c12e840f0f1a) (w 0x25a423884e10076 0x1e443d342e3860a 0x11dc021861f081e 0x1d0c4b4869109c2)) (q (w 0xadc17183230d92 0x13142aa854b159a 0xade25384c70a4e 0xe1c1538b2d12cd) (w 0x96c12f868d060a 0x86c00b8325064e 0x149c2aa82b70002 0xade25384c5098e))) (q (q (w 0x1304368844f0335 0xb8e18e831b0d12 0x130c0cdc5550335 0xadc253831d05c6) (w 0xc661e8870285c7 0x2d218dc31f0da5 0x19c27082b1037e 0x3b0473e842504b2)) (q (w 0xdd41c387750f5e 0x1ce4399831b0642 0x114439587650e52 0x103c21a8447089e) (w 0x40466287930f36 0x130425382e301da 0x4044b44067856e 0x1a443598e308563)))) (q (q (q (w 0x103c3c5878d0bf2 0xec021825d0c3e 0xac4238847709c2 0x39dc05584a70202) (w 0x13040338199063e 0x2cc15b84a705c6 0xa42033c0a1000e 0x7041f740ab998a)) (q (w 0x71a148c2e507ce 0x60416882a903f2 0x1e7c34886b311ca 0x11c210804104ba) (w 0x1d440a084e1007e 0x129c734843b0eaa 0x169c2aa851f0a96 0x86418f80ab0522))) (q (q (w 0x130c28f85550336 0xadc07682e300ce 0x2cc56680070142 0x248419f4067894e) (w 0x24843b040b38fea 0x16a4059c0b31b1a 0x1ecc2af819f03aa 0x165c12d82350ef6)) (q (w 0x6418483530692 0x44001801f002e 0x1e743b9878b081e 0x131c22685270606) (w 0x2842d384a7098a 0x332001c067000e 0x2d62066c17b027e 0x8dc16c8b6f1456))))) (q (q (q (q (w 0x6473e825b04be 0x33439a801f002e 0x10ec738876903aa 0xc2d3844d0f3a) (w 0x131426380070a4e 0x44b44019894e 0x103c3c8875e82f7 0xec02187830337)) (q (w 0x25a4000847109c2 0xf4457b41f98002 0xc2c158c8411062 0xc2c41f42b784ee) (w 0x96c11a80b3056e 0x1cd4008801f002e 0x39c42d4858b019a 0x11340fc80190876))) (q (q (w 0xc2638527098a 0x129c050800700ce 0x1c2cb80070b4e 0x13842108e5a8007) (w 0x25240cc81411a8a 0x1d7c3ca80eb01fa 0x129c3ce87791ce2 0x642ab82528033)) (q (w 0x6628f85a705ca 0x26cc059c921156d 0x7e618580cd941a 0xade41f88031112) (w 0xb462d085a71b89 0x130c0cac2e5032a 0x214200cc4a70032 0x9dc1588b491d92)))) (q (q (q (w 0x3842c582b70032 0x19c00380a10b52 0xe00385970006 0x2a0a00cc01d1ac1) (w 0x201443e88510416 0x291420142b184ee 0x194c11942e38416 0xc6e17286828613)) (q (w 0xa158c2b11081 0x2c2a18ec2510d8e 0xe341398b410516 0x1e543cd877f0ed6) (w 0xc7e6d584e1084a 0xd261288597000d 0x1384021803b0f05 0x64c0cb81c68087))) (q (q (w 0xddc39882a90da6 0x1d7c14287490206 0x11c3c1825d0eae 0x504270803f0082) (w 0x2d2023c0050332 0x1cb41bb8d7f05b6 0x6fc0e28dab1d32 0xc7c36940b5818a)) (q (w 0x1e543d286910d66 0x6421280eb018e 0x114402380b509c2 0x169c1688447089e) (w 0x1c25384c1003a 0x9442cf80670006 0x1d7423880428033 0x40c3a287470ee6))))))) (q (q (q (q (q (q (w 0x2482002c0050002 0xc2c673804397fe 0x1382023c7f51016 0x39f205acdab1b72) (w 0x1d9c05a80130036 0x155400285a71cd2 0x6426185590a3e 0x167c03384a70006)) (q (w 0x263a00cc251000e 0x82c1718407057e 0x2a6c5fa401b8e26 0x66205ac30b07a2) (w 0x38c43ad872d043e 0x19c2538def1682 0xb44227837704a2 0x3f40758251000e))) (q (q (w 0x3ae25385590986 0x204a081ce6b1035 0x204a0c9c1fd0416 0x6c38241979cd6) (w 0x64c0e2ca450333 0x39ac3f742d18e26 0x11c081819705a2 0x101c34b8a5c8207)) (q (w 0x210438983d10632 0x20e43f988311216 0x167c07585a90206 0x944003858b00ce) (w 0xd2400c860f01c2 0x11a00cc2510006 0x642cf84a7144e 0x213c12880671062)))) (q (q (q (w 0x94400385a9063a 0xb462a588b0808f 0xc2c50c889f1025 0x19c2cf87fd1072) (w 0x64168804704a2 0xb8e6988a3c85b7 0x1c4c1858c0917f9 0x40c17188050fde)) (q (w 0x210469288088207 0xb6c50c81030fe6 0x1c2c580670b3e 0x64168804704a2) (w 0x1c2d482510006 0x654003401984a2 0x129c12880190986 0x96430a87a6808f))) (q (q (w 0x1b245b7821f0d22 0x1d6c14883710702 0x13842388e690f3a 0x129c6a18dab018e) (w 0x147c00c859f00ce 0x39642aa8251000e 0x11c28f8555000a 0x167c0338007094e)) (q (w 0x16075801904a2 0x131c023c5a712d1 0x13142aa80070a4e 0x1e12884a7000a) (w 0x640028e9f098d 0x9440018007094e 0x165508db28007 0x204c1858115065d))))) (q (q (q (q (w 0x2122003c7fd1072 0x2a844a74019815a 0x1aec4d9832d1b66 0x1c0a033c87d0616) (w 0x1aec46780ad920a 0x201440180c78e16 0x1fc2075c7f30ffa 0x265a050c0030142)) (q (w 0xc2c5fe8221073e 0x65607c84c48207 0x2012148c8310fea 0xe5216dc841032a) (w 0x101c20182e385d6 0x81418ec3d10e26 0x3e44c18839063f 0x291438981988693))) (q (q (w 0x209c1058a05104e 0xf320ccc003094e 0x101c204834b873e 0xd3e1e68402869b) (w 0xd3417582f1131e 0xd4668a8968869b 0xdac1978a7d0da5 0x2d1a1a9cc230452)) (q (w 0xd564018c2301e6 0xd4a1bbcc631025 0x129c1a9c4c30816 0x3841aa80e10142) (w 0x371a1aac8b10142 0x1b4c15286b3089e 0xe361b583950d9e 0xe3416683d10809)))) (q (q (q (w 0x130c2d385a103a6 0x1c4c07f87ef040a 0x165c40187fd0fe6 0xe361aa84a705b6) (w 0x100c20482f10799 0x165c1a4838c871f 0x129c1aa82db0142 0x165c0cc42db9162)) (q (w 0x349441341998b16 0x207407f88070b2e 0x129c41784c50332 0x343a0ccc2db0006) (w 0x182c1fa86970c92 0x8a46118a8f065e 0xd440e785c7069a 0x1634261840b003a))) (q (q (w 0x3842c584a70b26 0x1c4c10581c48693 0xd241a9887a838b 0x162c07081c5094e) (w 0x242c07f8192838b 0x1b3c35683188693 0x20e4389838f06d6 0xffa1a8c58b107e)) (q (w 0x1b4c1b5835387a2 0x130c0e98ad7059a 0x16842d38101094e 0x165c1a4835110ba) (w 0x66616d8199038a 0x217a0e2c4db13c1 0x66642188b10332 0x12fc0d080ff1b19)))))) (q (q (q (q (q (w 0x32f44c141a18d8e 0x316407c84bf1072 0x165c26280e10342 0x162c35084a709b6) (w 0x237a0d0c0a10332 0x237c20341d3872e 0xe3c1d38397079a 0x38445842db8e1a)) (q (w 0xea42bc88c286a3 0x6c40e80ff100e 0xf3438284c501c2 0xc25388271862) (w 0xf34200401b8e1a 0xe8c6848c3111be 0xd2416d43558e1a 0x165c00d8355098a))) (q (q (w 0x6840cc858b094e 0x6c41b088de8037 0xea42bc89230806 0x38415880ff1036) (w 0x21f4105827702a6 0x1ea468488de8563 0x100c1e588de8693 0x237c57543558812)) (q (w 0xe361aa83971596 0x20bc0e282b10989 0xc25381a10036 0x2b04611401b8332) (w 0x384001881f0343 0x23241d880ac8563 0x20c407f880b1a56 0x22c435d858b0562)))) (q (q (q (w 0x165c0cc827710a2 0x33bc19d401b8036 0x25b4140831106d2 0x6660438034815b) (w 0x1382158c37d0da5 0x57c1e4c735007e 0x129c0fa80e71c52 0xfd6344832087cb)) (q (w 0x39c09d83c91421 0x1dc3f143c9894e 0x10de3208c6c881f 0x10e61b683790ee9) (w 0x22c40708cb30141 0xc066882e88a3 0x32cc18588b101c2 0x33622888b101c2))) (q (q (w 0x11563fe80f91071 0x208223ac3f50d9d 0x33441944778006 0x66e0cd821c819b) (w 0x1b3c3448cdb0642 0x334158837d089e 0x129c45884c3003a 0x32ca00dc01b0006)) (q (w 0x6c42e40cd86a2 0x148e2ba84428037 0x12293c1f10fb5 0x301c5fe40058d76) (w 0x129c41788270e16 0x6822afc30b0006 0xd4403381a18e16 0x3342af40678abe))))) (q (q (q (q (w 0xd4600d858b0b2e 0x260c3f780ff0fe5 0x15d61ce88c88abf 0x1f622cfc70b0af2) (w 0x17160e7820315c2 0x1f6a1a8c3511065 0x73c0ff820915c2 0x3ae42ba880c8b8f)) (q (w 0x215c3858af707ae 0x165c458835101fe 0x6e42f801b0b16 0x253a1a8c0f707c9) (w 0x308c4d98005800a 0x8a44cb43e58616 0x56a2fcc3af0b97 0x8a421b461583a2))) (q (q (w 0x54406783768c3f 0x212455f8a750486 0x3dc1e443778616 0x10ec1bb83c99b4a) (w 0x136c2ac85550b4e 0xc413801b0a3e 0x36921bbc5970ffa 0x641f286b381c2)) (q (w 0x162c3fe837710f6 0xc413801b0a76 0x89c05940198b2e 0xeb400240b38442) (w 0x1c2ac887b132e 0x209c00c81530166 0x165c00d858b0006 0x10c55b40058616)))) (q (q (q (w 0xc05088071812 0x4cc65d40078616 0x10e4828b9a8033 0xdde18583ab1346) (w 0x90c19d8c091209 0x308c1f2c10d001e 0x1b261858377111e 0x308c1d580431341)) (q (w 0x1b2400340438616 0x14102801b0ab2 0x8846fc82668d93 0x12c19d83b9120a) (w 0x1b4618581510486 0x1b240078243067e 0x1c021810d023e 0x136c185801b0ab2))) (q (q (w 0x1c4c08146c9839e 0x10ec1e4880a8207 0x2b9c19d43c98fde 0xa6c55b890501ae) (w 0xc2c0db81b10666 0xddc44783e5111e 0x40c1e486c90616 0x15642aa85a7000e)) (q (w 0x6c29d80050a3e 0x268447543778b16 0x6c21f2c3d7120a 0x8fc0a889a101ae) (w 0xf94446833b0486 0x77c3ec46df8616 0x88413382f30da2 0xcfc19d804b120a)))))))))) (q (w 0x47c6d2800f0486 0xddc36f80e1021a 0x169c08183c90d92 0x1554185851f09b6) (w 0x14ec0028559000e 0x1bbc58b0036 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544992735355641897),(2,42373686073567791272189826994809774132),(3,631404130127532503670473793564),(12,83018967064646),(13,38085627898353250938314837),(16,792726454290980997),(21,98967322140813),(33,1148517422124474516),(35,3505286745805134798852),(51,347130055597867035087642722608288904175701),(62,756695457309204614),(63,92369178460297),(64,105564995911824),(66,5756059760215013621788),(72,544759511306622050728527675525),(79,9335070436322008604836),(80,6198790622437203173461),(85,235235811505279897966051762182),(86,5172633483635360607147068117819544),(87,292758717542432797),(89,1148517422124540057),(90,77380661330747888367894688),(99,9408979012007554154677),(101,232760535889618931535023636501),(102,815244447461335125),(117,549711873971165366796736167960),(119,144131132672245765),(129,9408852909566773862569),(130,25389360799403214108672004),(149,954862087519273109),(152,1148557009912176828),(172,633901773380059428508748128276),(189,405366852517666823),(190,240188780772717486578908463125),(194,9224371956933029240979),(201,869283249036984348),(202,414377900465627161),(203,8265010639265696841756),(204,59243416400319521383055493),(205,2804215871770080878596),(208,9408979012004802273428),(209,102265387180181),(215,66498963579883003948712076),(221,140204712902849),(226,139644487065687),(233,1139516821281841321),(252,140199880499348),(285,2140029502325107515398),(288,1040433780048076967),(297,37480537763218633274032156),(298,238715522013962260),(299,1121523314164293729),(314,8707881124070914588813),(315,1157564200911634496),(316,220455974060076),(328,58035080853966462424596544),(341,76166975773727347460767768),(343,423364206113587226),(344,563009333223759925),(345,1157565308946088000),(347,9297825615172019322904),(360,563003285574426644),(365,1148557006153785504),(369,869298643810984093),(382,864796143695265936),(383,15034097808),(384,1153061707843117231),(388,9335119953376042066052),(396,1153061709118423233),(397,486445939729899561),(398,9408852893622244475037),(399,1148541612990996637),(420,9335065917328211648672),(421,1148524020670898357),(422,9445881489759290073248),(423,9445881489759759859872),(424,123616244115806033954414613),(425,1148524020469465248),(426,1153027620096778400),(434,124258908332187),(435,68727664451629),(443,347118091126000124882616811933992502337588),(454,1153060605781156000),(455,9445881489759759835296),(458,106115557081245),(462,139100905914525),(474,9298023809294114586780),(475,1135011022027219100),(486,140200686117036),(496,675609770074103902),(497,3136315798696392441860),(498,9408699764637844086932),(501,571992890830880800),(506,67623992074276),(509,77681453772965764817666184),(519,92919001325584),(532,8302007728900203028615),(539,127006747730084),(540,1819489987679658030),(541,224306412503116),(552,54709501692753113550348373),(554,8264952076524132671509),(570,563000534983155748),(571,756671264831758421),(573,9445746396616225054880),(592,68725181653069),(593,1139516820744937641),(596,53332421550148),(605,67623522172948),(628,9187523506980572004504),(633,14966907031),(657,1139534415615705294),(659,5756032705080064180249),(687,810733705034899477),(689,123709890928846),(691,123709890871453),(698,9445881522747256193181),(707,1135030266232471708),(708,4685909891720541642781),(711,1783495277937418316),(716,1121517267924459668),(719,1148557008301310109),(738,68008017912063334296305688),(739,8301759996826306986012),(741,12617949353),(746,9335178524913900683425),(764,139100369002653),(778,15944596504596),(783,127006747828393),(819,38387490413869084560539692),(820,130857454854319),(849,1153058409375604949),(853,140754200232105),(857,81919455272985),(860,342311506039349254),(915,342311506039324676),(916,213856219611140),(917,216055242866692),(918,218254266122244),(919,1153027620096827559),(920,213858904293420),(921,222652312633348),(922,224851335888900),(923,959366236768223379),(926,3252489),(935,3318043),(936,3350811),(940,3219749),(941,3252517),(947,3252519),(950,216057927548972),(952,217707194990636),(954,222105241501740),(955,224854020571180),(956,216060075294796),(957,220458121805900),(962,3350845),(964,127006345101462),(971,3252551),(972,3318087),(974,222657145061452),(976,217709342736460),(977,27381252195),(983,17282053177007426723718187985863229444),(987,140204712665248),(990,9298028307393566195836),(991,54429382639636),(992,1134992872366907445),(994,18135842856281024290144260),(995,200665972908036),(997,18135842856281025699545094),(998,1044962122311188649),(999,9445872513899875238061),(1000,140199679328406),(1001,292763116058705949),(1002,382851052867067933),(1003,117108257235078),(1094,12752167062),(1095,846776247090651269),(1096,69827377741886),(1097,51682885672982),(1098,6383316631413488566420),(1099,1837521980522930254),(1100,69825297276990),(1101,53332152991769),(1102,382838957635182617),(1104,9408812373322977894598),(1105,7564052382712138514580),(1106,1071984270166614182),(1107,69827176489022),(1108,1153061708313116883),(1109,51682885394454),(1110,77380587570808037050065044),(1111,1153061709319864540),(1112,50583374045204),(1113,99516071190662),(1114,69827377725500),(1115,270245118056046617),(1116,1148557009912430812),(1117,119307280253012),(1118,119305065365528),(1119,119307280253024),(1120,119305065463832),(1121,1148557007965921468),(1122,8302025742199402438809),(1123,1157494381789249600),(1124,1153061709319733436),(1125,1148557007965921461),(1126,77077323035185857238147232),(1127,9408979012007419617453),(1128,119307280056404),(1129,1148557009912398040),(1130,544996034964226096),(1131,119307280056406),(1132,572017632124526614),(1133,1153061709319864508),(1134,1148557008301686972),(1135,106115355779241),(1136,117108257234996),(1137,84122639433780),(1138,3320765255823988736044),(1139,117110606307475),(1140,117110136283270),(1142,11946606655),(1143,9445872513898734166197),(1144,990910129817165977),(1145,104464947265671),(1146,9445872513898734067869),(1147,9445872497403912134830),(1148,105007722922016),(1149,9335025395928627650708),(1150,105015844151461),(1151,119307280253014),(1152,139100368904340),(1153,104465350074518),(1154,17114325164),(1155,140204713124072),(1156,9297843613625530097688),(1157,6641553030194527731764),(1158,725165861937872960),(1159,139104932864153),(1160,47834460618772),(1161,68010047053911997807755400),(1162,69825498669118),(1163,14161330326),(1164,1139534415481462938),(1165,46733808001044),(1166,9445872513899069612189),(1167,84122774061188),(1168,10268893316),(1169,9445872482559699689625),(1170,990909030103941253),(1171,119861063303365),(1172,563017030140600349),(1173,88515048603696),(1174,1044959373397991630),(1175,1139529467276443853),(1176,8117549295912521187534),(1177,869298093920936096),(1178,9482747966750613733440),(1179,7969714102104837128325),(1180,67623992074260),(1181,45633759518740),(1182,35738154770464),(1183,83023128215684),(1184,53332622934081),(1185,69823350833184),(1186,69825498456112),(1187,1153061709319880926),(1189,2140029502323630850052),(1190,1135034664614461636),(1191,139100905971886),(1192,959382182504931349),(1193,139100369043604),(1194,4612100396326712680473),(1195,9298203972522273767557),(1196,12148048020),(1197,572010484829143110),(1198,69825498578976),(1199,1139538264241840292),(1200,106115020243117),(1201,13825794191),(1202,137454121795771),(1204,405366852517666820),(1205,633901772789642016568768454750),(1206,1148522370128224406),(1207,69827377856604),(1208,1139534965237235890),(1209,436895898602479645),(1210,139104127500494),(1211,1153058409375523029),(1212,9187550532977523703934),(1213,140204578291884),(1214,562985691106377760),(1215,68727664549933),(1216,53332622442513),(1217,810733700538114069),(1218,15503515688),(1219,414377898519330836),(1220,5192923324204900820964112870932630),(1221,69825498677280),(1222,184665178586136593),(1223,106115557138606),(1224,9334921779597931872280),(1225,104465282990230),(1226,69823350874141),(1227,12617949348),(1228,103366240927878),(1229,12617949357),(1230,98961750958101),(1231,130306356584580),(1232,103915996954781),(1234,68725651431484),(1235,563003285440069692),(1236,141304224751742),(1237,851279296895164548),(1238,382843355278901268),(1239,85767611424789),(1240,103366241173637),(1241,99517749108884),(1242,382835108740366361),(1243,9664471121),(1244,66497856775238581375606917),(1245,1139548159443697837),(1246,69825498578969),(1247,139104932921537),(1248,1139538264241578148),(1249,864776896871931929),(1250,69825297104947),(1251,53327991848968),(1252,436900846605959197),(1253,7342659923133277651031),(1254,1153061709319880894),(1255,76169411045732989051043988),(1256,47830903496724),(1257,88516524711956),(1258,238708374114467845),(1259,136903762026582),(1260,136903760986196),(1261,7084252354570109820981),(1262,141304224751680),(1263,69823350931488),(1264,139652338819167),(1265,1044959372659425413),(1266,562985691106320416),(1267,4612122903328927850521),(1268,53332153073696),(1269,68725651243059),(1270,563000534983155732),(1271,12751913011),(1272,990910679572783237),(1273,136904768676053),(1274,66498779337643682792120370),(1275,137454121820307),(1276,136904768659609),(1277,382841706011574301),(1278,554659403773521579766935830664),(1279,136904768675993),(1280,562996686222671901),(1281,62870046267194771252543621),(1283,68725987065885),(1284,999917878962200729),(1285,53332488675393),(1286,99517748904069),(1287,69827176415279),(1288,47833118089224),(1289,972895731307806868),(1290,562985690770677785),(1291,69827176357953),(1292,562997787881611284),(1293,562997787881807901),(1294,495453140528291910),(1295,4058752127208035762198),(1296,9445602264933125587089),(1297,9445881489759759761553),(1298,140754200305879),(1299,562996688168656916),(1300,69827176489054),(1302,140754200305877),(1303,139650863194285),(1304,127558852591782),(1305,136904701427878),(1306,12953575596),(1307,117657945956485),(1308,77380070868302693309612176),(1309,8302007728900404797638),(1311,12617949317),(1312,118761685827731),(1313,14429642884),(1315,1148555359034204353),(1316,8302003222551192674454),(1317,79167588868105),(1318,17181909223),(1319,13356122247),(1320,103366240952454),(1321,139654017376430),(1322,972869339471618183),(1323,7969808689242353901701),(1324,1153027619291398301),(1325,554003234286264390),(1327,8597155632980245651604),(1328,77380661420841874503508146),(1329,9372080980673323565141),(1330,70428452361209934345814166),(1331,11946737687),(1332,972865490711134341),(1333,16711999704),(1334,9445602264932722991264),(1335,138001327235220),(1336,572025877857533981),(1337,1153027620096704657),(1338,140200686010534),(1339,68010268703105347361185942),(1340,1013431976379195542),(1341,126451958226985),(1343,1035944471051493460),(1344,1044962122310688903),(1345,9445872482560035258516),(1346,968391031027835033),(1347,1044959369370869893),(1348,619037123143232545580559597714),(1349,69824827531289),(1350,124807187701924),(1352,9445809432165856174240),(1353,1148541612990922909),(1354,77380587521266241387331744),(1355,1067447680156934276),(1356,1017921279804940452),(1357,1153027619425738912),(1358,127005539614855),(1359,1144019870616305812),(1360,16040476847),(1361,1153061709319389359),(1362,12148138134),(1363,9408852906269715611798),(1364,292768064666411040),(1365,11141300287),(1366,1044962122311188615),(1367,572016533284118576),(1368,864770297587703849),(1369,572025877857574941),(1370,1153027619224289430),(1371,140199880654998),(1372,66497856797758229383905413),(1373,69827377684545),(1374,864788446912512165),(1375,140200686035094),(1376,1153061709319479477),(1377,6494006103054195196039),(1378,9664077865),(1379,12752167047),(1380,9335065929974743187604),(1381,139101174472878),(1382,562996688168853533),(1384,77380587498746592842129556),(1385,9445872513899606802629),(1386,138548934615101),(1387,4612176960270029594628),(1388,138004548583588),(1390,69827377684542),(1391,1035926878865449012),(1392,35738288914449),(1393,99517144965253),(1394,810733703222796349),(1395,92919940923524),(1396,117112149426308),(1398,139103321989265),(1399,3136320334185749331972),(1400,436895895045480456),(1401,382843355748802580),(1402,31131979875570177766735876),(1403,1153061709319749822),(1404,106115355779217),(1405,224306882363473),(1406,1130522268155822230),(1407,53332488708128),(1408,4575283472122610548780),(1409,50583642480660),(1410,1148557009912430780),(1411,572010485097168925),(1412,572010485097603104),(1414,53332421550112),(1415,46731391868947),(1416,1148540514956067020),(1417,1153060607593251003),(1418,37479061866046405432672284),(1419,37478951172067865758367772),(1420,468430992672219143),(1421,122604070322238),(1422,1153060607123431581),(1424,130299510718544),(1425,53332488593440),(1426,8523595835),(1427,1787975784061992985),(1428,314465183056003779485535461394),(1429,544759510679549847462585974924),(1431,68725651243067),(1432,68725651234845),(1433,69827176046639),(1434,69825296998447),(1435,1148557009039663292),(1436,103366241058964),(1437,12617949332),(1438,1139542110049312935),(1439,468430990793400358),(1441,68725651284027),(1442,382828510462550021),(1444,139101174407316),(1446,139101174407332),(1447,2515249074903823188992562502352900),(1449,83572547723273),(1450,69825297129531),(1451,990910129817288852),(1453,1153060609606778989),(1454,4685909891720273322016),(1455,108312969494662),(1456,68723839295520),(1457,1040435979474034838),(1458,631425591586668714559125586110),(1459,8117535783463230546077),(1460,35737349513248),(1461,69826370846779),(1462,631424986680919950936589779111),(1463,1819489987478298665),(1464,1148548762098712766),(1465,999917878962176132),(1467,139103053660317),(1468,9335115471767049961629),(1469,117110941851805),(1470,549710667369743584149977751590),(1471,563017030140698653),(1472,1824027674583752780),(1473,563003286044188704),(1474,562985690770808864),(1475,9445881521098660233422),(1476,9445881522747927675086),(1477,8523395679932774531204),(1478,69827377872990),(1479,66498484090639526938181777),(1480,4362461201),(1481,1468220762757849127),(1482,468430992672694351),(1483,7674638256168252850309),(1484,53331683303456),(1486,1148538315999994054),(1487,9408961004756541432034),(1488,563017030878896181),(1489,119859250946199),(1490,140754200223897),(1491,846776247694631065),(1492,139104932864216),(1493,140204444491992),(1494,9335065929974743072916),(1495,294039193212828857576277033660397229572228),(1496,5192923322692747399739050514710672),(1497,972895727750684820),(1498,126457663250569),(1499,69521536635570077949935753),(1500,140204444491929),(1501,140204444418241),(1502,972875386315767943),(1503,999917878962176153),(1504,563003286043754525),(1505,1153060609606516909),(1506,1153060607593250989),(1507,131404995559591),(1508,1148557009173881022),(1509,139104932790465),(1510,972895730300928153),(1511,126458804101254),(1512,69521204589670402033369222),(1513,1035946675980648595),(1514,69825901346878),(1515,972865490711117959),(1516,314465183056053325130361192492),(1517,7121298999746791473297),(1518,7121298993149721706653),(1519,3837386660635610390535),(1520,9445872513899606540453),(1521,86321931657350),(1522,9187550532977523703905),(1523,53332153073729),(1524,5903665252851260727429),(1525,136905037242564),(1526,117110136520837),(1527,972895731307823254),(1528,136904701427847),(1529,62870636553997930703454343),(1530,1035932379846656168),(1531,97314161918056),(1532,136905171460193),(1533,69825297277007),(1534,1153061707239014572),(1535,99517748977797),(1536,1013430876867567764),(1537,869299744060907697),(1538,9445872506202488479932),(1540,12148121757),(1541,972895731307823239),(1542,563003285842878496),(1543,563000535318634528),(1544,69827377872958),(1545,137454457340082),(1546,990910679573217413),(1547,124808395808902),(1548,7969754636151019479173),(1549,66498779337639292866560134),(1550,238708374383042582),(1551,136904700715105),(1552,6510329873),(1554,9445881514501254799550),(1555,1067452079008948356),(1556,9445872506202152771741),(1557,9445872513898734166173),(1558,84122774159492),(1559,9335178530960543547549),(1560,140204712665261),(1561,1787953244006555652),(1562,544758906216522944908151144581),(1563,9335178538108174377117),(1564,972895731106570390),(1565,1121518367436087446),(1566,972894631594926228),(1567,53332622934041),(1568,292768063391268881),(1569,105007722922009),(1570,77379554490089513994952861),(1571,999917878962176135),(1572,1121518367436087431),(1573,972895731106242695),(1574,1153058409711075525),(1575,633901773859697305627943149716),(1576,292763116192899092),(1577,9335025395928627650713),(1578,1139528917520195737),(1579,77380587521264590978752660),(1580,1139516820744904852),(1581,9445872513898734117019),(1582,1130525566757953671),(1583,76472860125378542650794137),(1584,69827377815614),(1586,69823350931481),(1587,990910679572709523),(1588,77379812613877415105822880),(1589,16913375373),(1591,9335178524913699397813),(1592,9408852908469007302810),(1593,1153061706366836926),(1594,8191327264458146988164),(1595,1153060608667254995),(1596,9445872495206566863053),(1597,138554371571901),(1598,999919528296767623),(1599,1139538264241610925),(1600,495453138984640553),(1601,9187469458837173674137),(1602,436884902144081949),(1603,53332488675360),(1604,69521425955105635693084806),(1605,97867676172351),(1606,999919528296767638),(1607,11141300371),(1608,8560239617486827618436),(1609,1044962118485704840),(1610,35738289143849),(1611,6567788570246478528553),(1612,140204713124056),(1613,140754200207513),(1614,140200685912214),(1615,9335065929974743187652),(1616,1148557009039925461),(1617,127005539770518),(1618,959366238378950809),(1619,972885831676248197),(1620,972895727280791687),(1621,1144037465621381325),(1622,1139548160517439581),(1623,1787985130246430726),(1625,12148088980),(1626,4612122903329531928601),(1627,139654017433777),(1628,103366643851433),(1630,5132063715993626837453504102244504),(1631,8707908162161353261224),(1632,88859885128367218314510342),(1633,15503769769),(1634,1842018980395655174),(1635,1153061709319880876),(1636,9445872513898734149806),(1637,29139004497942),(1638,572025878662783005),(1639,563017029805056045),(1640,69824827506713),(1641,51682885672985),(1642,614085967227608350223638904980),(1643,1013431976379072665),(1644,1017926228882333860),(1646,16040902799),(1647,1153059506269577376),(1648,1468229559052197894),(1649,69824827367446),(1650,9187271275161513533573),(1652,1148541614467629209),(1653,139101174407337),(1654,69824827367449),(1656,35738289143837),(1657,7969961801733610061959),(1658,116010624778388),(1659,17181909161),(1660,1139538264241643693),(1661,9335178458384990478353),(1662,1153061705090981983),(1663,16711876777),(1664,77077802650529023699435670),(1665,140204444491991),(1666,140204444549345),(1667,572025879535558743),(1668,106115422920873),(1669,70126220951341722831732870),(1670,761196308224704647),(1672,70126220951341720818466950),(1673,12752216230),(1674,53332018831392),(1675,1010197459030734808591603654679),(1676,9445602264932789985425),(1677,307037240588872628475169177628),(1678,140204713033921),(1679,1139534415213011092),(1680,6235720156976914792593),(1681,6235706646178032681105),(1682,1148541612990898329),(1683,572010484829126688),(1684,1148557009174143198),(1686,1153060606586691772),(1687,47833453633555),(1689,1148557008368713906),(1690,1324083581899038729),(1691,423386199231766547),(1692,1044928033289609351),(1693,954862087519248519),(1694,255042852133805447216663412740),(1695,999919528229519510),(1699,8301994206003068993669),(1700,76171071275208273185276037),(1701,977385583885426841),(1702,85771571437601),(1703,9335178530961348853917),(1704,9408852905719624155286),(1705,1139534415213011140),(1707,999917878961823879),(1708,67103352950413652806238343),(1709,69826371084375),(1710,69826371051545),(1711,50033618206745),(1712,3763487110841554223108),(1713,1013429776953213073),(1714,123709689569425),(1715,1153060609606779053),(1716,1022438075987951764),(1717,53332622811168),(1718,977398225181523992),(1719,1044931881915850887),(1720,191870819483724),(1721,1144037465621504206),(1722,69825498456124),(1724,51682885648391),(1725,1071984270166507670),(1726,15973802153),(1727,885524789128048197636),(1728,1475820599486753849348),(1729,18135842874295424141901830),(1730,7084238843221471821852),(1731,139104932864215),(1732,436899197473169440),(1734,7121127828872801714200),(1735,140204712665279),(1736,122060287959187),(1737,1153060608667254963),(1738,7822122094977765023765),(1739,8744747577974843482260),(1740,118211661512857),(1741,29017651170518961356374044),(1742,67103352950438941372235908),(1743,477901076598062975933941399685),(1744,1062977068563013765),(1745,572024230133956687),(1746,47833118089236),(1747,864795044384989340),(1748,1787942797505085444),(1750,1783478785128718412),(1751,562996686692458525),(1752,99517748945029),(1753,1148555359906676908),(1754,563003286044188737),(1755,117661570228361),(1756,3763541157889266212870),(1757,118209446723737),(1758,972865490711109768),(1759,13745371881480),(1760,382835107062530056),(1761,69825901289497),(1763,37782953658532082909397038),(1764,9408965514403885097150),(1765,7969952794534355206277),(1766,27203708975716163979223060),(1767,1071984270166507591),(1768,3837138962656239230993),(1769,589329282504707858800415850583),(1770,116561924366485),(1771,5903665252851260653701),(1772,7969961830870668173448),(1773,972895727750684808),(1774,69823350833177),(1775,9187491977934352736390),(1776,9335065929974877429893),(1777,999917878961815702),(1778,33551012259561783922475052),(1779,1842007985816510510),(1780,4612122914324849532953),(1781,309512213530320782689804173358),(1784,864788446912544809),(1785,436884902143983641),(1786,118210252030105),(1787,999917328065151126),(1789,4665489063924366846413394807013524),(1791,126457663250599),(1792,33551491928951996283306028),(1793,2398315446753254703125),(1794,69827377856572),(1795,572025878662881333),(1796,162179173105668),(1797,90713736257556),(1798,7969952812676565639318),(1799,126457663250575),(1800,69827377815617),(1801,810742502202318997),(1802,68723436593188),(1803,292763115857453076),(1804,382843355748802585),(1805,69826370871355),(1806,572008835561693263),(1807,27203967239144242183143449),(1808,3579073718800229974060),(1809,68726725271643),(1810,3468402264857574121497),(1811,1837537373954228256),(1812,1842020078028251140),(1813,68726724976693),(1814,27203708975711765798461486),(1815,69827377815646),(1817,5192910944804581875748044407046296),(1819,105007723020320),(1820,563017031013433421),(1821,1819524072808636460),(1822,4685968447862754295870),(1824,47834460495897),(1825,1139540463197888669),(1826,7010438348433854881862),(1827,554003234286264358),(1828,572014334193680422),(1829,33551012273072582468943916),(1830,7969952790685863182469),(1831,53332622876701),(1832,468418345805676589),(1833,436895897461628957),(1835,391835709247488007),(1837,98531291680769657035685929),(1839,35738288857105),(1840,1639378441399410732),(1843,1148557008301703358),(1844,1783494178157273166),(1846,441403896880578610),(1847,572025877991931983),(1848,37480242601799905253621788),(1849,12839492374438441771036),(1850,98531217857769513719308294),(1851,68725584339004),(1852,14610258207224705490976),(1855,76472380379406792505098386),(1856,3837138962656105013265),(1858,310765968152494085),(1859,137997233012830),(1860,76473265944723366846775390),(1861,4095636601008636354566),(1864,47834460266516),(1865,1148515773058433174),(1869,436896997912928321),(1873,140200686010518),(1874,106114818867350),(1875,1148541615004565708),(1876,139100368904345),(1877,12147933247),(1878,468400752277233669),(1879,69825297096763),(1880,12148064406),(1883,59380607868999),(1884,139103052759068),(1886,9335065917328211706009),(1887,2576173057811192995662985037332508),(1890,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614024,get4 s2614024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fc4d0888f001d 0xf94446833b0286 0x7fc68681150616 0x90c19f43c9822a) (w 0x46400781470d93 0xddc65986d18212 0xc2c00d8559000e 0xc063882c800f)) (q (w 0x3694070804286ef 0x10e2fc8103109e 0x20643858ac111b9 0x40c6d2884e8dbf) (w 0x10c36f80f3018e 0xada021c37701d6 0x31c36880eb82a6 0x1400383770086))) (q (q (w 0x14ec2c585970616 0x1c2c2ba40058036 0x160028832800f 0x1aec38183d7000d) (w 0xf5c66440078e16 0x1c2c063c7030087 0x115474841038d76 0x152c00283170ffa)) (q (w 0xeec47242b78036 0xfbc1f482d505be 0x24342d387e906fa 0x23ca16ac1cf03f6) (w 0x247c0b94377828e 0x209c26d85131832 0xf441bb8be31026 0xadc16a86a1097e)))) (q (q (q (w 0x209c28f80050aaa 0x152c2ac88130006 0x330c43b42b78036 0x138420d842105ab) (w 0x209c2538cc50282 0x1cb22bac0030a96 0xc9c183801f02f6 0x15d40bdc4c70646)) (q (w 0x147c2538e690876 0xadc424837d0aaa 0x169c002801b0a96 0x147c2d38e70856f) (w 0x15d625384c7089a 0x15d4368c13b1995 0x6c2cb87fd08aa 0x15d615b8005062e))) (q (q (w 0x1b7e424890d0f6d 0x7ec3f482e904a5 0xadc43d88130dbe 0x1cfe00d85750b2e) (w 0x36cc04583b1036d 0x19f4174865b0fd2 0x131c070873f04a6 0x114c35d853b094e)) (q (w 0x169c738844d0892 0x1b7c00d851f0b16 0x165c15b887b1026 0xefc47242538aea) (w 0xfbc1f48305050a 0xdec07f89fb064e 0x6ec424857583aa 0x162c2d382530aae))))) (q (q (q (q (w 0x21ec002801b0a3e 0x872129c2b70b2e 0x1b34394828d0eae 0xc8c1938689003e) (w 0x3e409e81371c32 0xc7c3fa42b78006 0x3904002431f8fde 0x108466187fe8dbf)) (q (w 0x2ac0a084e10836 0x1554050851f094e 0x1554734837d02f6 0x169c00d851f094e) (w 0x94c05086df063e 0x1c401417b800a 0x162c36f87ef02f6 0x5ee129801b0a76))) (q (q (w 0x1b7e40181bb0fe9 0x1b7a39fc13b0c29 0x155c2d3873f0aea 0x162c0bd80ff0ab2) (w 0x5ee002801b0a3e 0x1b7e4038d25103d 0x1d0610581ff1015 0x1b7c18ec31d1085)) (q (w 0x25ea3a1c7410006 0xc6420383b705e2 0xede38983d106aa 0xc5c36387431016) (w 0xc36f858b000a 0x1d0e129817b0e82 0xaac0dd80071015 0x6c29d858b0e86)))) (q (q (q (w 0x5ec0a982530b82 0x108466188588557 0x2ac0a084e10836 0x147c2aa8821094e) (w 0x373426340ab8006 0x15541be85a70156 0x14155851f094e 0x1c42e40ab8036)) (q (w 0x94c29d858b0156 0x213a055c80d0036 0x156429d858b0206 0x94c105801b0156) (w 0x169c2ba414182f6 0xc9c00f804682f7 0x129c0a0837b0faa 0x155c00280ff0a3e))) (q (q (w 0x207a023c01b0156 0x213a0a0c82d0376 0xc0a08103076e 0x94c18b853b0b16) (w 0x2ac2ac80050322 0x155c0bd80470036 0x1400d851f0156 0xea41aa400590be)) (q (w 0x4cc449401b840a 0x2ae6c687f4808f 0xb445c18e2502f9 0x5ee66980aa8207) (w 0x5ea081c9410206 0x1fba0bdc1030a96 0x3a14263417d8bf2 0x94e25383511c52)))))) (q (q (q (q (q (w 0x2843f9817d1005 0x173c235889682fb 0x5f40fa825384a6 0x15340bd889309ba) (w 0x1425381030a96 0x5ee1788bdc8207 0x73c09983d112da 0xb445c188930abe)) (q (w 0x2b20bec3170142 0xf4420082eb05e2 0xe9c023896c815b 0xf4435d870d015a) (w 0x5f40ca84db1006 0xc5c05084a70522 0x1c341d480ac82fb 0x1fd440187ef0d76))) (q (q (w 0x152c05084db19a6 0x14081817d0a9a 0x7d4129819482fb 0x5f444984dd0fee) (w 0x40e00284a70206 0x207c4498133157d 0x20fa0bec003103a 0x73c66a42538f7a)) (q (w 0x12fc45880e10b9a 0xa462e086a109b6 0x2bdc4e684870b75 0xd46482896c8557) (w 0xa4644981330521 0x20b440381fd0f6d 0x7f40bd43b7903e 0x5ee40c83d106a2)))) (q (q (q (w 0x155e2e784950fb5 0xb6c0e781fd040e 0xedc449813302f6 0x12543f0417b8006) (w 0x15d60e781fb0b9e 0x1b9c14e829704cd 0x44c083800f0486 0x5ca2fcc3b102de)) (q (w 0x1bc0078513020e 0xd442ba85f900ea 0x136c25f88930266 0x202c35d85c10d42) (w 0x15341db817b109e 0xc148853b0a96 0xf8a0bdc0050206 0x111c39343b7803e))) (q (q (w 0x172426180c5003a 0x129c26e80451162 0xf9444644479126 0x206441f85f9822a) (w 0x3aa440e4743905a 0xec44dd4745900e 0x1aec09983510e8f 0xeb411089968e93)) (q (w 0x1d143a48809156e 0x224c00181330e86 0x111c2a6854b0a76 0x186a081c0050206) (w 0x23940c082af0cc2 0x1efc193830506f2 0x3314263801f064a 0x2bec3968db90ea2))))) (q (q (q (q (w 0x2f9c09f8e7908d6 0x129c26e804503c6 0x15342a4853d1126 0x140bd8103088e) (w 0x5ee18f87fc8207 0x5ea157ccb31071 0x4ec3fa417b8276 0x111e0998abf063f)) (q (w 0x224c223813b0fe5 0x22cc6594447800a 0x224c099833f0486 0xd423a1c17d0616) (w 0xf4420382f1008e 0x242c41888390e26 0x1b920bec74302fa 0x5f42234743929e))) (q (q (w 0x1ff20bec0050206 0x1d1644984478276 0x1fba3a4c13b1005 0x47c007474b8276) (w 0x1d563f78753821a 0x90c09d87ef07ca 0x1564185888d067e 0xf9644981330142)) (q (w 0xf941a888cf0e91 0x1d1405088930266 0x40c00284510a76 0xf9466987f287cb) (w 0x1ac429443e5800a 0x1b4c227872688a3 0x31406580fd0706 0x1140a984c50986)))) (q (q (q (w 0x32e44984a709ba 0x3f641385f91025 0x2ada1e4c3c91019 0xc1e488071812) (w 0x113e18586c88793 0x3f42ac81330791 0x156444981330006 0xcaa065c8330196)) (q (w 0xc2c55b80b3075a 0x209c43d88930266 0x16bc29140b38006 0x2adc03388cf0b6a) (w 0x4cc0668003105a 0xf9406580b31126 0x20cc002810302fa 0x2a94664888c80cf))) (q (q (w 0x224c35d870b0266 0x3aa066c003105a 0x2cc29d80cd0342 0x40c0be80cb00ce) (w 0x3ac2075c3e5000a 0x3ac084811915ce 0x14ec06688930266 0xf9406580670166)) (q (w 0x20cc002810302fa 0x2ce1be82b680cf 0x32e08180050e89 0x64c4098be319a9) (w 0x1c341d38400819b 0xbc40668a1b10f6 0x12fc1e8835106ee 0x209c42486a109b6))))))) (q (q (q (q (q (q (w 0xfa2066c0470006 0x335439681cf1d8a 0x12fc07080c50202 0x3ae1be81330d42) (w 0xc9c2638307076d 0x5f6253832301fb 0x4cc1a8828301d5 0x209c26d837d02fa)) (q (w 0x1fa2075c0450006 0x73c0fd81a195c2 0x3354409872d1d8a 0x38406280ff0202) (w 0xa0c35084db097e 0xc413813306a2 0xc0c00f8324856f 0xee4762833d0e5a))) (q (q (w 0x131c1db83248793 0x15143a3881287cb 0x107430d866111ca 0x328c19f8877046a) (w 0xf94181868d060a 0x4cc1a882830d76 0x131c09f844d0a76 0x3ac43d82b7098a)) (q (w 0x209c25384dd008a 0x32c06688930006 0x32e00280670206 0x5ea066c04b04cd) (w 0x144498103159a 0x3ae03380a1094e 0x1c4c35d83a70159 0xd4409d87f51006)))) (q (q (q (w 0x224c075813309b6 0x3ae06580a1000a 0x25d2059c0b30fed 0x1712081c5b50b5e) (w 0x22bc1418d971d8a 0x2bda0bdc5790e16 0x22bc0bd89050206 0x200c39685790e16)) (q (w 0x3e406281010abe 0x114065831701c2 0x224c25384dd0166 0x31603380eb000a) (w 0x8d4122861b0ffd 0x241466383430cb6 0x22bc329868d0606 0xc8c1b588dc8207))) (q (q (w 0x40c40184c50a76 0x28406588030e16 0x1444980b30266 0x129c06284c50a76) (w 0x14669806701d6 0x1b7c18e880c8143 0x19c07f87410006 0x328a059c0cb0142)) (q (w 0xbc420340c58626 0xd44421871307a2 0x1d0436f80eb808e 0x32c0028a190006) (w 0x1eda059c0b30142 0x40e40f882d0416 0x3ac0bdc20b1085 0x1405980030206))))) (q (q (q (q (w 0x3b12059c0a10196 0x77c1f783e905be 0x7fc10487da81d7 0xade69087e28207) (w 0x4cc07588210206 0x3b4080872d01c2 0x129c566837d02fa 0x171a0bec0450006)) (q (w 0xb7e1a882831d8a 0x3ae5c8843901d5 0x1c2c2bc8d97115d 0x130e07587ea863b) (w 0x1dc261831d1019 0x208416f835102de 0x3840be81330006 0x404396873301fe))) (q (q (w 0x129c26e80ed008a 0x28405980051126 0xc9a16fc0670196 0x4fc1bd83b7876e) (w 0x129c2638045100e 0xa0c1e485c68987 0x131c099813f06a2 0xc1c1db43c9894e)) (q (w 0x130c1e489fb06f6 0x131c022800303fe 0x41c59543b7894e 0xc741d882a10b5e) (w 0xcf41ea88af000e 0x1c2c09f83e50606 0x131429d885d06a2 0x1144068133094e)))) (q (q (q (w 0x10746518858800f 0xc9c00f872d0f42 0xdec2a28303060e 0xedc23b800713f6) (w 0x13740be80450266 0x32c05080051126 0xb7c26384c5089a 0x1603380b3094e)) (q (w 0x206a003c54b0521 0x1442f40678a9a 0xd5455a8aca800b 0x3cc480881a8143) (w 0x198434040b381c2 0x5f62d480048197 0xb7e3fa89911005 0x35ac714846b0875))) (q (q (w 0x55407b85cf1612 0x4ec3fb431d8b2a 0x4cc7558890876f 0xf5600283c99126) (w 0xb7a261cb491031 0x5f41ea80e119a6 0x1a443098db885bf 0x11cc022813f1652)) (q (w 0x150c25384dd0dda 0x1abc45888930aaa 0x33ac40143d5800a 0xb7c1ea847719a6) (w 0x2a2c3fa42df82fa 0x6a16fc00505be 0x2a2c3f9401b8e32 0x130a16fc00505be)))))) (q (q (q (q (q (w 0x7f414880070a9a 0xf2462c887a800f 0x155a003c20b000e 0x81c0e782910a9a) (w 0x28d41bb43c983fa 0xf24007887b0946 0x384084811907aa 0x11dc002820b000e)) (q (w 0x5da003c17d05be 0x9941ff43c98a26 0x29c440642658666 0x5bc132836b0742) (w 0x224444983b90266 0xb7c0be8007000a 0x247c752426588ee 0x89c110830b1a1a))) (q (q (w 0x298c48144c38666 0x130c1d1898f079e 0x1c00286eb04ca 0xf22132c47705be) (w 0x136c25f88930266 0xf26007806f0d42 0xf541e4834910b9 0x99407081090232)) (q (w 0x5f416f8477000e 0x265a003c8331086 0x19943774265929e 0xd26659847685bf) (w 0x1bcc2398bd51b71 0x11450b83c30d6a 0x1444984a709ba 0x38445884c7089a)))) (q (q (q (w 0x1c253817d0692 0x330c5298d7c800f 0x1e00388328693 0xf2618b8455098d) (w 0xf9a1eac3b91c89 0x199433f44779666 0x1e5c71784248987 0x1145c684731cd2)) (q (w 0x252a294c4a709ba 0x333c75780ed0202 0xad429488b5098a 0x224c26e8b8d008a) (w 0x1425386af1122 0x264a294c17d000e 0xf1c48187710506 0x197421245578772))) (q (q (w 0x1ec473985570de6 0x1ca43968b250f2a 0x3fc08080450e56 0x4cc26384dd01da) (w 0x1c00284a71126 0x155e2e0852902fa 0x28642e80a11085 0x24340fd80eb0fd1)) (q (w 0x1cb439a8d171026 0x4040228cd50e66 0x137407080ed01fe 0x12fc4498133098e) (w 0x1435084a709b6 0x17162ab817d000e 0x40402287351a2d 0x224c26384dd01da))))) (q (q (q (q (w 0x5f40038005094e 0x17e42ab83c88bf3 0xf2600384a70b8a 0x11344ca83c31d7d) (w 0x129c26e85578b82 0x17e638c88428b8b 0x5ec050c85d0142 0x1444981330b8a)) (q (w 0xf24294817d000e 0x7c1ef83268b8b 0x4dc35c83e302c2 0x11422684c1094e) (w 0x1c2ab80048c27 0x155e0be84a709ba 0xc7c3a4801b0e95 0xc7c449401b9126))) (q (q (w 0x4ec3ff431f82fa 0x1bcc1dc8341048a 0x15141f08db908e6 0x137402285570036) (w 0x1425388930266 0xf24226852902fa 0x173c43b401b8b8a 0x38ec33386f28a8b)) (q (w 0x155c1bc8d748aaf 0x155e2268e710f3a 0x155a2e2c6b5142d 0x9142a24557883a) (w 0xee4191834107be 0x11cc37686f30d12 0x17142ab8db908d6 0x11342608b55132a)))) (q (q (q (w 0x3a1efc0450266 0x30d40bb831300de 0x21641d481fd1946 0x144c421885d101a) (w 0x215a260c53b097e 0xf7c1f084c112e6 0x136c449813309ba 0x1c00286a1094e)) (q (w 0x6c1e4852902fa 0x1ff43098ebe87bf 0x3a6c6dc44c1889a 0x2654260853d0aae) (w 0x1374022844d16aa 0x1c72260c893094e 0x240c20383ff1596 0x1a040e783b9059a))) (q (q (w 0x11ac23985cf0de6 0x14f418f83e11b72 0x1bac35084c1088e 0x114099844d0a52) (w 0x1c44984a709ba 0x5f41e4801b07be 0x3ac2074005800a 0x20340ff80a102de)) (q (w 0x1374022872d0e66 0x14a40be88930266 0x40407f80ed01c2 0x1c00284a7098a) (w 0x1cb439980ea8037 0x7ec48680450fd2 0x40466a881309ba 0x4cc07080ed01fe)))))))) (q (q (q (q (q (q (q (w 0x12fc44988b10522 0x129c00386a109b6 0x6e002817d0036 0x1c00281950fed) (w 0x2ec2002c01b094e 0x1441040079596 0xb8c52c40038006 0x6e0fe800586aa)) (q (w 0x2863218d0b0c5d 0x3ae3178a530c59 0x5f640b80f31001 0x18320cac6451a09) (w 0x3cc3fe42919a92 0xb1c52942e39026 0x224c18e84dc863f 0x3a9454f431d894e))) (q (q (w 0x33da1e4c30b1366 0x113473843df8e22 0x111e001885a881f 0x268411389211549) (w 0xc2c08a8ba712b2 0xaec06681508983 0xc2c4d0823f0676 0x172c08684db0652)) (q (w 0x14a6573833e819b 0x32cc086811f019a 0x28da066c30b0982 0x32cc067800f0232) (w 0x51c09444c189b6 0x13042a2c0cf0012 0x334260c4bf1966 0xcb44a789ce8aaf)))) (q (q (q (w 0x18361ed8a2e8b8b 0x656322819509d1 0x136c25f81090c1a 0x183467285288c1b) (w 0xca41ac8281052a 0xf6c4468aa50b8a 0x3342ab85cb0616 0x28d44814329888e)) (q (w 0x3a92294c39f131e 0x210c29489970442 0xc2c19480cd0982 0x1c2446440cd9066) (w 0x229418f87cc8653 0xcfc34d83410c86 0x13062a584c4863f 0x236a294c2251381))) (q (q (w 0x197452d45578e16 0x183632982808b8b 0x2732309c9c10501 0x2a3430946678e16) (w 0x9c415c894f1972 0x8041ff461384da 0x184e11486128d23 0x203461b83af14dd)) (q (w 0x267a35cc0e101e6 0x1b2630486070062 0x1b7e2c9841d09c5 0x30fa394c64b1b8d) (w 0x144435547418b2e 0x11bc33f46ab8e2a 0x10644a6446f8d06 0x1d26163839c8e8b))))) (q (q (q (q (w 0x34a2002c2050009 0x1564409474b8cd6 0x1d7e28a8bba8ebb 0x148a3b0c87d1092) (w 0xf0423b45238aca 0x1d8e0ed815a88ef 0x18c23b2c2d70985 0x91418f47698cb6)) (q (w 0x1dbe714843a8ed7 0x2823b9c66b085d 0x2aec42f40a1848a 0x2bca3bfc70f0efb) (w 0x1dfc223401f803e 0x1e0607c8da48eff 0x191435485111006 0x1dfe223877f019a))) (q (q (w 0x1c923c1c54b1415 0x22923c3c77f07b6 0x91465183410dea 0x1e36527800e8f17) (w 0x22fa3c5c6430f15 0x2aec43e478f8006 0x1e443c781948f23 0x191435484db097e)) (q (w 0x21743c1877f0f0e 0x215c38d8842832b 0x324a3bfc195088e 0x198c47247838c82) (w 0x15542a188e48f0f 0x1e3e189800e8a87 0x224a3c8c1951085 0x1e4e26d813313c2)))) (q (q (q (w 0xade15b81e11705 0x3fc15b81fd1019 0x33425384c501c2 0xade3bf854b0f22) (w 0x1dac3578a290ffd 0x1e4c2cb82b7100a 0x1dfc22387910e22 0x3e416842b790ba)) (q (w 0x231c2ca8cd285a3 0x1dfc15b82d10006 0x344a0cac0cd032a 0x3b1215bc8df07f2) (w 0x1cb476242d19866 0x1dfe73a85c88ed7 0xcfa3c8ca27102d 0x65467b47938286))) (q (q (w 0xe541c74195888e 0x1e7e2ac87ee871f 0x101a1c7c1fd071d 0x7f41c783d305d6) (w 0xf4e2108d3c871f 0x224a3b4c41b0ed1 0xfe46b747a58b2a 0x7dc57047a786ee)) (q (w 0xc941bc821c8f53 0x103c26247b18646 0xf0c5ea440f898e 0x15b448282aa8f6b) (w 0x15b646d86e50ca6 0x215a056c6bb0159 0x1ee622381950e2a 0x111c3dc87090389)))))) (q (q (q (q (q (w 0x15245ec41c5832a 0xf0c6c485cd06f2 0x1eee25381e31aea 0x210c0e287b9019a) (w 0x217c0ca84470e2e 0x65622381950e12 0x111a0e2c90f10ed 0x1b920cac19519ee)) (q (w 0xaec47b4447873a 0x1ef652688768f73 0x12fc3eac5c10a29 0x137c09983e08fb3) (w 0x136c3ec8bca9117 0x1f663508bcb1182 0x14ec3f181e10b99 0x100c15d88f714e6))) (q (q (w 0x223e1d4892303fa 0x129c44789731019 0x18fc0e2488f8b2a 0x1f663ec86a5111e) (w 0x222a447c9b70d01 0x1f663ec84a70b2a 0x1f6435088c11795 0x7f41a747d99086)) (q (w 0x217c4068c310752 0x1a9431f8858869f 0x11042958b86912f 0x1aec09888c30b0a) (w 0xafc6a58406913f 0x2b2c1e68701058a 0x225c307889f074e 0x2f2c487885f0d76)))) (q (q (q (w 0x1fdc1a78191097e 0x121c57b434f8fb2 0x210a3ecc6bb0e02 0x1a5c5f0434f869e) (w 0xe8c199c333065a 0xf4a44bc6a51066 0x102244fc95b1ab6 0x5a41d184031806)) (q (w 0x1fdc5e588971066 0x5a64ee8843069e 0x1b921a7c1f31319 0x145435348979d0e) (w 0x136c25f85c1117f 0x232638b816902a6 0x5a2467caed1495 0xb141a048eb9516))) (q (q (w 0x242e12a87ca91e7 0x1d840dd85db0f6d 0x136c25f885f0d4e 0x23ac38b816902a6) (w 0x19ca0b4c8431192 0x18d44df4761858a 0x110a0b4c84302d2 0x31fc51a48c98a56)) (q (w 0x7f408a8a8291d7 0x248e0b4885a923f 0x23ac20449498006 0x2a4433448eb8806) (w 0x23ac1d38acb146a 0x300c20148eb8bf6 0x18224a5c3a31d7a 0x25ca184c6050612))))) (q (q (q (q (w 0x18f43f84967894e 0x28d4175840092db 0x33143cd498d8692 0x1dfe25384c50efe) (w 0x14f46dc8473112d 0x1143bf853b0a92 0x129c2ca895b1126 0x1e6e31e88208eff)) (q (w 0x209c44bc20b11d5 0x18d43bf89918c7a 0x264e4a489230fee 0x18224cfc63d100d) (w 0x24444d1c40b1c16 0xdac1d4899f01fe 0x252431a85fb1326 0x82c1aa49939246))) (q (q (w 0x264c3bf885706ab 0x237c137477f8fee 0x259c44b88569327 0x18d43bf83a9101a) (w 0x20a23bfc7f71292 0x25cc43b48978c7a 0x6c4ddc20b102a 0x129c3bf8897071a)) (q (w 0x1dfe3fb89231292 0x23224dfc63d105d 0x118c6c78af70fb2 0x23264df88c311b6) (w 0x363c565866d1791 0x232646489bf139f 0x129c4b9801b1035 0x2bdc29582aa8037)))) (q (q (q (w 0x6c155cd8f1186 0x21f200dc4db0b82 0x82c155435586aa 0x6c1aa82ab85b6) (w 0x19b4316401b89b6 0x9042fd885f06ab 0x6c1d383971596 0xb6a00dc6351192)) (q (w 0x18f4414838f1376 0x1fdc3bf801b1106 0x6e4918949094e 0x173216dc63d1039) (w 0x15342ca88eb039e 0x264448f899f0c6a 0x25244b682db0c6a 0xd2216dc01b1246))) (q (q (w 0x14a44c642eb85d6 0xe3e37586350bf6 0x14a446f824104d1 0x14ae2fd8d090452) (w 0xb6e4a4838f05b5 0xb6c1c7c3a31065 0x225a16dc8590036 0xaac420477f9192)) (q (w 0xe3c31a84db0a56 0xb6c055877f10b2 0x248c4a486c70036 0x248c3cd89488037) (w 0x41c0238cd48557 0x3a023c4db097e 0x7f460c80470f4e 0x215c2ca8967101a))))))) (q (q (q (q (q (q (w 0x5a426d84bf0a26 0x217c41987190c6a 0x6c3fb852b0e1a 0x21644a486350556) (w 0x11e15f86728037 0x6c49186370005 0x5a615f86688037 0x56a155c65111b5)) (q (w 0xe3448181cf0266 0x14f474586ec85b7 0x1314344895b081a 0x129c48883e507c6) (w 0x103631e800287c7 0x4f409b80110e4d 0x13144498309089a 0x3e42fd89110816))) (q (q (w 0x18d4253881d112e 0x504417444d8006 0x334c2c5840d0d8e 0x50600d89231516) (w 0x2b444182eb0801 0xf3c1a4888285d7 0x136c31b82eb015a 0x248c545800302a6)) (q (w 0x268a0a0c1410036 0x18dc41489110bf6 0xbae0018635103a 0x2b2c1758a3505b5) (w 0xea44c183a706d6 0x248c0a0840d0746 0x165422641418036 0x103400188270c6e)))) (q (q (q (w 0x18441f182d485b7 0x106c1f286890dda 0x224c26e813d026e 0x215a09bc003094e) (w 0x267441981370b2a 0x1c64491801b05b6 0x172c410401b8282 0x4de491801b081a)) (q (w 0x50416ac70d10bd 0x6c1d181368283 0xa94485401b8282 0xa041208354826f) (w 0x6e00d88428283 0xb6e65f82930c0d 0x331a175c57911b9 0x19cc4e643558cda))) (q (q (w 0x2ec15e82f887c7 0x19943c343e58186 0x14ae35f860c889b 0x19fa306c9410035) (w 0x1a9466386350cb6 0x1b8440683b10c92 0x183429d854d0dca 0x6c172885f0d76)) (q (w 0x369400d460d8b2e 0x1dfe48787f68c23 0x1e9e308878790ae 0x15b2306c9a90c1a) (w 0xdac1f7456d8d76 0x20340f1856d104f 0x15b600d85c109b6 0x224e32885810dc1))))) (q (q (q (q (w 0x217c17280ff0ad9 0x3a9c2f7456d8036 0x7fc449889788f6 0x1fdc42b880d1d72) (w 0x15b4460885f0d76 0x26a430680ff01f2 0x1a4c65f456d9042 0x123c580460d8dc2)) (q (w 0x18fc44588589193 0x129c2ca86a50c6a 0x256a3d3c56d0f4e 0xb944a248eb808a) (w 0x248e410801b123f 0x15b43d380f90f0e 0x1e9e2258b008f0f 0x1e1c38a892310ad))) (q (q (w 0x1840af456d8ada 0x15b62b688328f0f 0xe74372852b0dd1 0x2c1432989048a57) (w 0xf8e3ec83e29247 0x3a9a4a0c3590765 0x195c37449498fb2 0x2e5a4b3c39d0502)) (q (w 0xa64305496d9aca 0x26461e186f2931b 0x349a4cec2d70871 0x19b4334499f83c6) (w 0x26a62b6885a9347 0x26ee1df8caf1d89 0xfba4dfc65f1c01 0x86419049cd83ee)))) (q (q (q (w 0x26e608989b893bb 0x12f2502c533031d 0x25941b480dd0a6a 0x16dc69f40dd8622) (w 0x28262818a088a6b 0x3782515c30b1b61 0x140c6ec4a3d89fe 0xfc61f88c02948b)) (q (w 0x2aba52dc4ad1abd 0x1c443524a5d8c6e 0x29be2ce8c2094c7 0x3872056c70d0159) (w 0x15d44864a7188da 0x28b638a8a2c8aeb 0x36ba53ec2071b3d 0x7f42ba4a838712))) (q (q (w 0x2a2e483885e8aeb 0x2b044914a8d8c7e 0xc2c3848aa317ea 0x248e546856d10be) (w 0x1afc4b280d5001d 0x254c59e8281147e 0x2a845298bf11466 0x18fc2fd8bf919f2)) (q (w 0x215a4a9c30b0dd6 0x28fe30888c11752 0x254e2b6892312a6 0x165442c86391115) (w 0x248c4a98a3f094e 0x191454549239042 0x65251fc92312a7 0x1c543524a8b8c6a)))))) (q (q (q (q (q (w 0x6c2ca87ba951b 0x2a3e46086a88f77 0x184454787bb1065 0x184651f89231516) (w 0x136c25f815309d1 0x184a3ddca8b151a 0x1aa449083c902d6 0x241c3dd87f715c6)) (q (w 0x248c308816b9516 0x184e34b83428c23 0x19fa308c61110b5 0x1e9405947bb851e) (w 0x1fbc2ca89c88167 0x38448080b3100a 0x7bc0fa87ee8167 0x2a7c09982e30166))) (q (q (w 0x6c1ed80e11202 0x3a059c6110ada 0x2a7c0a181471456 0x6c2b683db05c7) (w 0x2ce059861101c2 0x1654308831d1001 0x3aa42c48816863b 0x221c18e89a90036)) (q (w 0xcca059c0b310f2 0x184407086a51582 0x2cc18ec7091352 0x18cc2798db28667) (w 0xa04124866d0686 0x37648285fb01ba 0x14f42a48bdf169d 0x3dc09d87410dbe)))) (q (q (q (w 0xc2c06e887f0c72 0x184425f86c709b6 0x85c11683af0d76 0x20040be83af1672) (w 0x2cc4d4861101c2 0x5c206ec3331056 0x7e406e433380e2 0x2cc4d4861101c2)) (q (w 0x18fc3358b9e81bb 0xc7443c41f98bf6 0x1fda059c0b301ba 0x26bc3fb40dd8d72) (w 0x2cc06e8610863b 0x376059890f0ada 0xbac3568a17110d 0x6c41e83af11ea))) (q (q (w 0x20040be80f90af2 0xbae06e80b30c22 0xcb44908aa5129d 0x1844070830b1456) (w 0x2002175c9a905d6 0xb9438588871bba 0xbac4158719109a 0x229a06ec0dd0166)) (q (w 0xb8c06e44f39c8e 0x1c64385861101c2 0x2ce4d480b305d6 0x267c1e1867b07d9) (w 0x65431a8907100a 0x115400d81e30166 0x18d427440dd8c22 0x136c06e80f9019a))))) (q (q (q (q (w 0x3360598611097e 0x1c540ca86350d49 0x2ca066c0b3019a 0x19ec4a240dd92a6) (w 0x2cc42b8195133e 0x33435580dd0036 0x5ac059401b8166 0x1dda00dc85b0036)) (q (w 0x1062059c2e105ae 0x1e6c00140cd88ae 0x1a6c19e40dd8036 0x106c00c878882d7) (w 0x924334862f058e 0x662fd80030c6a 0x196c1a183b90de5 0x4cc31786310d36))) (q (q (w 0x16544ad84df0836 0xb8e29d8a0a832b 0xbae4a78b130501 0x502274c6930dc9) (w 0xcec34d856d8622 0xd222c4c245120a 0x16241a44611858e 0x14a400186350032)) (q (w 0x6c00186350bf6 0x18dc42c401981ba 0x6c001801901bb 0x214c35188568033) (w 0xc1c192401b90b6 0x338429084dc8693 0x203233dc7990f3a 0x1ae637286ab8afe)))) (q (q (q (w 0x6a351c7150d45 0x8f200dc8570e2a 0x1af4370423d807a 0xdac1bd86b88dbf) (w 0x15ec22146b987de 0x12d447d47a58ad2 0xf443ec482b821e 0x20d45168838914f)) (q (w 0x24062bf8c2891eb 0x1362461c9cf1185 0x105c4f18923805e 0x101417788f692a7) (w 0x1aec3e788ae880b 0x12b439a8afa8f9f 0x173c2478d6112b6 0x4dc56548f78b2a))) (q (q (w 0x256e0ee89d0826f 0x27ba4cfc36d16dd 0x2d742e749a98772 0x27461818342935f) (w 0x12b444c84731bc9 0x35ac26f84e311b2 0x27424f7c59516aa 0x2b2c1918a350492)) (q (w 0xa02505c36b074e 0x19dc7444a178492 0x256c3fb4a3f8c92 0xfa44ce83ec9517) (w 0x6da546ce3b133b 0x3582547c0870242 0xc1c45584e108e2 0x369442144718d1e))))))))) (q (q (q (q (q (q (q (q (w 0x2b3600c88529523 0x2b3e32884110c15 0x1012545ca8b10ad 0x28d256dc7190ae2) (w 0x2d4c56d8ae38ca6 0x11c4191836b180a 0x183c09d815d00c6 0x11c64198e570e32)) (q (w 0xea444c83b90809 0x16a43ee880709be 0x4ec0ad81d903a2 0x15c423888c3105e) (w 0x2b3454589d30e32 0x1ee420444719522 0x11c43fb44098806 0x9143c5831e88e3))) (q (q (w 0x1ee60fa815a863f 0x190c05080570f99 0x2a2e65b826a8143 0x344215dc2bb0501) (w 0xa741344a91848a 0x1a5c1fb8a350dc6 0xe341228ca30682 0x2b6e1708e3a87ef)) (q (w 0x2b9e2fd822b13c5 0x196c31888a51395 0x1a1c44c86ed0772 0x21220cac595032a) (w 0x203a318cda512b6 0x2a2a4adc5710af2 0xc943e682170906 0x914181869b114a)))) (q (q (q (w 0x272c5408a909397 0x18446be49cb8d36 0x167c3e783548c23 0x138a2cfc5710e16) (w 0x35742d4865b1b9e 0x1b44405859f10a2 0x369442288310276 0x18c423882450032)) (q (w 0xfa456d83ee8c63 0x11c432086309517 0x4cc50583f68c63 0xfde1c681cf02b6) (w 0x274e38c89d30719 0x1744e58a6702b9 0xfdc38682b704de 0x273c05642b7848a))) (q (q (w 0x20e40ca8840815b 0x274c12284db056e 0x136c3188641015a 0x9cc21c40ad88e2) (w 0x1fda0caca8d1516 0xc441a140ad815a 0xc1419142b7920a 0xc9c14283ee87ef)) (q (w 0x15fc223447186f2 0x6dc6b18096888f 0x15c460286530be2 0x21060fa83e88c63) (w 0x210a4e5c0570681 0xfc6b049d399da 0x55c27188d908e6 0x55e2ca80e501ea))))) (q (q (q (q (w 0x18c424084870c55 0x81449384170bfa 0x135c47d8d2d0a32 0x1b9427486950d7a) (w 0x20341d4857f1202 0x2b407880e109b6 0x55447b447393a6 0x271c07280f5027a)) (q (w 0x145c23d415782ae 0x6dc29984650886 0x8147218cbd0362 0x14ce40783a912b6) (w 0x11cc299815710c5 0x384307801909b6 0x11ce4e980ad01e2 0x274c239871910ad))) (q (q (w 0x55e056860f02ae 0x20ca239c13d0f0d 0xc7c352415782ae 0x380c12f431f8c86) (w 0x6431f801a8c63 0x236200dc1570d42 0x55c09d8595183e 0xef45b7401b8036)) (q (w 0x217a0abc3ef07d2 0x167e2cf83bd8036 0x15fc3e78355088d 0x10e41f743558d76) (w 0x1ccc6c082e91722 0x1e1e1bc8ec4888f 0x3c4406859f10ad 0x80c719459f815a)))) (q (q (q (w 0x17c27187e50b16 0xfb247bc4db007e 0x111c17283ef0f0e 0x76c50888f70e5a) (w 0x256c29988450276 0x21ac40788630e16 0x38400c84db0b3e 0x39407a80f10036)) (q (w 0x123c6b0401b815a 0x226c0af85cf007e 0x4ec30781dd0b2e 0x2b400d80e501ea) (w 0x3c41aa880c8037 0x10fc2dd43558e12 0xd541de4447887a 0x20cc566801b015a))) (q (q (w 0x2b61ae83b28037 0x171a00dc01b0fed 0x1bc1bb81770772 0x123418d4355828e) (w 0xc6e37085f50c92 0xd0c1dec3b919e1 0x3c0a38533849a 0x20341bd83230606)) (q (w 0x384085811b022e 0xef419d459f8036 0xba43ee43bd848a 0x8243e985c785ca) (w 0x50c0624787839e 0x18cc337839c818b 0x17f44938d4f049a 0x5c40078a81009e)))))) (q (q (q (q (q (w 0x1a545d6880d03fe 0x2b2425984b50d32 0x9c489880c91ef 0x217a47bcbad11ee) (w 0x23dc47dc13319c6 0x167c00d801911a2 0x1a74299800e91ef 0x5c2299c37b096a)) (q (w 0xef429980270f0e 0x1a745d6801b11f6 0x16a1dec37b1592 0xef447b45338916) (w 0x6c00c88d10b3e 0x282c20443bd90ae 0x10ac29986328b3f 0x210c38c859e8a67))) (q (q (w 0x6c070817b0ae2 0x6c1de811b1242 0x2ef4653800e82f7 0x2b2425a869d175a) (w 0x16a4428459f8a1a 0x4cc26f858b18be 0x5ec56484a50b3e 0xef400d85710a1a)) (q (w 0xbf20bdc83310ae 0x1c6420442fd945e 0x167e51a8788877b 0x2b323c3c075001d) (w 0x12cc26848f782f6 0x4ec60e48fb8ad2 0x271e34e833a92b7 0x242a4e9c68b09b9)))) (q (q (q (w 0x3c40ad80f1027a 0x282e259869e9217 0x299e3058e1309ad 0x32844ba85af0375) (w 0x231462980ac9517 0x15c446e84b318e2 0x82c23d40ad8a1a 0x23144a04a8d8a1a)) (q (w 0x7fc23e8c731152 0x16d4286847b0bd6 0x92c215863295b7 0x33c093424b8cde) (w 0x506320814095d7 0x97a57bc695193d 0x313a585c2e516a6 0x23ea589c50b0ae2))) (q (q (w 0x2bda569c6bd15a6 0x15c460286e50bfa 0x25d463b8c9e95ef 0x1a8a58fc571124e) (w 0x216257bc50b15ee 0x16d43a54b298c72 0x2cae32d8cc68e97 0xfb22a8c5510ba1)) (q (w 0x206a596c3c1059e 0x75c4054b3d83ae 0x1fc451a8d189683 0x9625a3c81f0da2) (w 0x81c202423d847a 0x19ec25688ea880b 0xa0c4f78e3b11ca 0x20a46e982490502))))) (q (q (q (q (w 0x1bb451483b90cb6 0x1a5c35686bf0de2 0x2d7437284e90eca 0x173c6b5853b147e) (w 0x19fa274cb550b9a 0x2cac33f4765856a 0x18f445786490f9e 0x1edc1038ac49053)) (q (w 0xecc1a288e491d7 0x23ac48587f6868b 0x6443e7836b068a 0x35ac41482d305ba) (w 0x17342a085cf091e 0x24143ec43459066 0xd1468d851d0886 0x35ac2e680190d8e))) (q (q (w 0x19443e785cf091e 0xe8c4214345915e 0x20842cb885f068a 0xd1429d8c86868b) (w 0x210c0e787b6868b 0x21441d48b3c8767 0xa5417c43b38766 0xd161d983448a3b)) (q (w 0x1aec37288a70f49 0x15fc29d8c871682 0x217c1a286bb0dca 0x1f741778b46868b) (w 0xe9c56585951302 0xe8c40e83a9100e 0xea440381d7103e 0xf46bf43b3903e)))) (q (q (q (w 0x97c12c80fb01d2 0x239410c82dd04aa 0x2d746b58b070da2 0x260431e8b250b9e) (w 0xa9440680e98b2a 0x357207dc3a91596 0x346400d87f315be 0x26043ef82ef079e)) (q (w 0xecc2ca80fb1596 0xbbc68c40fb8746 0x7746a687ef146a 0x2b2c1d383a903ae) (w 0xece3568b5a84ab 0x3ee1a2825501f5 0x95651486871115 0x1f8a07dc0fb1085))) (q (q (w 0x2be41074405880a 0x6c58e896b0802 0x1bc41dc840510b2 0x1b9435686bf1452) (w 0x16542e689810a76 0xcea107c0fb068a 0x15fc6a64345849a 0x3ec0e7840914e6)) (q (w 0x208207dc843041e 0x78c1b580fb127a 0xb8c372420f81f6 0x1732171c82f0d76) (w 0x192429d867f19fa 0x217c35d88db0dca 0x78c17283ed0772 0x1e6c10780fb05c6))))))) (q (q (q (q (q (q (w 0x78c2ca84e885c7 0x83c171891f0f36 0x297207dc85701f6 0x1832107ca290766) (w 0x183c52e86490c8e 0x7543e942e38d42 0x12442a843b385ca 0x102652d8d1a880b)) (q (w 0x5ba274cd710ac1 0x1845a7456180d6 0x1836714815b02be 0x1834077c06301dd) (w 0x1bc603189d48c1b 0x57c07180610e69 0x10ec0778e2902b6 0x20143ecc1e9080a))) (q (q (w 0x1c343ec87f48fbb 0x2dec00d47d98fba 0x3ab4147819e8fbb 0x1dd416e808314ba) (w 0x1adc09f81c3113e 0x28a446c82370d0e 0x1e7432e8e4917aa 0x17342a085cf091e)) (q (w 0x1a1c50780e88107 0x137c0228db881d3 0x3a4419419f89ba 0x4742b08c1a81d3) (w 0x1f8c07482070746 0x19e472d84e30266 0x67c34384a50dda 0x217c3bc87950106)))) (q (q (q (w 0x125424788430e1a 0x17342e7853b0a82 0x183421d40838b2e 0x173c2a0848f0fee) (w 0x3a604186c70b9a 0x16542c9858d0fb1 0x210a041c08301d2 0x22c3c440e985aa)) (q (w 0xea408b8575036e 0x70e40687e310b2 0x70c40687dd10b1 0xee409984951452) (w 0x12b435a891509be 0x1bac4d787231a36 0x17342e7853b01d2 0x20c35080190d8e))) (q (q (w 0x165c2e080fb1042 0x3a62cb8d6a8107 0x20e410863d0106 0x24842cf41c383ae) (w 0x45c0db8a8f0116 0xb5453787e285ab 0x9542bf83a910b2 0x217c04181cf101a)) (q (w 0x170407d870d0386 0x3ec386885f0b2a 0x20120e1c8430b82 0x170407d870d03ba) (w 0x2f540de88d885ab 0x2dec00d87ff0cba 0x75c16a81dd0fde 0x1c344f080830386))))) (q (q (q (q (w 0xb562e080fb09b6 0xb542b0c1dd0fe9 0x20e3cd80830386 0x70e2c685410b99) (w 0xdbc3bb8b010ec9 0x2bec24783ed06fe 0x35ac2e782e5127a 0x20842cb81c30d8e)) (q (w 0x86c12c41c38106 0x10e433d87330c2e 0x11409f8ea91066 0x1374324867f056a) (w 0xdac2568c2f09be 0xb9449e8d1b07da 0x35ac2478821101a 0x6436385cd0b9e))) (q (q (w 0xf6c39186bb0386 0x20c2e080fb0d42 0x296c3fb40fb8b2e 0x173c6b5848f1a36) (w 0x3ec00c86c70b9a 0x20c0f185970386 0x3ee25289248107 0x2bea041c79b0105)) (q (w 0x4fe2e785cd0a82 0x20320e1c92102e9 0x4cc16ac7e31a46 0x183627484ad09be) (w 0x4cc49080fb09bd 0x89451a40fb82de 0x3c121837704ce 0xbdc07d811b0216)))) (q (q (q (w 0x12543f18077040e 0x38dc1bb40fb9086 0x42c471800f06f6 0xb843bb43778236) (w 0xfa41df83bb027e 0x32cc41987d306f6 0x14ec07d801906ee 0x3ee04185cf0b9a)) (q (w 0x45c24a848f0c19 0x17346b580fb101a 0x20c00c86c70b9e 0x1f8c043892081f7) (w 0x45c1d482d5036e 0x75c35581e1101a 0x3ec0f181cf1086 0xfa207dc5970106))) (q (q (w 0x15045a742d586f6 0x17346b584e308d6 0x124c2a843778b9e 0x1cec03483771b5a) (w 0x4c071872d0e56 0xdde07d87f681c7 0x57c25780f51b01 0x138c21084df02b6)) (q (w 0x9442e784950276 0x124e41983770106 0x412204c6d10811 0x4c01f80e3095e) (w 0x57c0ad84df09c6 0x1b1c247840881c7 0x17342e78d6b0032 0x6c249883b06ee)))))) (q (q (q (q (q (w 0x137a07dc59701f6 0x33ac07d4105894a 0x253a204c8430106 0xdac42083b91206) (w 0x102407181330b96 0x20c12880190d8e 0x165c07d831706ee 0x212a041c37703ba)) (q (w 0x34409340e38c6e 0x3ee4c68a6681a3 0x2a2a1bbc08310ad 0x192436f4409914e) (w 0x123463c867d0886 0x82c546850d0bea 0x1e6c42f87f70cba 0x217a249c4090ae2))) (q (q (w 0x124e20484931b86 0x2b656d80ad0885 0x328446e87cf0ca2 0x124c42145518ae2) (w 0x1836576849e8927 0x17e41bb849310b1 0xdac495449386ee 0xb9435d88dd0636)) (q (w 0x169414187a68637 0xb8c52e8c811ab6 0x217c107c65d041e 0x1fdc172850d0636) (w 0x15c43cd86c71042 0x1aec0ed86b885c7 0x20cc172820f10be 0x1e6c36382e31042)))) (q (q (q (w 0x83e24983770ae2 0x11ec42f81cf07d5 0xdac1d6892715b6 0x231462b8bad0966) (w 0xf6c2b8811d0a1a 0x192452e885e85c7 0xfbc1b58c0511ba 0xb9417187f703ce)) (q (w 0x83c58e8821101a 0x83e24983770ae2 0x125c1f780b104bd 0x2c043d5828f051a) (w 0x32042258a710ef2 0x19741728d5b14ba 0x83c385882110be 0xddc3cd80830d8e))) (q (q (w 0x1fd2058c8590926 0x33c2107c4090aa2 0xc6e40982e386f6 0x7fc4158c19001d) (w 0x1434171881b06aa 0xb560f382d486ab 0xfae09e842109c5 0x287a249c4af1a6d)) (q (w 0x101a09ec13d0842 0x201410583bd03a6 0xddc2b8820f10a2 0x21f20e9c08304ee) (w 0x1b822a8c8491b1e 0x2b4c47d8c690c06 0xef42df8acb0d7a 0x14341058a8d18be))))) (q (q (q (q (w 0x15c41078851100a 0x136c13b81d30aa2 0x1c2c05641d38106 0x194c328857111ba) (w 0x252438140ad9942 0x1aec650870b0ca2 0xddc1dc885f077b 0x194c48283bc8aa3)) (q (w 0xd5440243bd9942 0x74c1bb8551077a 0x16a412a41d38162 0xaba0e9c1d306ab) (w 0x74c3fe8839023a 0xabe04180b101ba 0x238c1148cf51189 0x3740e980191066))) (q (q (w 0x1fdc05882af0ae2 0x217c204884283a7 0xddc6e1808304ee 0x2cac09e42af83a6) (w 0x39407a82e91b02 0x76c6d28a1107de 0x23741b5870b0f9e 0xddc15782510ae2)) (q (w 0x33b442f80b103a6 0x20ca09ec1d3055e 0x4f435983bd9966 0x18dc0e982af0162) (w 0xb9c74040b190b2 0x74e1e083e6827b 0x24f2157c1db1279 0xcc21e0c80d03ce)))) (q (q (q (w 0x83a2a8c6e70c06 0x6c0bd81530566 0x182a107c0b10106 0x92c17542b3882e) (w 0x1944329800f0886 0x1ba435e8111024a 0x1c641d18c6f15a2 0x2c42fd820f1086)) (q (w 0x5ea107c3770ae2 0x2c4041801b015a 0x3c125894e815b 0x12cc20b89270aa2) (w 0x2eb434a869d096a 0x17ec286811d118a 0x8c4159424b8ae2 0x20841b583c08567))) (q (q (w 0x33b442f42eb875e 0x92c3fb82eb11ba 0x2c410783db015a 0x1022107c3770ae2) (w 0x20c0bd80ad0e1a 0x9aa041c3770162 0xa0454088a5057e 0xc3c186800f0482)) (q (w 0x83c6598082815b 0x181c36c869e82f7 0x19042948229015a 0x5ec26685cb0bf6) (w 0x20c320861f15ce 0x1f6a041c0b1041e 0x19ca056c1ef03ee 0xb1431480b18906)))))))) (q (q (q (q (q (q (q (w 0x1c1434a861309fa 0x14bc2c1417b8e06 0x190c3c586a483ef 0xd0437a86a4841f) (w 0x7740ad4241914a 0xbae6ff83408497 0x2b044cb85ff1609 0x1c2c664430d8d4a)) (q (w 0x12c427f84f486ef 0xee42c586f2875f 0x2eda1e0c3411bc6 0x1c6c35344098972) (w 0x13122a8c5050a5f 0x3e40ad45f99276 0x187e0a583428c07 0x190e5ca846d13a5))) (q (q (w 0x29b233cc37b064d 0x1c2c5c4467b8582 0xd740d381888d57 0x127a0d3c6e501ae) (w 0x127a359c43f0882 0x17ac21f84410412 0x215235bc5650bde 0x69c64646b98032)) (q (w 0x1af435c8919034f 0x69a36cc5650bde 0x24642b285ef0d7a 0x21140418846834f) (w 0x14e41cd81a28dbf 0x20c2598ac9106e 0x1b9442985650d7a 0x69c2b285ef0d7a)))) (q (q (q (w 0x34429c41a78db2 0x214c2598ac9182a 0x1acc10181a7062e 0x17bc2f586bd0d6e) (w 0x68a068c6d90aca 0x12cc564853906ba 0x219a0d1c5650d7a 0x34437281a31752)) (q (w 0x1b642b285ef0d7a 0x4d409c873481a3 0x13fc42a41a38876 0x69e06888530106) (w 0x12ce21f84410c19 0x1f8207ec68f01f9 0xd0a306c1db03b2 0x316c0c446b380b2))) (q (q (w 0xa0236cc6bd0d6f 0x1b92370ca3516c6 0x13f421886e1074e 0x3406b818701b6) (w 0x159422082050db2 0x16b425b86bd1232 0x1b8421840d78e32 0x1104006818701b6)) (q (w 0x6241ae898881b7 0x13b46b38a3501b6 0x1c6448c80d10d7a 0x1ada068c5ad0aca) (w 0x1af406884fd029a 0x16b42b284b71232 0x1c6435e8c2b0e32 0xc62068c0d70aca))))) (q (q (q (q (w 0x34442a40d78b5e 0x205c516880e81b7 0x200451687f8830f 0x256c47a883c8313) (w 0x23bc2e081870312 0x73c38c86bd0aca 0x61e06d80190416 0x640c4c08310a5)) (q (w 0x4da06dc0db030e 0x58403086e506d6 0x794477883701e2 0x1c6435e8565104a) (w 0x159425985f4826f 0x4dc3fd88d70e32 0x1f9c38c838d0b82 0x34440880d115da))) (q (q (w 0x28b442d40d181b6 0x219209bc0d1159a 0x20c43588f704aa 0x208c31e81878032) (w 0x20c0d3858b071a 0x36c0688019026e 0x35c2b288ef0b82 0x159461587190d7a)) (q (w 0x216a068c7190d7a 0x100206dca2d0106 0x36c429413791be 0x69e397833a81b7) (w 0x8b451a840105f6 0x2d3418583a30e32 0x16c458f41e595da 0x12c427f8a3d16e6)))) (q (q (q (w 0x214c38c80d110aa 0x53475240db81b6 0xd7618584a31cfe 0xcf406f83cb0319) (w 0xf2e18984b9029a 0x16c427b85e31789 0x1c641c68a491bfe 0x128c34a8bc28947)) (q (w 0xcf4752833f07e6 0x128e38c838d1946 0x12ce1f989031595 0x12cc2ea8a770dc9) (w 0xe3425186970d3a 0xcd409b44a38e32 0xda446f41378622 0x62c3718ae30802))) (q (q (w 0x1c6409b80d1000a 0x88c01082a2826f 0xce45e286d7001e 0x1afc46f8401146a) (w 0xf2c0a78719026e 0x128c0688719000a 0xc0c19188328043 0xfcc565823f0676)) (q (w 0x4ac4c1802106d6 0x1c64002838d06ba 0x163fb80db097e 0x14010c6b901b5) (w 0x4de38c8a24800b 0x390c32880d10885 0x6c401480968317 0x11e427e8ba30366)))))) (q (q (q (q (q (w 0x62c2d885f10932 0x194432986950d7e 0xea472182050dca 0x25e01080d10e32) (w 0x56c0ec8ccb0fb5 0x62e27e81330fee 0x18ca19ac6e50d2a 0x62a1aec5fb142e)) (q (w 0x102c10b80351922 0xd743238af3064e 0xdac1cb83a70132 0x11f423c807f066a) (w 0x4dc38c85f10932 0x25c2af84bf0256 0x10f406d800503ca 0x208201ac0210b62))) (q (q (w 0x1fdc04cc16116a6 0x157c01a81cf041a 0x36c00281e5012e 0x38642058158806b) (w 0x1fdc4ba86e906d6 0x34438c80350abe 0x36c00281e5012e 0xd600281e51066)) (q (w 0x58204bc3c705bd 0x15e42af8821119e 0x36c00281e5006a 0x140e88eb8800b) (w 0x163fb80350b82 0x208a01ac0651b7d 0x1448788670c7a 0x2ad40a585be80cb)))) (q (q (q (w 0x17d424f8a951596 0x34438c85ef08f6 0x14576820b0f6e 0x36e00c88d681a3) (w 0x218403285a9030d 0x243c2e0886710d6 0x36c002820b0f6e 0x1c1e784030746)) (q (w 0xe3457680d10a0e 0x1410587190b82 0x1c28680d0800f 0x1c644a54007800a) (w 0x2182032c0050416 0x2eba068cacd0d72 0x141c0a5817314d2 0xe3457680650042))) (q (q (w 0x82c00385710af2 0x110a002c719000a 0x8942b6400788f2 0x1da426e40218c0e) (w 0x4c0ad4065971a 0x16cc73340db82be 0x1b9c35d87228257 0xe1c4ee41378dd2)) (q (w 0x1ab458d84f682b3 0x1a7461e41878d2a 0xec00b8aee8317 0x56c0b084c9098a) (w 0x7960918c0083a3 0x12e4189814d01bd 0xcd6001884685bf 0x1f2432743698dbe))))) (q (q (q (q (w 0xdec6ba438d8eee 0xe8e31f8608872f 0xa044bd835b14c1 0xc042038403052a) (w 0xb1c6bd435b87a2 0xe9e13d82490f12 0x2cc436786b10e51 0x121c3b043cb8aa6)) (q (w 0xc4457c43f39b92 0x1a8445d86a68947 0x13de06781508967 0x9141368d390f0d) (w 0x20c43140c5818a 0x16e458845658032 0x15c638483e28adb 0x34a22dfc5070be5))) (q (q (w 0xe0c1f445d58b66 0x1ade20886588bdf 0x52c5048bcf09f1 0x182a35cc5030962) (w 0xdf464a46d98ca2 0x12142458d008dbf 0x12ae25584c48dc3 0x10c2376c43109f9)) (q (w 0x2694262471988f2 0x1c4c2d985be8ecb 0x186c5c986188b7f 0x1e1e2b984d88ed3) (w 0x289a3c5c5b314f1 0xfba3d3c559134a 0x37720f8c2e903e2 0x15cc0f247ab85ca)))) (q (q (q (w 0x120c1e8870483cb 0x1f3e38985b30862 0x25da01ec03d02b9 0x3dc39947d98e12) (w 0xb1433a40e781ce 0x13523eec62f0c56 0x1a5c19e44d58a02 0xd723efc3d10632)) (q (w 0xa4c54c47f39542 0xe2407889ec903f 0x1e1e28687869053 0x138241dc20b1199) (w 0x14dc221488b8d0e 0x227e2fd84270d3e 0x8c41598c7b1671 0x12d41b248bb8bf6))) (q (q (w 0x1b0450548c58e6e 0x20f407c8866919b 0xe2c36648cf9002 0x29d21c5c7770e52) (w 0x1561858abf00aa 0xcb2227c147089d 0x1ac007411d823a 0x27ec07f891a91b7)) (q (w 0x237e2a5888891bb 0x313445648eb8032 0x153c2e848ad89b2 0x23d6019892291df) (w 0x23de061847f0171 0xbbc1ca48fb8402 0x240e1be8320872b 0x12c4019802f09a9))))))) (q (q (q (w 0x18ac24384f48067 0x120c24384fa89ab 0x15ac47d84429217 0x73c05c456b8afa) (w 0x24662138a3a91f7 0x246e147828907dd 0xe8a491c5ad1919 0x105c0cc43a38bf6)) (q (w 0x1e1e08b87868333 0xc9a492c50f02e5 0x25e2495c287050a 0x34c007493b8bf6) (w 0x225411940d3805e 0x134c0138ae8912b 0x15cc3c38bd702f2 0x77c620494983fe))) (w 0x256e76283ec9297 0x12862a584a10ba1 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,16980385985),(3,119860794851527),(12,16979255381),(13,1139537711398584407),(15,3136216737647807332357),(16,77077728908597523106914473),(21,98967322140813),(25,1121514519010779269),(26,22541666271249),(30,175654130839355399),(33,9445881522749269835967),(35,131407076245681),(42,140200686035079),(50,574473999819390250738065793106),(51,9371648620262064889941),(62,756695457309204614),(63,92369178460297),(64,105564995911824),(65,139102516093015),(66,5756059760215013621788),(72,544759511306622050728527675525),(75,8523825199),(76,6198790635076754546708),(79,9335070436322008604836),(80,9187519004480455909527),(85,5608377720134768689176),(86,702640713217089569),(87,292758717542432797),(88,131407076188334),(89,224854490431537),(90,77380661330747888367894688),(98,1044962118485704857),(99,9445881522749269852380),(101,468430991464464431),(102,116562259910788),(104,16980295892),(105,98417364869254),(107,9445881521098324664513),(109,17593863946245),(110,15436030057),(113,1035933475532513344),(115,1824004580007124998),(116,53332153049120),(117,9371990951566763212966),(119,184665178854596613),(125,4787208281858330549579497157853352),(126,3136216737648746856454),(129,1013398437112283152),(130,116004785676310),(142,959370086871089305),(149,1148557008301646014),(152,1148557009912176828),(155,76473708738658527365038268),(158,468396903651024913),(159,1837521980589604893),(160,9408879933363091505321),(171,14905541204448148529184),(172,562979093835259945),(180,127558852419759),(181,15235268758),(189,9445881505704490549398),(190,9150287705672744869909),(194,9224371956933029240979),(195,9261238420729274294334),(196,139096341798996),(197,972894631259168916),(201,869283249036984348),(202,1819524072808554528),(203,8265010639265696841756),(204,64381351133681695375556741),(205,2804215871770080878596),(207,30831076793430702073430092),(208,8264789916149141192736),(209,3320765255821773955076),(211,9445602264933595496623),(215,66498963579883003948712076),(221,140204712902849),(225,972861642084778116),(226,9335174024058354057312),(232,27808430148951556166459412),(233,571992890830880815),(242,1013428127954018461),(248,35738154639377),(251,9298167940976408625307),(252,140204444541135),(263,1148554809680666774),(285,2140029502325107515398),(286,727940178934465571109608914953),(288,77078208523943436401033366),(293,53327991848980),(297,9298028290349525336116),(298,572014334193680471),(299,1121523314164293729),(306,139100369043620),(314,8707881124070914588813),(315,1157564200911634496),(316,220455974060076),(328,76170886807767536089759877),(341,1153061709319610556),(343,35738154770457),(344,563009333223759925),(345,1062973771169046661),(347,1148520720860758166),(349,105015844151468),(360,2398360480550706520068),(362,292768064196550681),(365,8707908162161353302184),(367,118207835963539),(369,35738289086493),(373,1035941177349095574),(382,1144019871287615632),(383,15034097808),(384,1153061707843117231),(388,76473118397796776538341508),(390,1153061709319970997),(396,1153061709118423233),(397,8264843959344669638709),(398,85772108210197),(399,136904701190294),(404,1148557009912299708),(409,65287897906426778783719557),(410,7896071221203576725568),(418,127006345150599),(420,29139474219027),(421,1148524020670898357),(422,9445881489759290073248),(423,436871705521209361),(424,140199276650646),(425,1148524020469465248),(426,69825968529495),(429,9445881511752878268576),(430,1071983718196265132),(434,124258908332187),(435,68727664451629),(436,9335016377178527694912),(443,77078356178957523586900142),(453,1012672735568714942865633296413),(454,4575283464424686731308),(455,139101174472756),(458,869298643810885777),(459,572010483352510493),(462,139100905914525),(465,136904701411492),(467,127558852403350),(471,1013431976379195590),(473,35737685008413),(474,9298023809294114586780),(475,10201260055),(478,11342610484),(480,7969961805031943430254),(484,139650124660884),(485,37782953690057279227150365),(486,140200686117036),(489,31133160660864922755940356),(490,5534518675253393670207),(495,140204444229801),(496,675609770074103902),(497,9445881522747927412910),(498,515041091128496350622567727240),(501,463922444504342535),(504,106115691356337),(505,631424987086784353752124473511),(506,67623992074276),(507,32989308690452),(509,77681453772965764817666184),(514,53331481591837),(516,69521536635570073923379337),(518,66526292647977),(519,307038147283241843596432998420),(532,8302007728900203028615),(539,127006747730084),(540,1819489987679658030),(541,224306412503116),(547,123160269340877),(550,4685972943763988234284),(551,99517144965255),(552,4612109407376003186714),(554,8264952076524132671509),(567,59380607868976),(568,292763115857379348),(569,391835709717291015),(570,563000534983155748),(571,572024227247915055),(573,9445746396616225054880),(585,51682885181459),(592,563003285440143392),(593,106114886017169),(596,53332421550148),(597,50583239294995),(601,140754199715924),(605,67623522172948),(608,563003285440184340),(609,572016533283668015),(618,574474002033400409435856822470),(628,37480131907821365579317276),(633,4685968447862754230310),(635,963853893275656326),(654,864795044183654568),(657,139103322218702),(659,5756032705080064180249),(660,1139538264241578153),(661,1153060607593136285),(663,136904298922177),(665,69823804943402543954854023),(666,1148538315932745878),(673,37782363340203724858834988),(674,954848893044170887),(680,136904298913985),(683,1148557009039925436),(687,810733705034899477),(688,864774697848930337),(689,123709890928846),(690,1139533859148005463),(691,123709890871453),(693,547233879785268492816664854664),(694,140202699579596),(696,9408979025202230313134),(698,725165861937856576),(707,1135030266232471708),(708,1148545463831855273),(711,1783495277937418316),(716,1121517267924459668),(719,127006546428054),(735,77077323003654061233012889),(738,572024779621326918),(739,92368640942129),(741,12617949353),(746,1148557009174143191),(759,562985691710226461),(764,414377898989232148),(769,382835107532316694),(774,105562780213273),(776,139653480439977),(777,138001461330070),(778,15944596504596),(783,968378385436033177),(792,257511175171498902040569094152),(801,3837386685927398170694),(819,1148557009174143166),(820,130857454854319),(828,292763115253374996),(829,1153027619224346784),(840,7121298999746992775313),(849,1139547610493493461),(853,9408979014756534567118),(857,896320791397974151),(859,1135037412521058476),(860,1035946126090641542),(868,1044959372592316565),(872,47832312815641),(876,1139534964297597092),(879,562985691710398505),(880,77077212323189069018480783),(886,69521425950599287017750662),(888,238713322386694149),(908,126457864577158),(915,342311506039324676),(916,4612176960270029504558),(917,216055242866692),(918,218254266122244),(919,1153027620096827559),(920,213858904293420),(921,222652312633348),(922,224851335888900),(923,959366236768223379),(926,3252489),(927,47830702170132),(928,53332488675353),(929,9445872513898734067886),(930,9298203972522206658692),(931,1139548159443574941),(932,1139542110183596189),(933,1148557008704381135),(935,3318043),(936,3350811),(937,99516339626118),(938,6678405983748827086872),(940,3219749),(941,3252517),(942,8264843975289668870229),(943,77078208487905295748047000),(944,131407076245671),(945,35735805804564),(946,563000536660934676),(947,3252519),(948,98531513050719486512644174),(949,2398360480549229871108),(950,216057927548972),(951,27204041026120535947534340),(952,217707194990636),(953,9408915964910768808070),(954,222105241501740),(955,224854020571180),(956,216060075294796),(957,220458121805900),(958,139646366048321),(959,139104932864024),(960,391859901187923993),(961,127004935749768),(962,3350845),(963,1013427027301343385),(964,127006345101462),(965,1148541614467752086),(966,109413353537668),(967,12013584516),(968,74959156763273936035790868),(969,97867676197011),(971,3252551),(972,3318087),(973,11275280489),(974,222657145061452),(975,5756068766866458976280),(976,217709342736460),(977,27381252195),(978,139103053717710),(979,562996686692261908),(980,53330676531217),(981,69823350775833),(983,17282053177007426723718187985863229444),(984,88253983147315782721110020),(986,69825901346881),(987,140204712665248),(988,436884899660742676),(989,495453137709432877),(990,1153058408837726304),(991,54429382639636),(992,1134992872366907445),(994,18135842856281024290144260),(995,200665972908036),(997,18135842856281025699545094),(998,1044962122311188649),(999,77077507516134643295854726),(1000,140199679328406),(1001,292763116058705949),(1002,977398781111894113),(1003,117108257235078),(1004,9408979025202364735701),(1006,9371990951566763475142),(1007,1153061707239137430),(1017,8523287577046560399532),(1039,124257968726189),(1043,103908211294240),(1044,563000534513197081),(1045,1139529467276009619),(1053,77077323035185857238147225),(1056,436884902144081945),(1093,67625804152854),(1094,12752167062),(1095,648578826460995632),(1096,69827377741886),(1097,1153060609606656157),(1098,445709195115306919975552450692),(1099,77380661308244735987122336),(1100,69825297276990),(1101,53332152991769),(1102,382838957635182617),(1103,69823399128564615236436123),(1104,9408812373322977894598),(1105,7564052382712138514580),(1106,1071984270166614182),(1107,1153061709319626945),(1108,1153061708313116883),(1109,51682885394454),(1110,77380587629354832205881492),(1111,1153061709319864540),(1112,50583374045204),(1113,99516071190662),(1114,69827377725500),(1115,270245118056046617),(1116,1148557009912430812),(1117,76170849990862574783201413),(1118,119305065365528),(1119,9445854485206171025560),(1120,119305065463832),(1121,1148557008704340161),(1122,8338887690853832376467),(1123,1157494381789249600),(1124,37480722235160220412772396),(1125,1148557007965921461),(1126,1148542164492001458),(1127,9150539922647188176917),(1128,119307280056404),(1129,1148557009912398040),(1130,544996034964226096),(1131,119307280056406),(1132,572017632124526614),(1133,689131017068421252),(1134,382843356084346909),(1135,9372080965826292457557),(1136,117108257234996),(1137,84122639433780),(1138,3320765255823988736044),(1139,117110606307475),(1140,117110136283270),(1141,9371513496330056687701),(1142,11946606655),(1143,563003285104599072),(1144,990910129817165977),(1145,131404391637142),(1146,990910679572848773),(1147,7637744768020833730696),(1148,105007722922016),(1149,6493907013966452817953),(1150,105015844151461),(1151,119307280253014),(1152,9445872506201683009693),(1153,562985691106394148),(1154,17114325164),(1155,140204713124072),(1156,9297843613625530097688),(1157,1076479072627450006),(1158,725165861937872960),(1159,139104932864153),(1160,47834460618772),(1161,68010047053911997807755400),(1162,69825498669118),(1163,14161330326),(1164,8523409190731657134287),(1165,59927746158624),(1166,9445872513899069612189),(1167,69825498456105),(1168,10268893316),(1169,1013430327178879126),(1170,9187437903399185727636),(1171,119861063303365),(1172,563017030140600349),(1173,29140346839060),(1174,1044959373397991630),(1175,1139529467276443853),(1176,8117549295912521187534),(1177,869298093920936096),(1178,9482747966750613733440),(1179,7969714102104837128325),(1180,67623992074260),(1181,1121527164670107774),(1182,35738154770464),(1183,83023128215684),(1184,7084410015749225414812),(1185,69823350833184),(1186,69825498456112),(1187,1153061709319880926),(1188,8302007727797335957652),(1189,35738288988177),(1190,1135034664614461636),(1191,139100905971886),(1192,959382182504931349),(1193,8560307184677793996933),(1194,4612100396326712680473),(1195,9298203972522273767557),(1196,12148048020),(1197,1783461189788205088),(1198,69825498578976),(1199,1139538264241840292),(1200,106115020243117),(1201,13825794191),(1202,137454121795771),(1203,77380587498742194661343389),(1204,405366852517666820),(1206,68010120926460533521105029),(1207,69827377856604),(1208,1139534965237235890),(1209,436895898602479645),(1210,139104127500494),(1211,1153058409375523029),(1213,140204578291884),(1214,562985691106377760),(1215,68727664549933),(1217,810733700538114069),(1218,15503515688),(1219,414377898519330836),(1221,69825498677280),(1223,106115557138606),(1224,69826371108929),(1225,8560158547195238596744),(1226,69823350874141),(1227,12617949348),(1228,103366240927878),(1229,12617949357),(1230,1819489987746766880),(1231,14905261979071758606377),(1232,103915996954781),(1233,140203303690415),(1234,68725651431484),(1235,563003285440069692),(1236,10066845747),(1237,851279296895164548),(1238,382843355278901268),(1240,103366241173637),(1241,99517749108884),(1242,382835108740366361),(1243,9664471121),(1244,66497856775238581711151237),(1245,3763428559650096996358),(1246,69825498578969),(1247,4095641104608263618604),(1248,1139538264241578148),(1249,864776896871931929),(1250,69825297104947),(1251,14161526950),(1252,436900846605959197),(1253,109414159007879),(1254,436884902009765905),(1255,1148557008704118973),(1256,104464745938995),(1259,136903762026582),(1260,136903760986196),(1261,7084252354570109820981),(1263,69823350931488),(1264,139652338819167),(1265,1044959372659425413),(1266,562985691106320416),(1267,4612122903328927850521),(1268,53332153073696),(1269,68725651243059),(1272,990910679572783237),(1273,136904768676053),(1274,66498779337643682792120370),(1275,137454121820307),(1276,136904768659609),(1277,382841706011574301),(1278,554659403773521579766935830664),(1279,136904768675993),(1280,562996686222671901),(1281,62870046267194771252543621),(1282,122608030015634),(1283,68725987065885),(1284,122060220833945),(1286,99517748904069),(1287,69827176415279),(1288,47833118089224),(1289,972895731307806868),(1290,562985690770677785),(1292,562997787881611284),(1293,562997787881807901),(1294,495453140528291910),(1296,9445602264933125587089),(1297,9445881489759759761553),(1299,562996688168656916),(1300,69827176489054),(1301,12147957893),(1302,139104932864213),(1303,139650863194285),(1304,127558852591782),(1305,136904701427878),(1306,12953575596),(1307,117657945956485),(1308,77380070868302693309612176),(1310,1139534415213011077),(1312,118761685827731),(1313,14429642884),(1314,968391028141875336),(1315,1148555359034204353),(1317,79167588868105),(1318,17181909223),(1319,13356122247),(1320,103366240952454),(1321,139654017376430),(1322,972869339471618183),(1323,7969808689242353901701),(1324,1153027619291398301),(1325,6107619353),(1327,8597155632980245651604),(1329,140204444549313),(1330,70428452361209934345814166),(1331,4787208281858330549579496553808040),(1332,972865490711134341),(1333,16711999704),(1335,8523620369),(1337,1153027620096704657),(1338,140200686010534),(1341,126451958226985),(1342,58337533764408135539343493),(1343,1035944471051493460),(1345,68725181423645),(1346,968391031027835033),(1347,1044959369370869893),(1348,619037123143232545580559597714),(1351,66498779238544706290983045),(1352,8560329705974331154566),(1353,1148541612990922909),(1355,1067447680156934276),(1357,1153027619425738912),(1358,127005539614855),(1359,1144019870616305812),(1360,16040476847),(1361,1153061709319389359),(1362,12148138134),(1363,9408852906269715611798),(1364,292768064666411040),(1365,11141300287),(1366,1044962122311188615),(1367,572016533284118576),(1368,864770297587703849),(1369,572025877857574941),(1371,140199880654998),(1372,66497856797758229383905413),(1373,69827377684545),(1374,864788446912512165),(1375,140200686035094),(1376,1153061709319479477),(1377,6494006103054195196039),(1378,9664077865),(1379,12752167047),(1380,9335065929974743187604),(1383,1139534964834541732),(1385,77380587557297238369304789),(1386,138548934615101),(1387,4612176960270029594628),(1388,138004548583588),(1390,69827377684542),(1392,35738288914449),(1394,810733703222796349),(1397,6641530511650326749316),(1400,436895895045480456),(1401,382843355748802580),(1402,31131979875570177766735876),(1403,9445872513349314060476),(1404,106115355779217),(1405,224306882363473),(1406,1130522268155822230),(1407,53332488708128),(1408,4575283472122610548780),(1409,50583642480660),(1410,1148557009912430780),(1411,572010485097168925),(1412,572010485097603104),(1413,5608458773933012099108),(1414,53332421550112),(1415,46731391868947),(1417,9445872513349314060436),(1418,37479061866046405432672284),(1419,37478951172067865758367772),(1420,468430992672219143),(1423,77380587521267341637361870),(1424,130299510718544),(1425,53332488593440),(1426,8523595835),(1427,1787975784061992985),(1428,15435898921),(1430,571992889958408224),(1431,68725651243067),(1433,69827176046639),(1434,69825296998447),(1435,1148557009039663292),(1437,12617949332),(1438,1144000075715584033),(1439,468430990793400358),(1440,864776896872185889),(1441,68725651284027),(1442,382828510462550021),(1444,139101174407316),(1446,139101174407332),(1449,83572547723273),(1451,990910129817288852),(1455,108312969494662),(1456,68723839295520),(1458,631425591586668714559125586110),(1459,8117535783463230546077),(1460,35737349513248),(1461,69826370846779),(1462,631424986680919950936589779111),(1464,1148548762098712766),(1467,139103053660317),(1468,9335115471767049961629),(1469,117110941851805),(1470,549710667369743584149977751590),(1471,563017030140698653),(1472,1824027674583752780),(1473,563003286044188704),(1474,562985690770808864),(1475,9445881521098660233422),(1477,8523395679932774531204),(1478,69827377872990),(1479,66498484090639526938181777),(1480,4362461201),(1481,1468220762757849127),(1483,7674638256168252850309),(1484,53331683303456),(1486,1148538315999994054),(1488,563017030878896181),(1489,119859250946199),(1490,140754200223897),(1493,140204444491992),(1497,972895727750684820),(1498,126457663250569),(1499,69521536635570077949935753),(1500,140204444491929),(1501,140204444418241),(1502,972875386315767943),(1503,999917878962176153),(1504,563003286043754525),(1505,1153060609606516909),(1507,131404995559591),(1509,139104932790465),(1510,972895730300928153),(1512,69521204589670402033369222),(1513,1035946675980648595),(1514,69825901346878),(1515,972865490711117959),(1517,7121298999746791473297),(1521,86321931657350),(1522,9187550532977523703905),(1523,53332153073729),(1524,5903665252851260727429),(1525,136905037242564),(1526,117110136520837),(1527,972895731307823254),(1528,136904701427847),(1529,62870636553997930703454343),(1531,97314161918056),(1533,69825297277007),(1534,1153061707239014572),(1535,99517748977797),(1540,12148121757),(1541,972895731307823239),(1542,563003285842878496),(1543,563000535318634528),(1544,69827377872958),(1545,137454457340082),(1546,990910679573217413),(1547,124808395808902),(1550,238708374383042582),(1552,6510329873),(1554,9445881514501254799550),(1555,1067452079008948356),(1558,84122774159492),(1559,9335178530960543547549),(1560,140204712665261),(1562,544758906216522944908151144581),(1564,972895731106570390),(1565,1121518367436087446),(1566,972894631594926228),(1567,53332622934041),(1569,105007722922009),(1570,77379554490089513994952861),(1571,999917878962176135),(1572,1121518367436087431),(1573,972895731106242695),(1576,292763116192899092),(1578,1139528917520195737),(1582,1130525566757953671),(1584,69827377815614),(1586,69823350931481),(1587,990910679572709523),(1589,16913375373),(1593,1153061706366836926),(1594,8191327264458146988164),(1597,138554371571901),(1598,999919528296767623),(1600,495453138984640553),(1601,9187469458837173674137),(1602,436884902144081949),(1603,53332488675360),(1604,69521425955105635693084806),(1605,97867676172351),(1606,999919528296767638),(1607,11141300371),(1611,6567788570246478528553),(1612,140204713124056),(1613,140754200207513),(1614,140200685912214),(1616,1148557009039925461),(1617,127005539770518),(1618,959366238378950809),(1620,972895727280791687),(1621,1144037465621381325),(1622,1139548160517439581),(1626,4612122903329531928601),(1627,139654017433777),(1631,8707908162161353261224),(1632,88859885128367218314510342),(1633,15503769769),(1636,9445872513898734149806),(1637,29139004497942),(1638,572025878662783005),(1640,69824827506713),(1643,1013431976379072665),(1644,1017926228882333860),(1646,16040902799),(1647,1153059506269577376),(1652,1148541614467629209),(1654,69824827367449),(1657,7969961801733610061959),(1659,17181909161),(1661,9335178458384990478353),(1663,16711876777),(1665,140204444491991),(1666,140204444549345),(1667,572025879535558743),(1673,12752216230),(1674,53332018831392),(1678,140204713033921),(1679,1139534415213011092),(1684,1148557009174143198),(1686,1153060606586691772),(1687,47833453633555),(1689,1148557008368713906),(1690,1324083581899038729),(1692,1044928033289609351),(1693,954862087519248519),(1699,8301994206003068993669),(1702,85771571437601),(1703,9335178530961348853917),(1704,9408852905719624155286),(1705,1139534415213011140),(1707,999917878961823879),(1708,67103352950413652806238343),(1710,69826371051545),(1712,3763487110841554223108),(1714,123709689569425),(1716,1022438075987951764),(1717,53332622811168),(1718,977398225181523992),(1721,1144037465621504206),(1724,51682885648391),(1725,1071984270166507670),(1726,15973802153),(1728,1475820599486753849348),(1729,18135842874295424141901830),(1730,7084238843221471821852),(1731,139104932864215),(1736,122060287959187),(1737,1153060608667254963),(1738,7822122094977765023765),(1740,118211661512857),(1741,29017651170518961356374044),(1742,67103352950438941372235908),(1744,1062977068563013765),(1745,572024230133956687),(1746,47833118089236),(1747,864795044384989340),(1748,1787942797505085444),(1753,1148555359906676908),(1754,563003286044188737),(1755,117661570228361),(1757,118209446723737),(1758,972865490711109768),(1760,382835107062530056),(1765,7969952794534355206277),(1768,3837138962656239230993),(1769,589329282504707858800415850583),(1770,116561924366485),(1771,5903665252851260653701),(1773,972895727750684808),(1774,69823350833177),(1775,9187491977934352736390),(1777,999917878961815702),(1779,1842007985816510510),(1780,4612122914324849532953),(1781,309512213530320782689804173358),(1784,864788446912544809),(1785,436884902143983641),(1786,118210252030105),(1787,999917328065151126),(1789,4665489063924366846413394807013524),(1791,126457663250599),(1794,69827377856572),(1795,572025878662881333),(1796,162179173105668),(1798,7969952812676565639318),(1799,126457663250575),(1800,69827377815617),(1802,68723436593188),(1803,292763115857453076),(1804,382843355748802585),(1805,69826370871355),(1807,27203967239144242183143449),(1808,3579073718800229974060),(1809,68726725271643),(1811,1837537373954228256),(1813,68726724976693),(1814,27203708975711765798461486),(1815,69827377815646),(1819,105007723020320),(1820,563017031013433421),(1821,1819524072808636460),(1822,4685968447862754295870),(1827,554003234286264358),(1828,572014334193680422),(1829,33551012273072582468943916),(1830,7969952790685863182469),(1831,53332622876701),(1832,468418345805676589),(1833,436895897461628957),(1839,35738288857105),(1840,1639378441399410732),(1846,441403896880578610),(1847,572025877991931983),(1851,68725584339004),(1865,1148515773058433174),(1873,140200686010518),(1874,106114818867350),(1876,139100368904345),(1880,12148064406),(1883,59380607868999),(1890,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24621f85770121 0x150a4b5ca390e01 0x51400745438cc6 0x1ad451449798292) (w 0x1e543cb87790b1e 0xe9c5298d7a8b1f 0x24093477989da 0x25dc2fe8900824f)) (q (w 0x1ca42ae86ca9203 0x1ecc1e383c50716 0x1abc1c5c43b0ef6 0x302a2aec5ab0b46) (w 0x11c200477b885a 0x152c3a040478e02 0x17ce63985f28803 0x29ca3d9c2e71ba1))) (q (q (w 0x17421caca59072a 0xc5406f498183c2 0x2e7463e843081bf 0x20dc0018834862b) (w 0x22824c4c5070a1a 0x228623e84791152 0x38f2454c1d51279 0x16744c8498d8cba)) (q (w 0x26be2ce89c89323 0x13f2453c70d114d 0x1aaa4e9c69d066e 0x10f465546ab8b66) (w 0x27765ed878893ab 0x13e202fc05f02bd 0x53419f49ed885a 0x15cc4f849ef8626)))) (q (q (q (w 0x244e08b89129417 0x24fe624893f1875 0x30fa50bc56f0885 0x340934a1f8b3a) (w 0x28962db8974824f 0x2d5a51cc6c1170d 0xbfc2334a3b882e 0xfbc1df8dea947f)) (q (w 0x29260fa8b611be6 0x1662063c6bb018d 0x12c42808c15127e 0x2f40d280c0927f) (w 0x29666b684d2834b 0x2f406081fb0135 0x2986163867494bb 0x7fc00581130121))) (q (q (w 0x42411689588123 0x19042944a6d956e 0x118420c45298bf6 0x4543fb402d805a) (w 0xcea538c833101a 0x11ac3214a738d2e 0xd6414a82ba8c87 0x30e45da84f88577)) (q (w 0x25fc344815894ef 0x9d613a846692ff 0x1fda53cc0f11065 0x4e43b54a818a1a) (w 0x4d46d4476b826a 0xefc1dd87309517 0x2a561638342951b 0x2cea334c2490cd2))))) (q (q (q (q (w 0x364446435986b2 0x223206cc0d506b2 0xd7c1b18b3b019e 0xc2c2fd80d90d3e) (w 0xcc408886c881b3 0xa041168607053e 0x36418585fb0492 0x1a7c37d8a6086b3)) (q (w 0xc2c06780d50686 0xd64316862f0906 0xa7c19840d58bf6 0x10ba54cc22d0c0e) (w 0x2a641408669029a 0x18bc316848301aa 0x17ec00680d906b2 0x1b2450640d58616))) (q (q (w 0x93400740d98462 0x3643c6862f06b3 0x36606a830b0bf6 0x20444368b5315e1) (w 0x1b2641287fb10c2 0x210c42f8ab31019 0x8c44f1800e9567 0x18b41268ab5801e)) (q (w 0x2b2e06c80d50bf6 0x8b454c84cd0c11 0x294c37d89050d3e 0x18bc02b86690686) (w 0xc2c2fd8ab5049a 0x35656580d901aa 0x1b1206cc42d1559 0xd8c32a8651120a)))) (q (q (q (w 0x12dc4b84363887e 0x110c20a86d8899b 0x27bc00746d98462 0x17ec26686d912e3) (w 0x10b406a86250616 0x2ffc3c64a99884e 0x354312830b13de 0x1894185833a955b)) (q (w 0x183404c4ab581aa 0x8c1f280998fee 0xed41984acb81c2 0x13bc2f582111596) (w 0x1c7c25c84e5001e 0x116c1b189050d3e 0x17fc635865508c6 0x190431f830b0bf6))) (q (q (w 0x2a64556842d01aa 0x10543054211956a 0x17ec10889710462 0x84621680d50c4a) (w 0x8b432a80930545 0xfc44f7878d131e 0x84418583cf146a 0x24e06a8625156a)) (q (w 0x26c40188c7b0c15 0x27bc3c68231141a 0x354312830b0bf6 0x208449e88428423) (w 0x2a64049821086c7 0x24c51589708127 0x24e06a8625085a 0xc2c5278151067d)))))) (q (q (q (q (q (w 0x28ac3c9878c8423 0xc42a43b58616 0x116e31f885a87e3 0x354272c63507e2) (w 0x263a049c8530126 0x844473833b079e 0x2b7441742118616 0x20c1f382e5105a)) (q (w 0x9ec1dc890510b6 0xfbc0e08dd289df 0x189431085fb07ce 0xb2c166830b01aa) (w 0xd0c02b842f090a 0x190431f830b09de 0x35431280930c42 0x79c2f744ef86d6))) (q (q (w 0xb9441687f1100e 0x253c55a83b907ce 0x19041b584ef1342 0x13be06a8625076a) (w 0x15cc2f1809b07c9 0x1f428c8b0b09ae 0x22ec10b8601045a 0x10f423c833114be)) (q (w 0x138421788e9094a 0x18fc185813300ae 0x208404182110836 0x24c27783b50c6a) (w 0xcfc06a86410c4a 0x1f606a86250616 0x1f404dc45b01a9 0xed4108884310aa)))) (q (q (q (w 0x1f604980d50c4a 0xacc29684630885 0x15f40c642119476 0x14dc1dac41109ae) (w 0x53439b88c5113e 0x23a434f8211001e 0x1f421684270962 0x1f618585fb0126)) (q (w 0x24e29b84b10769 0x194c5a4857f026d 0xd74362818d0762 0x24c22184870b72) (w 0x290427e853709fe 0x18fc0a68737118a 0x12c434f807d01aa 0x31ea049c5fb0616))) (q (q (w 0xacc19886d708c6 0x2982108ca3b0462 0x18cc1a184870df2 0xed60a7824d09fa) (w 0x24a108c1250421 0xed4108800f0222 0xc2c2fd84b10d3e 0xeb4198409380fa)) (q (w 0x92454a4211845a 0x1f4185828106ba 0xe4c3f9898e86bb 0x1f41858b3b1366) (w 0xf963f98280876b 0xc2c47389b306be 0x17ec4fb811100fa 0x1b14220867486bf))))) (q (q (q (q (w 0x13862bd86e688f3 0xf92277caa10501 0xd8a1f2c07d0616 0x22a43f7436383b6) (w 0xdac1cc83630fe2 0x21721b1c2170662 0x18404189bb0702 0xfb412f825910aa)) (q (w 0x20840ed82e5127a 0xc2c30783630fee 0x24c06a86410c6a 0x35422d884307ca) (w 0x116e1168cd886c7 0x24141a1814706c5 0xc2c12686330cea 0xf9413f843d00fa))) (q (q (w 0xed42fd841108b6 0x15ee172867e8a5b 0x14b40078a2b06c5 0x104422d835f076a) (w 0x241419d43638bf6 0x934185827f0cea 0x178e306815a8a5b 0x934319852d09dd)) (q (w 0xc2c1b18125001e 0x116c21e835f00fa 0x29821b1c5fb0822 0x263c4cd44ef920a) (w 0x2334530452d946a 0x304442e45ef8886 0x20c42a460d90be 0x19ac04d860d0daf)))) (q (q (q (w 0xd8c18583b90bde 0x17ec12686330cb6 0xc2c19d809300fa 0x23342214093849a) (w 0x51c54e409b8cd6 0x194c1cd83e48bdf 0x8c415988bb0662 0xd8c049800f024a)) (q (w 0x24e1af830b0bf6 0xc2c1a28aa10a59 0x1f42fd824d0c66 0x2234552852c8567) (w 0x263c1cf87f2868b 0x33c00789b10726 0xc2c1da82b3068a 0x354436242b380fa))) (q (q (w 0x1a7c28d83650a6e 0xd1625c8a4105be 0xc2c51585ef001d 0x18cc277834286bf) (w 0x3c02e82350a66 0x8c4116825f04b2 0x18d418585fb042e 0xd721b1c07d01aa)) (q (w 0xd8c19883990756 0xdac49e43638616 0x8c40ed833106cb 0x20341b1814f001e) (w 0xc2c1af87f7142a 0x18d4001885505ca 0x29b41e4436381aa 0x21741b1814d068a))))))) (q (q (q (q (q (q (w 0x18fc18585fb10aa 0x18d4001809300fa 0x1f4454f434581aa 0x20821b1c30b1366) (w 0x214c06a8641068a 0xe0c3b243458126 0x310c1a143938ab2 0x43408f800f049a)) (q (w 0x21743fb8a15101a 0xd7a086c2e50616 0x43441043998212 0xd141cc80d50c82) (w 0xe6e0998762821b 0x200c0a783930ea9 0x384001839b0ff6 0xd141cc810d10a6))) (q (q (w 0x43604980d50c6a 0x43608682b31085 0xd7c5368399153d 0x18fc086885a868b) (w 0x924132410d81aa 0x19bc4a7832a84cb 0x8c436c82650c66 0x17ec266814f001e)) (q (w 0x996086807d0616 0xcae41180191049 0x434049826501a1 0x9940a680d084cb) (w 0xd12132c10d0126 0x116a1a2c2650566 0xd7422183ad1a5a 0x146c35f85d90b62)))) (q (q (q (w 0x12e4520869f09fa 0x9941a280d1099a 0x35431f807d0126 0xd762fd830b021a) (w 0x9343198a610685 0x34426686d9001e 0x43403e809304ca 0xd7e1ae85fb0616)) (q (w 0x21121c9c57b10a1 0x1bbc35a840f0af6 0x178437343938726 0xa405e43998dc6) (w 0x64409480230132 0xbe407088210726 0x19242ff86530662 0xd0c4a783b90732))) (q (q (w 0x188c337848b08fa 0xd74363830b0cb6 0x129434a85c108d2 0xd7c2d884fb09fa) (w 0x434132834501a2 0x18d403e80930566 0x2ac204cc0d50c82 0x2d4c12e82f985ca)) (q (w 0x253c4d8800e8727 0x2643198249049a 0x17ec185810d00fa 0x1d4c198409986ba) (w 0x1d0c00785850462 0x18cc124824d129e 0x1c8c28d8afd1216 0x13341af843d0132))))) (q (q (q (q (w 0xacc132834501a2 0x35431f807d0126 0xd742fd830b021a 0x18cc37e83428133) (w 0x16e436c800f049a 0x24c13280d1099a 0x17ec185810d00fa 0x842159c09906ba)) (q (w 0x247448286d90252 0x146c095874b0e16 0x26435d82b309f6 0xd1406884cd06ba) (w 0x1f4049810d04ca 0x17ec18580d50c7e 0x11744d5809e80fb 0x1bf437a80c70dc6))) (q (q (w 0x1382049c6510d76 0x10b425e8acf1356 0x241429480930c66 0x1f42fd8d330686) (w 0x26632886bb049a 0x27e1cc84e10a25 0x182c289845d06ed 0x18fc04f89ab159e)) (q (w 0x241429480930c5a 0x1aec03e85fb07ae 0x199c28940d18ca2 0x181c567863f0c42) (w 0x27a06ac6510bf6 0x50204fc6bb0262 0x35404f89ab0532 0x1f42fd842d01a2)))) (q (q (q (w 0xd0204fc651049a 0x27c66186330126 0x1f42fd80990622 0x1462049c443049a) (w 0x53c51985171942 0x19440498057028e 0x2032049c443049a 0x1a5418c85e314f2)) (q (w 0x2a040d98aeb09ae 0x179c2f285d71746 0x8cc233827d0936 0x15bc30589ab0056) (w 0x53c28b8519124e 0x110c03e8133028e 0x9342fd8a331986 0x1fc053805a8133))) (q (q (w 0x1fe2b784670936 0x12c427e86fd0681 0x19b4519807f0a32 0x182c015824d0c66) (w 0x1fe661807d0bf6 0x20f442689031109 0x1f044ed884e813f 0x2b9449e40a78642)) (q (w 0x29c41f8831103a 0xd0418183d101a3 0x35612681cf153a 0x43634f86fb0685) (w 0x2124094c1df0fd1 0x3440b7806b1a9a 0xd4c086830301aa 0x133c265857d01aa)))))) (q (q (q (q (q (w 0x143412686330886 0x29c640881c8263 0x29c5a08848814f 0x281a053c30301a2) (w 0x211c424880b0b2e 0x29c19f4141909e 0x63c05b81b306a6 0x123417f806b00b6)) (q (w 0x1fc286813108ce 0xac119827d103e 0x249c30582171356 0x18d4661844300fa) (w 0x17ec319865b0c5e 0x3c0498099049a 0x934519885a80b7 0x146c48b8d5080ff))) (q (q (w 0x3b439340a78a2e 0x152c4d38765003a 0xdc1be800311ae 0x210c42e8833088a) (w 0x18bc64e80a70c6a 0x3c1268a330bf6 0x16c03f885300fa 0x3c04984430132)) (q (w 0xa044828d12803b 0x18cc336801d0caa 0x3c221824d0bf6 0x16e4938604803b) (w 0x89403fc2b70501 0x26632084371346 0x2540d985e708cd 0x63c32a812701f6)))) (q (q (q (w 0x245c188890509ae 0x15bc04c8a4f0682 0x1f42fd8517124e 0x934221842d00ae) (w 0x214c2af8910814f 0x29c3878a4c816f 0x2faa053c00f003a 0x3b649383a3184e)) (q (w 0x29c28c8515063e 0x7402b842d00fa 0xc6c41c40a7801e 0xee40688141015a) (w 0x3ee39284470e0a 0xfa417180ad1025 0x2dfc40440ad8f82 0x504056883f1072))) (q (q (w 0x3ec38286890772 0xd4c05c8725088e 0x2b6286850f01aa 0x2b42be89fd147d) (w 0xa4c32a86050c42 0x85c4d5802b0466 0x24c221807d0bf6 0x14c02b804f085a)) (q (w 0x1434493800f003a 0x24143c440ad814e 0x249c056860b0caa 0x7402b84430bf6) (w 0x90452740ad801e 0x3ee02b824d0c7e 0x85c2f881ff01a9 0x181430380cd08ba))))) (q (q (q (q (w 0x241437e86f50caa 0x144c02b807d0682 0x934316842d01f6 0x1e6c42d40cd8bf6) (w 0x2214500881681ab 0x214a098c867107a 0x1b7c42341418006 0x5060a0882510e6)) (q (w 0x2b404980cd0885 0x336007801d014e 0x1c02108c9891079 0x90630987070bb2) (w 0x844132c14110b5 0xf4403e851301aa 0x33431082410772 0x24c12680ad0a26))) (q (q (w 0x29c07d8057085a 0x34e2049c00f003a 0x2b63208351044a 0x7402b80a70126) (w 0x7fc44a401d801e 0xdf4193881701c2 0x221442688711436 0x3540a0821710ce)) (q (w 0x20f400188368127 0x82c1a940cd906a 0x73c0ff80d08423 0x5c40d9812e81a3) (w 0xc0c302845d01a2 0x33404983b90686 0x13c216824d0bf6 0x85c00780d500ae)))) (q (q (q (w 0x63c03e802b1356 0x26ac07d82110aae 0x1f40078057015a 0xee40a0809e8127) (w 0x33418186970e06 0xee4132409f81aa 0x15c223809f0686 0x1c9406a80cd001e)) (q (w 0x85c21680fb049a 0x24c02b80ad00fa 0x19542fd805b0526 0x3c221801d04fa) (w 0xc2422e86e680b7 0x17ec4d5805b0d76 0x15c64e80ad00fa 0x3c2218655049a))) (q (q (w 0x17ec22186550c0e 0x15c12689a300fe 0x299c097405b801e 0x2ec046846508c2) (w 0x177c2ee85d302e2 0xa0416580810b76 0x1c1c380869d0622 0x17ec48286130686)) (q (w 0x10b400e844300fa 0x32740568053009e 0x1884007824d00ae 0x204151407f80b6) (w 0x5d409781fb0352 0x3c02b804f02ee 0x1f4300841108c2 0x93402b8c9d015a)))))))) (q (q (q (q (q (q (q (w 0x332049c655001e 0x84a04fc0d504ca 0x45c2b78459017a 0xbfc13a40d189a2) (w 0x4bc0fd81ff0356 0x5dc0ba802b01a2 0x1e3434e860b103e 0x16c03f86550126)) (q (w 0x1f42fd80ad193a 0x13c00e8443049a 0xae007805300ae 0x181400d84e510c1) (w 0xee44828655013e 0x1f42fd834114d6 0x16e02b842d049a 0x63c45180b70d91))) (q (q (w 0x26ac05e85eb0816 0x181c16d86fd0dea 0x115c09685fb0c5a 0x1fe230845d08be) (w 0x6bc392801b0d91 0x24e2dd82150dfe 0x27e0a088cf0645 0x2b606a80cd0e16)) (q (w 0x24c0568d93013d 0xc0c04082a306d6 0x20606a80cd0d2e 0x1b9c45181410261) (w 0x180404080bd0a3a 0x354066807f0c42 0xee41eb8905031e 0x29ac18186970622)))) (q (q (q (w 0x11742308a4f0682 0x93402d845708be 0x13c216801d0886 0x4b4007805300ae) (w 0x93464e802b00fa 0x49a029c00f00ae 0x1a740c584d10afa 0x1f402989270f1a)) (q (w 0xac007801d0886 0xae4938098803b 0x264086845f0041 0x12f46be86410bf6) (w 0x10b402b801d0056 0x760078443049a 0x86232846117d5 0x2392015c31111f9))) (q (q (w 0xfa436982a90896 0x14e6078b4307de 0x1b3202dc63f1275 0x1fe1c083e70512) (w 0x20644882b51719 0x29f2049c7171749 0x7ec4dc409984fa 0x2b638a8b12813f)) (q (w 0x16fa05bc71515ed 0x1b0406b40cd8416 0x35e24486e081a3 0x2282096c7110fbd) (w 0x143448941318b72 0x62e1e7852c8283 0x2b4a0d5c58112cd 0x1c2418641b38ad2))))) (q (q (q (q (w 0x48609081988423 0x33ca0ccc42709a9 0x30e46fd4215828e 0x9963e784328483) (w 0x30c05d82bd0151 0x200c07c883e8177 0x34004801c84eb 0x10f42fd8cc31522)) (q (w 0x1c4c622401d887e 0x18d426d801c8513 0xc06e86a101aa 0x2a440048744803b) (w 0x35406e801d0bf6 0x1a8400c84bf09b6 0x2a4200ec0030c6a 0x18d435080d509b6))) (q (q (w 0xa4e00180dd0bf6 0xa4c12385a900c9 0x35406e885d10be 0x18d425386a10032) (w 0x7600e80658006 0x1b3a06ac07d1065 0x147c36742478a96 0x165451442938d62)) (q (w 0x340a686ec8567 0xade51a833a856b 0xaf65c686770b91 0x2162165c389116d) (w 0x210c42e8a6b1c22 0x217c288871b0e2a 0xb6e28886a71772 0x319a17fc5b3188d)))) (q (q (q (w 0xc74458410f821e 0x6442e81910ab2 0x20c432430982a6 0x16c42f6430d8032) (w 0x3174644431b8932 0x30ba18ec695087a 0x7844f44345873a 0x93c53a4351892a)) (q (w 0xd6e0a3835b1536 0x2aba1aec42f0fb9 0x1de46db435f8c72 0x1aa43e689930906) (w 0x298c34d8311114a 0x337c17d4377848a 0x101c201829512d6 0x4243c6429587a2))) (q (q (w 0x263217dc30b0232 0xe662c584fb0836 0x141c0a284b9154d 0x327434b83f28737) (w 0x4b61e8812d1d46 0x101c14a84a306b5 0x2eec352812d02ca 0x1c441e88cf7149a)) (q (w 0x59657d88ee825b 0x389c2c9858d0876 0xd6e24a8980852b 0x3b121cecb2712b5) (w 0x8dc30d43b5964e 0x104c26c42378cc2 0xfce2a7879c87cb 0x83e10784ed1985)))))) (q (q (q (q (q (w 0x100e21385b119ad 0x31632082250189 0xa5c03c80271b41 0x314134878305e6) (w 0x190402b8589044a 0x4aa03cc2451986 0x1c4c06840c59886 0xa044bd896481a3)) (q (w 0x13f43148706852f 0x103e35d8724880f 0xcca209c2cf0ee1 0x14c2e843338226) (w 0x10ce09d84e280a7 0x1b2a1e9c0db07a5 0x10de2a785c90896 0x226c09d849307a5))) (q (q (w 0xd6a1e9c59703ba 0x16ac70f44478a96 0x2a5a0e0c5a30382 0x110451c42a18542) (w 0x116e2428e0e88af 0x35ac2e782871c95 0x264459a8915164a 0xf0c0f183ed13be)) (q (w 0x122e4c7883288c3 0x21a224cc6c10e05 0x21c05e44a38a9a 0x328c03c86108997) (w 0x3a03cc2450676 0x171451444cd93da 0xf962b783e4899f 0x329226ac14913d9)))) (q (q (q (w 0x16dc22b44e18616 0x13b62db8c8c89cb 0xb2c1c4855313d5 0xfc1e98d608597) (w 0x226c2e78d6b08d6 0x36c0af8597181a 0x166c0e843d383ba 0x3e42a58b830942)) (q (w 0xe2470241d183ba 0x20cc4c18d9488d7 0x21d400e886a8943 0x204400e880e89df) (w 0x13402583408a2f 0x21bc00e88648a33 0x25bc2ce82bc8a3b 0x312c64e42bd8a96))) (q (q (w 0x14b65bd88328a53 0xf1e1e283c711c9 0x14ce2a58553101d 0x21ba29bcd6b09d1) (w 0x1594436430d861a 0x157e2a688608aaf 0x181a2b2c7110ce9 0x18fc2fd83a30d6e)) (q (w 0xdb444e45698466 0x2cb421c81568adf 0x9344e58bf082af 0x143c70388048873) (w 0x3946c1457b9066 0x16261be89e70646 0x2fc407d87211499 0x1c8207dc3db0b82))))) (q (q (q (q (w 0x50c526833d0dea 0x18fc2fd8be50b82 0x7e4076458d8626 0x27dc2bd80ed8d82) (w 0x3ec007858d0a2a 0xf6c2fd85c100fa 0x28418f40fb94d6 0x28407d885c8143)) (q (w 0x3b423c40fb8bf6 0x9f413d85fb13ee 0x2172076c07d0ad2 0x10fc04d83030b12) (w 0x2fc42158a53014e 0xa0c076800f006e 0x54c28a856904f6 0x1f441980a101f6))) (q (q (w 0x18fc2fd8be50b82 0x196465f409b94d6 0x1be412b84fc814f 0x1d1421e8675021a) (w 0xc4c25c86690d3e 0x140406c8a43001e 0x18fc2fd8be50136 0x139c19e409b94d6)) (q (w 0x268c14b89050d3a 0x25f207dc63f0bf6 0x1fdc2e3885d03ea 0x32dc16480bd021b) (w 0x2f9428480fb0cea 0x10f4496802114d6 0x19542fd863f0b82 0xe8c115802517d6)))) (q (q (q (w 0x1f4419809b082a 0xe8c115810c83f3 0x12f4287807d1066 0x2fac32a87dd052e) (w 0x10bc3178249082a 0x17ec31f8009087a 0x26c00581f9087e 0x258c05e410d94d6)) (q (w 0x18bc1248abd021a 0x8ac01281f9085e 0x8420a892d0746 0x170431f85fb087a) (w 0x8604d800907b6 0x2174429854b0561 0x255c5af86070c92 0x1f44198021129a))) (q (q (w 0x24005863f0bf6 0x247c43a40218136 0x2841078778804b 0x17ec1228cff1986) (w 0x2f1c3bc409b8c7e 0x43648f885e8143 0x2c120fcc09b1042 0x3ec4e086530532)) (q (w 0x17ec42a81f911a6 0x1f4010801b0c7e 0xcac00c802481f7 0x142442989070136) (w 0x8431f80fb0d52 0x27dc4a9800e804b 0x9ec65f86d50db6 0x36425881990cea))))))) (q (q (q (q (q (q (w 0x1f404d850112ee 0x215207dc5fb0c7e 0x1f401081998036 0x7e43ec80fa83f3) (w 0x17ec5f2802513f2 0x304a010c0210c7e 0x3645af83130972 0x210a012c63f0bf6)) (q (w 0x3b400740218042 0x294c21e8bf112ae 0x1c5c31f85fb0aca 0x10ba076ca4d0e22) (w 0x19bc1638a330872 0x29ac28080ed0492 0x10e43bc842e81db 0x92433782c71466))) (q (q (w 0x2f94526871114d6 0x29aa07dc63f0bf6 0x214a0fcc1530faa 0xa7c0da84a1098e) (w 0x181c005818f094a 0x1d140168dd50d3e 0x11e40fc89d3004a 0x25342c1827d0816)) (q (w 0x1104243862f014e 0x3ec2b28a53087a 0x2f942e0807d01da 0x1c4438b863f0bf6) (w 0x1e2012c021149a 0x1fda03cc63f06ee 0x1d1207dc63f13fe 0x1a7c07d84bd0016)))) (q (q (q (w 0x1104053827d08f2 0x1f45508565087a 0x2f9403c80ed0e22 0x18fc52687170bf6) (w 0x10f4004835c81f7 0xe8c4a6829d0466 0x63e31f85fb17d6 0x5bc0e789e11705)) (q (w 0x9ec529862f066e 0x10540188027014e 0x18fc2fd8be500fa 0x1e452687110e2e) (w 0x10f41d386748063 0x63c01887451242 0x29ac2e0807d0a2a 0x2f9403c80ed0e22))) (q (q (w 0x293438b885d0bf6 0x274a018c0fb0c7e 0x28431787dd090e 0x9407d88530062) (w 0x2934388807901da 0x17ec5f2802114d6 0x1c6c42b40218c7e 0x141442b4025949a)) (q (w 0x1054221403194d6 0xc6010803080f3 0x202a050c6891741 0x214c0d78a831576) (w 0x2c52685e90bc2 0x110420c8dd5005a 0x142c6ef818f087a 0x16c315807d1066))))) (q (q (q (q (w 0x17ec31f862d049a 0x3b455d884881db 0x16e02d802514d6 0x178442981af1565) (w 0x37540058a4d0bd2 0x1f7421e84410e8a 0x63c016863f0bf6 0x29a076c50b00fa)) (q (w 0x294c13d8cbf08be 0x18fc2fd818f01da 0x1c843de40a780fa 0x29ac307805b014e) (w 0x215a012c02510ba 0xc431f80251a0a 0x9601888550042 0x248400783130679))) (q (q (w 0x214c00c886c80b7 0x66428889f9014f 0x18fc0188a6b004a 0x8604d802100fa) (w 0x17d2012ca0f11c9 0x28419140318936 0x26e1028a9280fb 0x2042050c50b0a5d)) (q (w 0x1332076c80f0032 0x1cd414a40fb9486 0x50c038800e831f 0x24940dac17917ae) (w 0x7e608b850f03f6 0x21720dac1b502e5 0x7dc0d641998332 0x5c419988da83ef)))) (q (q (q (w 0x9162d68926841f 0x95e258850109a1 0x172214ac2e91399 0xde422642998a7e) (w 0xac60a4800e853f 0x2e2a164c66b1849 0x5145c542b18562 0xd2c51042b18562)) (q (w 0x1c24063431f9446 0xc610180308657 0xcde4248505108d 0xd2e33585b9128d) (w 0x225a1aec7a51185 0x11244df43778062 0x43a1d1c67f0d06 0xdf4632410f8ae6))) (q (q (w 0x10ae0f38526874f 0xc2159c6af0565 0xe8441940318aee 0x842d784568743) (w 0x1e9449382568873 0x113620b8a128893 0x115e24785930b91 0x117e08b857d09a5)) (q (w 0xf4e249813b07a5 0x118223cc9b11065 0x165c1e944618b3a 0x121e2c58bd487a7) (w 0x20ca0f2c1e51065 0x104426c41238246 0x20ca24dc1170afa 0x22344194115822a)))))) (q (q (q (q (q (w 0x12f632586d28943 0xc5622085b70629 0x1732187c30f1065 0x46c1f244cd8a7e) (w 0x75c40743e58a1a 0x79c078847089b3 0x2e8414283f489cf 0xa161bc891b07de)) (q (w 0xfd606687130261 0x20ca293c9c302b5 0x88441943ab8756 0xcbe19788328443) (w 0x20ca196c32d1065 0xcc4419439f873e 0x47e08f88328663 0x20ca097c317025d))) (q (q (w 0x44441941098212 0x46608c88328223 0x20ca092c1251065 0xc2c4194227844e) (w 0x8a611488328617 0x20ca116c22d1065 0xc5c11942318462 0xeb61d688328467)) (q (w 0x20ca2b2c9971065 0x2afc419456992b2 0x15ee54288328aef 0x20ca2bec9b31065) (w 0x2a7c4194583929e 0x163656088328b13 0x20ca2cdca511065 0x2a9441945af956e)))) (q (q (q (w 0x16fe52b88328b77 0x20ca2e2ca0d1065 0x2d3441945c79692 0x175e5b388328ba7) (w 0x20ca2eccb3b1065 0x23a441945dd9196 0x178648e88328bbf 0x20ca2f1cac71065)) (q (w 0x2ffc41945e59812 0x17a645988328bcf 0x34ea2f6c8f11065 0x28ac41945ef862e) (w 0x17fe18b8da68beb 0x20ca306cea91065 0xf2441946119d62 0x115618b84548793))) (q (q (w 0x20ca05ac0b51065 0x172c41946138eaa 0xd361a688328b97 0x25020cbc1971065) (w 0x8444194621862e 0x6e18b801a8423 0x20ca311c31715d5 0x113c419411d823a)) (q (w 0x15602a8832889f 0x9d20c5c18b1065 0xd8c4194275862e 0x18ae3a9883286c7) (w 0x20ca093c317024d 0x2fb4419463f9332 0xbee17d88328cb3 0x662270c4e11065))))) (q (q (q (q (w 0xc7c4194199862e 0xc7e4b08832862f 0x54263868f1369 0x844324017802e) (w 0x168c1e344c790ce 0x7c19343c78b56 0x6f4448401f8202 0x3cc30a4101837e)) (q (w 0xf4438985f2837b 0x2ccc71641bf8b6a 0x368c33f8e23068e 0x38e45c68c111c0a) (w 0x38e42ae45f38d5e 0x2954131824e8abb 0x1c12330c177067e 0x21ba207c707081e))) (q (q (w 0x24c2263c4c70032 0x2522333c4ff0962 0x33c63a46698a1a 0x16cc2588a3d1592) (w 0x12f2067c4ff0f16 0x35ac3d044bd8a9e 0x55607a81550e5a 0x249a335c01910b9)) (q (w 0x13fc6a98c391246 0x145c40b46758962 0x19de0eb898a8a2f 0x16cc06684591075) (w 0x1a3e3c287c888b3 0xffa35bc06104bd 0x2ea177c2ef040e 0x6bc220843f093a)))) (q (q (q (w 0x2c0048113010e 0x17d4490400b83f6 0x32e16980ca835f 0x12821ffc0570d65) (w 0x444007443f9486 0x1b162ca85cc8d67 0x197c20e8a1d09b9 0x36c0c7441d8b26)) (q (w 0x1b262a78740831f 0x23620c7c3eb031d 0x10a1f5c5950cba 0xcc2021c6bb0dee) (w 0x167459246d5845a 0x1b6e2dc89268db3 0x15fc1d48201151d 0x1bb61b683f68dc3))) (q (q (w 0x2efa37ac5b91449 0xc7400346f98a0e 0x1e34a84f50bd6 0xc762d185ab0875) (w 0x1db434287950ed1 0x391a27acb6b0dde 0x13f2153cb33054e 0x7da37dc4b9029a)) (q (w 0x7de2c3802d08ba 0x1ba222ec0e10661 0x1c2c2ea812b0e92 0x24841b145878af2) (w 0x1bf627088e111ea 0x1aec1f185ff0dc9 0x1bc439981568bff 0x13ce32e84f282af))))))))) (q (q (q (q (q (q (q (q (w 0x208237fcd7d1041 0x1c8e1b585cb8b96 0xd0a39bcc0b001d 0x128c40c44f189e2) (w 0x6443a44a38a66 0x1dcc317474390d6 0x7dc0db47458c5a 0x1f9400c87e683ef)) (q (w 0x8a611488208e93 0x10f621e84410b09 0x1d2e2f184f70941 0x10fa138c2711041) (w 0x118c59b47538316 0xcba1c7c38f0bba 0x1282231c109061e 0x21540a585dd8316))) (q (q (w 0x1d8e0a5816e8eab 0x20323b2c2bd10bd 0x1d9442947698cee 0x214c2a6880c8ecb) (w 0x1dce0a585ba8edb 0x218a233c64908cd 0x33fc41047798b2e 0x1b4c22b83ca8f07)) (q (w 0x17d400743cb8aa6 0x28d425085e30286 0x2d23c2c5d9073e 0xa05ac713069a) (w 0x238c3c2434d8c76 0x3845138a708f27 0x129c33581530f0a 0x20823aac7550f26)))) (q (q (q (w 0x8442c406f80de 0x1e4e541880c8f0b 0x1a9a1efc3df1041 0x217a3cdc8570a22) (w 0x4b401088590566 0x215a3cdc79b025b 0x4b63cd871b025a 0x8545e98a69001d)) (q (w 0x215428480210296 0x333442f479b825a 0x1d5442b880d1776 0x1e6c10581fd0a12) (w 0x2a2096c12d10aa 0xbd404c80c308fe 0x2a6038820704f6 0x11fe38d871110f9))) (q (q (w 0x19ac42a809310b9 0x312c1fd4093825a 0x4b6258814b0d72 0x1e6e42e87171935) (w 0x1e6c049c09310a5 0x1ef605088568f37 0x29dc09647c98126 0x2e9428780210296)) (q (w 0x2152096c0930962 0x19743e4812d1a0e 0x1ae2096c7850f36 0x45c334479b842a) (w 0x191632288208cd3 0x143c5dd812d10bd 0x154c36940938126 0x524294412d8712))))) (q (q (q (q (w 0x224442e4529801e 0xd041dc83cf1992 0x16f46b9853107f6 0x311c6258c390b16) (w 0x5dc105852910be 0xfee522800f0292 0x16ba136c26d1041 0x141c1fa45298296)) (q (w 0x8f611e825e87eb 0xfa427382a90f89 0x5840ad83ef0076 0x1e9a273c0f106f6) (w 0x89c2b4453181e6 0x4241b145bd8232 0x16f400781098286 0x113e3fb844f07b6))) (q (q (w 0x145a2dec1af0fed 0x23844098ce90a22 0x16452a816f022a 0x16ec308824f009a) (w 0x1fdc22781d50b7a 0x1660ed81cf03c6 0x113e0ea81db0fdd 0x16f60f181db0ff9)) (q (w 0x145a02cc0d500b1 0x1434288850703aa 0x3c03887da8a23 0x5e40a181d503be) (w 0x77e0e7817317ae 0x17a42a28a55067d 0xc2c28881df11c2 0x4542c441df839e)))) (q (q (q (w 0x1660ef805907b6 0x59c18585bf001d 0x73c02c81470286 0x1640d7816e80b3) (w 0x1660ef8115039e 0x215a094c1e30251 0x76c3fb805903c6 0x239432d87ba80b3)) (q (w 0x17342c585910e0e 0x6be2e8848f0922 0x379c4728afb1731 0x23920efc1e306f2) (w 0x123c24883bb161a 0xb5c0f185d107d2 0xa4c26642e185c2 0x13241b5845c8a23))) (q (q (w 0x208222ec54b134e 0x1e9426b43bd877a 0x1c3c21c454581c2 0x131e18684c68873) (w 0x7122c4c7551b09 0x842b841c58042 0xcce0fd83328ae3 0x11622c8c1fb17d1)) (q (w 0x845c344598a0e 0xe5610083948bd3 0xad215bc30b056d 0x18e411b42b58972) (w 0x32e31c80ca846f 0x2d92054c0090151 0x21c2b547a78042 0xdde1018376810f)))))) (q (q (q (q (q (w 0x103a153c2ad054d 0xdf403e42ad8042 0x103e3aa86fc80fb 0x11da1e6c3cd0931) (w 0x7ec10744778d5e 0x3a60ee80e8841f 0x5a24cc63704a9 0xbc4410401781ee)) (q (w 0xbc6179882081ef 0x2082111c2231041 0xbdc41042218442 0xbde320882085e7) (w 0x2082176c2ed1041 0x1dc410426184c2 0x1d603a882080ef 0x2082039c0731041))) (q (q (w 0x89c410406d80da 0x98e1318820844f 0x208211fc23f1041 0x8ac4104225844a) (w 0x90e12188208457 0x2082134c2691041 0x9bc410426784ce 0x9ae135882084df)) (q (w 0x8ca127c251049d 0x944323423384a2 0x1ee128807a8ad7 0x8ca128c53f15fd) (w 0xa763048605053a 0x3a302c9850c5d 0x254419346098486 0x1a244fa447588ea)))) (q (q (q (w 0x192436986cd0a76 0x11d623a82170c16 0xeba08ec30b0239 0x14a132c5b304ca) (w 0xa4e2e8846d0526 0xc92317c1f507dd 0xc9607a815d002a 0x1ec2320c07512e1)) (q (w 0x191e3ac872b060e 0x22417880730185 0x58400a83268d9b 0x139e078837b09ce) (w 0x1a5c20346d383ce 0x101e6cc8c9d1d46 0x1e9c383862919ad 0x39c25587328c53))) (q (q (w 0x1ffc049884a81cf 0x323c00746fd8042 0x98e03a806f04c6 0x4da3acc3bf1c41) (w 0x261453a47a78ca2 0x10bc02b87888f8b 0xcea217c605146a 0x12405f47c98486)) (q (w 0x42c0b940498186 0x1f3e03a8d468f9b 0x1f566de8c2d02ed 0x3a3e6c1430f99) (w 0x20323ecc7d50a32 0x1f646a380270f0e 0x14343e68add0772 0x9c49047dd8416))))) (q (q (q (q (w 0x1e1c08b8e0d02f2 0x182a013c50d0416 0x60c00747df9ad2 0x926124824d0502) (w 0x6dc0d884170116 0x38426b86330fc6 0x7240ae85fb03b2 0x2034020803f040a)) (q (w 0x214c42c88571086 0x1b2c396836b0a76 0x106c19286c91c0a 0x60425288e50e52) (w 0x296c21984931156 0x19409d86d119a2 0x198c32d8e2f1576 0x9e43a68771171a))) (q (q (w 0x1bac35783670102 0x1063fb85a9164a 0x76640180830ff1 0x136c00d8083098d) (w 0x357432e801b90ba 0x1bac032804103b2 0x1f54037800e8083 0x10dc3ee885683b3)) (q (w 0x210c394879d08d6 0x1dd45c686631576 0xd9c2d48b250102 0x214c041885d0d5e) (w 0x137213cc6eb00ca 0x9e42568d79084a 0x2043b886630f2e 0x16a41b38b25171a)))) (q (q (q (w 0x214c041885d0d5e 0x10602086eb00ca 0x10602085a90931 0x854032c107001d) (w 0x7f4040cbb314d2 0x157471742798296 0xc96357865d18c2 0xd02212c06f07f5)) (q (w 0xbaa21bc243029e 0xbae2588bef1872 0x192235c07702ed 0x52c0bb81731952) (w 0xd26072834880cb 0x11601f804502b9 0x1a9a06fc18301bd 0x13e46ff83410dee))) (q (q (w 0x30e4010814b177e 0x1bdc6ab824e8307 0xcfc19e864507ae 0x840a586a713fe) (w 0x131e32289fe894b 0xbaa26bc64513e5 0x2ef400744dd8296 0x393225ac69d096a)) (q (w 0x105c2bd44f980ea 0x51c1218c9c8abb 0x18ce5e88bee8af7 0xbdc2fd822b13c5) (w 0x10fe1e8843e8d93 0x2df23a6cc150c45 0xf841e0858b046a 0x32a41fd43c18cba))))))) (q (q (q (q (q (q (w 0x134a1fdc4b10012 0x12c421247dd9ae6 0x314440944258012 0xe661cc8bd48fcf) (w 0x1f9e0708be30fcd 0x37fa3eacdcb0fa9 0x12d452f44818902 0x12d635488e109c2)) (q (w 0x15a2354c78d0e6d 0x18ca019c1250066 0x13c5f746338962 0x2614320404b8096) (w 0xcf4160824e8e6f 0x1fc6189814d13de 0x9ba25ac5f50969 0xae1a0833f0056))) (q (q (w 0xc441a0823f0501 0x1a923f9c7d1120a 0xf544c647fb8c8a 0x22405443d58cba) (w 0x2a61898ea28113 0xc821fbc37507ed 0x50c0544807967e 0x261417b8a308153)) (q (w 0xae015826c9013 0x207619d82bb04d1 0x207e1c788a70885 0x332c191813313a1) (w 0xdac1d4881301e2 0x34741f182c50556 0x155c272881f07a2 0x122c11f82b69043)))) (q (q (q (w 0x51429a42b7873e 0xe7e18a84310a36 0x108a218c3d1086d 0x1c9c3ca861d086a) (w 0x12ac395868b15ea 0x261c10d89730992 0x3fc2fc838506e6 0xe7c54440ff8c76)) (q (w 0x110425b85b70d82 0x29042408d908437 0x1d40b68641001e 0x25d4457416d80de) (w 0x229c0dd87a50b6e 0xd761a5835c870b 0x31a1cfc0051089 0x31e2d9834b0a46))) (q (q (w 0x10d62d982ff1911 0x120627284590885 0xf3218bc20d062d 0xac4221849f0112) (w 0xfd428380cd08b2 0x105456c40cd8b66 0x19b414b8655045e 0x1a4c34a84431486)) (q (w 0x3440bd82c90e0a 0x110a117c3d10632 0x2a40df87d907ca 0x3441e8850d0416) (w 0x1f343e781d8837f 0x172a1e6c50d0416 0x196452143e5856e 0xc8c4d483e8882b))))) (q (q (q (q (w 0x14ec373836b08b3 0x26dc094848b8ba2 0x12e42dc8b6c893f 0x3c4b18cdd08b6) (w 0x90c17886cd0182 0x12340f1848a88b7 0x127c178826708b6 0xa8a22dc7f30d76)) (q (w 0x122e112808b05e2 0x204a22dc45b1085 0xee43e9843717c6 0x1fa40948ae105d2) (w 0xc0c47682e28253 0x90c5f187e71026 0x212409482f104ce 0x194c11280e108b6))) (q (q (w 0x52c3f9826302de 0x160a094c6a10e4a 0x4a40a585cb0b76 0x1872094c6a10e4a) (w 0x1bdc11a84fd0836 0x1a642fb816b1b76 0x181a22dc14b0d36 0x34ca24fc653044a)) (q (w 0x3a255c3130972 0x2e225bc06f00ea 0x9bc14d88f712c6 0x2e603b82f104e2) (w 0x4a40a5849f0fe5 0x1a8439280dd08b6 0xec4656412990b2 0x73c4db82130ba2)))) (q (q (q (w 0x1c6405e429b8ca6 0xcf42dc80d713a6 0xfa410d83b900f2 0x90c1b586dd001e) (w 0xbc40fd82670546 0x73c13e86bb0536 0x1a84392865302da 0xb40a587f3044a)) (q (w 0x98455540799086 0xec43f482a315c2 0x212446e881303f6 0x102c016807910c6) (w 0x194c11284ab0c16 0x52c3f986a10e4a 0x127c06e845b039e 0x1a8439280dd08b6))) (q (q (w 0x4a442c814b0fe6 0x35e131817680f3 0x78c23882d105c5 0x38408980ed0cf2) (w 0x12dc00781790022 0x35e06b81470286 0x17445f3855f01d9 0x2e425b89b7020e)) (q (w 0x78c3f9817702e6 0x3b416687d28173 0x5e4017811304e2 0x51c0a184b7001e) (w 0xbe06b81e30172 0x214a05cccfb0e91 0x2e40fd80ed1ca6 0xbc2ab83690d76)))))) (q (q (q (q (q (w 0xbe2ab83690a26 0x1a8439280dd00f2 0x2e6110856480f3 0x52c2dd85af0b06) (w 0xc2c2df81d881af 0x184408c860881db 0xcba08cc10906c6 0x58c0078129844e)) (q (w 0x4240768119028e 0x1e418580d70a26 0x99a03cc6a10e4a 0x267206bc24300da) (w 0x1fda076c76b0e66 0x180a0a3c1e30c06 0x58e42287f503ba 0x191c39d8cfb00d1))) (q (q (w 0x3e40b080170076 0x78c35d81470fee 0x51e42180dd10a6 0x11c409c801701d9) (w 0x16f4587815b02c2 0x218c42487fd08aa 0x1e43508725028e 0x90c0a7861080f3)) (q (w 0x5e61d680b881db 0xcec11f85830b95 0x1e41858179120a 0x77a03cc6a10e4a) (w 0xdb468a82d7161a 0xf8c1dc83e907da 0x22c47b41d984f6 0x1f94221807703f6)))) (q (q (q (w 0xb3440787a90356 0xfa41f681d906f6 0xf8c1dc884303c6 0x52c3f9827b04fa) (w 0xbc42b807909ca 0xfba017c0dd0d42 0x21741be854b05c2 0x6ae421885303c6)) (q (w 0x214a017c857005e 0x86e06e81d987e2 0x172a110c3351089 0x52c08c42278b1a) (w 0x3740ec802f0233 0x215c0a381aa805f 0xdac05c4147805e 0x17342c5829317fa))) (q (q (w 0x164185885d0a96 0x2ce059843a8173 0x2e442941ab9492 0x204a05cc843044e) (w 0xef41b5862b0a62 0x218c3fe887b0b96 0x51c11380ed0172 0xbe10d8079005e)) (q (w 0x7da03cc2871ca1 0x269c264836b01c2 0xb62a5840b005a 0x242a05cc5211cd9) (w 0x141c35585d50296 0xee43e083e8828f 0x5dc19e81cf03fe 0x16cc37c814b0d3a))))) (q (q (q (q (w 0x51c1cd84b70a0e 0x15e423e85f083b3 0x16cc38586ab0baa 0x21540ec884283ef) (w 0x80c0fb41d9803a 0xb5472f880d0fc6 0xee442181d90fee 0x7442a885d0256)) (q (w 0x7fc25b8dda83b3 0x21542e088d70736 0x86e541880d003a 0x3f44df841f0c31) (w 0x15541468ad70d1a 0x386403e8323064e 0x1fdc07c856f12aa 0xdf473b801f0436))) (q (q (w 0x210c0ec885901ba 0x2e5c15040fd805e 0x10ac16686e3017e 0xfa41f38583039e) (w 0xee466e82c708fa 0x1aac09585d50bc2 0x110a0ecc70b0d76 0x124060808d0146)) (q (w 0xef4076862a8147 0x89e08c88548437 0x2174298821b1019 0x3f411387f703b2) (w 0xbc00e88551086 0xbe42980fd0e46 0xf4433982c51be9 0xbc42e88a71a3a)))) (q (q (q (w 0x3c25b8dd681fb 0x10c405481d98296 0x111c3ed41fd83fa 0x3c3f980891026) (w 0x10c4054814b03fa 0xbc07e87551506 0x229c1d480468113 0x11e1e8870d0d76)) (q (w 0x1c3445388210885 0x203207ec87b0ffa 0x6ec023858b1c9e 0xc5401780fd10ba) (w 0x11e35080890a36 0x215c07ec1d10fed 0x11c044802f07ca 0x2260028802808f))) (q (q (w 0x1404d879310b9 0x214c023802f07ca 0x11e06e83f0805f 0x2e62017c853005e) (w 0x2cc1f741fd891e 0x26741df83bb03be 0x2c3468a81fd0f3a 0x1e8400b8a8a83bf)) (q (w 0x2c340fe8d1502c2 0x1fd407c816303ba 0x36045c8877082c7 0x5c58781391516) (w 0x56c07c84710ade 0x86e0ed80f902c2 0x2bcc2aa828d0335 0x255403e801f064e)))))))) (q (q (q (q (q (q (q (w 0x1a200fc0f906fa 0xc9c0ad80150272 0xfc403407d82c2 0x2a2c0af821d1a6a) (w 0x1f407280f50e66 0x1dd439e875b0ece 0x1f615483bb1d8a 0x108c0cdc7bf1981)) (q (w 0x1dac3b38797002a 0x66a10ec1391d8a 0x1dc400a84230ece 0x267416b8d810f32) (w 0x4e410e8df30f52 0xde40b0815b026a 0x18dc0fa81fd06da 0x170c29281c88337))) (q (q (w 0xe473086830746 0x6bc39687c302be 0xefc7628a8d0ed6 0x7d431b83b907ba) (w 0x8760f8807c8393 0x77a02fc05f0e59 0x194c24541df83c6 0x11e411f8582844f)) (q (w 0x1f444828a430676 0x13020bcc30b02f2 0x99a130c54b134a 0x9c619c82638576) (w 0x68a146c1dd1005 0x77430181fd161a 0xa6e17986908527 0x34540b080170525)))) (q (q (q (w 0xaa600e8854802f 0x7f43d08a8b00bd 0x7a4202405f83e6 0x52c39b802a858f) (w 0xbdc2fd80d9130a 0x13c2168c7f7059b 0x127c48282970d3a 0xbdc51889a30bf6)) (q (w 0x1c2c06342d5930a 0xb4400f885c818f 0x378a00fc02f05aa 0x210a168c5070296) (w 0x9a200fc2a9003e 0x19b414b80f70446 0x1a6c00782f7114a 0x1f1421889ef138e))) (q (q (w 0x7c01783d1130a 0x16dc5bb858481ef 0x273c0dd88c30556 0x1812111c70d0696) (w 0xa5a170c7c50d36 0xc044e3869b1862 0x1c341e889850f8a 0xb8402b874485c7)) (q (w 0x1a6c4c283d10682 0x7c01782f70f8a 0x354017401f81ee 0xb4200fc853003e) (w 0x15c015402f8b66 0xbdc5188745009e 0x36ca027c9850bf6 0x15e13d83d711e6))))) (q (q (q (q (w 0x3de1f6899f07d1 0xcf438380b113a5 0xe7202bc0570682 0x77c42b40b18b7a) (w 0x34743b08c9c85a3 0xb440dd884285c3 0x52c170884285e3 0xb8616882f10b72)) (q (w 0xa4e0ee8b450525 0xc5422184450fee 0xb840b1851b114e 0x215400f82d10d42) (w 0xb4442142e18032 0x5ac2c8829c8603 0x1f8c100802d0296 0x7441ad880d0fee))) (q (q (w 0x21741e8854b1506 0x7c17086a10ad6 0x3454149402d8602 0x15a0e8c28d1006) (w 0xb402342938d2e 0x51c42e402d90ae 0xb141274047805a 0x51e1ff87070686)) (q (w 0x51c1dc86df1085 0x1be40a586950d3a 0x11c01685b319d2 0x1c4c2404047803e) (w 0x11e016804707ea 0xfb43248587089d 0x4ac32d83b90cfe 0xe720a3c5b31a52)))) (q (q (q (w 0x9d4162c1db1c2e 0x18ec17281471006 0x11c0168843003e 0x24f40ed87f684eb) (w 0x9d442182e186fa 0x1fda13ac047003e 0x25b2180cb531b82 0x3374180820d15f2)) (q (w 0x5ec38281331486 0x16cc52383d10d86 0x9d4016871309ca 0xb642c801f008e) (w 0xaa2023c37d055d 0x7ec5c7402d805a 0x15d43db884284eb 0x81c3db43018b16))) (q (q (w 0x393c180880b0fb6 0xaaa180c58b1842 0x1bac13b8849139e 0x16dc22182d10602) (w 0xaae01682f10b72 0x213c178c3d1080d 0xd62180c14b03be 0x20640548c9d0b22)) (q (w 0x3084727884f0fd6 0x21ec180858b03be 0xaae0a5802d0556 0x1b7c39283b902f5) (w 0xbc20bdc6c707b6 0x1a840bd88430296 0x264007417b8296 0x167c1268963136e)))))) (q (q (q (q (q (w 0x172442180a9193a 0x6b204cc14b0a96 0xe9404a8be3140a 0x3a8c2cf824d0622) (w 0x204c0c980a9193a 0x110c16880991092 0x5ec2c585b90b6e 0xb40a582ab1506)) (q (w 0x88c0b14095803e 0x7c01681df03a2 0x215c04a80fd012a 0x11c476280f6812b) (w 0x4e4031872d0e66 0x7740ad8161026a 0x33638980cc8133 0x1a5434e86290c3d))) (q (q (w 0x16cc36f83b90df2 0x202a07bc01f10ba 0x13b42218a830122 0x141c07b84030296) (w 0x141c15880cd10ba 0x2542d9802d018e 0x254063802c8123 0x33617282c4818f)) (q (w 0x7a063c0c710b9 0x246063809105c2 0xb44218713045d 0x215404880950b66) (w 0x2152016c01f081a 0x23e419e4091881a 0xb9418580590296 0x31e016801f012b)))) (q (q (q (w 0x31c07bc7551085 0xefc58b40c7805a 0x1c1c32d867f051e 0x24f41f683b9068e) (w 0x3f631e82e50b7a 0xa3c327868f0721 0x7c06380fc826b 0xe3207ec6bb005a)) (q (w 0x1b9c21e8673054a 0x1c1c32d867f0c92 0xfb41b5836f0772 0x7bc202893d015e) (w 0x18f417280fd0322 0x4d20b1c6bb003e 0x196c46a867f0896 0xfb41dc83470e0e))) (q (q (w 0x4d6172863d127a 0x3f40f380af0161 0xb9406381630ffa 0x14ec3d340fd803e) (w 0xf6c35081638b9a 0x125a0bdc93d06d6 0xa3c3d6813d08de 0x2c459380790516)) (q (w 0x16f449e82e50ffa 0x16f4222817b0c7a 0x31c07e858b0ada 0x1f1c2544079803e) (w 0x123c1478b010c9e 0x387a07ec8d50cfe 0x3f432f817b961a 0x7d43178b451a2a))))) (q (q (q (q (w 0x1e443d88031102 0x31c00f863d05ca 0x34540fe817a80f3 0x2ac0ee801f01fb) (w 0xb406386eb02f7 0x139440f419380f2 0x6b6375884904ee 0x6b20e8c1dd01f9)) (q (w 0x64e01680790326 0x2ac0c980fd10f5 0x7c06386eb00f2 0x21ec063828d005a) (w 0xefc0d740798326 0x64e1f683b9068e 0x19fc32486e70a76 0xdac1dc82ad0cb6))) (q (q (w 0xf6c03c893d07da 0x1aec00f863d05ca 0x1bac0bd80c70b7a 0x58a03cc0c7005a) (w 0x1a842de893d06d6 0x162c2b6838f1086 0x31c016801f00f2 0xa3407e407990ae)) (q (w 0x31c03c887b1006 0xefc3944079803e 0x1c0c35686cb161a 0x17441dc858b08da) (w 0x2d0c17283ed0b9a 0xf6c39281e30a96 0x1e4363801f0d42 0x58c01680f682c7)))) (q (q (q (w 0x3f607e87f481ef 0x2c34118896908b9 0x123c185843f0022 0x3f42a585d10922) (w 0x1fba0bdc56101fb 0xc2c21f81d70bce 0x3dc0bd80fd03ba 0x7c016807902c6)) (q (w 0x3f601680d481ef 0x2563aa80951091 0xb9449e83810161 0x3840cb40b18ffa) (w 0x15dc09981bd02b6 0x2543fe80b11092 0x24cc1d088128163 0x29d4099824f037a))) (q (q (w 0x16442480550aee 0x1ff418580b1039e 0x2ae41984095812a 0xb404a40b1823e) (w 0x3f407b8079003e 0xfb41c08ec480f3 0x76c593893d012b 0x21743fb80f785ca)) (q (w 0x47e1d586d481fb 0x7c06380fd1085 0x1e405a807903ee 0x58e01680d5005a) (w 0x2ac40182e5028d 0x2ae00f863d0dd6 0x210c17280c510b9 0x1e4016801f0156))))))) (q (q (q (q (w 0xe0c1f740ab818e 0x1fd43f7805905ca 0x31407b8842818b 0x7c063802d0156) (w 0x1e401680b50157 0x31601680d502c6 0x3f207bc62b0c7d 0xb941f683b90256)) (q (w 0x3a4a07ec1cf0fea 0x384099830b023e 0x2d4c11a815f02c2 0x73c07e82030726) (w 0x31c06280ab0c7a 0x2ae00f802d00f2 0x58409980f30109 0x8345a987f702be))) (q (q (w 0x1bac05583db040a 0x31c00f8079005a 0xfba016c0c5039e 0xe8407b4079812a) (w 0x7c0168090810b 0x3940e4401f90a6 0xd1c0fa86f10132 0xb9431783791be6)) (q (w 0x18c4030872c805b 0x37cc04c8ec501ca 0x18bc1bc81f50de2 0x64c0ce815a8123) (w 0x3bc05783ed0ed6 0x1cd40b287a0812b 0x56c03080e50e5a 0x9440fe86f102be)))) (q (q (w 0x2ae2a78b228133 0x7f412881a30131 0x2660ee80ab0de2 0x2be17281e312f9) (w 0x1b2a048c2e50121 0x19fa062ceb71b36 0x8f42d386170e52 0x87c2498d2f04b2)) (q (w 0x36c3ad87670e5a 0x4ec52d8079077e 0xb941f684730c7a 0x16449e83710702) (w 0xf3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,16980385985),(3,5192918373956085552022920720220375),(5,67707963172960929854849157),(11,3579051185407185330196),(12,16979255381),(13,5608368711288796930101),(14,8120885333),(15,17114497145),(16,2040039),(18,314473645684378088724119371820),(19,1013427027100016793),(21,1044926383082504232),(22,42374213275090809915698651652482736153),(23,1148541614467367065),(24,9445746394416463192209),(25,1121514519010517044),(26,22541666271249),(30,175654130839355399),(32,69827109249077),(33,1148557008167469247),(34,39034340671495),(35,562985691106320409),(36,7674638256168252833927),(37,972895731307323527),(39,140203236442152),(41,309514329667076999896604573728),(42,140200685658164),(43,77078245408419439179186326),(44,4362502177),(45,104463873392772),(47,29319771881875341989519364),(50,7969961801733878521988),(51,9371648620262064889941),(54,79723788034088),(55,84121834545192),(57,79723788017704),(58,84121834528808),(59,84122371432488),(60,37783396366871904620191769),(61,648593671881523241),(62,1159778957460019236133100572430744152403288080),(63,563017027993190445),(64,7969961801733878522006),(65,139102516093015),(66,106113409269812),(67,547233879785268492816664821893),(68,1013416029232005144),(72,3837359652233126682649),(73,16711688345),(74,347129554743836290148360719124922804445209),(75,8523825199),(76,563003283292364825),(77,140202833617053),(79,8117414155484079988869),(80,136904298897601),(81,539804727765020336780639010951),(83,1139533865390080096),(84,140200685805715),(85,68725986926624),(86,1139547610023633044),(87,563003284097769513),(88,66497856856305024539598900),(89,3320765255824458596401),(90,9408875429214177984564),(91,1139547610023633084),(92,53882311630898),(93,62871743399174749788635270),(98,20771662155537440117046058921576947740),(101,56630217924649),(102,3136239255646212661268),(103,1148557008301646037),(104,140202833830081),(105,98417364869254),(106,1892404),(107,792723704102576168),(108,1044962122311327879),(110,15436030057),(111,7748474770410060284051),(113,1035933475532513344),(115,14942277077601376845828),(116,53332153049113),(117,9371990951566763212966),(118,118206560108584),(119,184665178854596613),(125,8523368657784918917252),(127,20106662764624204788161473941250220038),(128,69827377242135),(129,1013398437112283152),(130,116004785676310),(132,105563385126964),(134,139644486819881),(135,1013428677709635731),(136,117107988783156),(138,86321931657268),(140,968379483269005352),(142,117110606078004),(144,7859051652060552429701),(145,117108525670452),(146,117107988668468),(147,702645114753835061),(148,801722106458308648),(149,1148557008301646014),(150,563009333559205917),(151,7822122130718134927413),(152,9445881502405955821775),(154,347129557137227489067890317359784640380956),(155,76473708738658527365038268),(158,468396903651024913),(159,1837521980589604893),(160,8301994186211859808392),(170,16118796218247631296296920847959080966),(171,314456416978594864540265103366),(172,562979093835259945),(180,127558852419759),(181,15235268758),(182,8486470636347233214504),(188,1148557007629221928),(190,9150287705672744869909),(193,77078208451877048350351510),(194,9224371956933029240979),(195,9261238420729274294334),(196,139096341798996),(197,12953575476),(199,2535556245424471096701411957850130),(202,1819524072808554528),(203,8265010621120264962076),(204,1040449171868319797),(205,20106662764622390624560714510562959380),(207,30831076793430702073430092),(208,8264789916149141192736),(210,62870636581025026227159176),(211,9445602264933595496623),(213,309514329593235979306726277145),(217,9445872504552818409685),(218,972865490711117969),(221,140204712902849),(222,46731190542358),(223,1148541614333370521),(224,38386900036986235108270105),(225,972861642084778116),(226,1139547605190885472),(232,53332018536473),(233,571992890830880815),(236,64985666469539169132658728),(239,53332018733109),(242,1013428127953821748),(248,35738154639377),(252,1121513415740956817),(254,6510207008),(263,65287787225962336526418065),(264,140204713123892),(266,972895727750684807),(269,382841706011492377),(270,141574579768068754410778878470549823291417),(272,7896161332229927927872),(274,11611185192),(275,9334899273145271853096),(276,11073388584),(277,11074052136),(278,11611185204),(280,11074052148),(281,774709854475821097),(283,56631425884201),(285,2140029502325107515398),(286,88859885123836129285840932),(287,11745419304),(288,569517707998579912017085382804),(289,11208286248),(290,8302039254097997709509),(291,563017030140862524),(292,8523170473009478852740),(293,53327991848980),(295,1035923583015108649),(296,68725987041312),(297,9298028290349525336116),(298,572014334193680471),(299,1121517267924459716),(304,563003285440004116),(305,7047507507757093814312),(306,77077507516134644235378822),(307,792724804889280552),(308,1044931881714614312),(309,8560081975006121230376),(310,1044926384022028328),(311,1044931881714384936),(312,7047507506656709771304),(314,66498484090637877402304657),(316,972895729965310105),(322,562985691106353184),(324,77077323035185856701276317),(328,76170886807767536089759877),(329,77077507502623843809648790),(330,53330676514833),(331,1148542163887702188),(332,563003286044237904),(333,7121298999745717608488),(334,8560307171478016008233),(335,314470320990737138361597116469),(336,130302598029444),(339,572014334193311791),(340,14362288213),(343,35738154770457),(345,572025879065796695),(346,1035949974515990675),(347,106115556081704),(349,12819341489),(350,69827377766485),(355,53331481567257),(356,9445881510652964102334),(357,563003283292266521),(358,127008022667304),(362,1148557008704299048),(365,16711950489),(367,118207835963539),(369,1148557008704118824),(373,8486475169637701501078),(374,97318524297256),(375,7121298999746925633681),(377,106114751537192),(379,15638257704),(380,105562780344361),(381,109411675840564),(382,1144019871287615632),(383,9408852906269715611783),(388,47834460299289),(389,1466420),(390,1139537163924217958),(391,12013690932),(394,1148544363515281623),(395,9445881507352281227316),(396,1153061709118423233),(397,68010194893611054184792209),(398,224308895670348),(399,106114818875444),(402,4686036001857165066324),(404,1148557009912299708),(405,1148557009912316124),(406,103366039601204),(407,97867541938228),(409,7969700589106730508421),(411,9187455935386055524416),(418,9335178530960543432861),(420,29139474259987),(422,544992185599828009),(423,436871705521209361),(424,6510272529),(425,1148524020469465248),(426,69825968529495),(430,77380661434351572800413889),(431,572016533216559145),(433,105563183808564),(434,103908211236896),(435,68727664451629),(443,77380661308244735986737297),(450,9445881522746920968385),(453,2576175541549363167388518943653951),(454,4575283464424686731308),(458,140750441652369),(459,572010483352510493),(460,65289927034751440615432254),(463,1139534415010627648),(464,106115556941876),(467,572025876515299353),(471,1013431976379195590),(473,35737685008413),(474,25692072027291420736094233),(475,10201260055),(478,9932537896),(480,7969961796234306715751),(483,572009384579162156),(484,139648044269620),(485,4612122915424025559069),(486,1013427027099983912),(489,68725987008537),(490,675609770074103878),(495,140204444229672),(496,675609770074103902),(498,12952436776),(501,572013784035155990),(505,14942425702990713929806),(507,68723436593172),(509,7969961830873352577159),(512,563003285574426649),(513,1040455223410811033),(514,53331481591837),(516,69521536635570073923379337),(518,66526292647977),(519,990910679572750388),(521,14610114072242869862441),(522,968391029819629620),(526,468430992605634639),(530,65289927318514504312086568),(532,8302007728900203028615),(535,574474002033391397287658618920),(536,1148536115432579112),(537,51682885550105),(538,77077507516135194125549774),(539,118210251776040),(540,140204444491995),(543,1148536115432554548),(548,9335174017465445949646),(550,972895731307413637),(551,85772108046369),(552,4612109407376003186714),(555,53332488675407),(556,5534315989077550432276),(559,7969952822025635733657),(560,8523620417),(561,90170222338100),(563,8117504253867792105581),(565,7969714099905612619816),(568,292763115857379348),(570,68312168067065630916313141),(571,572025876515356719),(572,103366039478324),(573,9445746396616225054880),(575,1157562006384918624),(579,122604070166590),(588,572023680042516567),(589,972894631258988697),(592,12751913012),(593,1135023664799686749),(594,9408960992660772241561),(601,140754199715924),(602,1121515068766494772),(603,84122438541352),(605,67623522172948),(606,68725986926652),(609,572016533283668015),(611,136903627317288),(613,62870636581019528467644549),(614,563003286044237856),(615,572014334193680454),(618,8523368657784918974599),(619,136903627808808),(620,954848889419759649),(622,8486475169637701501081),(624,117108995465268),(627,292763114984939545),(628,37480131907821365579317276),(631,1144031967324389497),(633,572014334193418278),(634,2576138397908276654113774499119148),(635,963853893275656326),(636,7969952790685863157800),(648,563003285842657312),(651,1117010369560412188),(652,12751806599),(654,1035945576267456614),(659,7084252339174329466900),(660,1148536114023440436),(661,1153060607593136285),(662,117110941655092),(663,136904298922177),(664,562996686692261913),(665,954848891298914397),(667,2515258979633616757054436358225948),(673,314474553005945612848089907244),(674,9335011883480209981461),(680,136904298913985),(686,968391028141760564),(689,123709890928846),(690,12617809972),(691,123709890871453),(692,11007066164),(693,136355080093737),(694,140202699579596),(696,1148557009912053934),(698,725165861937856576),(701,1148524018120319016),(702,97868145918004),(705,139100905914420),(708,689118917004001308),(711,12064742637990081839180),(712,707149264204210309),(716,1121517267924459668),(717,103364227547188),(719,127006546428054),(733,11745280052),(738,97866468073524),(739,139101174136884),(741,12616892456),(745,139101174267956),(747,8117535783463230349364),(748,12617678900),(750,12953239604),(751,117107988676660),(753,12751790132),(754,11611119668),(755,97867072053300),(756,9445881521099935301838),(758,990910129816936500),(759,954848892909838389),(761,572025879535648872),(762,10268745780),(767,5192928284427907756267380466221109),(774,139098758258740),(776,11141300276),(777,5608481308422950846488),(778,15944596504596),(784,7084410015748688412725),(785,5756068781163868618805),(789,86321663098932),(791,436884902009765913),(793,8486475169637701173382),(801,468430991934496847),(802,16712015912),(812,117109934825524),(816,576949579511410225524986028182),(819,8302025744948517314766),(820,123709353599129),(821,8322211925),(826,1139534415213011094),(827,69825498677277),(829,1153027619224346784),(849,1139547610493493461),(852,7969961830872345886852),(857,959348643239854132),(859,3837138962656105013255),(860,1035946126090641542),(866,572010485164728352),(868,127007888285736),(872,47832312815641),(873,35737684910105),(875,139102583955577),(876,8523620411),(877,9408843900169972523205),(880,9335011874131072393349),(886,35738087759892),(888,238713322386694149),(890,1148557009107017943),(893,122060220711059),(894,136896043286552),(895,15973802024),(916,4612176960270029504558),(919,1153027620096827559),(920,213858904293420),(921,222652312633348),(923,8523364120095532040232),(927,47830702170132),(928,53332488675353),(929,1144053407936053374),(931,1139548159443574941),(933,963874784063692852),(934,4462664967283387007182228157538357),(935,3318043),(936,3350811),(937,118210453078068),(938,12953264180),(940,29319771904415333379162156),(942,8264843975289668870229),(943,77078208487905295748047000),(944,131407076245671),(945,968361891083747464),(946,139652204830817),(948,85770430586972),(950,116558702321757),(951,27204041026120535947534340),(952,217707194990636),(953,118209245290548),(954,222105241501740),(955,224854020571180),(956,1008922871139590228),(957,1040450275608535175),(958,139646366048321),(959,139104932864024),(960,391859901187923993),(961,16711876648),(962,2039910),(963,1013427027301343385),(964,127006345101462),(965,1148541614467752086),(966,109413353537668),(967,12013584516),(968,74959156763273936035790868),(973,8486475169637701255321),(974,222657145061452),(975,5756068766866458976280),(976,217709342736460),(977,27381252195),(978,139103053717710),(981,69823350775833),(983,17282053177007426723718187985863229444),(984,88253983147315782721110020),(985,468396903785242641),(986,69825901346881),(988,436884899660742676),(989,495453137709432877),(990,136903493427296),(992,1134992872366907445),(996,104465551122472),(997,18135842856281025699545094),(1000,140199679328406),(1002,972894628239057032),(1003,117108257235078),(1006,628941248031092350388593606804),(1007,8707854111820072910996),(1016,1035946121661300777),(1017,140199276494888),(1021,17181909032),(1028,15503769640),(1038,8560140528398481260584),(1043,103908211294240),(1044,563000534513197081),(1045,1139529467276009619),(1056,436884902144081945),(1093,67625804152854),(1095,648578826460995632),(1096,69827377741886),(1097,1153060609606656157),(1100,69825297276990),(1107,140204712779969),(1110,77380587629354832205881492),(1114,69827377725500),(1116,1148557009912430812),(1118,119305065365528),(1119,9445854485206171025560),(1120,119305065463832),(1123,1157494381789249600),(1124,37480722235160220412772396),(1128,119307280056404),(1131,119307280056406),(1135,9372080965826292457557),(1136,117108257234996),(1138,3320765255823988736044),(1141,9371513496330056687701),(1142,11946606655),(1149,6493907013966452817953),(1151,119307280253014),(1152,633901773859652265782103515293),(1154,17114325164),(1156,9297843613625530097688),(1158,725165861937872960),(1159,139104932864153),(1164,8523409190731657134287),(1167,69825498456105),(1168,10268893316),(1169,1013430327178879126),(1171,119861063303365),(1172,563017030140600349),(1173,29140346839060),(1175,1139529467276443853),(1178,9482747966750613733440),(1179,7969714102104837128325),(1180,67623992074260),(1182,35738154770464),(1183,1121518367771648213),(1185,69823350833184),(1186,69825498456112),(1189,35738288988177),(1194,4612100396326712680473),(1198,69825498578976),(1199,1139538264241840292),(1201,13825794191),(1207,69827377856604),(1209,436895898602479645),(1212,118207768879236),(1214,562985691106377760),(1215,562985691106353193),(1218,15503515688),(1221,69825498677280),(1226,69823350874141),(1230,1819489987746766880),(1234,68725651431484),(1238,382843355278901268),(1239,572010484694515741),(1243,9664471121),(1246,69825498578969),(1250,69825297104947),(1252,436900846605959197),(1258,139653010940109),(1259,136903762026582),(1260,136903760986196),(1262,69822587381744580758257809),(1263,69823350931488),(1266,562985691106320416),(1267,4612122903328927850521),(1271,14429765779),(1272,990910679572783237),(1273,136904768676053),(1277,382841706011574301),(1279,136904768675993),(1281,62870046267194771252543621),(1282,122608030015634),(1283,68725987065885),(1284,122060220833945),(1285,1013428677709635717),(1288,47833118089224),(1290,562985690770677785),(1291,1013431426824708302),(1292,562997787881611284),(1295,69825498677273),(1300,69827176489054),(1302,139104932864213),(1303,139650863194285),(1306,12953575596),(1307,117657945956485),(1310,1139534415213011077),(1312,118761685827731),(1313,14429642884),(1316,309514329593235979306726195225),(1317,79167588868105),(1319,13356122247),(1324,66498779337617298539855896),(1325,6107619353),(1326,4219246330294658315468693994274948),(1330,70428452361209934345814166),(1332,972865490711134341),(1335,8523620369),(1336,81917106159640),(1337,16845881510),(1338,140200686010534),(1341,126451958226985),(1343,1035944471051493460),(1347,1044959369370869893),(1349,218254736023556),(1350,213859374194732),(1360,16040476847),(1361,1153061709319389359),(1364,292768064666411040),(1377,6494006103054195196039),(1378,9664077865),(1383,1139534964834541732),(1386,138548934615101),(1390,69827377684542),(1405,224306882363473),(1407,53332488708128),(1409,50583642480660),(1411,572010485097168925),(1412,572010485097603104),(1415,46731391868947),(1418,37479061866046405432672284),(1420,468430992672219143),(1423,77380587521267341637361870),(1424,130299510718544),(1426,8523595835),(1427,1787975784061992985),(1428,15435898921),(1430,571992889958408224),(1431,68725651243067),(1438,1144000075715584033),(1440,864776896872185889),(1449,83572547723273),(1451,990910129817288852),(1456,68723839295520),(1460,35737349513248),(1464,1148548762098712766),(1468,9335115471767049961629),(1472,1824027674583752780),(1473,563003286044188704),(1474,562985690770808864),(1478,69827377872990),(1481,1468220762757849127),(1488,563017030878896181),(1490,140754200223897),(1493,140204444491992),(1499,69521536635570077949935753),(1500,140204444491929),(1501,140204444418241),(1504,563003286043754525),(1505,1153060609606516909),(1509,139104932790465),(1510,972895730300928153),(1514,69825901346878),(1527,972895731307823254),(1529,62870636553997930703454343),(1531,97314161918056),(1533,69825297277007),(1534,1153061707239014572),(1541,972895731307823239),(1542,563003285842878496),(1546,990910679573217413),(1547,124808395808902),(1550,238708374383042582),(1562,544758906216522944908151144581),(1564,972895731106570390),(1566,972894631594926228),(1578,1139528917520195737),(1584,69827377815614),(1586,69823350931481),(1594,8191327264458146988164),(1600,495453138984640553),(1601,9187469458837173674137),(1602,436884902144081949),(1603,53332488675360),(1605,97867676172351),(1611,6567788570246478528553),(1612,140204713124056),(1626,4612122903329531928601),(1637,29139004497942),(1643,1013431976379072665),(1646,16040902799),(1654,69824827367449),(1661,9335178458384990478353),(1665,140204444491991),(1674,53332018831392),(1678,140204713033921),(1679,1139534415213011092),(1703,9335178530961348853917),(1708,67103352950413652806238343),(1714,123709689569425),(1717,53332622811168),(1718,977398225181523992),(1721,1144037465621504206),(1731,139104932864215),(1736,122060287959187),(1742,67103352950438941372235908),(1746,47833118089236),(1753,1148555359906676908),(1754,563003286044188737),(1755,117661570228361),(1773,972895727750684808),(1774,69823350833177),(1779,1842007985816510510),(1780,4612122914324849532953),(1784,864788446912544809),(1787,999917328065151126),(1795,572025878662881333),(1796,162179173105668),(1800,69827377815617),(1802,68723436593188),(1803,292763115857453076),(1805,69826370871355),(1813,68726724976693),(1815,69827377815646),(1819,105007723020320),(1820,563017031013433421),(1821,1819524072808636460),(1828,572014334193680422),(1847,572025877991931983),(1874,106114818867350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fc1c080591279 0x36e0a584a0818f 0x2e12079c375165d 0x249c2a240f785b2) (w 0x1b4039800e81fb 0x2d8412881aa80db 0x7c50487f680e7 0x51e28184dc823f)) (q (w 0x1a6c3e08225159d 0x1e3408b81cf07d2 0x1fcc0ba81770772 0x340048c0b0096) (w 0x140c0a581470232 0x15b43fb801f0d72 0x1d1c6d94009823e 0x114c33e865b0097))) (q (q (w 0x173c2e8851f09d2 0x15fc35d86c7097e 0x18ba08cc01f101a 0x66c238884100fa) (w 0x2fdc265407d83ea 0xd140368a430c92 0x120c33886fb09fa 0x58e32d86bb0962)) (q (w 0x1b404682bf0179 0x58c15a84430ce6 0x1aec02540bd99ba 0x7d4273880d0afe) (w 0xafc0d2404b803e 0x61429c867300da 0x12c66e80bd02c6 0x20342bf8119091a)))) (q (q (q (w 0x12c40fe87e309ce 0x7c67d817903ea 0x12e00480dd0d76 0x32d4142821d1491) (w 0x7f4128837d0156 0x1b60fa885910ba 0x3b45fe85df0af9 0x1c9400f806d0616)) (q (w 0x2406e86a10096 0x216407e807c8097 0x16dc2dc84db0962 0x173c24a8179003e) (w 0x1b60fa80dd0b16 0x35ac247807310b9 0x1b40fa858b0b9e 0x210c42b80090096))) (q (q (w 0x290c18581288013 0x332c505880c8097 0x47c521813309fe 0x1ce004801f0f16) (w 0xbfc03985df0095 0x12c4004878b09fe 0xa4c19e4073803e 0x1f8c115812080fb)) (q (w 0x57c055805f00ba 0x77440680e504a2 0x215c42e82cb0496 0x4cc0dd811f003e) (w 0xf4403e8a430022 0x7c218826500e6 0x17e03983e500e6 0x1e3a039c70d06b9))))) (q (q (q (q (w 0x290c27e8343085a 0xb5402f40bd930a 0x1b2405e40fd90ba 0x12c465a83b9017b) (w 0x210c00f811f00be 0x2f207ec0fd10ae 0x17c25880fd07a2 0x1b2452140bd803e)) (q (w 0x7c02f80bd0f16 0x3c092804a817b 0x261407689ef0c22 0x7c02f80bd0097) (w 0x210c35d802c80bf 0x17c08f885910ba 0xb40dd885c805b 0x47c0488842805b))) (q (q (w 0x217205ec05f0c7a 0x7c01680bd00e6 0x2643fb402d90ae 0x17c00f8a09005a) (w 0x25409a402d90ae 0x18f442c893d05ca 0x1fdc35d80d500b2 0x7c504885d1086)) (q (w 0x1052039c02d00be 0x1cc0dd82530616 0x1ce016801f0dd6 0x292204ac659087d) (w 0x94417280ab03fa 0x17c50487f700b2 0x254421405f803e 0x7c039830b00be)))) (q (q (q (w 0x1132016c857005a 0x158c60a405f8bbe 0x13fc258891900e7 0x105c5b88474812b) (w 0x10d424183e90772 0xebc1be81db012a 0xbfc3c5814d001e 0x28243fb84ff0962)) (q (w 0x7c01680cf10ba 0x9941648072812b 0x534007871307a2 0x13fc25882ff0f16) (w 0x210c04a805e80e7 0xbfc0a6800f00e6 0x12c4016878b09fe 0x1c341c2402d803e))) (q (q (w 0x51c4c2834080bf 0x249c5ab40738296 0x13e44f780fa812b 0x24281814b130a) (w 0x16cc00f84b10fee 0x4e40aa40bd805a 0x7740b0815f01ca 0x140c4708c3c819f)) (q (w 0x12c00440fd8962 0x2601685b3003e 0xdec43d8c551025 0x1d641f4404b86fa) (w 0x9441be8b61050a 0x47e02f885c8233 0x1fdc00f83d100e5 0x24bc42e4073817a)))))) (q (q (q (q (q (w 0x16e42db84430962 0x2f600f8503005a 0x2f605e89e51085 0x126c090cbc11019) (w 0x16e42db84430b16 0x4a600f8503005a 0x47c03980bd0fed 0x1ce3fb8129003e)) (q (w 0x203205ec1e31681 0x140c25881d708be 0xb42dc85b70886 0x1ce03987f7003e) (w 0x7c03980fd0fed 0xb42dc85b70886 0x217416a806c80e7 0x1cc2c585cf0232))) (q (q (w 0x242036c843005a 0x1b403988430c7a 0x17402480ba80db 0x20340678201011a) (w 0x17c42e82cb04a2 0x110c4db81fd05e6 0x123403685b90b6e 0x162c00f80730b9e)) (q (w 0x26408f4049805a 0x7c039804900da 0x1cc0ee80090093 0x1cc0ee804907ca) (w 0x2a2c24787a08013 0x20340ad80ef0a82 0x14ec04a85d701c2 0x11142c585cd0b9e)))) (q (q (q (w 0x12400489270886 0x7c2db807303ba 0x16cc42b802d0b72 0x3240c04009805a) (w 0xee404e81cd0396 0x126033886a805b 0x12e40a2810701bd 0x294045800f0502)) (q (w 0x28c06080c3013e 0x217a02fc2f30752 0x217a033c00912ba 0x302036c0090b3a) (w 0xea4179829b005a 0x217436c81df1086 0x1d4403685cd0a96 0x26dc57d807703f6))) (q (q (w 0x2c242e0849d00ce 0xb60c8800910be 0x21740ca805f1085 0x1b42e6853b0a96) (w 0x12344db807703f6 0x1104234879d00ce 0x217c5848d15005a 0x1db433b402d8012)) (q (w 0x1fdc016805f901a 0xb6004885310be 0x5e42980f9002d 0x654421402d805a) (w 0x7ec3ce80c305e6 0x26dc2478077011a 0x2c2403685cf091a 0x214c42f80170fee))))) (q (q (q (q (w 0x5e01684450012 0x214c42f89af1019 0x76200bc009002e 0xb621b833d0626) (w 0x21740f082270fc5 0xb451a8765074a 0x243fb81cf0296 0x77400b81e31086)) (q (w 0x2459e402d802e 0x5c016859d00cf 0xf84166881480db 0x1ce2a687ef0296) (w 0x4bc44c831311d9 0x30c0708029098a 0xbcc0a580770ec6 0x1fdc42181ed0fc6))) (q (q (w 0x1cc2e4848d101a 0x78c03381cf00da 0x5c0ee8017005a 0x5e00b802d09b2) (w 0x372016c00910bd 0x4cc02e802b130a 0x3e431a815b02c2 0xb3406e405d83ba)) (q (w 0x5c02e80170fee 0x2b0c127401790a6 0xcfc1e783f90116 0x17634d816b1d4a) (w 0x26b2033c4610059 0x257c13a821701c2 0xa7420584190b02 0x7ec1ca859100ba)))) (q (q (q (w 0x223a02ec3a90296 0x7443fb406d958a 0x1974036805d00e7 0x15ac033884310b2) (w 0x217401686a1002e 0x186a02ec02d057a 0x3fc32e868b0472 0x20343b6885912e6)) (q (w 0x5c26d805d10be 0x322c4e2405d8012 0x2c5419040678606 0x271437982170cca) (w 0xbd404583b90546 0x167c4ee82830ca6 0x15d442187e30752 0x16740ef86d914de))) (q (q (w 0x1cc0a586c70322 0x1d9442e406d802e 0xb402e800900da 0x17402f885e80bb) (w 0x195c2b6405d8012 0x26142b8813700ae 0x1fcc13d86bb0682 0x10c27587f30762)) (q (w 0x1aec449856c8087 0x326202bc32b0e12 0x216c42f832b0086 0x7d43ce899c8087) (w 0x2cc6f383ee80bf 0x1b60fa848f15f6 0x17041ed853b0085 0xfa414f86f28087))))))) (q (q (q (q (q (q (w 0x7d42ce83c30dda 0x10c2a4853d01f2 0x216c26387f68087 0x1bd419540438086) (w 0x10c42940739172 0x3a021c85b09ae 0x246258810b09aa 0x15b42ff86570c41)) (q (w 0x22e419583290e12 0x10c3b640958042 0x188c0938632813b 0x166460a84c7013f) (w 0x8404e84b10a02 0x10e29d804310b6 0x140401083150db5 0x27612b893f10be))) (q (q (w 0x217429d80a39c0e 0x3062a58852814b 0x2174021885b014a 0x28c42940438086) (w 0x28e29d854b10b6 0x216a040c5090101 0x15c42f40a58f0a 0x30e29d885d123e)) (q (w 0x14ec1ed80950219 0x28c02180c310ba 0x52c040404390b6 0xefc1dd806c8103) (w 0x60a02fc48f00be 0x14240a584a50d3a 0x166460a809e80db 0x27e01084b10a02)))) (q (q (q (w 0x17a2051c5b10489 0x16cc2f58131000e 0x215a003c70f0872 0x3266c380c38086) (w 0x33e010800d0fe1 0x8470887ab0ffd 0x1414010800681bf 0x1c1578804800f)) (q (w 0x217429d80df06fa 0x202064c0c30192 0x32606180c903fe 0x32406fc5050f05) (w 0x361c43140c38186 0x21aa064c85d013e 0x1fe41be800718ca 0x32604f80c910c6))) (q (q (w 0x1eac3f7837b1279 0x217404a885f089e 0x206a077c3db0a76 0x3bc2ac87ef074e) (w 0x1e0c29d8857000e 0x14ec06488570a0a 0x2aa2064c0c30086 0x15b443e81d50786)) (q (w 0x131c02588130822 0x12e431893f04ae 0x28e49f80a304ad 0x361c42e8e1110ca) (w 0x21aa077c04b0042 0x12c00380ef0146 0x3be0a583c08097 0x21dc43e85090c72))))) (q (q (q (q (w 0x217404a84c70042 0xf6c29d88130ab2 0x243c708885c81fb 0x71442e40ff81fa) (w 0x8407f88150ab2 0x436487885c81ff 0x1c07f881b0ab2 0x324025853b01fa)) (q (w 0x1e021853b0186 0x10e51e8a430ce9 0x9aa003c00710b5 0x3c0b4822b150e) (w 0xbdc2fd80d901d6 0x1a546a7404b930a 0x32651786208187 0x11aa06cc74d09a5))) (q (q (w 0x152c42740fd8412 0x240207fc8451092 0x95c04f88430e2e 0x29ca08cc0070a76) (w 0x14ac1e786e50e5e 0xf3c0d3411f8752 0x1c5c29d811e824f 0x1c08c88430eda)) (q (w 0x47e38b811e8233 0x1afc32981270501 0x1c5c37286e90d2e 0x46608c8856824f) (w 0xbac1dc8bd510b1 0x162c60a80211486 0x12c4280853b127e 0x306060885c8253)))) (q (q (q (w 0x215a098c9090ff1 0x30608c81290182 0x15e42880570129 0x27e12b8901013d) (w 0x14ec039811f0091 0x231c29d8057013e 0x1b6a024c0070d8e 0x3fc49f82570b6e)) (q (w 0x27202bc53b10a2 0x237c435409d8a76 0x2a841278a74813f 0xc64382814f0d2e) (w 0xf44388802100fa 0x1a5c3b0870080fb 0x1a9a08cc33d0682 0x1f42dc811909d6))) (q (q (w 0x1f6388802107a2 0x27a04ec09d013e 0x15c04e84d707be 0x12606080070092) (w 0x21f423f807d0ff5 0x1c06080491092 0x26144f7404990b6 0x16c4333404b8096)) (q (w 0x19942a140578b5a 0x27e3cf87f8813b 0x210c024855110b5 0xfec0074049800e) (w 0x35b452c8c150216 0x14ec26d88670962 0x1c426804902a6 0x12426d88fe8183)))))) (q (q (q (q (q (w 0x3042a6881704f2 0x124003884d10f2 0x46c048879a8183 0x1564433820b0a0e) (w 0x21340248005110a 0x12c452c80c1000e 0x14ec26d855910ce 0x124002888502a6)) (q (w 0x2460608007109a 0x141c0488279102d 0x1c42680490182 0x30602484c70123) (w 0x1af437380c909b9 0x844f985fd0892 0x30e4049809504ae 0x12c460a800f0292))) (q (q (w 0x213c2cc810b0a12 0x202c2a68553108a 0x24c00388490a76 0x1a0204ac0490122) (w 0x18e442880c98cba 0x12540a986fd0126 0x24c0fd87e105f2 0x3fc29d80730102)) (q (w 0x212406080951906 0x12404880930a76 0x28c4224073800e 0x24c086853b0ab2) (w 0x20204ac0931016 0x1cc2e08095121a 0x1e00380490122 0x12da024c9791871)))) (q (q (q (w 0x34c13340738216 0x12dc17e842d02ea 0x27bc1a0833f179a 0x52c4c280fd005e) (w 0x5cc08384b6805f 0x12e4107408182ee 0x141c21440918482 0x3ec1b580c2812b)) (q (w 0x28e283810707ce 0x1fda060c37d1169 0x141442b8007143e 0x1fea061c85f10b6) (w 0x30c42d80d38e12 0x37a41ef884281ff 0x1fdc42980ff10ba 0x3fe061885b0a02))) (q (q (w 0x21ec1ef8955066d 0x3fc3fe886301a6 0x1414280800709b6 0x17a07fc0c310b6) (w 0x7d42e8849115fe 0x1fdc02fc07d1086 0x141406180ff10ae 0x216a061c85b000e)) (q (w 0x210a07fc0c30f06 0x3fc0618bcb123e 0x17c42f410b90b6 0x1fdc42d80070216) (w 0x287c42f405f81fe 0x210a085c07d0fee 0x1fdc085810d93ce 0x1c07f805f10ba))))) (q (q (q (q (w 0x285c02b405f90b6 0x361c42b40ff8b62 0x2172085c85b00be 0x210c08580c18182) (w 0x1c42b885f0a5e 0x30e42d805f0186 0x17c0618d0310ad 0x131c42d405f90b6)) (q (w 0x3fc50440c380be 0x215c48780c081ff 0x210c172885f128a 0x17c061806d0126) (w 0x10ba003c85b000e 0x3ac316827b0cde 0x17e2fd82f7130a 0x165429f854f0049))) (q (q (w 0x16a471740258d5e 0x30e0fa8c1c8183 0x1142085cdb50cd5 0x12da08dc5a102fe) (w 0x1214501411f8286 0x95442c41298176 0x48442e41358042 0x217c00388550b2a)) (q (w 0x4de1cb88428243 0x1c5c35286350269 0x215440681370b2a 0x215c42f885b000e) (w 0x7a43fb41218242 0x48642b880d0242 0x24c421839710bd 0x48442b885b101a)))) (q (q (q (w 0x18d459088b88243 0x145435287a50cb6 0x1c245dd88a71a3a 0x5441508bf2826b) (w 0xafc18988b9146e 0x2a8c3d2811919ba 0x347424689b70ae2 0x8409a83d1114e)) (q (w 0xedc06141198e12 0x203442981191086 0x215400c81210fee 0x1c24259885b000e) (w 0x1c42a80190242 0x321a061c85710b6 0x1c42a87f703d2 0x7bc5e041198aa6))) (q (q (w 0x165c42d80931086 0x215442e880d0232 0x30e42b80c3000e 0x46642880931009) (w 0x1e0a090c00710a9 0xc2442941358a16 0x216c09088430142 0x24c3fb41378186)) (q (w 0x216c09b81399086 0x24f438a87fa826f 0x216c0f3837b10ba 0xc2409a88528287) (w 0x50c4f2885b0242 0x4d609b80c303ce 0x50e42d877f10b9 0x1de10480770fa9)))))))) (q (q (q (q (q (q (q (w 0x50c4608bab0ef9 0x4dc06185c110b6 0x2034003813510aa 0xea42bf81268187) (w 0x210c42d80c310ba 0x1c42a866b10a6 0x215c2ca87b4824f 0x34c42f41358f0a)) (q (w 0x1c42a8127026a 0xca2069c85d10b6 0x7d41f5885f06ca 0x30c1db87850afe) (w 0x34c42d800710aa 0x215c42e812702a6 0xb944a28856826b 0x22b2069c12701a6))) (q (q (w 0x1fdc42f81170e12 0x19ac45e80d30afe 0x216c42a81350186 0x1732069c85d000e) (w 0x19ac42941278a6e 0x34e069800710aa 0x6cc0d4847b163d 0x142c38a8579016e)) (q (w 0x34c42e80ad0d46 0x19ac429885b0186 0x215a056c00710aa 0x2b409080a50566) (w 0x2dc1ef885e816f 0x48205bc84310b6 0x3940c740d38b2e 0x34c05283b70f72)))) (q (q (q (w 0x7d405681530242 0x1dba05bc857016e 0xa6420e86f1097a 0x1f8c4db81f3069e) (w 0x38bc42f8711072a 0x34e2cb80211652 0x32a012c0250d89 0x3a41ca88e5136e)) (q (w 0x1074012885f0e22 0x7740108b29181a 0x4340698375070e 0x2b4061885b014a) (w 0x9642b80b70242 0x1fda049c0931085 0x24e42d8093004a 0xdf414a81f90fc5))) (q (q (w 0x215c04980ad0fee 0x96061885b004a 0x216c01280a11085 0xddc0f887e28143) (w 0xdf41d3885f0e1e 0x142c2b980ad0142 0x28642d80250186 0x9405086690fed)) (q (w 0x165c08540258186 0x215c049802510a6 0x214a003c00710aa 0x30442f4025804a) (w 0x4843c288430136 0x1c05680c310b6 0x24c3c080248127 0x384405240258242))))) (q (q (q (q (w 0x1fda049c093015a 0x94049885f1772 0x1f2a003c00710b6 0xe7c053402588ee) (w 0xa1c3dd40198032 0x12e025805e8127 0xd5a02fc30d1101 0xc1459283c50372)) (q (w 0xd9a050c6af06ea 0x3ea052c3871272 0x13fc2588a3d1056 0x584080815c814f) (w 0x27458188e4815b 0x1ddc18e8b8d0cc6 0x17443a409d87ee 0x1c00f886b10fa))) (q (q (w 0x220c004886e816f 0x222400488728187 0x214400488468197 0x21b4004887c81a7) (w 0x3ee1bc8c6481d3 0x4060a683131d49 0x2162085c6ff10b1 0xc8a086c6eb0096)) (q (w 0x4fa090c30506e6 0x4843bb87751702 0x48607881e9058e 0xee0ad803b02c1) (w 0x2a2c0e3803902bd 0x30c171885e8073 0x210c08680070196 0x43632d810a8187)))) (q (q (q (w 0x203442980a710ad 0x1bbc00a84ba814f 0x56c0b083c31516 0x1bb43b8810d03b6) (w 0xe42d18180802b 0x196c70d83c30de6 0x1dc43a7873303b6 0x42c32d8e1b0eea)) (q (w 0x1b4c00a80f501ca 0x217c0048854802b 0x5600380150073 0x5416b81db16d1) (w 0x12c42140158186 0x30e00380090097 0x5202fc19900bd 0x30a00ac0070036))) (q (q (w 0x1c004885f01f6 0x1c02f801510b2 0x130c4648680802b 0x101458382d30cca) (w 0x1c31e81e90242 0x1ad404b87708037 0x1bc40ad81271516 0x77436c859d03fa)) (q (w 0x12fc00288570036 0x19c3d180b88037 0x25c04582490eee 0x1ad40db81b11486) (w 0x26dc09382010dc2 0x287c4de859d03fa 0xea42bf81dd0db2 0x6c07080f1101a)))))) (q (q (q (q (q (w 0x215c42c8015097e 0x174429401b800a 0x215c31e801b00cf 0x6e0038015000a) (w 0x1b4c23084bf014d 0x29e31e80068117 0x76c587803b02ad 0x210c045885301f2)) (q (w 0x217c42c80150036 0x382200dc0070012 0x97c11e86b700c6 0x9cc00382dd0c7a) (w 0x5410c83490432 0x1c02f885d0036 0x35ac2c78b92802b 0x16740fe84cf1c92))) (q (q (w 0x2406e885f03ba 0x54003860f10aa 0x1d0c2ca84988037 0x6c26d8083003e) (w 0x1a00dc007002a 0xb4003403b80ce 0x210c002885680bf 0x8ec1e184f280cf)) (q (w 0x1872000c6ed0002 0x1ccc0228b19007a 0x43d8868d060e 0x1bb43ba87310eae) (w 0x44958ddc8003 0x13d201ec0670003 0x29fc3da85ab06f2 0x215c68f83c318ca)))) (q (q (q (w 0x136c307803d01c2 0xf600a801b00ce 0x2022c2a71bb9 0x19c022803d01f2) (w 0x2152000c0150036 0x6c000806719da 0x600a80070c6e 0x19a00ac04310a5)) (q (w 0x62442a403d8f56 0x6c01e80008087 0x1c01680428003 0x334033821b007b) (w 0x19c000803d01f2 0x2392000c85d0036 0x25c1b380ab04a2 0x1abc0ee86d903fa))) (q (q (w 0x24408401b8002 0x6c01c403d9036 0x7c435401b800e 0x6c1e98000808b) (w 0x19e01c80068037 0x22e2c986430b9d 0x12e375804b10b1 0x210c42f809b1019)) (q (w 0xd9c1e38a288137 0x197431b8c611c72 0x12c055c6af000e 0x1a025c0670002) (w 0x1b4404d40678082 0x6c025806710ae 0x169c3948ba08037 0x1a401f84e31116))))) (q (q (q (q (w 0xfa416b8a8d0e72 0x296c009897d050a 0x76c5b08da50276 0x6c1be81f11422) (w 0xe9c00d40138002 0x1c00980390002 0x15c06c8d9c8027 0x14ec3bd8919182a)) (q (w 0x644055882910b2 0x442a84b109fe 0x15c0878c748037 0x6c406857313e2) (w 0x6e42a84ff0962 0x18c030855501cd 0x25c0568775013a 0x214c07c80a507ee))) (q (q (w 0x435780130036 0x85c32487de8037 0x3cc70a8e2b0a76 0x6c04c8856807f) (w 0x9200dc0130002 0x2fec737402586fa 0x10400d404b8b4a 0x1c01c801b800e)) (q (w 0x564344836680af 0x23423380c480c3 0x110c4938687088a 0x162c2da843309be) (w 0x15cc0688d650512 0xd4421880d0fc6 0xedc02386d114b6 0x74022863d10be)))) (q (q (q (w 0x6c00980010b82 0x215a009c00700ae 0x402b801307a6 0xb3442a40018fee) (w 0x1cdc6ed40138002 0x1d449b401b842a 0xd600080811242 0xbe0008507005d)) (q (w 0x141c017820b0035 0x4c437401b8002 0x4e42b88590036 0x120c6db816904dd) (w 0x261437f880901d6 0x6e02785fb05ee 0x40b9807302ed 0x4166801a805f))) (q (q (w 0x1f5408f802e8037 0x6c42c40478002 0x25f404580b2809f 0x78c5b08d6b099a) (w 0x13c00386370b2e 0xba41f7404f9086 0x1dc02387e3039e 0x215c000850d06fa)) (q (w 0x20c42e8843009e 0x21c0054047800e 0x2c503880c8017 0x165c1a887e305e6) (w 0x2a400784b7079a 0x215c42f80010af6 0x21740008047079a 0x1c01c80070106))))))) (q (q (q (q (q (q (w 0x214a023c85500ce 0x760238007003a 0xc74050807f0eed 0xdf435783c313be) (w 0x7600e8854808f 0x114c1e180471121 0x1abc1be8ba1116a 0x13e230880a808f)) (q (w 0x84c176860101ad 0xc44268811707b2 0x293c6b981c30056 0x13e461c816d0486) (w 0x1ae40a38a0917de 0x5c28184b1005e 0x1c004801b0b82 0xae00e80010296))) (q (q (w 0x7fc0fd83c30341 0x401a81cf121a 0x8d46fb402f8056 0xf84279841b0b16) (w 0x141c42483c307aa 0x4c000814b005e 0xbe00e84db0056 0x15e42489951025)) (q (w 0x52c00d8409096d 0x2031c01d0002 0x7426d801301de 0xbc02b85070056) (w 0xbe015801d0002 0x5d40e780e108b1 0x74000814b1bb6 0xd60ff803480cf)))) (q (q (q (w 0x1c01580e90a0e 0x1a600e84db0002 0x12dc435850300cd 0x4181831313f6) (w 0xdec003801d0012 0x1fb428380fc80cf 0xfa464281eb01d2 0xdec033833d0772)) (q (w 0xbc0698069007a 0x52c003800909b6 0x215a017c01d0002 0x401588d7006a) (w 0x38a015c01d09b6 0x6c003804f072e 0x4a015c02f0056 0x136c003802b0c6e))) (q (q (w 0x1c016802f003a 0x109435c4013803a 0x82c0318dda8057 0xb6009801d0002) (w 0xaa00bc01710ad 0x400380170a06 0x4e009801d0036 0x7400985070059)) (q (w 0x1f5c3ee40138002 0x6e2308842802f 0x1fa419981fb00c9 0x52c1e180571296) (w 0x6c42480130002 0x4c16781d28037 0x6e00d805e803b 0x2dc02e84611089))))) (q (q (q (q (w 0x6c26d80010a06 0x400d88d7000e 0x9d4221401b89b6 0x40ff85070636) (w 0x9fc2328b788057 0x3564502844304fa 0xac03d800d012a 0x15e461a81b70362)) (q (w 0xac2018566801b 0xf0c4a587eb0122 0x141c0a589230026 0xdf41b5800103fe) (w 0x248c009836b001a 0x7fc283814b02e2 0xb94009400d8002 0x6c00683c307ce))) (q (q (w 0x1c7c018400d80be 0x1a841e1894b0fd6 0x110c00380090026 0x25428381491246) (w 0x1944051402b8002 0xb941e1839910b2 0x141c0a489230886 0x41c089800f012a)) (q (w 0x9401580130002 0xdc07080131c2e 0x41c089800f0036 0x3602f8001001a) (w 0x744ca80471031 0x257a00ec00d0f82 0xd0c11986270c4a 0x6341b0844304fa)))) (q (q (q (w 0x12e416f85b1176e 0x3c5208d910626 0x4c0b8807100d6 0x4283814b1246) (w 0x248c07f85ee804b 0xae00085070296 0x12e42d88c170d3d 0xb65208d910626)) (q (w 0x2ec094848919ad 0xb409780291406 0x35940c3802b0fae 0x94283814b1246) (w 0xf0c4a581030fb6 0xae00989950002 0x110c517823312bd 0x16c419e8a650c4e))) (q (q (w 0x1fc418984b913de 0x1ac0078a411b22 0x1c00480130046 0x4283814b1246) (w 0x40c3ed80250056 0x4c4ca83c31296 0x6c000800d003a 0x6c1d9803c8037)) (q (w 0x3400384db0026 0x29c009400d9086 0x30e400b400d801a 0x140c2588a0907f6) (w 0x42e0803b0296 0x215c00680070012 0x110c04780be802f 0x27bc21382f512c6)))))) (q (q (q (q (q (w 0x359452087f10202 0x5dc10a807b001e 0x82c283892314d2 0x52c0068013002e) (w 0x1c009863d0002 0x5e1c483ca801b 0x215200dc2070369 0x20c42e400d801a)) (q (w 0x215a00ec007001a 0x9600e8013015e 0x1a740a0804d192d 0x105c2698921001e) (w 0x45c3c38573021e 0x143400e837d0026 0x964068001004a 0xbd40998105052d))) (q (q (w 0x341a989dd05de 0x1f8a015c3d10002 0x16a016c00d06a2 0x7ec0b7859100d6) (w 0x85c3d7402f8002 0xa4421084af007e 0x138c26f8011082e 0xbc099892102ce)) (q (w 0x54c350860f0ad6 0x442e8013022e 0x46003800d0106 0x1e2449081670015) (w 0x17ec01583a507fa 0xf440fd801110b2 0x1a8400083950e3a 0x165c003800d0106)))) (q (q (q (w 0x210c42e801b00c2 0x1c00680830026 0xb4000811710ae 0x2e4068857004a) (w 0x2c00080271085 0x10440d4011804a 0x2c008880b037e 0x1c0068001004a)) (q (w 0x8dc2cb819e8017 0x269432586850d62 0x4b4494801708ae 0x4c00e83890aa6) (w 0x4600688570016 0x2e00983b30015 0x210c0df804110bd 0x44003800d0016))) (q (q (w 0x10443540018002 0x340018001003e 0x4c003863d000e 0xe0a583c88003) (w 0x17b42ae80490f49 0x442e85030962 0x2e36b885c800f 0x143c25a4007800e)) (q (w 0x1e003885b0002 0x3b41de86590d65 0x10c006c0010616 0xe32008c85d097e) (w 0x24f41af84910126 0xb9470d8c81165a 0x4e000865d00b2 0x210c2e381250ea5))))) (q (q (q (q (w 0x215c53d88590026 0x12fc01c801501aa 0x4008885d0106 0x33c354400b8016) (w 0x4e18580330023 0x216a00ac1250899 0x1404009400b8016 0x4e000800d0016)) (q (w 0x42e982310ea5 0x160c160881c802f 0xc2c2e583bd0e96 0x1c00086450452) (w 0x1e42e800b0026 0x16540108b2904a9 0x28b442b802110b2 0x2c0098855000e))) (q (q (w 0x84442f400790ba 0x217400380138002 0x62c3a540078016 0x46a005c0010b8e) (w 0xcba00dc4ad0a8e 0x5200ec30f0222 0x400e40158002 0x215c0f28854803b)) (q (w 0x25ba010c001101a 0xc5a012c64b0ab6 0x1fda013c0010e26 0xae000822909c2) (w 0x1fdc00088e10005 0x217a001c8550012 0xdac29d87d1116a 0x248408e840f045a)))) (q (q (q (w 0xc2c00384e10bea 0xfcc02940098002 0x14441f4885f1c76 0x1f441b580f70116) (w 0x216453d822d00b2 0x210c2fa8921023a 0xc2c06a875509c2 0xac3fb8001000e)) (q (w 0x22001c00310ae 0x1fdc2e084bf11a2 0xb9450a40038006 0x215439f880c8013) (w 0x9b415d85188057 0xaa016c24304d2 0x341de812301c2 0x38e45c0400d8002))) (q (q (w 0x197471780c71c76 0x2164010884318c2 0x64406a80070d5e 0x3401c80010a5a) (w 0x1d4c42140218006 0x21ba00ac001002a 0x1c0048015064a 0x2600084bf01aa)) (q (w 0x1c2a987690071 0x13fc0044015901a 0x5442a803910ae 0xc010800d101a) (w 0x5603c800c8013 0x400380090006 0x86000852d1086 0x560008015000d))))))))) (q (q (q (q (q (q (q (w 0xe2a015c3d3000d 0x943578add0036 0xac40684bf0096 0x2400180070042) (w 0x73c525815e8037 0x217c05a80270276 0xac00d884310ae 0xc00680d5002a)) (q (w 0x3431e80010012 0x3a001c85b0006 0x8a42e5801d005a 0x1914000830b0cb2) (w 0x4442a40098006 0x1964000830b13ae 0x400180090616 0x1b1c56a893c801b))) (q (q (w 0x48c413832c8023 0x24185801105ca 0x26000800700b2 0x20340f48553190d) (w 0x1c09c88430a5a 0x3400480010006 0x1ef40048842800f 0x2152001c003000e)) (q (w 0x419640078cd6 0x36000830a8013 0x8c2008c0010459 0x42b240158002) (w 0x7600085688037 0x166a010c0010b05 0x42dd40258002 0xae00085c4804f)))) (q (q (q (w 0x174a017c0010941 0x42ec40318002 0xd600085e28067 0x179201bc00108f1) (w 0x42f340398002 0xfe00085f48077 0x1622020c0010c19 0x430940438002)) (q (w 0x1260008196808f 0x152025c0010421 0x40c5404f8002 0x1560008a7080a7) (w 0x35202bc00106c5 0x4308405b8002 0x17e00082fa80bb 0x452030c001063d))) (q (q (w 0x41d040638002 0x19e000862a80cb 0x1d52034c0010451 0x42ee406b8002) (w 0x166000805880e3 0x1dca039c0010a51 0x423140758002 0x1e600085ca80ef)) (q (w 0x1d4a03dc0010779 0x4084407f8002 0x20e00080ec8103 0x212043c001056d) (w 0x405840858002 0x600080da8117 0x2363fb82db10b5 0x219a047c00310a5))))) (q (q (q (q (w 0x3a443c4091808a 0x21c400f88748127 0x200400f8804812b 0x266069884c812f) (w 0x21e204dc01f09dd 0x97204ec87d003e 0x38e40e040a185ce 0x18e43578c611c5e)) (q (w 0x38dc19e40a38cba 0xdac006815b0266 0x16403d80e100f2 0x22d4123875c814b) (w 0x1dc00740a78d5e 0x25a03bc069007e 0x1e41b58003116a 0x22d2054c08300ee))) (q (q (w 0x11602288630a66 0x1ea055c40110f1 0x9c01040ad80ce 0x11429388690266) (w 0x1ec070807906d6 0x1dc3fc80ad07b6 0x11600188630106 0x11443389d90f05)) (q (w 0x2012022c4db0006 0xc00f80a513be 0x1dc02c807906d6 0x8c13840af8106) (w 0x8fc013833b1486 0x3405788850042 0x9e03d807900d2 0x1dc001809f0151)))) (q (q (q (w 0x9c0528083015a 0x8fc010885c804f 0x1e40068069103a 0x215a041c0270c8a) (w 0xdac022808304c2 0x11603d80e100f2 0x9e02280df004d 0xaa2022c08f000e)) (q (w 0x1f22041c08f004e 0x1dc037824304c6 0x1be03c8069001a 0x16c43f80c10089) (w 0x27e041802710e2 0xe403389050f91 0x27c443807b001a 0xc2428b40398106))) (q (q (w 0x21c403788010072 0x23c01380030106 0x215450c80468073 0x23c013807b01c2) (w 0x1e40168077008a 0x11601c864500d2 0x11442a83091019 0xe4322802d015a)) (q (w 0x1e40348027011e 0x1e40438842804f 0x290c02b4027804e 0x6a016c00d0056) (w 0x250a008c0210022 0x6e01382e500b2 0x290a01cc1d1004d 0x1fb41a182030116)))))) (q (q (q (q (q (w 0x96409e8579046a 0x341bf828b007a 0xee41f7836b09b6 0x18f4001801f07da) (w 0xed4013805905ca 0x404b80390126 0xc06583ed0772 0xb9404784db00b2)) (q (w 0x1ca01cc01b004e 0x23a008c0750022 0x44400802703a2 0xe4442801b110e) (w 0x4600d8003013a 0xf5c48280211785 0x1aec008870b0256 0x6c01c8885110e))) (q (q (w 0xfc3c68cd68023 0xe0c01e4021801a 0x15c1dc806307d2 0xf6c01f89210002) (w 0xe626d801b00b2 0x2c9c5b0841307d9 0xe404b80f7076a 0x16401380030036)) (q (w 0x4642d808f0022 0x15401640138026 0x1642ce89c907b6 0x275452e4039811e) (w 0x134109848d1be2 0x32451784fb00a2 0x17c007805d0cc2 0x104284800100ea)))) (q (q (q (w 0x1ff401f89ff1242 0x12c009803910ee 0xb417280cf001a 0x16c0138b2907b6) (w 0x2e943fb40138022 0x4c00883db0e42 0x4c03687f68027 0x74442b40138022)) (q (w 0x4e013808f0026 0x4c681801b10bd 0xd3444340118022 0x244013805b1106) (w 0x2e0c33540138006 0xc42b859710a6 0xb6008885500b2 0xb400d809b0119))) (q (q (w 0x215200dc0110006 0xd9400440118022 0x1640068da501c2 0x2600880270036) (w 0x16c3ff834d1001 0x1ac3fc4011804e 0x6e0048003108a 0x18c02180bd1391)) (q (w 0x212402b859d057a 0x24035803f1242 0xaf442e402d8036 0xb43fa87fd002e) (w 0x82016c01b0012 0x20442583b9090e 0x2402d806b0002 0x19341e38e488003))))) (q (q (q (q (w 0x1abc2f982351c72 0x18e432e833b18c2 0x1fd43ff80530112 0x3442a802d0002) (w 0x6004802700b6 0x212c426863b0441 0xc26d801100d6 0x6c004802700b6)) (q (w 0x26403580968023 0x400880090006 0x38430a40018022 0x3c01d802b101e) (w 0x4040178133029e 0x2114430805300c2 0x4004800d0006 0x6e0e8886c8023))) (q (q (w 0x2401381d11091 0xb60e8887a8043 0xdc016836b014d 0x8400b807f0076) (w 0x6e013800d0036 0x2010c4a31315 0x210a00dc0110036 0x6f440c402d8012)) (q (w 0x1c403f81330076 0xe6006802d000a 0x9c02d80a31095 0x23ec3ed403f8012) (w 0xae4161853102b6 0x93c1b580e10f66 0xac0148023046a 0x4cc0a7803b006e)))) (q (q (q (w 0x14c038807f0676 0x215431e8039007e 0x8e013805b001a 0xdac40b85590d9d) (w 0x290c35780250076 0x140178885029e 0x8c426887100a6 0x2400680110036)) (q (w 0x18ec12a40058002 0x16c00188650ef2 0x46013840d004e 0x4443380ab000d) (w 0x1426d80010006 0x147431d8354800f 0xc26d802700b6 0x44060887e8023))) (q (q (w 0x1c2e0801910ba 0x16c001800509b6 0x6f401e40058012 0xdac1308092800f) (w 0x3c01580e1006e 0x1840808071029e 0x2404c800d012a 0x2ff2008c0030122)) (q (w 0x221400887130b66 0xec0188007110e 0x4cc0a7800f002a 0x264030810100e2) (w 0x4004800d012a 0x1e00180050122 0x94032817d0f21 0x7c4268071009e))))))) (q (q (q (q (w 0x1c009866b094e 0x2400180050122 0x2172000c00102a6 0x5c2ce81d71706) (w 0x1ac42a87fd0fde 0xb40298035010a 0x5c42e4005811e 0x82003c02d10aa)) (q (w 0xc42b86c703ba 0xb40298035010a 0x2152002c007000a 0xb400080050aa2) (w 0x9c03e885e800b 0x1e000802d000a 0xc003875f10e9 0x14016806b0002))) (q (q (w 0x2ff42ed867a800f 0x1544297871b10ea 0x3419d824f00c2 0x14c01a802700b6) (w 0x1c0028001005a 0x4c40eb86c4800b 0xcc03287fd0fde 0x1c4029803509ee)) (q (w 0x136c016806b0016 0x2052003c003000a 0x1c18480490566 0x2c42e805b011e) (w 0x1ac27b803300ca 0x14c01a800509b6 0x96a003c02d00e2 0x2ca433d820d16a6)))) (q (q (q (w 0x7410b80070e36 0x8d4038806b09ee 0x16c006833b049e 0xb40298035004e) (w 0x1e00284db0002 0x1ac0008003117d 0x2e00284db005a 0x24d447587410231)) (q (w 0x24005847f0e22 0xc002802d0002 0x2843f64003800e 0x8342ed8b5317fa) (w 0x14bc38d8b290cf6 0x8d412780070006 0x14c03080350676 0x9c000802d00d6))) (w 0xd00b6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h56 h58 h59 h64 h91 h92 h100 h114 h120 h122 h123 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2614024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3937,(R u1 Z3 1),(R u1 Z3 1)⟩,Z817,(R Z1654 u92 92),(R u114 Z2583 114)⟩,⟨⟨(R Z193 u100 100),Z4152,(R Z193 u100 100),(R Z193 u100 100)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z479,(R Z1234 u120 120),Z2252,(R Z3259 u123 123)⟩,⟨(R Z643 u5 5),Z1515,Z2375,Z3601⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4022 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,Z920,Z1785,Z2626⟩,⟨(R Z323 u5 5),(R u85 Z1112 85),(R (R Z2062 u100 100) u120 120),Z3052⟩,⟨Z503,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R Z3314 u120 120)⟩,⟨(R Z695 u142 142),Z1538,(R u15 Z2395 15),Z3665⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4049,(R u1 Z101 1),(R u1 Z101 1)⟩,Z969,(R u101 Z1895 101),(R u114 Z2677 114)⟩,⟨Z404,(R u85 Z1166 85),Z2135,(R u121 Z3143 121)⟩,⟨(R u15 Z530 15),(R (R (R u91 Z1392 91) u92 92) u123 123),Z2333,Z3385⟩,⟨(R u15 Z734 15),Z1562,Z2435,Z3774⟩⟩,⟨⟨⟨Z149,Z4114,Z149,Z149⟩,Z1022,(R u101 Z1938 101),(R u56 Z2813 56)⟩,⟨Z459,(R u56 Z1197 56),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1487 85),Z2354,Z3496⟩,⟨(R u15 Z786 15),Z1614,Z2473,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,Z821,(R Z1658 u92 92),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z285,Z4167,Z285,Z285⟩,(R u21 Z1080 21),(R u101 Z1999 101),(R u57 Z2925 57)⟩,⟨Z488,(R (R Z1256 u17 17) u27 27),Z2259,Z3291⟩,⟨(R (R Z665 u69 69) u79 79),Z1519,Z2381,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4027,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u114 Z924 114),Z1809,Z2639⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1131 21),(R u57 Z2070 57),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z507,Z1331,(R Z2299 u173 173),Z3318⟩,⟨Z709,Z1542,(R u15 Z2401 15),Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4070,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z980 91),(R u37 Z1907 37),Z2753⟩,⟨(R u1 Z417 1),(R u85 Z1171 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3168⟩,⟨Z547,(R u21 Z1452 21),Z2340,Z3418⟩,⟨(R (R u15 Z746 15) u143 143),(R Z1575 u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4122,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1037 u92 92),Z1958,Z2824⟩,⟨Z465,(R u56 Z1202 56),Z2201,(R Z3210 u122 122)⟩,⟨Z604,Z1496,Z2361,Z3505⟩,⟨Z790,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2480,Z3909⟩⟩⟩,⟨⟨⟨⟨Z35,Z3951,Z35,Z35⟩,(R Z826 u79 79),(R u114 Z1755 114),Z2600⟩,⟨Z291,(R Z1102 u150 150),(R u56 Z2025 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z495,(R u121 (R u91 Z1274 91) 121),Z2268,Z3297⟩,⟨Z671,Z1525,(R u15 Z2386 15),Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4035,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u114 Z929 114),(R (R Z1814 u97 97) u100 100),(R Z2645 u123 123)⟩,⟨Z371,(R u21 Z1141 21),(R u121 Z2093 121),(R u57 Z3111 57)⟩,⟨Z511,(R Z1339 u122 122),(R u101 Z2316 101),Z3323⟩,⟨Z720,Z1546,Z2413,Z3742⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,Z989,(R u37 Z1912 37),(R u114 Z2796 114)⟩,⟨(R u65 Z437 65),Z1188,(R Z2164 u122 122),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z560 u79 79),(R u21 Z1462 21),Z2344,Z3449⟩,⟨(R u15 Z778 15),(R u91 Z1586 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨Z178,Z4130,Z178,Z178⟩,(R Z1041 u92 92),(R u37 Z1969 37),Z2852⟩,⟨Z471,Z1219,Z2211,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z613,Z1504,Z2367,Z3521⟩,⟨Z794,Z1634,Z2485,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3959,(R u1 Z42 1),(R u1 Z42 1)⟩,Z894,(R (R Z1760 u97 97) u100 100),(R (R Z2615 u59 59) u179 179)⟩,⟨(R Z297 u69 69),(R u85 Z1107 85),Z2046,(R u121 Z2942 121)⟩,⟨Z499,Z1293,(R Z2274 u100 100),Z3306⟩,⟨Z684,Z1532,Z2390,Z3649⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4041,(R u1 Z89 1),(R u1 Z89 1)⟩,Z946,(R u37 Z1879 37),(R u56 Z2654 56)⟩,⟨Z400,(R u85 Z1156 85),(R u121 Z2106 121),(R Z3129 u53 53)⟩,⟨(R u15 Z517 15),(R u91 Z1384 91),Z2325,Z3351⟩,⟨(R u15 Z728 15),Z1553,Z2425,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4107 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1933 101),(R (R Z2803 u117 117) u120 120)⟩,⟨(R u65 Z447 65),Z1193,(R Z2169 u122 122),Z3193⟩,⟨Z576,(R u85 Z1475 85),Z2348,Z3489⟩,⟨(R u15 Z782 15),(R Z1603 u79 79),Z2467,Z3895⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4138,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1985 101),(R u56 Z2869 56)⟩,⟨Z475,(R Z1230 u120 120),(R Z2220 u123 123),Z3251⟩,⟨(R Z617 u92 92),Z1511,Z2371,Z3557⟩,⟨Z803,Z1641,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3938,(R u1 Z5 1),(R u1 Z5 1)⟩,Z818,(R Z1655 u92 92),(R u114 Z2586 114)⟩,⟨⟨Z264,Z4153,Z264,Z264⟩,Z1076,(R u101 Z1996 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z480,Z1235,Z2253,(R Z3260 u123 123)⟩,⟨Z650,Z1516,Z2376,Z3602⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4023,(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,(R (R Z1787 u33 33) u36 36),Z2627⟩,⟨Z333,Z1128,(R (R Z2063 u100 100) u120 120),(R (R Z3099 u122 122) u123 123)⟩,⟨Z504,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),(R Z3315 u120 120)⟩,⟨Z698,Z1539,(R u15 Z2398 15),Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4067 u36 36) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u91 Z970 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2682⟩,⟨Z405,(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R u91 Z541 91),(R (R u91 Z1393 91) u123 123),Z2335,Z3388⟩,⟨(R u15 Z736 15),(R u15 Z1563 15),Z2437,Z3810⟩⟩,⟨⟨⟨Z155,Z4115,Z155,Z155⟩,Z1025,(R u101 Z1939 101),(R u56 Z2814 56)⟩,⟨Z460,Z1199,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨Z592,(R u85 Z1488 85),Z2356,Z3498⟩,⟨(R u15 Z787 15),Z1620,Z2474,(R (R Z3906 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,Z822,Z1712,(R (R u114 Z2592 114) u122 122)⟩,⟨Z287,(R u21 Z1081 21),(R u101 Z2000 101),(R u57 Z2926 57)⟩,⟨Z489,(R u121 (R u91 Z1265 91) 121),Z2261,Z3293⟩,⟨(R (R Z666 u69 69) u79 79),Z1520,Z2382,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4031,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u114 Z925 114),Z1810,(R Z2641 u123 123)⟩,⟨Z359,(R u21 Z1132 21),(R u57 Z2074 57),(R (R Z3104 u92 92) u122 122)⟩,⟨Z508,(R (R Z1336 u92 92) u122 122),(R u101 Z2304 101),Z3319⟩,⟨Z710,Z1543,(R u15 Z2402 15),Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4072,(R u65 Z116 65),(R u65 Z116 65)⟩,Z981,(R u37 Z1908 37),(R u56 Z2767 56)⟩,⟨(R u1 Z420 1),Z1180,Z2144,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z548 91),(R u21 Z1455 21),Z2341,Z3445⟩,⟨(R (R u15 Z748 15) u143 143),(R u91 Z1580 91),(R (R Z2457 u44 44) u176 176),Z3823⟩⟩,⟨⟨⟨Z172,Z4123,Z172,Z172⟩,Z1038,(R u37 Z1959 37),Z2849⟩,⟨Z466,Z1213,Z2203,Z3211⟩,⟨Z606,Z1500,Z2362,Z3506⟩,⟨Z791,(R (R Z1630 u64 64) u160 160),Z2482,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3952,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z827 u79 79),Z1756,Z2606⟩,⟨Z292,(R u85 Z1103 85),Z2026,(R u121 Z2939 121)⟩,⟨Z496,(R u121 (R u91 Z1277 91) 121),(R Z2270 u100 100),Z3300⟩,⟨Z677,Z1527,Z2387,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4038 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z930 u81 81),(R (R Z1815 u97 97) u100 100),(R Z2646 u123 123)⟩,⟨(R Z376 u136 136),(R u21 Z1142 21),(R u121 Z2096 121),(R u57 Z3112 57)⟩,⟨Z512,(R (R Z1340 u92 92) u122 122),(R u101 Z2317 101),Z3325⟩,⟨Z721,Z1547,Z2414,Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4103 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,Z990,(R u37 Z1913 37),(R u114 Z2797 114)⟩,⟨(R u65 Z440 65),(R u56 Z1189 56),(R Z2166 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z565,(R u21 Z1464 21),Z2345,Z3471⟩,⟨(R u15 Z779 15),Z1588,Z2464,Z3870⟩⟩,⟨⟨⟨Z179,Z4131,Z179,Z179⟩,(R u21 Z1044 21),(R u37 Z1970 37),(R (R Z2855 u117 117) u120 120)⟩,⟨Z472,Z1220,Z2214,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z614 u92 92),Z1506,Z2368,Z3522⟩,⟨Z795,Z1635,Z2486,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3960,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,Z1765,(R (R Z2616 u59 59) u179 179)⟩,⟨(R Z298 u69 69),(R u85 Z1108 85),Z2052,(R u121 Z2943 121)⟩,⟨Z500,Z1294,(R Z2275 u100 100),Z3309⟩,⟨Z689,Z1533,(R u15 Z2391 15),Z3651⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z957 u17 17) u27 27),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2656⟩,⟨Z401,(R u85 Z1157 85),(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨(R u15 Z519 15),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2329,Z3352⟩,⟨(R u15 Z729 15),(R u15 Z1556 15),(R Z2430 u79 79),Z3767⟩⟩,⟨⟨⟨Z139,(R (R Z4111 u36 36) u100 100),Z139,Z139⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1934 101),Z2806⟩,⟨(R u65 Z449 65),Z1194,Z2170,Z3198⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1478 85),Z2349,Z3491⟩,⟨(R u15 Z783 15),Z1606,Z2468,Z3896⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4139,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u56 Z2878 56)⟩,⟨Z476,(R Z1231 u120 120),(R Z2221 u123 123),Z3252⟩,⟨(R u15 Z619 15),Z1512,Z2372,Z3560⟩,⟨Z814,Z1642,(R u121 (R u114 Z2516 114) 121),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3939,(R u1 Z9 1),(R u1 Z9 1)⟩,Z819,Z1656,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R Z272 u5 5),Z4165,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R u57 Z2923 57)⟩,⟨Z484,(R u57 Z1242 57),Z2255,(R Z3262 u123 123)⟩,⟨Z651,Z1517,Z2377,Z3604⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u114 Z922 114),(R (R Z1788 u33 33) u36 36),Z2630⟩,⟨Z336,Z1129,Z2064,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z505,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2285 37),(R Z3316 u120 120)⟩,⟨Z699,Z1540,Z2399,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4068,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z971 91),Z1905,(R u114 Z2688 114)⟩,⟨(R u1 Z408 1),(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3155 u117 117)⟩,⟨Z542,Z1447,Z2336,Z3412⟩,⟨(R u15 Z742 15),(R u15 Z1569 15),Z2439,Z3811⟩⟩,⟨⟨⟨Z158,Z4117,Z158,Z158⟩,Z1027,(R u101 Z1941 101),(R u56 Z2815 56)⟩,⟨Z462,(R u56 Z1200 56),Z2198,(R Z3207 u122 122)⟩,⟨Z598,(R u85 Z1490 85),Z2358,Z3500⟩,⟨Z788,(R (R Z1627 u28 28) u160 160),Z2478,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3949 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z823,Z1730,(R (R u114 Z2593 114) u122 122)⟩,⟨Z288,(R u21 Z1083 21),Z2011,(R u57 Z2927 57)⟩,⟨Z491,(R u121 Z1268 121),Z2262,Z3294⟩,⟨(R (R Z668 u69 69) u79 79),Z1521,Z2383,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u114 Z927 114),Z1811,(R Z2642 u123 123)⟩,⟨Z360,(R u21 Z1133 21),(R u57 Z2076 57),Z3105⟩,⟨Z509,(R (R Z1337 u92 92) u122 122),(R u101 Z2310 101),Z3321⟩,⟨Z718,Z1544,Z2409,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4076,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z982 91),(R u37 Z1910 37),(R u56 Z2768 56)⟩,⟨(R Z429 u137 137),Z1182,Z2152,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z554 91),(R u21 Z1456 21),Z2342,Z3446⟩,⟨(R (R u15 Z749 15) u143 143),Z1583,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩⟩,⟨⟨⟨Z173,Z4124,Z173,Z173⟩,(R Z1039 u92 92),(R u37 Z1960 37),Z2850⟩,⟨Z469,Z1214,Z2205,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z609,Z1501,Z2365,Z3517⟩,⟨Z792,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2483,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3954,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z828 u79 79),(R u114 Z1757 114),Z2610⟩,⟨Z293,(R u85 Z1104 85),(R u56 Z2031 56),(R u121 Z2940 121)⟩,⟨Z497,(R u121 Z1280 121),(R Z2271 u100 100),Z3302⟩,⟨Z678,Z1529,Z2388,Z3644⟩⟩,⟨⟨⟨Z87,Z4039,Z87,Z87⟩,Z936,(R u37 Z1873 37),Z2647⟩,⟨(R Z377 u136 136),(R u21 Z1144 21),(R u121 Z2100 121),(R u57 Z3117 57)⟩,⟨(R u15 Z513 15),(R u91 Z1379 91),(R u101 Z2320 101),Z3327⟩,⟨Z722,Z1550,Z2416,Z3749⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4104 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,Z992,(R u37 Z1914 37),(R u114 Z2798 114)⟩,⟨(R u65 Z441 65),Z1190,(R Z2167 u122 122),Z3186⟩,⟨Z566,(R u21 Z1467 21),Z2346,Z3475⟩,⟨(R u15 Z780 15),(R u91 Z1592 91),Z2465,Z3871⟩⟩,⟨⟨⟨Z181,Z4132,Z181,Z181⟩,(R u21 Z1046 21),(R u37 Z1971 37),(R (R Z2856 u117 117) u120 120)⟩,⟨Z473,Z1222,(R Z2217 u123 123),Z3246⟩,⟨(R Z615 u92 92),Z1507,Z2369,Z3524⟩,⟨Z796,Z1636,Z2487,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z906 u17 17) u50 50),Z1782,(R (R Z2618 u59 59) u179 179)⟩,⟨Z300,(R u85 Z1109 85),(R (R Z2058 u100 100) u120 120),(R u121 Z2944 121)⟩,⟨Z501,Z1296,Z2276,(R Z3311 u120 120)⟩,⟨Z690,Z1536,(R u15 Z2392 15),Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4047,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z962 u17 17) u27 27),(R u101 Z1889 101),(R u56 Z2665 56)⟩,⟨Z402,(R u85 Z1158 85),(R Z2112 u97 97),(R u121 Z3137 121)⟩,⟨Z521,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2330,Z3353⟩,⟨(R u15 Z730 15),Z1557,(R Z2432 u79 79),Z3769⟩⟩,⟨⟨⟨Z141,(R (R Z4112 u36 36) u100 100),Z141,Z141⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1936 101),(R u56 Z2811 56)⟩,⟨(R u65 Z450 65),(R u56 Z1195 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3200⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1481 85),Z2351,Z3493⟩,⟨(R u15 Z784 15),Z1608,Z2469,Z3900⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4140,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z477,(R Z1232 u120 120),(R Z2222 u123 123),Z3257⟩,⟨(R u15 Z621 15),Z1513,Z2373,Z3598⟩,⟨Z815,Z1647,(R u114 Z2579 114),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3943,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z820,(R Z1657 u92 92),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z284,Z4166,Z284,Z284⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R u57 Z2924 57)⟩,⟨Z486,(R u57 Z1245 57),Z2256,(R Z3263 u123 123)⟩,⟨Z663,Z1518,Z2378,Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4025,(R u65 Z65 65),(R u65 Z65 65)⟩,Z923,Z1808,Z2636⟩,⟨(R (R Z350 u69 69) u79 79),(R u21 Z1130 21),(R u57 Z2067 57),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨Z506,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3317⟩,⟨Z700,Z1541,(R u15 Z2400 15),Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4069,(R u1 Z104 1),(R u1 Z104 1)⟩,Z972,(R u37 Z1906 37),(R (R Z2698 u100 100) u120 120)⟩,⟨(R u1 Z414 1),(R u85 Z1170 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3158⟩,⟨(R u91 Z546 91),(R u21 Z1449 21),Z2339,Z3417⟩,⟨(R (R u15 Z745 15) u143 143),(R u15 Z1573 15),Z2444,Z3816⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4121,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1036 u92 92),Z1957,Z2823⟩,⟨Z463,(R u56 Z1201 56),Z2200,(R Z3209 u122 122)⟩,⟨Z600,(R u85 Z1493 85),Z2359,Z3501⟩,⟨Z789,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2479,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3950,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z825 u79 79),(R (R (R Z1735 u33 33) u36 36) u50 50),Z2594⟩,⟨Z289,(R u21 Z1085 21),(R u56 Z2019 56),(R u57 Z2928 57)⟩,⟨Z492,(R u121 Z1271 121),Z2265,Z3296⟩,⟨(R (R Z670 u69 69) u79 79),Z1524,Z2385,Z3637⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4033,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z928 114),(R (R Z1813 u97 97) u100 100),(R Z2644 u123 123)⟩,⟨Z370,(R u21 Z1140 21),(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨Z510,(R (R Z1338 u92 92) u122 122),(R u101 Z2311 101),Z3322⟩,⟨Z719,Z1545,Z2411,Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z985 u81 81),(R u37 Z1911 37),(R (R Z2778 u50 50) u53 53)⟩,⟨(R u65 Z434 65),Z1187,Z2156,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z558 91),(R u21 Z1458 21),Z2343,Z3447⟩,⟨Z777,(R u91 Z1584 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩⟩,⟨⟨⟨Z175,Z4126,Z175,Z175⟩,(R Z1040 u92 92),(R u37 Z1961 37),Z2851⟩,⟨Z470,Z1216,Z2207,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z612 u92 92),Z1503,Z2366,Z3519⟩,⟨Z793,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2484,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,Z883,(R u114 Z1758 114),Z2613⟩,⟨(R Z296 u69 69),(R u85 Z1106 85),(R Z2033 u36 36),(R u121 Z2941 121)⟩,⟨Z498,Z1288,(R Z2273 u100 100),Z3303⟩,⟨Z683,Z1530,(R u15 Z2389 15),Z3645⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,Z943,(R u37 Z1875 37),(R u56 Z2652 56)⟩,⟨Z388,(R Z1154 u151 151),(R u121 Z2102 121),(R u57 Z3118 57)⟩,⟨Z516,(R u91 Z1381 91),(R u101 Z2322 101),Z3328⟩,⟨Z723,Z1551,Z2420,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4105 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1932 101),Z2799⟩,⟨(R u65 Z443 65),(R u56 Z1191 56),(R Z2168 u122 122),Z3192⟩,⟨Z567,(R Z1470 u157 157),Z2347,Z3488⟩,⟨(R u15 Z781 15),(R u91 Z1597 91),Z2466,Z3872⟩⟩,⟨⟨⟨Z184,Z4134,Z184,Z184⟩,(R u21 Z1050 21),(R u37 Z1972 37),(R u56 Z2862 56)⟩,⟨Z474,Z1225,(R Z2219 u123 123),Z3247⟩,⟨(R Z616 u92 92),Z1510,Z2370,Z3525⟩,⟨Z797,Z1640,Z2488,(R (R Z3928 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4019,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z908 u17 17) u50 50),Z1784,(R (R Z2619 u59 59) u179 179)⟩,⟨(R u15 Z308 15),(R u85 Z1111 85),(R (R Z2060 u100 100) u120 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z502,Z1305,(R u37 Z2278 37),(R Z3312 u120 120)⟩,⟨(R Z692 u142 142),Z1537,Z2394,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z967 91),(R u101 Z1891 101),(R u114 Z2675 114)⟩,⟨Z403,(R u85 Z1159 85),Z2117,(R u121 Z3138 121)⟩,⟨(R u15 Z525 15),(R (R (R u91 Z1391 91) u92 92) u123 123),Z2332,Z3375⟩,⟨(R u15 Z731 15),(R u15 Z1561 15),(R Z2434 u79 79),Z3773⟩⟩,⟨⟨⟨Z146,(R (R Z4113 u36 36) u100 100),Z146,Z146⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1937 101),(R u56 Z2812 56)⟩,⟨Z455,Z1196,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3204⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2353,Z3495⟩,⟨(R u15 Z785 15),Z1609,Z2471,Z3901⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4151,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1066 85),(R u101 Z1988 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z478,(R Z1233 u120 120),Z2250,(R Z3258 u123 123)⟩,⟨(R u15 Z622 15),Z1514,Z2374,Z3599⟩,⟨Z816,(R Z1653 u92 92),(R u114 Z2580 114),Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
