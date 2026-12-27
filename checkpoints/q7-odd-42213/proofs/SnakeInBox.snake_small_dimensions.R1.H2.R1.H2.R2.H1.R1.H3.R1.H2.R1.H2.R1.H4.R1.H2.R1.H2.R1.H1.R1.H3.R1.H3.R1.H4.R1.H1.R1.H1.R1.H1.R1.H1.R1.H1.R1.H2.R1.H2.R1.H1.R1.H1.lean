import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2739531 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 13490495621) (lf 1062977070778040484)) (node (node (lf 110510650499205) (lf 1474612) (lf 110510650499205) (lf 110510650499205)) (lf 3288703013) (lf 6241755205) (lf 139104127590605)) (node (lf 99516339626117) (lf 3959840787) (lf 8855378520966094717072) (lf 16577781943)) (node (lf 103914654638229) (lf 8254906427) (lf 139103322218715) (lf 3277077))) (node (node (node (lf 10000343173) (lf 136349106503696) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 12027736550504854511622) (lf 131407143297191)) (node (node (lf 918828892453707908) (lf 138551887888456) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 5436465223) (lf 131957436039342)) (node (lf 5838659603) (lf 103916265447603) (lf 14765670596) (lf 16846119099)) (node (lf 423355958903881742) (lf 8389107765) (lf 6510338139) (lf 3309867))) (node (node (node (lf 4765048839) (lf 92369446043676) (lf 4765048839) (lf 4765048839)) (lf 26940786663433) (lf 40136939708425) (lf 128108608430249)) (node (node (lf 3422724115) (lf 131956697071716) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 8781650092566125265038) (lf 141303419347153)) (node (lf 18143619768341) (lf 34638307581975) (lf 999917328870719638) (lf 141304224653533)) (node (lf 53328528777233) (lf 1135011022429913260) (lf 436900847076114464) (lf 3162439))) (node (node (node (lf 22541666164741) (lf 123156577386536) (lf 22541666164741) (lf 22541666164741)) (lf 128104447385737) (lf 1044945627757707400) (lf 1941613)) (node (lf 29138736029701) (lf 91882494582086001678942224) (lf 101553901350691461298487312) (lf 67076786634802)) (node (lf 828750302635278484) (lf 136901614297269) (lf 16846151899) (lf 1157563659344281824)) (node (lf 29139809902597) (lf 4228259873) (lf 6913040483) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3277179) (lf 1106053) (lf 1106053)) (lf 1026919682631049348) (lf 15369543813) (lf 1892455)) (node (node (lf 92919001391241) (lf 125356540198966) (lf 92919001391241) (lf 92919001391241)) (lf 7315234853) (lf 14027432133) (lf 1135039063399170220)) (node (lf 6641530511650192507012) (lf 12148170899) (lf 5839151123) (lf 136905775456441)) (node (lf 121506572181645) (lf 16845889723) (lf 15101305037) (lf 3227941))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 127008023060679) (lf 9076843046387410583718)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 6375989319) (lf 62129722499121)) (node (lf 5838921751) (lf 103915996995733) (lf 14765555860) (lf 68727732019261)) (node (lf 270365) (lf 33538661785629) (lf 6376087639) (lf 3244337))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 22542538801160) (lf 40136872591368) (lf 136904835899593)) (node (node (lf 12013707411) (lf 131956831289446) (lf 12013707411) (lf 12013707411)) (lf 3288719401) (lf 62128917192783) (lf 9445818464107210014928)) (node (lf 144128933447761928) (lf 34088551759894) (lf 9076798001593970114710) (lf 1153060609606910140)) (node (lf 6509830169) (lf 1564735) (lf 141302345490641) (lf 3342663))) (node (node (node (lf 40133852274697) (lf 136350717116456) (lf 40133852274697) (lf 40133852274697)) (lf 8560081976655523119240) (lf 745549) (lf 68727060930637)) (node (lf 10182836931262867980292) (lf 97318390276241) (lf 132506252353743) (lf 2023603)) (node (lf 102265051635858) (lf 101716973658265) (lf 9224371956933029675162) (lf 3227907)) (node (lf 55528894275589) (lf 4161241120) (lf 59930162520101) (lf 3293533)))) (node (node (node (node (lf 1089541) (lf 98965710602256) (lf 1089541) (lf 1089541)) (lf 30239321546759) (lf 56630151028807) (lf 60480052543526)) (node (node (lf 6198790635083801870468) (lf 138550679928886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686285) (lf 14832738501) (lf 62129856897071)) (node (lf 47830433718291) (lf 33538661834789) (lf 1728659) (lf 140754200477880)) (node (lf 8117414157133615939732) (lf 1548349) (lf 139103322218653) (lf 3211559))) (node (node (node (lf 13221798021) (lf 117657945423896) (lf 13221798021) (lf 13221798021)) (lf 127005875298439) (lf 118211393151111) (lf 136904835916005)) (node (node (lf 7674566190327676371080) (lf 1753174) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449600047) (lf 14966989007) (lf 62129789599792)) (node (lf 100615582834823) (lf 101716973625493) (lf 51682885648454) (lf 68727664902204)) (node (lf 6509830169) (lf 103916399665309) (lf 123160269373654) (lf 3178813))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 92919941079177) (lf 128107132035271) (lf 136905372803241)) (node (node (lf 14161207443) (lf 138554572243056) (lf 14161207443) (lf 14161207443)) (lf 3288703017) (lf 62128917192781) (lf 9445818464106941382832)) (node (lf 17593863929864) (lf 7010591510958326464662) (lf 6241869851) (lf 141304224751857)) (node (lf 123705863938193) (lf 516151) (lf 141302345375905) (lf 3260747))) (node (node (node (lf 84122371432583) (lf 109963242962996) (lf 84122371432583) (lf 84122371432583)) (lf 385069) (lf 1794253) (lf 68726792233005)) (node (lf 10537312403) (lf 1080961229026328744) (lf 132505178579145) (lf 1859795)) (node (lf 51131384569877) (lf 833265998702641304) (lf 68725718605853) (lf 3326211)) (node (lf 99517413531813) (lf 55530505183301) (lf 55531914428452) (lf 3195245)))) (node (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 56630687948871) (lf 131407277777095)) (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (lf 15906218149) (lf 14832738445) (lf 132507192058031)) (node (lf 30238247673863) (lf 32988906012692) (lf 14832787653) (lf 8389615675)) (node (lf 6375612439) (lf 33539064504349) (lf 139103053652125) (lf 3162411))) (node (node (node (lf 2617319431) (lf 131951596797976) (lf 2617319431) (lf 2617319431)) (lf 1035927981531652230) (lf 1035941177416278150) (lf 132506789404873)) (node (node (lf 7674638256168252833928) (lf 136354475212896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 13893165199) (lf 141303419363537)) (node (lf 118209782145159) (lf 828761849185206420) (lf 423386199232135190) (lf 141304224768221)) (node (lf 18143888220177) (lf 139100905971885) (lf 1843297) (lf 3195205))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 101716705222821) (lf 128106595131529) (lf 8855486620552901755048)) (node (node (lf 29138736029715) (lf 2064508) (lf 29138736029715) (lf 29138736029715)) (lf 3288670225) (lf 62127843385361) (lf 1007667)) (node (lf 101715631349909) (lf 9076653869361651826838) (lf 14967087323) (lf 141304157634800)) (node (lf 123156108116112) (lf 12819316910) (lf 9445746397716005126304) (lf 3211601))) (node (node (node (lf 110511187370119) (lf 126455917625396) (lf 110511187370119) (lf 110511187370119)) (lf 1532077) (lf 5436448837) (lf 132507057823949)) (node (lf 10537345173) (lf 3959857203) (lf 132506252353737) (lf 16712130791)) (node (lf 3394471143134332141580) (lf 4228358203) (lf 68725718491165) (lf 3227913)) (node (lf 125906229469349) (lf 13758963909) (lf 130307766132933) (lf 3211631))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 810742502202318980) (lf 125907571875973) (lf 1044961022799544484)) (node (node (lf 92919001325701) (lf 109963377180726) (lf 92919001325701) (lf 92919001325701)) (lf 4094042157) (lf 7315497029) (lf 139104127590573)) (node (lf 10537312389) (lf 11289668611578937106450) (lf 8855446076609906966672) (lf 16577650871)) (node (lf 121506840682645) (lf 12819341499) (lf 16980353243) (lf 3293461))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 118211393167559) (lf 9076870068535266394310)) (node (node (lf 113809185431687) (lf 1638472) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 6376005711) (lf 131407076245678)) (node (lf 47832446984211) (lf 101716973740197) (lf 14765670548) (lf 138555311210682)) (node (lf 423372451980984334) (lf 4094009373) (lf 53332690001999) (lf 3326251))) (node (node (node (lf 9597689991) (lf 98966515908636) (lf 9597689991) (lf 9597689991)) (lf 26940786647049) (lf 44535120453641) (lf 136905372803301)) (node (node (lf 1812127763) (lf 136354743648356) (lf 1812127763) (lf 1812127763)) (lf 16040452239) (lf 1712209) (lf 141303419347121)) (node (lf 13745439023113) (lf 34088551858214) (lf 1108007568553951382) (lf 141304224522429)) (node (lf 6509830173) (lf 1135011022429913244) (lf 53332622835744) (lf 3211591))) (node (node (node (lf 40133852209157) (lf 125355600674856) (lf 40133852209157) (lf 40133852209157)) (lf 101716705222793) (lf 1044949476249747592) (lf 68727060930661)) (node (lf 29139004465157) (lf 97318524493969) (lf 123709085573321) (lf 2056439)) (node (lf 828746454143238280) (lf 101717107875993) (lf 14967070875) (lf 3162371)) (node (lf 55528894308389) (lf 4094042145) (lf 15504023779) (lf 3195229)))) (node (node (node (node (lf 1204357) (lf 83572547584016) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 1026932878649892996) (lf 56631493189671)) (node (node (lf 110511187435657) (lf 126456051843126) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 14832771277) (lf 1135037413527748780)) (node (lf 1237015) (lf 12550856883) (lf 1522266157846519826) (lf 141303956185273)) (node (lf 121508719730829) (lf 12550824091) (lf 16980386013) (lf 3309861))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 118210990497927) (lf 9076870068535266164902)) (node (node (lf 97317584773257) (lf 131955757547606) (lf 97317584773257) (lf 97317584773257)) (lf 4228243495) (lf 7449731143) (lf 62129789829200)) (node (lf 47832446984199) (lf 99517816152213) (lf 1761367) (lf 68727731888189)) (node (lf 6509830173) (lf 68723570810925) (lf 6376054863) (lf 3326257))) (node (node (node (lf 10134610055) (lf 123155772080156) (lf 10134610055) (lf 10134610055)) (lf 26391030841352) (lf 43985364631560) (lf 136904835899561)) (node (node (lf 14161191059) (lf 138553901154406) (lf 14161191059) (lf 14161191059)) (lf 62125695688745) (lf 53331750412305) (lf 9445818464107210014896)) (node (lf 17593863946260) (lf 101717107957927) (lf 1794139) (lf 1153060609606779068)) (node (lf 6509830161) (lf 4228341815) (lf 141302345490593) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 138549740404776) (lf 40134926016521) (lf 40134926016521)) (lf 8560118005452542083208) (lf 745551) (lf 68727060930605)) (node (lf 86321931657363) (lf 132503030833321) (lf 123709085573265) (lf 2056419)) (node (lf 119859250954395) (lf 136901614280873) (lf 1810525) (lf 3252619)) (node (lf 10773132750418941878276) (lf 4161142816) (lf 59930162274341) (lf 3342685)))) (node (node (node (node (lf 1409359877) (lf 100065222246416) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 56630687899719) (lf 56631426072614)) (node (node (lf 7379454317793297612932) (lf 1490998) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906250925) (lf 15906480325) (lf 1648379043718479918)) (node (lf 1677910023) (lf 29140480991253) (lf 14698602707) (lf 136905708339384)) (node (lf 8117414155484147122316) (lf 4094124085) (lf 16980353229) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 123155503644696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 819750800968704134) (lf 127007486173319) (lf 128108608659657)) (node (node (lf 7674638247921714299016) (lf 125359358771296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 16040730831) (lf 62129655382064)) (node (lf 118207768879239) (lf 103915996881045) (lf 51682885648406) (lf 68727664771132)) (node (lf 270353) (lf 139100906021045) (lf 123160269373646) (lf 3277117))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 128104447402149) (lf 114912455614601) (lf 132506789159081)) (node (node (lf 7748434236364146507923) (lf 1966192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695672361) (lf 53331750395921) (lf 9445818463007429755056)) (node (lf 88520954929301) (lf 9076653869361651925158) (lf 6376087635) (lf 141304224751841)) (node (lf 123705863905425) (lf 516143) (lf 1153045214564942032) (lf 3293515))) (node (node (node (lf 92918464454791) (lf 117659824472116) (lf 92918464454791) (lf 92918464454791)) (lf 483373) (lf 1794255) (lf 13429734148748914294828)) (node (lf 12147925139) (lf 1080961229026328720) (lf 114912724066449) (lf 1859763)) (node (lf 51131384569869) (lf 1116994424628740264) (lf 68725987057741) (lf 3350935)) (node (lf 95119098552453) (lf 55530236715013) (lf 486444291670442020) (lf 3309933)))) (node (node (node (node (lf 4630683653) (lf 125353990062096) (lf 4630683653) (lf 4630683653)) (lf 10846928735012546469894) (lf 56630687883271) (lf 128108608413863)) (node (node (lf 112710479126669) (lf 126457259802696) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 15906480269) (lf 132507191861423)) (node (lf 47830433718279) (lf 29140413874196) (lf 14832787605) (lf 1702428837122097210)) (node (lf 6375858209) (lf 68723570860085) (lf 9298167940976811278492) (lf 3195179))) (node (node (node (lf 4764803079) (lf 136349643374616) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 1035945575865442438) (lf 132506789404841)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 16040845519) (lf 141303419363505)) (node (lf 819738705199775878) (lf 846776247694688404) (lf 135804653068487) (lf 141304224768189)) (node (lf 2214830105) (lf 139100905971869) (lf 53332555735073) (lf 3227973))) (node (node (node (lf 13745036271623) (lf 100066832859176) (lf 13745036271623) (lf 13745036271623)) (lf 97318121808009) (lf 1044949476249747652) (lf 9150634525732254580904)) (node (lf 29139004465171) (lf 7583703081) (lf 62128917192721) (lf 811091)) (node (lf 101715094446217) (lf 9076653868811560468630) (lf 16846135515) (lf 141304157634784)) (node (lf 1351717) (lf 12819284142) (lf 1153045214564843680) (lf 3244369))) (node (node (node (lf 110512261111943) (lf 131953475846196) (lf 110512261111943) (lf 110512261111943)) (lf 1532079) (lf 6241787981) (lf 132507057823917)) (node (lf 99516071190661) (lf 3557187603) (lf 123709085524113) (lf 16712130775)) (node (lf 3394471143134332092428) (lf 4094124059) (lf 12839366271999406604316) (lf 3326221)) (node (lf 125905424130181) (lf 125907840344261) (lf 128108474179749) (lf 3244399))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (lf 1026915284316102788) (lf 15369609413) (lf 1062975421309026468)) (node (node (lf 110511187370117) (lf 117659958689846) (lf 110511187370117) (lf 110511187370117)) (lf 7315267629) (lf 7315628109) (lf 130307497500845)) (node (lf 12147990677) (lf 12282405043) (lf 1728595) (lf 1117028512710705334)) (node (lf 121506840682637) (lf 12685107355) (lf 14832853149) (lf 3178789))) (node (node (node (lf 13221568645) (lf 1179664) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 127007486189767) (lf 9076870068535266394278)) (node (node (lf 95667176464518) (lf 123159664394326) (lf 95667176464518) (lf 95667176464518)) (lf 3288719399) (lf 7449747535) (lf 1974385)) (node (lf 3691175943) (lf 101716973740181) (lf 14094467220) (lf 2072701)) (node (lf 1318945) (lf 8389107757) (lf 6510338135) (lf 3178801))) (node (node (node (lf 10134560903) (lf 100066027552796) (lf 10134560903) (lf 10134560903)) (lf 216195324652584968) (lf 44535120437257) (lf 132506789388489)) (node (node (lf 10134659219) (lf 138553766936676) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715618958) (lf 53331750412361) (lf 132507057660081)) (node (lf 18143619751945) (lf 34088551858198) (lf 1108003719927611542) (lf 139104127525053)) (node (lf 2214797329) (lf 1135011022429847708) (lf 53332488618016) (lf 3227975))) (node (node (node (lf 40134925950981) (lf 126455112319016) (lf 40134925950981) (lf 40134925950981)) (lf 6789194545579406164104) (lf 1044949476249731208) (lf 62129722662989)) (node (lf 10182728842672787832836) (lf 132503030849705) (lf 132505178595529) (lf 2023651)) (node (lf 828750302635278472) (lf 136901614297257) (lf 14698569883) (lf 3187075)) (node (lf 55528088969221) (lf 34088887386144) (lf 15436906723) (lf 3244381)))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 1630279) (lf 61029808136231)) (node (node (lf 110512261177481) (lf 131953610063926) (lf 110512261177481) (lf 110512261177481)) (lf 11879686309) (lf 15906513101) (lf 1957999)) (node (lf 1677910035) (lf 12282388627) (lf 1761491) (lf 140754200477928)) (node (lf 6936696433977169445004) (lf 16845856923) (lf 15101304989) (lf 3326245))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 127007083520135) (lf 9076870067985174806694)) (node (node (lf 114910844690577) (lf 136353804124246) (lf 114910844690577) (lf 114910844690577)) (lf 3154436111) (lf 7449862223) (lf 62129789829168)) (node (lf 100615582834835) (lf 103916265447589) (lf 52232641470535) (lf 68726792364093)) (node (lf 2214797329) (lf 68723570810909) (lf 123710025195735) (lf 3227955))) (node (node (node (lf 11208351879) (lf 125354795368476) (lf 11208351879) (lf 11208351879)) (lf 26391030824968) (lf 43985364615176) (lf 128108474212521)) (node (node (lf 10403111059) (lf 1884262) (lf 10403111059) (lf 10403111059)) (lf 3288719377) (lf 53331750395977) (lf 8892402629997261095088)) (node (lf 13745371906056) (lf 101717107859607) (lf 6376104027) (lf 1139548160517701820)) (node (lf 88521223381137) (lf 516155) (lf 141302345474257) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 1376296) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 181425459019852) (lf 68726792429645)) (node (lf 99516071190675) (lf 132503030833297) (lf 132505178595473) (lf 2056403)) (node (lf 119859250946194) (lf 136901614280857) (lf 68725987057755) (lf 3260675)) (node (lf 10773348923201055662084) (lf 4026925088) (lf 59380406698052) (lf 3318163)))) (node (node (node (node (lf 2483101701) (lf 109960827043856) (lf 2483101701) (lf 2483101701)) (lf 56627600613383) (lf 47833655336967) (lf 60480052314150)) (node (node (lf 9887797121270329483268) (lf 117661166649416) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 13758931085) (lf 1648378493358686254)) (node (lf 3691192343) (lf 33538661720085) (lf 14430134419) (lf 140754200363192)) (node (lf 8117414157133615890572) (lf 4094124061) (lf 14832738461) (lf 3309863))) (node (node (node (lf 1105927) (lf 125354526933016) (lf 1105927) (lf 1105927)) (lf 1035927981531660455) (lf 127008023044231) (lf 128108608659625)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819243183) (lf 14966972615) (lf 141303419363565)) (node (lf 118209782161559) (lf 846777897163571364) (lf 47834259308566) (lf 68726725247036)) (node (lf 6509830161) (lf 139100906021021) (lf 123160269340878) (lf 3350935))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 101716705222823) (lf 128107132035269) (lf 136904835670185)) (node (node (lf 1220629) (lf 138555109113976) (lf 1220629) (lf 1220629)) (lf 3288702993) (lf 62128917192777) (lf 1007715)) (node (lf 88520954929289) (lf 9076653869361651925142) (lf 8255168603) (lf 141304224686305)) (node (lf 88521156264080) (lf 4228341815) (lf 1013431976714698912) (lf 3342667))) (node (node (node (lf 110510650499207) (lf 123157382692916) (lf 110510650499207) (lf 110510650499207)) (lf 163831125229612) (lf 14631420108) (lf 13429788193594314162220)) (node (lf 86321931657349) (lf 1466419) (lf 132506252353741) (lf 1728691)) (node (lf 2213753419977885646860) (lf 1116994424628740248) (lf 53332555702301) (lf 3178761)) (node (lf 125905692598437) (lf 1459208065542299652) (lf 59380406452260) (lf 3342701)))) (node (node (node (node (lf 4630814725) (lf 126453501706256) (lf 4630814725) (lf 4630814725)) (lf 10847144907794660253702) (lf 12027664488512367419398) (lf 131407143526599)) (node (node (lf 112710479093893) (lf 131954818023496) (lf 112710479093893) (lf 112710479093893)) (lf 15906349229) (lf 8707854109071898083468) (lf 131407143362735)) (node (lf 47832447000599) (lf 270245118056103956) (lf 14161584277) (lf 16980599003)) (node (lf 6375858203) (lf 4094074925) (lf 1826911) (lf 3244331))) (node (node (node (lf 2617434119) (lf 138548666662936) (lf 2617434119) (lf 2617434119)) (lf 26940786663461) (lf 1646665) (lf 136904835915977)) (node (node (lf 1543675923) (lf 1835104) (lf 1543675923) (lf 1543675923)) (lf 11745419407) (lf 14966972559) (lf 141303419347177)) (node (lf 963853893275631750) (lf 846777897163456660) (lf 135804653068439) (lf 139105067180253)) (node (lf 53328528777241) (lf 139100905906333) (lf 53332622934096) (lf 3293509))) (node (node (node (lf 22541666164743) (lf 109962437656616) (lf 22541666164743) (lf 22541666164743)) (lf 101716168319113) (lf 936859236700815496) (lf 9150666052579047833768)) (node (lf 15944596496389) (lf 62125695639569) (lf 101553310987325458780586000) (lf 811059)) (node (lf 6789122479188201341064) (lf 101717107974313) (lf 14832853147) (lf 141304157569248)) (node (lf 29140078370853) (lf 4228358193) (lf 1153045214430625952) (lf 3293521))) (node (node (node (lf 84122371432581) (lf 136351522422836) (lf 84122371432581) (lf 84122371432581)) (lf 12483674284) (lf 7315529805) (lf 139104396091597)) (node (lf 10268876933) (lf 3959873587) (lf 132505178546321) (lf 16712130743)) (node (lf 88521223397525) (lf 8254890043) (lf 12839492372788972978204) (lf 3178773)) (node (lf 125906229502117) (lf 112713432342661) (lf 130307497435301) (lf 3285391))))) (node (node (node (node (node (lf 141838207991812) (lf 3219847) (lf 141838207991812) (lf 141838207991812)) (lf 1026919682362613892) (lf 13758931077) (lf 1062977070777794724)) (node (node (lf 110512261111941) (lf 123157516910646) (lf 110512261111941) (lf 110512261111941)) (lf 4094009381) (lf 7315496973) (lf 1080994217999302828)) (node (lf 12147925125) (lf 12550840499) (lf 6107619411) (lf 2039929)) (node (lf 121508719763613) (lf 16845873339) (lf 139103053766813) (lf 3195173))) (node (node (node (lf 10000375941) (lf 85772107743256) (lf 10000375941) (lf 10000375941)) (lf 100616656707719) (lf 113812943986823) (lf 8781695141208057757862)) (node (node (lf 113261375774854) (lf 125358687682646) (lf 113261375774854) (lf 113261375774854)) (lf 4228259887) (lf 5436465167) (lf 62129856946225)) (node (lf 5838659591) (lf 103915996995749) (lf 120960373522580) (lf 68727732019293)) (node (lf 2214830105) (lf 8389107741) (lf 6510338127) (lf 3211569))) (node (node (node (lf 11208302727) (lf 109961632350236) (lf 11208302727) (lf 11208302727)) (lf 26391030841380) (lf 43985364631620) (lf 132506789388457)) (node (node (lf 10403094675) (lf 1867876) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 62127843434569) (lf 141303419314353)) (node (lf 144128933447761928) (lf 30239925518358) (lf 1108007568553853078) (lf 1153060609606910172)) (node (lf 53328528744465) (lf 1135011022027194524) (lf 141302345490653) (lf 3293511))) (node (node (node (lf 22541666230281) (lf 131952670539816) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123428) (lf 647245) (lf 62129722662957)) (node (lf 10182836931263069331474) (lf 132503030849681) (lf 114912858284177) (lf 2023635)) (node (lf 828750302635262088) (lf 136901614297241) (lf 16846119067) (lf 3195139)) (node (lf 55528894341157) (lf 4161241136) (lf 1876069) (lf 3277149)))) (node (node (node (node (lf 9798992004) (lf 92368640737296) (lf 9798992004) (lf 9798992004)) (lf 56628003282983) (lf 47834058006599) (lf 60480052543558)) (node (node (lf 110512261243017) (lf 136351656640566) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 14027432077) (lf 62129856897103)) (node (lf 30238247673875) (lf 1482805) (lf 1794259) (lf 1153058410315186360)) (node (lf 8117288054694580748428) (lf 9224227824150620029082) (lf 139103322218701) (lf 3162407))) (node (node (node (lf 13221666949) (lf 109961363914776) (lf 13221666949) (lf 13221666949)) (lf 127005338427527) (lf 127008023109831) (lf 132506789404901)) (node (node (lf 6493974569610265067656) (lf 138552827412566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449468967) (lf 14027448519) (lf 508967238280806448)) (node (lf 118207768879251) (lf 103916265447573) (lf 52232641372183) (lf 68727664902236)) (node (lf 270361) (lf 95509714816837451367415836) (lf 123710025162959) (lf 3309875))) (node (node (node (lf 13355835527) (lf 126454307012636) (lf 13355835527) (lf 13355835527)) (lf 101716168335525) (lf 128106595147973) (lf 136905372803273)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 7583703087) (lf 62127843418185) (lf 9445818464107209818288)) (node (lf 17593863946248) (lf 105015642742935) (lf 8255152219) (lf 1153060608667254972)) (node (lf 123705863938201) (lf 4228309039) (lf 141302345474209) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 100067638165556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034107016) (lf 1695949) (lf 68726792429613)) (node (lf 10268876947) (lf 132503030800529) (lf 123709085556937) (lf 2056371)) (node (lf 1286173) (lf 136901614182553) (lf 53332555816989) (lf 3293443)) (node (lf 10773348927599370608644) (lf 1613893) (lf 59380406698020) (lf 3178861)))) (node (node (node (node (lf 4630585349) (lf 117657408552976) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 56629748359175) (lf 128108608643271)) (node (node (lf 86321394720901) (lf 123158724870216) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 15906611405) (lf 132507192058063)) (node (lf 5838675991) (lf 32988906012708) (lf 14698569875) (lf 8389615707)) (node (lf 4228128791) (lf 8389107771) (lf 16980353181) (lf 3326247))) (node (node (node (lf 1543577607) (lf 126454038577176) (lf 1543577607) (lf 1543577607)) (lf 1035923583082487942) (lf 963883583378350214) (lf 136905372803303)) (node (node (lf 7674638256168252850312) (lf 131956428636256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702671) (lf 16040714439) (lf 141303419363561)) (node (lf 118209782145171) (lf 846777897163571348) (lf 51682885550102) (lf 141304224768237)) (node (lf 794657) (lf 103915996946589) (lf 122610177982670) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 1277980) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101716168335497) (lf 114912455598217) (lf 9150666052579048063144)) (node (node (lf 15944596496403) (lf 2031736) (lf 15944596496403) (lf 15944596496403)) (lf 7583703085) (lf 53331750363153) (lf 1007699)) (node (lf 101715631349911) (lf 9076626847213796245654) (lf 6376087579) (lf 141303956250849)) (node (lf 123156108116120) (lf 12819316918) (lf 1153045214564941984) (lf 3178833))) (node (node (node (lf 92919001325703) (lf 125356405981236) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 1679437) (lf 139104396091621)) (node (lf 99516339658901) (lf 3691421747) (lf 123709085556881) (lf 1126035161941164210)) (node (lf 3394471143134332141588) (lf 1116994424628641944) (lf 68725987057693) (lf 3211529)) (node (lf 99517145063557) (lf 1459221259950268420) (lf 125909316706469) (lf 3162479)))) (node (node (node (node (lf 2508919334607006007301) (lf 131951059927056) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 10847144912193109417990) (lf 12027736546106405347334) (lf 127008828350631)) (node (node (lf 918828891648401540) (lf 136352864600136) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218125) (lf 1695823) (lf 131957436235950)) (node (lf 3691175955) (lf 32988905898004) (lf 14832672917) (lf 16980598971)) (node (lf 6375858199) (lf 4094074909) (lf 53332690034775) (lf 3260715))) (node (node (node (lf 4764917767) (lf 1245208) (lf 4764917767) (lf 4764917767)) (lf 22542605918217) (lf 44535120453701) (lf 136904835915945)) (node (node (lf 1812111379) (lf 126459138850916) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 16040714383) (lf 132507057856689)) (node (lf 1253401) (lf 1499191) (lf 1108007568553951430) (lf 139105067180221)) (node (lf 2214830097) (lf 851282596235411612) (lf 53332622934048) (lf 3342661))) (node (node (node (lf 40133852209159) (lf 117659019165736) (lf 40133852209159) (lf 40133852209159)) (lf 128105521160357) (lf 8560226109437932765320) (lf 9150666052578913616040)) (node (lf 29139004497941) (lf 7583703057) (lf 101553901283135817486237712) (lf 679987)) (node (lf 720660063086346376) (lf 101717107974297) (lf 14967070931) (lf 141303889133792)) (node (lf 55528357437477) (lf 4228358177) (lf 1859683) (lf 3277139))) (node (node (node (lf 92918464454789) (lf 138550545711156) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 5436448781) (lf 139104396091565)) (node (lf 12147957909) (lf 3691405331) (lf 132506252353681) (lf 16577781975)) (node (lf 88521223348365) (lf 4228341811) (lf 15101305051) (lf 3227925)) (node (lf 125905692565637) (lf 15369576645) (lf 1062977070778040516) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6a446dc3d107d1 0x237e209853091bb 0x238620c85a30a61 0xe7c3a6859710a5) (w 0x1ba41ac48e38722 0xc141aa435186a2 0x4040fb833c86b3 0x1e4042800e91cb)) (q (w 0x23a624a809e91cf 0x1122475c5a50a6d 0x1b741a348ed8826 0x104c29b48ef8c26) (w 0x174030800691e3 0x1ba4379862491e7 0x28405180b291eb 0xbc20548f788ea))) (q (q (w 0x1d1c29085230cee 0x5a247cc50f0e3a 0x5b247dc17d018e 0x23f60c78195070a) (w 0xd1247fc069029d 0x1b7c29949018db2 0x2416078800e9207 0x241e2908523005e)) (q (w 0x1d1c484c6ed0a45 0x243617b83449217 0x1bfc21c490f8252 0xcda488c5410a86) (w 0x151a489c33b04ba 0x108c2a0c5410dce 0x100429245478b5e 0xc6248bc107122b)))) (q (q (q (w 0x23aa48cc39f01be 0x1b8c3a348eb822e 0x24762f0860e9237 0x236248fc0ff0a45) (w 0x248638886e30e92 0x1c54451864f11a5 0x249621580569247 0x17fa493c6550e29)) (q (w 0x10a42a249298c9a 0x24b61fc85209257 0x174a497c36b124d 0x193c38a49318b16) (w 0x24d607f88429267 0x14a249bc6e9066d 0x13e42ee493987f2 0x24f617b831a9277))) (q (q (w 0x22c249fc6610e99 0x3fc43849418df6 0x25162ce85c09287 0x1c4a4a3c0ff10dd) (w 0x1d3a4a4c6550dfa 0x3fc440494b8cee 0x253e07f887a929b 0x11b43d087ed0fa5)) (q (w 0x1bec388495184ea 0x2556113835692a7 0xcda4abc6fd0e21 0x3a4acc0f30612) (w 0x1954389495b81e6 0x257e215800e92bb 0x1e8e13a87730f45 0x9aa4b0c50d0a45))))) (q (q (q (q (w 0x89c1a8496380aa 0x259e36e85f092cb 0x9f24b4c3bb0e95 0xf241f5496b8e3e) (w 0x24d607c893492db 0x11d24b7c5970a45 0x21ba4b8c5850b2a 0x216a4b9c85906c6)) (q (w 0x25ce4b9836906be 0x25d642083631089 0x25de230848908c5 0x3a4bcc28d04f9) (w 0xeec19b497b861a 0x25fe110835092fb 0x260619d86f50a4d 0x57a4c1c6610e9d))) (q (q (w 0xdbc4364985839e 0x1b9c37a8356930f 0x262e2c785d29313 0x9b23d0c7a104e9) (w 0x25a24c6c6410456 0x12dc351498f8b22 0x264e24986c89323 0x1c04216897b06ad)) (q (w 0x124423a497b8452 0x12d44cbc559132b 0x1b4a4ccc5db0bba 0x3a4cdc67f05d6) (w 0xd5a4cec133025e 0xc144be499f8e06 0x4c4096800e92fb 0xd1a4d1c8931343)))) (q (q (q (w 0x156c37b89a585ea 0x148c292849108ea 0xd34441810b0416 0xbdc1cf8318934f) (w 0x40c083884710e2 0x269c06a80c5001e 0x1434488834d1106 0x25c448349118e26)) (q (w 0x269e17b8318920f 0x78c18f49a9875a 0x220c1b2885d1357 0x256a4d4c3ad1352) (w 0x26a443889ad820e 0x17fc292889901aa 0x164c24b84911142 0x211c389855908ea))) (q (q (w 0x9f24d7c50d120e 0x89412a824f0542 0x1cec1cf89ab10ba 0x22644d488a10e3e) (w 0x11d42028493092a 0x32443886f70ac2 0x354017800f01e6 0x211c4d785230a42)) (q (w 0x1c4c3868911120e 0x15437c84370a1a 0x221212ac61f0c36 0x217a488c229134e) (w 0x11d2488c9111356 0x14a428789a9892e 0xa64101802d0a4a 0xffc2ff8603049e)))))) (q (q (q (q (q (w 0x37c1cf8911114e 0x93e37c871310e6 0xf1423280230675 0xfe429485930916) (w 0x143c2888475001e 0x156c37b49118dea 0x3c23a8309135f 0x1494291840107f2)) (q (w 0x14a2488c9ad1222 0x3c2ca83f90206 0x241c287851108ea 0x26ce2ca89389363) (w 0x1d724dac50f08ea 0x26e634589b78d9a 0x3f44ddc0ef001d 0x26fe16d83ea937b))) (q (q (w 0x270616381a507d9 0x270e261805908c9 0x148a4e2c50d0a85 0x20b24cbc525132e) (w 0x21ba4e3c82b06c2 0x271e4e3836706da 0xc5a4e4c3d107cd 0x3d40b349cb83c6)) (q (w 0x1bdc39c8522939b 0x27461ff8602939f 0x26d24e9c50f08e9 0x9ec4888907020a) (w 0x1cca488c23304ee 0xd8448849b58db2 0x170a488c71306d6 0x31400749d589aa)))) (q (q (q (w 0x148c2a1802f13af 0x14342ad85610a42 0x10dc286890693b3 0xe9c1f649db80aa) (w 0x277e17b834293bb 0x1e744f0c8030ed1 0xa6434449e3800e 0x9f24f2c5ff0c06)) (q (w 0x78c12349e78772 0x279e1d989e693d3 0x1c4f0c9e10f9d 0x10244f249eb88da) (w 0x27be33186b293db 0xc5a4f8c4d5088d 0x278423649f385ee 0x27d636a85ee93c3))) (q (q (w 0x1aca4fbc3050671 0x1a042ff49f985b6 0x27f61c8833693f7 0xed61da83bd04f9) (w 0x34a3b8c7730ee1 0xc2c13e47738612 0x280638e86f693ff 0x280e44486631119)) (q (w 0x1b22502c4d50b89 0x1c32503c6d10526 0x282e30d8a098df2 0x281e3648a070d15) (w 0x92a506c3a107d9 0x28460368a0f85b6 0x284e03684d50895 0x14da50ac06d0895))))) (q (q (q (q (w 0xbdc1a34a17823a 0x286e33587309433 0xfb250ec117029d 0x28863688a1f858e) (w 0x2832511c06d1439 0x42c0a74a2585b6 0x1dac3b48006944f 0x28ae033814e9453)) (q (w 0x1cba516c06d0891 0xc1419a4a2f8906 0x28ce184800e9463 0x9d251ac22504f9) (w 0xd844fb49e393c6 0x28e60e385c4946f 0x283c40f82d90489 0x19c1224a0f80da))) (q (q (w 0x283c44e881505b6 0x283e26b85c4848b 0xd0a3cec79d04e9 0x1b542f64a3b8dba) (w 0x1f3e3e7846c947b 0x28fe1db83b104f9 0xcf419b81f71465 0x290633187349467)) (q (w 0x290e46c875111a5 0xcda4f4c2db13d1 0x8c0494a45805a 0x292614a8336948f) (w 0x203a525c3611461 0x23ca526c06d00d2 0xd623b4c76b0ed2 0x1a0c300476b86c2)))) (q (q (q (w 0x1d943b18006949f 0x1d960de85be8ec7 0x14da528c11d0a69 0x4640a74a538216) (w 0x28760d88a1c94ab 0xd2252bc0d50295 0x23ac4584a5987a2 0x21b450888a294b7)) (q (w 0x297e14e83be94bb 0x542530c0e102a1 0x15ac2914a6380c6 0x160c23a4a6581aa) (w 0x1494291849114cf 0x299e2c98a6694d3 0x314007802f0a42 0x10bc286854314d2))) (q (q (w 0x2752534c0550df2 0x1b450e4a6b8392 0x11d2536c89d143b 0x1bdc38e8739125a) (w 0x228a537c9d30e73 0x285c458842914d6 0x16944584a71881a 0x29c42ce8a6914e7)) (q (w 0x282c3928a431126 0xb44e84a69907e 0x26ac0078529118e 0x37c288859307f2) (w 0x215c39c8a6f073e 0x109438989b10696 0x8a44368a111146 0x1be4521888114d2))))))) (q (q (q (q (q (q (w 0x187c30d80550416 0x1ce65058725107e 0x8941b589e71465 0x244621289109467) (w 0x28cc4368a111146 0x186c10586f91486 0x1544d687250c3e 0x15437c89109423)) (q (w 0x16fa488c61f0c36 0xd843894a338392 0x1c4a537c23314d3 0x284439c4a7186d6) (w 0x29c239cc83f1416 0xd1a508c61b0df2 0x29c608e85350dbe 0x1c8a53aca1110d9))) (q (q (w 0x15421b84730e72 0x29e6204860294ef 0x1b3453dc75d0e19 0x14440078a790d16) (w 0xc841968a770dee 0x187c310861b0df2 0x9ec13b85b90e72 0x10dc257846f0566)) (q (w 0x26e2190c0551222 0x29de184800f14f2 0x11bc4d685b90672 0x29f63878437095e) (w 0x3c4dcc2011371 0x11bc37b851114ff 0xc9c3878437095e 0xacc488832114fa)))) (q (q (q (w 0x187c39c85b904ee 0x1be402a861b0c42 0x29f636f85348643 0x9ec39c87230641) (w 0x154488843708e6 0x143448383c48643 0x1ce402a8321085e 0x4ea190c27b04ee)) (q (w 0x11d42ad86f70612 0x148c29285430922 0x1be4217850d132e 0x8b402a89ad0c3e) (w 0x2a06018800e920f 0x14a437a85110676 0xc8402a89ad0a46 0xcf41848a7e9507))) (q (q (w 0x29da53fc70f066e 0x6140594a778646 0x17f43668245016e 0x3c10285110a4a) (w 0xcec0ed8a471372 0x166c53f870d14ee 0x186c10586f91506 0x26b441f861f0c42)) (q (w 0x29d42dc87391422 0xc8415982bd04ee 0x10dc257847308de 0x61602a8911120e) (w 0x29ba122c06d029d 0x15437c8a11030a 0x78c12441858c36 0x1544d884368643))))) (q (q (q (q (w 0x221420688ea920f 0x26e64da83189363 0xc624d8c42f1361 0xe8418c4a1185ea) (w 0x26d4537c0df148f 0x29de1d0857714eb 0x241e483842913b5 0x22444d88a77108a)) (q (w 0x29624d8c739107e 0x20fc4d8820b022a 0x276e2d28a169363 0x227253fc2f714dd) (w 0x3640a54a83848a 0x2a1e17a8354950b 0x14a2544c0df02a1 0x288c4504a8b8812))) (q (q (w 0x21ac41f81c9084a 0x1ce445789b10452 0xffc4d588c4951b 0x19c41184fd08ca) (w 0x724468815100b2 0xfb2547c0df073e 0xe7c5478a9185b6 0x2a34483843710aa)) (q (w 0x20fc0e4861b00aa 0x1ce44d8822910d6 0x1b45448854951b 0x10a421788a1120e) (w 0x8a439c886b151a 0x2a3641f81c91362 0x2104547c06d02a1 0x265c06a85bf0aee)))) (q (q (q (w 0xd342a1859d120e 0x10bc28682550e26 0x8a430d86f90852 0x2a3441f81c91362) (w 0x20fc2178a5a84ab 0x1b41904a5b881a 0x144418686f69527 0x21cc4ed886e952b)) (q (w 0x95444049b19362 0x15452d8185086e 0x20fc20689b084ab 0x26c612a8429030a) (w 0x15dc4edc5a50b7d 0x21cc48381c91086 0x10a452d8185107e 0x1b6418c4a9784aa))) (q (q (w 0x21b44f088f29533 0x4442ab847f0b46 0x5dc0bd85c50b7e 0x15dc12781510296) (w 0x10a40c2861f01be 0x20fc0e489b106ca 0x9543898a5b0742 0x215c54b861b0df2)) (q (w 0x21fa0bbca5b120e 0x1ce40c28177151a 0x5ee1b6888082ef 0x5dc30d86f90e26) (w 0x93e03e80b0830b 0x1c4a12ac3670e25 0x14444b7447f86de 0x1ce61e883ea8aaf)))))) (q (q (q (q (q (w 0x277a479c36f0e29 0x198c39749b187a2 0xe341c586f693c3 0x19ac1d587308717) (w 0xd9c4d88892871b 0x1be438981770416 0x25c12741778c36 0x296e1c283c0849f)) (q (w 0xfb2546c08f02cd 0x4a429b4a9785b2 0x2a761b687129537 0xf1a0bbc1770309) (w 0x1c3a0c2c3c304f2 0x1b412543c386c2 0x234a54fc8a3078f 0x80a52ec20b14ba))) (q (q (w 0x17fc30180230d0a 0x2a8627783fb08ca 0x297455083ff13c9 0x82c43689e9118e) (w 0x1d5c469861f0c36 0x5dc45e8753061e 0x2944458461f9416 0x241c291842f0a0a)) (q (w 0x35406f88570b1a 0x23641d0840d0632 0x282c0bb88bd0ea6 0x187c114889305ee) (w 0x241e4e488928c3f 0xd9c3a988d90742 0x1c4c1b7886d05b6 0x187c41f875711a6)))) (q (q (q (w 0x5dc45e861b0df2 0xfbc294461f9416 0x29762c688569393 0x20fc1058911153d) (w 0xdac43682db153a 0x220430d86f90e26 0x22f43ab88d30c3e 0xfaa30fca0b02ee)) (q (w 0x14342924911835e 0x2a7e0dd83ec9417 0x1b742f74aa1874e 0x183a552c31b1547) (w 0x2aa629a8aa78db6 0xf62555c4d90895 0x18a2556c27704f2 0x2abe37c86310bc6))) (q (q (w 0x2ac600580090279 0x14fa559c3830789 0x29145254ab58b5e 0x16b429f4a45860a) (w 0x14542a24ab78a26 0x2aee38181371573 0x3a55ec50d0a89 0x42c0a44abf826e)) (q (w 0x2b0e2f086109583 0x1f643dcc8070f71 0x2b1e3248712958b 0x9e418382050669) (w 0x14c02a83569593 0x2b3625b86a09597 0x184a567c2970329 0x178c3124ad18db6))))) (q (q (q (q (w 0x2b5631e871295a7 0xd5456bc2bb046d 0x59256cc6f51312 0x2b2c56b4adb808e) (w 0x4d42a2835706aa 0x59c011833895af 0x3fc19c4add81f6 0x1d26330874895bf)) (q (w 0x2b8627485af0bb5 0x1cc2571c0851399 0x10343164ae58cc6 0x151430d835695cf) (w 0x594010816095d3 0x1be4318871295d7 0x2bbe07f833695db 0x1ac578c4d90899))) (q (q (w 0x2bd6206862895e7 0x1d3a57bcad10a69 0xfbc2f84af98b16 0x2b6e0288ada95f7) (w 0x2bf645584131139 0x18a24bcc2b512f1 0x3fc2924aff8092 0x2c0e37983349603)) (q (w 0x1a582c50d1601 0x16b42a047718ee2 0x18bc37f8628960f 0xa4c3024b098bc6) (w 0x2c3611883569617 0x2c3e46982dd1049 0xf62588c4130a69 0x9ec1e24b138706)))) (q (q (q (w 0x2c5e0ed8338962b 0xd4a58cc2010671 0xaec1ab4b1b857e 0x9f458ec30506b2) (w 0x2c4a58fc6e30e3e 0xce21acc359163a 0x1b9c2914a499492 0x2c762e781669627)) (q (w 0x652590c4d90d65 0x17843094b238052 0xcda593c413164b 0x8121acc30506b2) (w 0xce42928b2987fe 0x2cb602883529657 0x17fa597c58b0a45 0x188a598c67907f6))) (q (q (w 0x17e43a34b338bc6 0x22441d38844966b 0x232c1d3884e966f 0x22841d388469673) (w 0x1d1c37586049677 0xa414b8204967b 0x23a601588e8967f 0x1c323b5c6fd0ed5)) (q (w 0x1bf41e14b418df6 0x2d0e37d87128787 0x26325a2c7571265 0xd84522498d80f6) (w 0x93e0e6824e948b 0x252256ac6f915a9 0x4a452c494986ca 0x2b663738ad894b3)))))))) (q (q (q (q (q (q (q (w 0x1a3b7c76f000d 0x1db400347678ece 0x1db63cc8274800f 0x9d23ccc79b04e9) (w 0x1eb418142758f3e 0xc0e3d783028f37 0x11b23cfc7cb08d9 0x1f4423647ad8f9a)) (q (w 0x1f2e3e9846c8f5f 0x142a236c7d508d9 0x202438d450b8fbe 0x1e3e402878e8e37) (w 0x1fda3e0c8050f81 0x20143b647cd900a 0x1e7e402879e8edb 0x1f8a3c3c8070f0d))) (q (q (w 0x201c3f847d1900e 0x1d9e40387668fa7 0x1eb23ccc8070f31 0x200c3bc47ad900e) (w 0x1dfe401877e8ef3 0x1e4a3c4c8030f11 0x200c3dd47939006 0x1f1640187c48f77)) (q (w 0x1a3cdc8030f35 0x1ff413a40078ffa 0x1ebe3fe87ae84eb 0x1ef23c1c7ed0f05) (w 0x1fb43e347bd8fda 0x1f563f687dc8f8f 0x1dba3eec7ed0fd1 0x1fb43e5476f8fda)))) (q (q (q (w 0x1e363da878c8f97 0x1dea3cbc7b50f2d 0x1ed43d5477b8f6a 0x1ed623888f88f57) (w 0x2b5a3efc6e313b1 0x2447b47e38e06 0x1fb60f18aa48fd3 0x17d23f8c3d1121d)) (q (w 0x259c18b47f783c6 0x100400747fd83c6 0x148c29488038a22 0xe8442a48058b16) (w 0xbe44f14807873e 0xc640f0880985f6 0xffc23248f7863e 0x276627c864511f3))) (q (q (w 0xce452480230409 0x13e42018464954b 0x4a41a24ad78c8a 0x1c043144b4787a2) (w 0x1d2a5a5c2291693 0x1bb45a6c687053a 0x148c2948b4f8926 0xbca5a8c58b1216)) (q (w 0xa341044b53856a 0x8ac320898d04d6 0x2d5e184833896ab 0xe7c1f64b5983f2) (w 0xb7c3318b2096b7 0x2d7e329846296bb 0x120c4a84b6189f2 0x2d8e2f785f1050a))))) (q (q (q (q (w 0x14245b2c4151451 0x1f2a5b3c5330a6e 0x224a5b4c5ab0b52 0xb7c1f54b6b87a2) (w 0x2dbe0fb833896db 0xe9c4214b71860a 0x89c0074b738742 0x1d1a5bbc98916eb)) (q (w 0x13a42e94b4d969a 0x2dee288800e96f3 0xf444414b7d923e 0x2e061d388dc96ff) (w 0x9325c1c39f11b9 0x1d3a5c2c2dd00ce 0xfbc2934b878b2e 0x2e2e0e48a249713))) (q (q (w 0x2e3657286d91395 0xfb25c7c1c91409 0xb419a4b918722 0xfd2564cac9060e) (w 0x17b43cf81e50f6e 0x1b543974b938bde 0x13542264b958bde 0x2e6626885c4972f)) (q (w 0x25aa5cdc2990d0d 0xa4e3a7874b0526 0x25ae107821513c5 0xcdc01682990409) (w 0x1d3c3a586ef066a 0xc1c5648336973b 0x2e7e02c80b89593 0x11b25d0c10f1451)))) (q (q (q (w 0x1d325d1c4c909a2 0xcec5d2c6870dde 0x65459f80990136 0x2ea633286aa974f) (w 0x5425d5c6ed0a89 0x84c5614bad81ba 0x2ec62d085be975f 0x2e8c3d883af0ade)) (q (w 0x2ece1bc87a30eda 0x2ed60a783410495 0x43c5dbc2ff0689 0x1acc2b589829773) (w 0x4340a54bbb8b8a 0x2efe36f8344977b 0x1d2a5e0c0590499 0x9d43d94bc38e3e))) (q (q (w 0x4145d347b3875e 0x2e9e42b88250b2e 0x2825e2c0070f01 0x4540a74bc7892a) (w 0x17bc0f283f49793 0x8ec5d34bcb8bda 0xe8c1e98bb2974f 0xc3c5d383eb07da)) (q (w 0x2eec26d87250d4a 0xc42054ba78362 0x2eee08285229767 0x2f3e2868bcd8b2e) (w 0x4fc3af8ba703ae 0x52a0ebc6a50b72 0x1e725d3c10f01ae 0xf2c1e78bb50ed2)))))) (q (q (q (q (q (w 0x2e9c1f683a307d6 0x2e9e14587b28ed3 0x2ed62f082130c25 0x11720ebc1d71161) (w 0x164c4964bd1884e 0x2f5606b876e97a7 0x2f5e12685eb0d65 0x2f6603684d5089a)) (q (w 0x75e0eb81c91721 0x53a5edc211068d 0x231a5eec05d0226 0x4645d04bdf8bde) (w 0x2f8608a83449743 0x17b20ebc2db03ad 0x12b42e14be38cc6 0x2f965d1846d0d62))) (q (q (w 0x2e4e36a87171725 0x102a5f3c0d50a45 0x65429384950056 0x4144264be9820a) (w 0x2fae2b585770a46 0x17d45f6c06107e9 0xac41f54bef849a 0x1fe45e585e10d2a)) (q (w 0x16ec3cf87ad0f6e 0x13445c9872f0ada 0x2f6435986ad0992 0x16845f245bb8cc6) (w 0x16fc1f683970f46 0xfaa5c9c5c509a2 0x2e4e5c98bd987a6 0x1cd25f2c7190e65)))) (q (q (q (w 0x6c45c9866b074a 0x2fac0eb82db11b2 0x143416d88d90b76 0xb6c2dd4b9383ae) (w 0x75c5c988a7115e 0x1a44107861083af 0x2afe09c8abe8b77 0xdda5c9c0d502a1)) (q (w 0x2fae19e833b060a 0x1740a7803d0491 0x1e7c3f7867497e3 0x2fd6030824897e7) (w 0x17d25fbc28517e5 0x1e7c3eb4bf98036 0x10a429f4bfb89be 0xa1433a4bfd8dfe))) (q (q (w 0xfd43b887be97ff 0x2712601c01b1803 0x16845fd4c058e06 0x2712603c43d0946) (w 0x224c0a787030216 0x11e423e85f50486 0xd1a603c59d180e 0x542604c14f0482)) (q (w 0x1842fa8c0b8036 0x43c08c876703ca 0x2ffc5e586dd1812 0x137c3ec87b90fa6) (w 0x303608a8c089797 0x11e423e85ed0dba 0x10f42518c071796 0x16fc2e281d705b2))))) (q (q (q (q (w 0x16845f94c078392 0xfcc4f54bf3850a 0xe445f581db0bea 0x4fc0cf811307d2) (w 0x35405e8bf30b42 0x1b42668151029e 0x128c0eb823b1146 0x228c0368bc897e7)) (q (w 0x16fc6038bf2981f 0x184a5f9c1c90b8a 0xa941a44c078dba 0xa0c39a4c11854e) (w 0x2f9260ac66f1827 0x28f43974c17872e 0x254260cc66d08f2 0x30642518c1b8b42))) (q (q (w 0x137a60ecc170b8a 0xb2460e4ac5958a 0x1b8260ac1c9182a 0x2f1407445e98bd2) (w 0x2fce60a8bf2978b 0x28ca60ac1db17d5 0xfc3094bf397e6 0xaa41528ac2983b)) (q (w 0x30862f085ee983f 0x12b625484ad0c1d 0x1efc0a8806d07e9 0x302a611c771178a) (w 0x2f43b84c0b80c2 0x90c0f28151029e 0x307601e8c1c984b 0xfd23d4ca290f51)))) (q (q (q (w 0x17842f64c2788f2 0x2fe60f28bf89853 0x1fd43b18c2517e9 0x2f746124bf58fde) (w 0x120424285f4984b 0x30b606b857c9857 0x1f3c3d78a290fce 0x30c63d187f4985f)) (q (w 0x15bc0744c3397fe 0x30de0898bc4986b 0x1dc261cc0bd0aea 0x15342368c2f177a) (w 0x30f624285ec9877 0x35c3dd87e50af9 0x17c261fcc0307ea 0x1b7417f806d1806))) (q (q (w 0x2fc4604814f0296 0x178460e4c419856 0x167460288929887 0x724121814f0216) (w 0x31162868526980b 0x1c3c08c3508d9 0x7941878bdd184a 0x90c0a78151017a)) (q (w 0xdec0d140078392 0x28a43ce83cd07d2 0x1c253837b97ba 0xb245f98c050b86) (w 0x54405e81e505a2 0x30e40e48243029e 0x90c0f2814f02a2 0x1e0e48bf3061e))))))) (q (q (q (q (q (q (w 0x17d23c0cc2b1875 0x1ee43e983f517fe 0x170c3dcc4df0fb2 0x1b46158bf10f02) (w 0x30b23e9c14f00c2 0x2ffc3f98bf50fba 0x1f4c2358c3f0bea 0x52c03680610482)) (q (w 0x1f4e6158bf1029e 0x87a3dccc2b0f71 0x1fd43c88bff1842 0x54405e87710ece) (w 0x1ee42e14bf58492 0x13f422f47818f02 0x233441286390852 0x5d23dcc8d31146))) (q (q (w 0x1f7404a857d072a 0x30cc3fa87f30ef6 0xfbc3dc409597fe 0x30c61580950bea) (w 0x12842538b2506f6 0x1e0423585a70b86 0x16403682410286 0x30ac5f882d117ea)) (q (w 0x72416c82c90fa6 0x1fbc3c7821e812b 0x17d42f88bff0bc2 0x2540308c0b0492) (w 0x75c0038bf11856 0x1e16481c917e6 0x308a04ac2431791 0x1e841e583e9072a)))) (q (q (q (w 0x1dbc3fa8bff0bea 0x30ac16882c90ee2 0x170c5168bca8187 0x15f4235854d0842) (w 0x1fbc3f987c10fba 0x17d410980dd17fe 0x184605824902a2 0x30ac3e9810f0186)) (q (w 0xc3c003809517e2 0xb640e48bf303ae 0x19bc1418730800f 0x30e2868bba812b) (w 0x1cc20bac7270bd1 0x13142254421947a 0x54405e8c3688d7 0x90c0f281c9029e))) (q (q (w 0x2f122f4c577061e 0x129c2e14727817a 0x1dc423685a706f6 0x15cc086877b8392) (w 0x1e060e48bf10ada 0xfa43c883cd0f31 0x17d42f0872d043e 0x18460582490be2)) (q (w 0x1e060e48bf10f02 0x1ee61cb83cd07d1 0x169c2e184a70341 0x2fc0d0c7b912a2) (w 0x53c0a58061178a 0x15b42b9830f0f02 0x1e060e48bf10aee 0x90436e83cb0685))))) (q (q (q (q (w 0x1dbc0a885f10f42 0xb4416487271846 0x1cb41f447d3821e 0x302c12485f50682) (w 0x1e0462087d300c2 0x72416482d117e2 0x17a42bb8573061e 0x1132003cbf3000e)) (q (w 0x27d404a45e989ae 0x30c42640958cde 0x1e062b580070aee 0x245c291842b12b5) (w 0x1dea3e9c50d0a8a 0x1b40a880bd01ba 0x1c0c08587d31132 0x2f9c0a5477b9112))) (q (q (w 0x13143cf47dd8a1a 0x22640f7844b0f0a 0x402e803f17e2 0x1f74085877b0fa6) (w 0x2f3c426856f0aea 0x15ac18782c905a2 0x1f723bdc8890e06 0x1dee3bd856b022a)) (q (w 0x23123e9c05d14a9 0x1c3c081b10ef6 0x1b448b88988ef7 0x4e409b814f001e) (w 0x1c0c4e2850d0216 0x1f7600c82488f03 0x18445f81510426 0x43c4e2876f0dfe)))) (q (q (q (w 0x1dba4adc7d30216 0x30240a782ff00c2 0x256e3e987a112b6 0x22244ad82fd1819) (w 0xb4416481c90f02 0x1dec0e485bf0b3a 0xa146094007800e 0x794086837a8ef7)) (q (w 0x170c26284a717de 0x25443b687b7033e 0xdee1f683eb06f2 0x129e42b810517d5) (w 0xdee1f583d306f5 0x6841558c15048d 0x17406a8bc5017e 0xdec0a7814b00c2))) (q (q (w 0xe4411d830f027e 0x1cb41f683a507d6 0xfb42b9856d0aee 0x87c3cb87be817f) (w 0x18412641a197de 0x35c5de437b83ca 0x1e843d8876f075e 0x1b40d043af8eda)) (q (w 0x91c1268c2b1842 0x2f741d781df0516 0xdec1f683eb06f2 0xebe1f785208343) (w 0xc3c05f8bd90341 0x2fe00383eb07a2 0x92a0d0c0c310ad 0x76c12647818416)))))) (q (q (q (q (q (w 0x8c41ad47b197d6 0x93406a8c1492b7 0x4142934bbd82a2 0x72405f4bcb8a1a) (w 0x2f3e2ce8540817f 0x67c2df4bef8216 0x1b45f8c3eb029e 0x8ec09f8bbc97e7)) (q (w 0x2f3e2068bce977b 0xaac12381db094d 0x305c1c883a50f32 0x8ec09f83ed07d6) (w 0x306426f87d9000e 0x2fc2e285bf0946 0x19c00389dd03ae 0x2fc0038bf100da))) (q (q (w 0x309c23c8ac4894f 0x17d41558ba68fb3 0x87a4eec379048e 0x1e742f087930ed2) (w 0xfac12385f10556 0x76c2fa89dd0516 0x19c06a87d917d6 0xe440cf8bbd0296)) (q (w 0x4fc1f683eb079a 0x128c1bd823b061e 0x171400381d717ba 0x2fcc25380bf0b7e) (w 0x17c2003c007017e 0x72400340bf8bbe 0x1fcc3394007918e 0x19fc15041d78f96)))) (q (q (q (w 0x1c45842a18132 0xb2416887a0800f 0x4141dd8bea894f 0x1a6411686248ed3) (w 0x277626285c28fb3 0x289a562c66d0e69 0x1b42264ba780da 0x2f761e783ea977b)) (q (w 0x2fc61cb83cb07d1 0xc240798a491655 0x4e42a24b2b922e 0x11225f9c7030856) (w 0x1c7c3a64bf587de 0x3016376852097ff 0x11d2604c5e10be1 0x84c1244c0b8b26))) (q (q (w 0x2ff62868bfc981b 0x304e27284f108e9 0x30561b086371685 0x3c39183871489) (w 0x1bdc09c81370fbe 0x254c28687510a86 0x17941b083050df6 0xe1c5644c15982a)) (q (w 0x179437b85610e46 0x14345a187510c6e 0x3054564c6fb12a6 0x305611d830506c2) (w 0x148c29284910815 0x309600580f31847 0x150c29f80530276 0x30b609f86fb0a1a))))) (q (q (q (q (w 0xd845188a450409 0x30de31b8712986b 0x30560038c151859 0x2b261b083051591) (w 0x2b22616caad1869 0x15ac2df4ac98476 0x16fa61dc5211873 0x26542924c3f8aee)) (q (w 0x2b2444949958a46 0x1cca564c007182a 0x2f7260ac577074e 0x143461d4bdd8592) (w 0x3542b589609877 0x311e08389949883 0x311a564cc0f1591 0x10bc37b800f0fbe))) (q (q (w 0x14fc32c86170272 0x14345a18c250a86 0x220c1b083050df6 0x150a30bc23b00da) (w 0x289e37d850d144e 0x25b4182878106a5 0x227444182db06c2 0x2b2430b8a268f03)) (q (w 0x2a042924617800e 0x4e40078107146e 0x2d0c612865915d2 0xd8418286fb0a1a) (w 0x25b611d806d1106 0x3c5408107146d 0x196461d8ae90272 0x223418283611686)))) (q (q (q (w 0x8ec2868c2513aa 0x1bec4b687810df6 0x2b2400386170b3a 0x1ce616d87388c2f) (w 0x185c5e4806d113a 0x16742e146179592 0x25b626985c48f03 0x1522513c4d70b85)) (q (w 0x18a2564c10b081a 0x228a5e4c5490de2 0x30ee4698c0f93aa 0x11d230bc1c90c2d) (w 0xa643454c478846 0x61c05586cd0676 0xcec59f818c8157 0x62c17380b4831b))) (q (q (w 0x334055818d147e 0x12f403a800f0612 0x14fc2a284630976 0x12442c28475188e) (w 0x245c08281a10a4a 0x209427e88570a1a 0x1c2c30b86fb0476 0x2142055c0070ea2)) (q (w 0x1d745e688450e72 0xd8405585b90a1a 0xe9c1f440ab800e 0x290c0c6c3d10317) (w 0x26fa39cc6a51126 0x234a624c88d16d6 0x31244dfc3d1137e 0x1c05583610e72))))))))) (q (q (q (q (q (q (q (q (w 0x1ce628689168157 0x118a625c3a507d9 0xafc1194c4d80ea 0x118a627c6290c46) (w 0x224a628c07509fa 0x140a629c00706c2 0x16ca62ac46312ee 0x14fc231855909ca)) (q (w 0x213c2c2847498af 0x31645da88c698b3 0x315c20684290846 0x244292896107f2) (w 0x8ec2dc813f135a 0x1ce428680a90df6 0x11462b81a0976b 0x16e45da842b0a8a))) (q (q (w 0x1bda0d0c50d0df6 0x10a43ef8bb58bca 0x25841fc8c570b36 0x3c18480f30a4a) (w 0x143437d85b90122 0x2ed23efc16f0e72 0x16cc31583250ac2 0x315c27286b912c2)) (q (w 0x1514022805108c6 0x6843ef842b0a7e 0x8ec2dc813f0ea2 0x1c2c28680a90df6) (w 0x315425884628343 0x17944e743258a7e 0x10a4007830901e6 0x143439c8091064a)))) (q (q (q (w 0x151402283248123 0x6843ae80910856 0x8ec2dc813f0a1a 0x314c054870b0df6) (w 0x24605580070c2e 0x14345f98b2b001d 0x193c11d8c490e72 0x1c37d80910e26)) (q (w 0x3cc29240a98c2e 0x1c4c32789be8157 0x136c35941a18df6 0x2440d080a8864b) (w 0x91a048c617000e 0xe443a440a98426 0x1c441b08c488343 0x1bec048870d0c9e))) (q (q (w 0x193c4df8617000e 0x185c37d80910e1a 0x156c3914007800e 0x185e28a800e8123) (w 0x27ba003c1c9000d 0xfbc60446b985b6 0x41451f83368e93 0x1e00388b08fbf)) (q (w 0x2c4a4dfc75d0e21 0x12cc35049ef820a 0x2ed603485e89627 0x2f62624c05f029d) (w 0x30441f54bd9859a 0x315660f83ea98a7 0x315e1f8866d0bd9 0x45462cc3d10689))))) (q (q (q (q (w 0x3176249840a98b7 0x1072256c4ad0b85 0xa041704c5f8082 0xf3c10b834298c3) (w 0x2e8410c83468687 0x318e3d0879d0ede 0x319625284a10c1d 0x1a4c56144ad895a)) (q (w 0x31a63fc869298cf 0x1cca635c5a70b85 0x187c3124c6d8dae 0x31be1d087308c3f) (w 0x149a513c1c7144d 0x42c1a84c718bfa 0x31d605080b898e7 0x59a63bc0f7066d))) (q (q (w 0x1d4c3884c7981fa 0xf5c13d83da98f7 0x12640c480a087af 0x2c405b8291004e) (w 0x62625a843a804f 0x14a2148c6630d59 0x1d543a343db8b9e 0x31fe1ec835498fb)) (q (w 0x14a2640c6fd18f5 0x19dc3a34c838b16 0x321e2fc8b4c990b 0x2c02586c7011619) (w 0x322656e80250dea 0x2bfa645c6630841 0x11c0b14aff808e 0xe846454c8d86ae)))) (q (q (q (w 0x29061d08a409917 0x1512647c6610bd9 0x3a4c4c1351312 0x12d421c4c9180f2) (w 0x32562a285431927 0x183a64bc6fb0a2a 0x592208c68f0822 0x17ec1024c998266)) (q (w 0x1140b34c9b8062 0x10045944c9d82c2 0x327e52482049653 0x16942de4ca18672) (w 0x2b4656888de9947 0x329633d81fd0c01 0x5de31181770c49 0x6dc653c5a50b85))) (q (q (w 0x32ae2f186009953 0x32b631885e30bfd 0x14a258dc2c11635 0x8c45574caf9652) (w 0x1bf4596876a955f 0x178c0bb4b2d860a 0x1dc2658c6f90c62 0x2d9c659c1110236)) (q (w 0x2f8a65ac7cf08da 0x104c2254be38bc2 0x32e62868520996f 0x148265dca491935) (w 0x32bc19c4cbd87fe 0x330627c86d2997f 0x2af2555c0691555 0x167c2df4cc38272)))))) (q (q (q (q (q (w 0x15cc5024cc58ada 0xe943bd83ec998f 0x33262f186f68ef7 0x148a665c3a11719) (w 0x2732666c521005e 0xc245404ccf8106 0x52a668c33d066e 0x33560de8cd381be)) (q (w 0x174a66bc1c90295 0x10042944cd989f2 0x13fc2ec4cdb8206 0x7e419e4cdd8eaa) (w 0x138c2ea4cdf86d2 0x1642244ce18b5e 0x33960f18c0899c7 0x80a673c6ff0a89))) (q (q (w 0x23c0b14ce98532 0x24ae37f892a99d7 0x1182676c3ff0a49 0x165c3a64cef8852) (w 0x33ce1ff860699e3 0x257248cc2f71231 0x12d42a24cf586de 0x1bec2a14cf78a86)) (q (w 0x33ee1b6833699f3 0x25825f0c2f717c1 0x18f45044cfd8b2e 0x148c248852499ff) (w 0x340e1d083169a03 0xfaa682c1b70b7d 0x84c4d84d0785b2 0x10a431e89769a13)))) (q (q (q (w 0x342e3ab871092ef 0x343637c86370e19 0x14a2687c6311411 0x143429f4d118b12) (w 0x14fc02985429a27 0x345e24986869a2b 0xfaa68cc4310a81 0x345268dc3d1036e)) (q (w 0x1a8268ec6fb0a1a 0x18a4311822f0976 0x1bec3ab870c9a3f 0x348e33b86009a43) (w 0x320c37385f90e19 0x19f42054d259216 0x1d0c19b4d278cee 0x34a658085290dea))) (q (q (w 0x14345e94d2b81fe 0x34be07c896e9a5b 0x13942324d318a1a 0x34d6376874a9a67) (w 0x15962b2855d0a45 0x176269bc42d08c1 0x6bc1f445d98b1a 0x14a269dc3d11a73)) (q (w 0x34fe07f8d3d87fe 0x3b4184851501a5 0x14442914d41825e 0x3516286892a9a87) (w 0x34626a3c1bf07d9 0x21456b4d498266 0x352e14f868895af 0x180a6a6c51119d9))))) (q (q (q (q (w 0x1bb43a34d4f8bc6 0x122424685211aa3 0x286e1d28a1a9aa7 0x355616f84d90d61) (w 0x34526abc29d0d11 0x18fc3894d598a26 0x354e2458d529ab7 0x24aa6aec2db0d61)) (q (w 0x23c5524d5f8a2a 0x358e07c89609ac3 0x17126b2c0d5134d 0x116a4e1c1511386) (w 0x13943228d6787fe 0x1a6c3654d698846 0x35b60e18b5a9ad7 0x118a6b7c23b0cb5))) (q (q (w 0x70c1f44d71884a 0x1e4258845c9ae7 0x57a6bac1330a82 0x10e429f4d7780f2) (w 0x35ee07f89609af3 0x150a6bec3ff1971 0x3f40b14d7f8a26 0x1c0c09a89c49b03)) (q (w 0x361637885fe9b07 0x1bc43018ce90bfd 0x361e27c846499d3 0x5926c4c0ef1a99) (w 0x36360988d8b80f2 0x252a646c1311919 0x1c0c1ad4d8f8eaa 0x364e15786929b23)))) (q (q (q (w 0xd526cac7510e1d 0x162c2904d978dea 0x366e11483569b33 0x3676012802f02c5) (w 0x9526cfc4710b65 0xb7c1f64da18dfa 0x1bf432887129b47 0x369e2ce85d49b4b)) (q (w 0x36a637e864904a9 0x36ae0fc80ed0671 0x58a6d6c08f02c9 0x1e4c10f4d619ac2) (w 0x36c614b82029b5f 0x27da6d9c35d066d 0xfa26dac35d03f2 0x10d430b4db78742))) (q (q (w 0x185e37f85410a86 0x956381864304a9 0xcd26dcc2b90d41 0x9b26ddc1f9060e) (w 0xd4a112c22505ca 0x12421d4dbd8e02 0x36fe22d8465096e 0x3706242854d08d9)) (q (w 0xa546e1c0310405 0xabc10d4dc58bfe 0x249a6e3c60f0c26 0x178c5a54dc986ca) (w 0x1cbc24084469b97 0xce26e6c669099e 0x373e1828361020a 0x2ffe13e83b517fd))))))) (q (q (q (q (q (q (w 0x374628880f30ee5 0x13be27184ef08e9 0x4746e9c9030689 0x334e0d38cd29bab) (w 0x170a404c8090631 0x18126ebc4d7036a 0x18d46e54dd98d0a 0x24b62c4892c9b97)) (q (w 0x1e240958bdb03d9 0x376e3d0879d0ede 0x377613b827b0781 0x4ac1a380410a69) (w 0x3786250841e9bbf 0x1c4a6f1c6630bdd 0x5fc0594de58c9e 0xd844ab417f816e))) (q (q (w 0x37a626a8ca89bcf 0x25525b7c10716dd 0x6a40a549558272 0x37b60d483e89bd7) (w 0x70c61f4def874e 0xd7407d8b70987f 0x37c63318b9496e3 0x2dba57dcafb0a4d)) (q (w 0x14ca6f9c35d060a 0x8b45694df58b3a 0x37de28286e095a7 0x5426fcc6610bdd) (w 0x162c6bd4dfb80ce 0x37fe37a83389bfb 0x1d32700c50d19d9 0x313a701c6610722)))) (q (q (q (w 0x142a68fc70b1a3e 0xdb4388450b8f5e 0x1c4c3748ade9c0b 0x38262bb85c49c0f) (w 0x542595c5111655 0x12dc21b41b98372 0x1dc0ae4e0b8c4a 0x382c5a54e0d8262)) (q (w 0x383e0d889da9c17 0x3846115842d0c51 0x30da709c48d0bfd 0xd943894c378df2) (w 0xe444c14e158dfa 0x126c14f86869307 0x32061b38c809c2f 0x272270cc6ed0a4d))) (q (q (w 0x23c0af49c981aa 0x162c69a8b2e9c37 0x387625885dc9a6b 0x15f270fc39f062d) (w 0x1c045694e2188f6 0x357e0978d5e95a7 0x1b2c36984b30d45 0x19f427a86d28d97)) (q (w 0x74c27f85da9c47 0x389e2868b2e9c4b 0x16344b04e2981aa 0x352e24d8d4a9c57) (w 0x33e2596c3611659 0x1be40bb4cf98a1a 0x38b637c8cc882ef 0x2552661c7031985))))) (q (q (q (q (w 0xd8c6d249558e06 0x89631d82249b4b 0x381a6d5c3691b55 0xd8c7064e0786da) (w 0x1ed62c187b49c1b 0x325a4c4c7031311 0x6cc5ec4c97801a 0x2d560048b5497b3)) (q (w 0x252574c70115d1 0x292465f40958502 0x16c423985b4997f 0x189c372862a8b63) (w 0x189e1848daa8b6b 0x2d52315c5111849 0x11ec60c4b5580f6 0x2ae60628ab89833))) (q (q (w 0x2f52612c1e31279 0x24244b44bd581ba 0x652484c597020a 0x278a4b4c74f1c2e) (w 0xa9c1bc80bd183a 0xd1c123831b062e 0xde610982f713be 0xde41238283062d)) (q (w 0xc6a1bcc21305ee 0x92417b83790026 0xde60f185e10426 0x1eee3e787bb07e9) (w 0x1c3a6d5c1e90635 0xd1a70bc6fd06ca 0x124c3a74e2f8426 0x38ce1098b269c63)))) (q (q (q (w 0x1ba45808cbb15bd 0xdb407f87110dce 0x142408885349977 0x385a71bc4131c6b) (w 0x1ea41704e398ca2 0xa9c51d86109c77 0x17ec2054a3b8552 0x104c3074e3d8062)) (q (w 0x2e22720c5e11c7f 0x4740a64e438a0a 0x19fc1dc874e9c8b 0x86e01c821a9c8f) (w 0x14ca63bc36918ed 0x89c1354e498222 0x26b42914e4b80ee 0x48c17f83469c9b))) (q (q (w 0x394614081ee9c9f 0x327e07f8c9f15bd 0x1712729c413088d 0x16944784e558382) (w 0x198c2bb87349caf 0x396e53988f09cb3 0x16fa72ec6631841 0x27d45724e5f94e6)) (q (w 0x198c2fa4e618cc6 0x6ac0da880c9cc7 0x17b41448674836b 0x175a144c6db0be2) (w 0x16443a646759c3a 0x36ce1828db29c3b 0x2d660798b590c55 0x399602280490a81)))))) (q (q (q (q (q (w 0x17bc241866712a1 0x10a455b4e678be2 0x16a42994ab78dfe 0x1f2420f4e69822e) (w 0x13dc27584749cd7 0x45c0d7814e89d7 0x170c23d85be89ef 0x1bec3a8870c9cdb)) (q (w 0x39c626289509cdf 0x9b2739c64b1c29 0x82273ac077044e 0x1e5410e4e77955a) (w 0x1ebc3f34e798ede 0x16ca3f3ce210f5f 0x6dc1f44e7b8ab2 0x39fe51487fa9cfb))) (q (q (w 0x3a065fd82d512a1 0x1892741c63f1c29 0x3a162f182290c6a 0x3514214834d0b69) (w 0x64a743c63d15aa 0xa34366416d82da 0x1d8c3ba4e898532 0x13543584e8b80de)) (q (w 0x3a3e37c88cc9d1b 0xfa41f683cb094d 0xd1c36e86109d23 0x1c0c09b85429d27) (w 0x12447184e958a2a 0x38c60f1831a8923 0x3334010848b08b9 0x1d1a74bc3f91a02)))) (q (q (q (w 0xa740ca4e998dde 0x1f842bd4e9b853e 0x10e42a04e9d8f3e 0x9ec1df4e9f8c2e) (w 0x79c18b4ea184ee 0x3a961ae8a309d47 0x1bfc11584350c51 0x168c2cf87ce9d4f)) (q (w 0xd5411089fe9d53 0x27fe1b286fd06a2 0x2c6607d835f1631 0x14a26cdc7011b35) (w 0x1172755c40101fa 0x3ab620085290042 0x3abe37586f3071d 0x3ac617b811d0689))) (q (q (w 0x3a12759c1e30499 0x12421b4eb58e02 0x3ae63b687b69d6f 0x107a75dc06d1c89) (w 0xd5a75ec7cf0f8a 0x3140b34ebf826a 0x84c1254ec182ca 0x3b160d6814e9d87)) (q (w 0x35e2763c6fb158d 0x35e637d8d1d0a1a 0x2862764c66b12a1 0x32ec38a4ecb8426) (w 0x3b36033824a9977 0x3702767c0ff1519 0x1dc47354ed18ee2 0xd6c2068a529cd7))))) (q (q (q (q (w 0x2942769c7010c5a 0x17fa76ac3470dbe 0x18126e1c6011b86 0x48c2994ed78812) (w 0x118c27d82f29db3 0x3b6e2c685d485e7 0x3a76ec13502c9 0x2b7a063c02f018e)) (q (w 0x327a76fc30506be 0x33c264fc30506be 0x2efc5284ee18722 0x14346cc4ee3823a) (w 0x3b9e2868ccc9dcb 0xf3c4a84ee98b16 0x3bb618283529dd7 0xa1e143828b0bdd))) (q (q (w 0x25aa777c3a107cd 0xfaa778c2f905f6 0xe8418f4ef38392 0x3bde1d289509deb) (w 0x3be61e4810b06b5 0x2bda568c41315a1 0x14a257bc41b0256 0x3b841f64efb820a)) (q (w 0x7ac3c4879c9dc3 0x3bfe09488f09dfb 0xcd2780c06d09ed 0x1b41264f038dd2) (w 0x31ce1e48c729e0b 0x10e2783c7a31001 0x76c18b443980aa 0x3c2e34889509e13)))) (q (q (q (w 0x1c42786c31507d9 0x3082787c6fd06ce 0xb6c0544f1183c6 0x13542098a148153) (w 0x371c3b787949e27 0x3c5e0ed831e9e2b 0x17c278cc40b0a41 0xfb278dc1e507e6)) (q (w 0x19944a84f1d8392 0xb6c1f34f1f8cce 0x3c8e06c8c629e43 0x2e843ce4f2581c2) (w 0x3c9e2b685bc9743 0xc5a784c2f51e11 0x42c2994f2985f2 0x3cb600d87269e57))) (q (q (w 0x3cbe3b887bf07ed 0x2c92798cc430edd 0x1712799c2150836 0x30f626683f1187a) (w 0xb84031805f0f51 0x3cd627d85d48f53 0x3cde3ce82111451 0x3ce638b854d0e5d)) (q (w 0x16fc2e1856d1745 0x1c641cd87309e77 0x3cfe02984369e7b 0x3d061d282d707cd) (w 0x3b527a1c1c91b6d 0x3b5608e803b0072 0x1aaa7a2c7990f21 0x3d1e334872f08f6)))))))) (q (q (q (q (q (q (q (w 0x59a7a4cf450439 0x40c5454f4b804a 0x3d3e16c8b5a9e9b 0x1dfe3ce877f01c9) (w 0x16940948903168d 0x25b62b9896c9ea3 0x3927a9c12b1451 0x2bda072c7630efa)) (q (w 0xac4308477d8432 0x8f418b4af78556 0x2fd211ec3e713be 0x132c4a84bf580b2) (w 0x11727abcbd91eab 0x72c6834f598986 0x17408d814c9eb7 0xec020824a9ebb))) (q (q (w 0x7145b64f5f883e 0x3d8e08b814a9ec3 0x4ac3b84f65835e 0x3da620d85349ecf) (w 0x263a7b5ccb30ee2 0x12ac349498f8eaa 0x12a47af4f6d964a 0x15346174f6f8a6a)) (q (w 0x3dce38088cc9ee3 0x92412682a5043d 0x3dde02082489eeb 0x87a7bcc7190e61) (w 0xeec42b427184e2 0x84c52c4f7b9296 0x924728824a9efb 0x3dfe16f86b29ca3)))) (q (q (q (w 0xc7a7c0cf7306ad 0x3e160f18f83873e 0xc7a181c76f0605 0x116a7c3c39d03ce) (w 0x3e2e31c8f8989f2 0x25f27c6c2db0499 0x91a4bec0f706be 0xe5c7bc4f8f83de)) (q (w 0x215c4be88929ef3 0x3e46118862892fb 0x9323eec0130fb9 0x20fa7c9c0130032) (w 0x1e447ba4f9592fa 0x7741ce831e9f2f 0x92c15786ae9f33 0x73c49d46af8596))) (q (q (w 0xb4c165879c9f37 0x19dc32286069f3b 0x3ca61cd8f289f3f 0x3e861e683d30f39) (w 0x68e15582ad0345 0x104c2368797043d 0x1b6439742ad881e 0xe4478b8b3c9f47)) (q (w 0x3e6a7d2c6771296 0xec7bb4f9b8b22 0xf401b82489eef 0x36c27bbcf770a6a) (w 0x3e9e3028db18052 0x3ea60ee83a9063d 0x17fa7d5c131001d 0x18bc2ff4fad8dd6))))) (q (q (q (q (w 0x2ede0918bb69f5f 0x3eba7d8c6830405 0x42c5884faf8bc6 0x3ed61e787a09f67) (w 0x14d21eac3d512a1 0xbdc6ef4fb7881a 0x23c3298d869bbf 0x3eee60e8dc69f73)) (q (w 0xc5a7dec3a10e69 0x72c4124fbf8db2 0x353e31a8d4e9f83 0x3f0e1c9839d0f41) (w 0x2a327e2c3a71081 0x3efc3994fc7839e 0x3f2e0478b609f93 0x1a1a7e6c4150a69))) (q (q (w 0x6543a680990136 0x3f360958fcc9f9f 0x20327e8c6531981 0x6940e781d316da) (w 0xbbc329826c9fa7 0x3f5e1cb83e89fab 0x53a6a7c1f91a9d 0x4c44b2405b80b6)) (q (w 0xb94175827c92cb 0x3f6e32982691fb3 0x7b27eec11719a5 0x7e47524fdf8f0a) (w 0x3f866e588cc9d4b 0x3f3c3a6849b013d 0xcf437781f1131e 0x239463b8cdf032a)))) (q (q (q (w 0x27e1b483bb01ee 0x5442e180591eb1 0x21d46da88b291cb 0x13e432986d0931f) (w 0x337e1ce8ea298ef 0x2032751c30d1b35 0x1ac27acc1cf03a6 0xc146cd4fe38d22)) (q (w 0xf3c16783ea9fcb 0x366c3798b4a9fcf 0x8727f5c6411fd3 0x393c5db821d8556) (w 0x3fbe1148dbc9fdb 0x221a7f8c05904c9 0x2b34742498f931e 0x3fa2742c7011b96))) (q (q (w 0x19dc7d64fe98c76 0x3faa7d6cc850c8e 0x73c70d497b92f6 0x3fae23d84469c37) (w 0x189207bc0f71f8d 0x29cc45e4fc7959a 0x38e63ab8e389fe7 0x293a7faceb704d9)) (q (w 0x2347ea4ff783ea 0x283e0e58a0e9fab 0x52a682c5a51a09 0x1d546424ff9823a) (w 0x3ff6341827c9ff7 0x36ec5818a4f04f9 0x9ac13782b313ce 0x19443ab87149607)))))) (q (q (q (q (q (w 0x278651e89e09b77 0x3a51ec59d11bd 0x174a7ffc08300ee 0x11bc238848d0b6e) (w 0x2c0a800cb4d0e8e 0x1d4438a4b0383f2 0x356a802c6512007 0x106429b4d5b8df2)) (q (w 0xfec6ab50078b46 0x1b9478186030c02 0x7e432a895d168a 0x1a4410b8610a013) (w 0x3b263348ec8a017 0x23fa806c753124d 0x3ffc58148ff838a 0x181a313c6270c8e))) (q (q (w 0x3fd2581c67907f6 0xc2c47a84b71fb2 0x366e1148d9b1fd2 0x118423284af0875) (w 0x3ffe659846c9feb 0x180a807c41513d5 0x2b2c00750118dca 0x3bae1e58eeaa027)) (q (w 0x9ac80ac2b30471 0x12e422e501784de 0x406e3258712a033 0x3ee2618cc310ce5) (w 0x3ee627c8fcb1332 0x368a80eca291f41 0x13d42ee501f838a 0x408e1b78dbaa043)))) (q (q (q (w 0x249a812c12d06ad 0x79c4a8502786de 0x106c20c89eaa053 0x40b610c89e2a057) (w 0xc6418d839d03d9 0xba4171827ca05f 0x16042c78474a063 0xc9616f83248b1f)) (q (w 0xc7a7dac3cb1f69 0xd944ab5033802a 0x1d3c33087f692af 0x3ede7db8622a06b) (w 0x40de31b8643117d 0x37ea515c1c71455 0x3ea447b5039838e 0xc7c4c187eca077))) (q (q (w 0x260e324870c8fdb 0x80a81ec6970b69 0x3ec4301503f852a 0x8a41364fb18bfe) (w 0x100c1008602a083 0x410e02886288807 0x9b404781551b35 0xae456950458452)) (q (w 0x3f1e7e38628a08f 0x40f2824c0670371 0xfec4fd503d884a 0x412e34b847493f7) (w 0x1d3c826c67f04f9 0x1d2c375871f0fb2 0x2ffc37587d8a09f 0x1b22828c7010e9a))))) (q (q (q (q (w 0x6ec42550538d36 0x1c742c3874ca0ab 0x32ae3178caaa0af 0x2e405882b705e1) (w 0xade26585c28163 0x416603381c502a1 0x1d1a7fec71f1ff9 0x53a82dc6810b32)) (q (w 0x724547505d80ba 0x418617c8950a0bf 0x2da831c48d1699 0x3ff43a7506583a2) (w 0xefa7fec3b50e96 0x418c3a350678706 0x41a60e6815ca0c7 0x3ff2835c2cf1f85))) (q (q (w 0x36bc7d0506d8b22 0x41be1e88daf87a6 0x36ba785c68f1e15 0x27a4126839d0072) (w 0x78c16d83ed07d6 0x41c60ee83169b5f 0x2f1a839c4330c51 0x1bec63d4bc78056)) (q (w 0x2c661828b18a0eb 0x3f924b2c36312c9 0x19145814fe586ba 0x40f631c903c9607) (w 0x388a725c3631c95 0xd8c73a4e238eaa 0x3e6e3aa8f9a9ceb 0x1f6207bc36901ed)))) (q (q (q (w 0xa1461947d98e02 0x39a62838e689867 0x2f22767c3691d9d 0x73c04f4bc98dfe) (w 0x40268069008813f 0x28ea313c3690c4d 0x147f64a3b842e 0x366e31d8d9a9fdb)) (q (w 0x148a156c4150559 0x4142cb83370dea 0x24cc343500d8776 0x3334205874b053a) (w 0x148424987150bf2 0x1b8c2c587470dce 0x27a343c7530e22 0xdac804409f8b22))) (q (q (w 0x40263a98cfe9267 0x27aa83bc36d15a9 0x1c7c82649eb80ca 0x41361da874b0e9e) (w 0x224c41f86fd19e9 0x1a40a850799146 0x231a83ec1c520f7 0x1b2283fc8a30c92)) (q (w 0x160480050819b7e 0x1bbc1ad50838e3a 0x12dc79f50858dc6 0x3cfe75a8dcb1b36) (w 0x1a52843c07908c5 0x78418d4f079e0e 0x70c0e48826a113 0x53c02c845ea117))))))) (q (q (q (q (q (q (w 0x423e03e815ea11b 0x3432848ced5029d 0xb3c3d150938ea2 0x3714655509585ae) (w 0x10b40074dc58bc6 0x366e1b18d9aa12f 0x2dc619f8b711345 0x2f0e4f38bc304f9)) (q (w 0x3a1284cc1bb10ad 0x23c44e509b8582 0x12845fd509d9072 0x42860e48150a13f) (w 0xc6a3f6c1e30fd9 0x7a440450a385f6 0x228a7c3cf87063e 0x1d4c38650a5951e))) (q (q (w 0x42a64348861214f 0x1b4855c1af02a1 0x42be01c821ea15b 0x20fa858c71d1699) (w 0xb465750b39eca 0x17fc7d882990e82 0x3ec61ff89d10e1a 0x18bc33b8dc51b1d)) (q (w 0x42de0858b66a16b 0xb6c26a868d0d61 0x3c42ab50b99962 0x42ee34c86d08aaf) (w 0x29e485ec02d0a51 0xe4c25350bf8812 0xc641e48a86a183 0x8b413e4a8787d2)))) (q (q (q (w 0x43163aa88bca187 0x41ae1f4906b07d5 0x652863c1e11ee9 0x274204bc0970206) (w 0x2da864c5e30c66 0x101430250cb8962 0xad413e50cd8d02 0x38ee0318e3a856b)) (q (w 0x382a867c4c51969 0xfa2705c2290e02 0x28440dd8deb1df2 0x7ec53c4a11873e) (w 0x426c75a4ef98bc6 0x13ec0bf8804a137 0x14c21b82c3208e 0x372c75a8e85096e))) (q (q (w 0xbbc27f90ba82ff 0x1e82868c755209a 0x1e82869c3950746 0x259a1d4c3990752) (w 0x259e0f48dab07e6 0x19f45e986ed18f9 0x435e17c8318a1ab 0xe7418f828107d9)) (q (w 0x436e1e88eb0a1b3 0x4ac1a380410a6d 0x437e0d283e8a1bb 0x11d2870c6ed15f5) (w 0x10143148625096e 0x1c7c38e8527146a 0x18d42f186e30dda 0x14a45a7890aa1c7))))) (q (q (q (q (w 0x14ca5a7c59712de 0x162c87150e58a0a 0x9a42878c70a1cf 0x12dc15c8aff08ea) (w 0x372c75a8e851c16 0x31c631a85e30e02 0x40f44b7850f0b6d 0x3372705c58b19b2)) (q (w 0xb641264cdd83a2 0x43ae16d8eb2a1d3 0x4132876c40508e9 0x18d45a750ef845a) (w 0x43ce0e483e8a1e3 0x113422583f1201d 0x390e7218448a01f 0x2d2a70cc40b1c31))) (q (q (w 0x20144b7842d0de2 0x1d9c7cb4b4b8c82 0x43d63db83f69f2f 0x417287bc4790891) (w 0x46c624505d8236 0x78c0ee8ddaa1f3 0x1d4c6878b509bb7 0x3c36786824ca1f7)) (q (w 0x323a57acaf50a69 0x10b44014c8f87de 0x18f423184650a46 0x43f657f800e9007) (w 0x14a401286f10a22 0x1be431e88030a46 0x28861c88a209007 0x1d1a87dd09321f5)))) (q (q (q (w 0x3fdc873905b18e2 0x2d3c11485970bc6 0x21b421e852b21e2 0x31c645e814f00da) (w 0x25c7e7809b1c31 0x3e8204bc597032a 0x38661f683e905ae 0x25e0e880970722)) (q (w 0xd6c1348fc31e11 0x5fc25b8db90546 0x372c75a8e852136 0x28a411480970c6a) (w 0x17c43688250ede 0x53c02c806d00d2 0x1d7c380843d0a56 0x3540d7885718e2))) (q (q (w 0x42cc06c80e101be 0x25e46981171126 0x390a0bfc2f71bb5 0x5fc73c8ddf082a) (w 0x3540a283df062e 0x4741a380d901c2 0x3ac41e783cb05ee 0x1b402f8e78828b)) (q (w 0xd1c1e78145029e 0x47406c80e11d62 0x215c304859705ee 0x25e04b90b301be) (w 0x21b446381af1b5d 0x224c4518b4b1a7a 0x165c85980d50c12 0x2f647e183ec828b)))))) (q (q (q (q (q (w 0x5fe3b78e8b05be 0xec29a850512dd 0x3e8220ac23b02fe 0xfb41f58a29073a) (w 0x105443082db00ba 0x6bc06c80e1029e 0x37c04b8857028a 0x25e08b90b301aa)) (q (w 0x25c0a2c2f718b5 0x18ec868409791a6 0x1b4034886d104a 0x215c2cb84f7082b) (w 0x2d2e85980df012e 0x2014826822f1c15 0x22f45a585971146 0x37c06a852b10ae))) (q (q (w 0x25e04b90c52166 0x30ba5a5c2db1e19 0x170c736803b0942 0x23ac7348e0f029e) (w 0x14ac53981170362 0x42cc070872518e3 0x7245a54097812e 0x29cc2e14b4b80da)) (q (w 0x1c9463888bc9b5f 0x35404b90fb01c2 0x436c4434097a166 0x376e04b88809b97) (w 0x2d9a6efc5070a65 0xc5a705ca29024e 0x3b62721c0e50032 0x1b7c18b4e858a12)))) (q (q (q (w 0x376e6ed883e9d6b 0x254276cc2db1ad9 0xf247e94f098aea 0xd8c03b896502ca) (w 0x26844ad4fcf8262 0x6a41f483c9001e 0x354380831905ea 0x215c1cf80fd01de)) (q (w 0xf246f6495b81f2 0x426e118835b1fa7 0x3a4adc95b1bb5 0x73c1b18ccf1c1a) (w 0x43b425d85d4a167 0x113432f862d0986 0x57c02c8aff0092 0x10f438081310462))) (q (q (w 0x23f2868c52907de 0x43445bd402b8056 0x73c01590b30de2 0x148c288850f10ae) (w 0x36f2873c58b0a52 0x3f4e11483631fa6 0x57c085834d15e9 0x203a57ac70102ce)) (q (w 0x219a878c2db05be 0x74c5ad90f1161e 0x197c57a50ff834a 0x43440078409004a) (w 0x143c282852921fe 0x1bc4288839f1fa6 0x148c873843d0dea 0x4b47514af58b16))))) (q (q (q (q (w 0xc2c52f4ea386c6 0x42141ad874b0e8e 0x376c57a88bc94bf 0x42cc42b4af592b6) (w 0x11d2842cb2f0a22 0x8c43168057097e 0x3c03c842d07f2 0xed202bc701108e)) (q (w 0x3874118862d0d3a 0x12432f85f921da 0x73c3808d7715fe 0x15c0e7815f001e) (w 0x144437886ed1906 0x211a02bcb2f0a1e 0x15c7558025130a 0x228a02bcc830b16))) (q (q (w 0x197e098800f1d56 0x14442c5908500ae 0x256c6ed8af5165e 0x1c0484d800e80af) (w 0x35de1cf85110dea 0x35dc01290ff02bd 0x162c6ed865f1fa6 0x2cbc28886f51906)) (q (w 0x2bd44ad8057073e 0x2d4a02bc881117a 0x2dac1f4465f955a 0x2dac487889292b7) (w 0x15e440805715eb 0x2d4e24484b308e9 0x11d25edc12b17b5 0x177433a87b509ea)))) (q (q (q (w 0x1d542c58fb91aef 0xfb41c8904e9c3b 0x38740d29045058e 0x1d542c5863b06c6) (w 0x24ec6bb4e1d8e02 0x20926bbc7550b16 0x73c42b886d1e9e 0x38746bb81a503a6)) (q (w 0x15e02b8ddb0a56 0x2bd27a7c3910ff9 0x3545c4405780ae 0xc7a5c4c7ed0ffa) (w 0x27260f187fd1392 0x22f27dcc0e30edd 0x366202bc88100ae 0x354c3768fd38816))) (q (q (w 0x56431885dd2002 0x162c3a9900901fa 0x1be487d8687214e 0xac4d05045a126) (w 0x155c29481610aca 0x5920c8c0f90322 0xdbc6ad45659782 0x15c82288bc9783)) (q (w 0x25a202bcddb0a56 0x2d3a4b4c0f90b2e 0xbdc4e54b4f81f2 0x19146c28ceca09f) (w 0x300a6c2c67707fe 0x1482842c31f05f6 0x42ce2c1909b8a1e 0x30a2868c0df1ff1)))))))))) (q (q (q (q (q (q (w 0x18bc6e250e787de 0x14145f34dc58cee 0x2f9e48185330632 0x1b3a87fc6db0a61) (w 0x3fe2880c82509da 0x1b6c57d5103837a 0x1a345d74afb8a0a 0x441e3408474a20b)) (q (w 0x1d1c6668c5d0a41 0x442e327870ca213 0x4422802c36f2009 0x43b2884c6e30dce) (w 0x3eb66428fad0e3a 0x32ea886c6df1621 0xfbc3fb4cbb86da 0x443e37686610a4e))) (q (q (w 0x31f2888c74b0e9e 0x272c37686dd1bf2 0x2e260f1858b1712 0xe4457c910f0e95) (w 0x162c3f680d51712 0x149c06a8fa49713 0x21b45c488c69bf3 0x443e780889e9f4b)) (q (w 0x20fc41281d31aed 0xfbc224806d00d6 0x233445184131bf2 0x32f485a888110da) (w 0x42d62c58c850dda 0x295a889c0d51ec5 0x162c49d8b2f034a 0xb641e883e4a22b)))) (q (q (q (w 0x6940e98391104a 0x20fc07f8d771a6a 0xc456f511790da 0x224c1af8c9f2233) (w 0x3fc48f8c830dea 0x447641f911b8b16 0xd7c64f91191905 0x445288cc0ff060a)) (q (w 0x1b44518cbf0dea 0x6ec0a580d5029e 0x4741bb886d10ae 0x4fc2c58909067e) (w 0x167466c88a2a23f 0x45c0a7853300da 0x3d92890c58b0a0a 0x4484597912381aa))) (q (q (w 0x242443688570376 0x32fc5d98338a243 0x242c64186f50cfa 0x233265fc58b165e) (w 0x1a6c364862f11da 0x149c1f790ed09d2 0x2e4c3768cbd1146 0x228c5e181bb00da)) (q (w 0x391c7bd886d107e 0x32f448f871d0cee 0x23b62c58c850dda 0x3fdc7ec8d6b04f9) (w 0x191c33b86eb0e3e 0x242c33e84748c8f 0x1fc44404d6b8f6a 0x16dc27a85d2a24b))))) (q (q (q (q (w 0x1ed62c587b508ea 0x224c70e8e4b0875 0x3f2c755899b0412 0x20fc3da84f90ca6) (w 0x1ed62c5852b224a 0x23324cdc06909ed 0x215c29b84150826 0x16747ee811709ee)) (q (w 0x33744cd8824882b 0x10542b48385077e 0x143c63e874b0cfe 0x19fe440858b0e3a) (w 0x18ec3468e411199 0x3f644cdce230d9e 0x19f427a8c7d0e3e 0x231c451867f08ea))) (q (q (w 0x148a33fc7b50b16 0x392e2c5850f2226 0x3f662c580ff1ad5 0x1b742f08e79068d) (w 0x3b5429383ef0bda 0x53c06a80dd01ae 0x542889c11d0296 0x149c06a83331fe2)) (q (w 0x37cc1ae82210816 0x1d2c33091131126 0x11c438e850f18fa 0xb94151858b0476) (w 0x31f6463890910ae 0x11d433e84f51335 0x3f6441f81bb18fa 0x242446388a310ae)))) (q (q (q (w 0x162c7238bc305ca 0x31f6891883e9337 0x11d4287891f0a46 0xb944cd86531c46) (w 0x266e2c58e471786 0xabc34987930ff5 0x104c7208b271b8e 0x224c70e88cd0bc2)) (q (w 0xe7c5f38129024e 0x231c45188810b3a 0x35dc0e785d310ae 0x162c11d86a50a56) (w 0x3b8a5f3c4e9093e 0x33744124e1d8826 0x3f7427b885700d2 0x162c4518881082a))) (q (q (w 0x102a20acbe7107e 0xda464186f516de 0x2f9e2c5891f01fe 0x32cc7b5855316cd) (w 0x1fe440087fb0f5a 0x24741f983f10d26 0x178420985ed1c6e 0x231c451883f119a)) (q (w 0x1b3c36886610c76 0x2f0c15182e50d36 0x391c274849f0d4a 0x11bc2c5841517ce) (w 0xa4c1da81d4882b 0x31dc7e582e505de 0x24ec66c84bb096a 0x3f4a149c58b082a)))))) (q (q (q (q (w 0x3eb21dac58b199a 0x84c53844158c8e 0x84c2098a708aa7 0x8bc219862c8c8f) (w 0x314084422f8d3a 0x2a260dd8a888867 0xed25f3c11d029d 0x1bb46cc4c778dda)) (q (w 0x2be43a58c5d19bb 0x3eb619781071ed7 0x21627e9cf1110d9 0x21c27e9cfd31c66) (w 0x3f4e7e9885d1e22 0x19847e987f110f1 0xdc46bb81591216 0x424c343858b067e))) (q (q (w 0x3c3c5c4885a9fa7 0x242c6478c829fe3 0x323e2f091230b16 0x424c6478b8910c9) (w 0x13a451e85d290cb 0x162c5978d6b0a0a 0x9425e80b2947b 0x31745e385d303aa)) (q (w 0x320c27486750d7e 0x1afe2c58d6b1216 0x1afa647c58b1f59 0x1fc444446bf9c8e) (w 0x2e4c51e4d6b9e1e 0x35ac41a81af00da 0x4424386903710ee 0x1afa51ec8990b16)))) (q (q (q (w 0x28f44848cbb191e 0x1a1c2c591090e1a 0x354c63b4a3d90c6 0x429a5c9c58b20c6) (w 0x34945974d538dc6 0x2cd48594d258b16 0x17e466e4b358e3a 0x33762c58af90e96)) (q (w 0x43b48838d511b31 0x33746a94d518b16 0x2d1a66ec58b0e96 0x35ae0948d53a21a) (w 0x1dba7d6ce471785 0xbec00d84a71eee 0x1ff418f86df05f2 0x444281bc1e31396))) (q (q (w 0xe441cf88570b2e 0x21b461289cb01aa 0x130c654506385ee 0x308434686610d92) (w 0x21b445181e31c82 0xe7c81b8b5aa20f 0x196c883510d8386 0x18b2883c7070c12)) (q (w 0x32a4206843f017e 0x1a642958a730a62 0x165c8778afb209a 0x376c380885701f2) (w 0x228c44981e3221a 0x441c187886d119a 0x2fe46388bd20c6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8412530502476195242009),(19,66800826099900788803485832),(21,544759511011474145549174849669),(43,1139537711398125655),(45,144128933447737351),(72,138555311235258),(74,68726255132717),(75,9335092916379678318617),(79,9335065910730336477337),(84,508963386433019940),(85,115461875736723),(88,594274089346039146732810502280),(95,42540427911503047777852568262333358133),(97,120960708944029),(99,108312298430598),(114,1033125766064871882756),(123,8301940156211544694937),(162,3691421721),(182,544759510679549845812714553484),(186,37782953708079925550268453),(187,9187550532977523703905),(189,136901614051380),(191,2292090564598038846210442482728964),(194,138551150149788),(196,1035950524204638342),(197,68723637747741),(198,68723167985693),(200,626464157735285758365845921945),(208,1153060609605869629),(209,423364206113587226),(218,85771571437601),(220,130618134431408136),(235,33853944789827131569438764),(269,10846928735012546469897),(270,10847144917140509089798),(274,8892371076208741654664),(279,9076838540037728886919),(286,2287666511357753573417),(290,328785314934104086),(295,7674552683927042113669),(298,9187564042126064279705),(312,10847144912193042309126),(314,220455974060076),(323,55531914371117),(324,110016824881920224040419396),(328,563012083211083824),(329,633901773564562913995647164503),(336,626470504595802700874704461969),(342,222855504012178968679329153063),(346,105015844151468),(347,436900846203306001),(377,4868352777064123154445460496023688),(385,17531416866987303042596868),(400,454892702174330888),(402,62129655521297),(417,56628540227631),(424,855785096552431766),(428,9076626847213997441172),(444,463926290647785513),(445,454889953395154949),(453,1108009767241474203),(454,563017031214342189),(468,1819487788119474205),(471,14765670469),(474,9335079445721226248392),(481,1153058409375260853),(483,328789163828887577),(490,27203708975712865108738092),(491,1564854),(493,1157548812446998676),(513,8560320698774204096645),(520,508963389319012425),(522,77380587638373577205186729),(528,563009333827764284),(537,6641530511650326749316),(540,1035941177416278183),(565,436892599463755784),(566,224306412503116),(575,1121531562716111001),(584,1153060606586691772),(595,222105241526313),(598,463924644199129120),(629,123709689569425),(631,123709689569481),(635,5838675976),(645,3320801288470640820242),(672,122060220711062),(675,1013428127551529110),(681,3800421130838347161625),(683,16979828883),(690,55616491349509738674331684),(711,139103322218702),(728,15034212566),(730,1071984270166769830),(733,508963389318750249),(748,9445746397715199426717),(756,436889300592893960),(779,1040453574142902404),(783,75264709141079201391853767),(787,9335137994713458876569),(789,125357748822163),(803,3800421132487614603289),(815,131954214576272),(826,1153045214430617760),(831,42540427911503047814773095603662823511),(835,139104932864184),(855,4169450593401734242312),(860,563012082606932009),(863,2854839791214963490868506493392618741717729428),(869,77380144848956866029813934),(909,1801508028924248122),(915,1918587497101152796676),(924,118210990350469),(932,108308808376356),(945,213856219611140),(946,436900847075696665),(947,216055242866692),(948,76473708490929757775700120),(949,1121500773102297238),(950,213858904293420),(951,222652312633348),(952,224851335888900),(953,7748447747163028619411),(956,3252489),(957,68725651120160),(958,56630687752199),(959,143614948827469272595363414020),(960,122602056712224),(961,3318037),(963,3219749),(964,3252517),(966,3350821),(967,3186983),(969,3252519),(971,3350823),(972,216057927548972),(973,14646976032994075500562),(974,217707194990636),(975,213861052039244),(976,222105241501740),(977,224854020571180),(980,18610672678221916912980718385530798089),(981,3350833),(982,216060075294796),(983,191870819483724),(984,5030503101870477696321527396769800),(985,37478951172067865758367772),(986,42540427911503047814773084607807676440),(988,8389091360),(989,3320765255824928448516),(990,3318085),(992,3187015),(994,3252551),(995,3318087),(997,222657145061452),(998,3187055),(999,217709342736460),(1000,3219805),(1001,247720521641435143),(1002,3318097),(1004,8892375605650314944687),(1006,22542538678277),(1007,828761849185288349),(1009,569517405582540486678446145689),(1011,37480131907819716311875612),(1012,4422080338314117699579800034803847),(1014,77380587498685011130130452),(1016,5838921781),(1019,486444289657053225),(1022,454900949786730537),(1025,9187519001181518635156),(1026,1139534414272954502),(1027,138548934582325),(1028,18135842856281024290144260),(1074,42540427931314017452081736328958877721),(1133,4026982432),(1134,4026982429),(1135,463922444504809545),(1136,463924093772251215),(1137,76473782579684608089497653),(1138,497711744852354372390789259284),(1139,110511187443849),(1140,108313439240333),(1141,53332152991769),(1142,633901773564567417593529696343),(1143,463909248217432086),(1144,463922444504735766),(1145,1153058409375146137),(1146,1071984270166614182),(1147,18135842856281025699545094),(1148,1044961021591625864),(1149,102265387180181),(1150,66498963579883003948712076),(1151,40133852315665),(1152,67624126308374),(1153,51682885394454),(1154,86321663099012),(1155,12214304816),(1156,140754468380829),(1157,1153060608667254932),(1158,34088551882774),(1159,47832917008437),(1160,4161142809),(1161,6936791021115222950025),(1162,115462211010693),(1163,115462211281029),(1164,30240126771225),(1165,1153060609405583580),(1166,60480052568134),(1167,120960373399705),(1168,9445854491801495732348),(1169,1153058406153453640),(1170,64987179143083960426365063),(1171,1153058407294894249),(1172,8707894651363880632489),(1173,1040449725517078678),(1174,123709152665801),(1175,1153058407294869673),(1176,1153060607929073872),(1177,9187509996730573037737),(1178,84122639171612),(1179,1112492474403037332),(1180,120960038019220),(1181,9445818456959310438560),(1182,30240126828564),(1183,1139548159443697773),(1184,16712130646),(1185,900804048113434676),(1186,1004356049392238624),(1187,819739254820618292),(1188,136902688039081),(1189,9445872508951536042172),(1190,10268876852),(1191,1080948033208582196),(1192,3320765255823988736044),(1193,140754200223928),(1194,7932928714643804070023),(1195,140754199961769),(1196,103366442524819),(1197,12214304800),(1198,1121531560635859113),(1199,968384434159108228),(1200,14765711508),(1201,70125040170545079710187655),(1202,855784545856987271),(1203,454903698095767557),(1204,633901773527669405504108732569),(1205,31131979875570177766735876),(1206,563003284902903825),(1207,139102315061396),(1208,14832746653),(1209,833250047327371304),(1210,6825997952930667626524),(1211,9187518998432538239112),(1212,105015844151461),(1213,69822882502625414171771012),(1214,1139510221795147804),(1215,7010591510958125162646),(1216,8117450201325408387220),(1217,1153058410315161801),(1218,8301741982433502462088),(1219,136901614051368),(1220,7932991765588678590617),(1221,9445872500154973159629),(1222,8523301086745796616327),(1223,67706081564503874487107636),(1224,131407076188334),(1225,77380144857964063808397509),(1226,119860861976724),(1227,122609641046164),(1228,9445746390018014355616),(1229,5192923329040899391451792621772887),(1230,118207768879236),(1231,7932928714643804045462),(1232,100615582834820),(1233,84122774044726),(1234,98409981984790),(1235,32989040254996),(1236,130306960736462),(1237,454896551270359060),(1238,12147925126),(1239,9076816019291618558130),(1240,3691421734),(1241,112713432014996),(1242,68725651243059),(1243,636377351301034339092345258160),(1244,563000534983155732),(1245,84122639843460),(1246,10268876934),(1247,9298280544712867446968),(1248,11879587900),(1249,574464933982412659306904363028),(1250,135254830145686),(1251,1121498015665127448),(1252,990847447385677865),(1253,454896551270432809),(1254,6789122481387425824901),(1255,77682819070750988749389972),(1256,1044961022799585444),(1257,14161658060),(1258,508960090515644448),(1259,83023128215684),(1260,1085493419378811016),(1261,53332488675360),(1262,436900846203641888),(1263,34088551882790),(1264,4612194984565687418948),(1265,2140029502323630850052),(1266,76171182117838041390874820),(1267,139100905971886),(1268,508962286787174438),(1269,222852783929084819268595425286),(1270,76171182117838041390874757),(1271,135804451463325),(1272,508960089106333764),(1273,32989040255012),(1274,67627213692964),(1275,828762948898160788),(1276,62129655382057),(1277,9335097462319832735945),(1278,828761849185075261),(1279,9187334333253415149718),(1280,9335160511064878760114),(1281,8855464076159572877366),(1282,508960090381426720),(1283,633901471333153050184327495884),(1284,140754200363239),(1285,14430011540),(1286,68723033899040),(1287,53332488560657),(1288,74355690162257349088321556),(1289,4169401049959085973529),(1290,360328107062009881),(1291,423386198426705945),(1292,30240126844950),(1293,68727664943149),(1294,436896997510029337),(1295,11878760480),(1296,77380144857964063808266272),(1297,391853302507372569),(1298,563012079385387040),(1299,436900845800595473),(1300,218254266122244),(1301,436871705521209361),(1302,328801260268757017),(1303,563017029805252677),(1304,846777897297813668),(1305,53332622934041),(1306,1040433780048076967),(1307,1121496924677243028),(1308,436899746758729745),(1309,56628540219439),(1310,42540427931314017563018960381238083671),(1311,103915996954781),(1312,563012082607030325),(1313,141303955292272),(1314,1121499673590669445),(1315,68723033915412),(1316,828761849185280148),(1317,1121499673590669476),(1318,756683907134595081),(1319,9335097462319832473764),(1320,391858252256043033),(1321,83019436843078),(1322,247715573369208839),(1323,81915763957782),(1324,5838921766),(1325,1135011022027194523),(1326,15101304860),(1327,42540427923880029064611990147150610582),(1328,238708374114467845),(1329,328780366661976069),(1330,14093623317),(1331,16980353230),(1332,1121531562716225717),(1333,508960090515644441),(1334,72542928378963724721266713),(1335,562979093835128857),(1336,391851654179504153),(1337,14362091615),(1338,4612100382582011830297),(1339,563003283292266521),(1340,1044961022799282309),(1341,9298280544712867512544),(1342,47833453846550),(1343,562980193548083225),(1344,108312969494662),(1345,72542928378932934704570390),(1346,238708374114582547),(1347,609122116668293272103112933396),(1348,29139004497928),(1349,125908846542981),(1350,7416419872882147139732),(1351,328785314934104084),(1352,62126433837088),(1353,3726571094801937383449),(1354,1126035161940942995),(1355,32988100558865),(1356,67623992074260),(1357,51682885550135),(1358,1121531562716209305),(1359,32988570296345),(1360,68722698199065),(1361,59380406312996),(1362,68915560935102388437680265),(1363,60480052420678),(1364,495452589698629654),(1365,508946894765105169),(1366,1564845),(1367,9187519006128649724039),(1368,117657945956485),(1369,1135012122142802076),(1370,9076811512392852299974),(1371,1040455223679312073),(1372,1108003719121903763),(1373,118210789040275),(1374,135254360244374),(1375,118209782145156),(1376,680061137596874760),(1377,60480052568102),(1378,563005484933161020),(1379,1121531562515046584),(1380,9076798001593969074199),(1381,9076694401758298259591),(1382,131957435981998),(1383,66497856833789775383339156),(1384,463922444504735782),(1385,8781695141208258961583),(1386,136904701452472),(1387,8892362091551219982469),(1388,69521019982603231002017926),(1389,828754151395762311),(1390,6789217068524942598277),(1391,828761849185206425),(1392,9445818456958974943392),(1393,7416419867934143488133),(1394,563017031214735420),(1395,9076870067985174544455),(1396,576949881706115761722038304918),(1397,828750302635278469),(1398,136904701681848),(1399,846777897163571353),(1400,508946894630821896),(1401,508946894631018513),(1402,12214526005),(1403,56631426015279),(1404,1153060608667295932),(1405,990873288660639780),(1406,8855401035659521876039),(1407,9076843046387410083975),(1408,115461875736729),(1409,1085493418036633764),(1410,118210654806169),(1411,1013430327111630998),(1412,8892371100950437871782),(1413,8449626707038779580580),(1414,8523224525002509566087),(1415,131951059410985),(1416,463918595878494230),(1417,131957436063918),(1418,1135011021691650204),(1419,828761849185075237),(1420,1031424932129742981),(1421,9076874545743393079471),(1422,77681785940469776760602760),(1423,76473819184913246393303190),(1424,508966136420106257),(1425,66497856797758229383905413),(1426,56631627399206),(1427,463926292795432998),(1428,905331838540906661),(1429,905324692319305875),(1430,1121500773102297223),(1431,139103322128532),(1432,8892375604550803497161),(1433,9076870068535266418886),(1434,9445872504553489531099),(1435,1135007172124975158),(1436,1135033560404377661),(1437,1135017067729715261),(1438,77380587570812985120686244),(1439,125355601207437),(1440,140754200363223),(1441,136904768676024),(1442,1121528813467541688),(1443,5838921778),(1444,8560329705973257527462),(1445,34155733401255486446313493),(1446,77380587633869427754893516),(1447,9445872508401712603289),(1448,9445872508401713160340),(1449,131406270963909),(1450,69823878703367138647023751),(1451,828761848245551251),(1452,900821092691943571),(1453,29140279623709),(1454,563012082606874641),(1455,8892267502764704473224),(1456,8892344063958369771656),(1457,250093509938992619872183500836),(1458,14647106647829904506884),(1459,14647138180724011745284),(1460,222657480679500),(1461,1491007),(1462,62126567981073),(1463,828761849185247365),(1464,824258248953766039),(1465,98966516506685),(1466,824251651749724292),(1467,63777626210742464689619076),(1468,9445818456959444811983),(1469,14161068164),(1470,990891434092576900),(1471,109963377180735),(1472,8389058589),(1473,3691421725),(1474,508929300297359377),(1475,1153060608666992797),(1476,77380587593328776247156777),(1477,4612194978515151822873),(1478,4612194980714644938793),(1479,508960090381426713),(1480,12683968544),(1481,77380587588826834210005192),(1482,563009333827960868),(1483,508960089106317320),(1484,508960090381459488),(1485,1080994217999302821),(1486,633901773084911518939671339176),(1487,7674638256168252833801),(1488,17531453733450004876681220),(1489,1837530776884428881),(1490,626470203840285498541820240044),(1491,680083678659084313),(1492,508967237811044429),(1493,1130538760830238870),(1494,144131132672245765),(1495,495452590638030889),(1496,53332488708128),(1497,1026932878649893029),(1498,436889300592959505),(1499,47832917008403),(1500,34088551653395),(1501,120960373399709),(1502,360328106927792153),(1503,45633893752854),(1504,136904701190297),(1505,9445872497403442348204),(1506,1918587496001439842308),(1507,108313439338637),(1508,70126220933327874010955926),(1509,990910128676315293),(1510,139102315258013),(1511,118207567093831),(1512,7674777890300112208007),(1513,139102315454665),(1514,1823973793681547270),(1515,34155881006742070077235208),(1516,385041),(1517,391843407506776071),(1518,30239724216352),(1519,125351574126628),(1520,34088551882777),(1521,563012082741321796),(1522,68725651243067),(1523,391843406298685448),(1524,564567156582745544208336289949),(1525,74960337607122626161082516),(1526,97925795618181276076548105),(1527,118210788319255),(1528,68723436609568),(1529,968389382095954055),(1530,108311089848390),(1531,37480832969667857997201457),(1532,486444287844851717),(1533,33853243727977340482420752),(1534,127008492937417),(1535,9335115471767049961629),(1536,2804229396311381688324),(1537,2804229396311583113222),(1538,16846127300),(1539,56629546868774),(1540,56631627382820),(1541,139103053758670),(1542,463901000940683272),(1543,900782054391398432),(1544,30239858483222),(1545,132505782591689),(1546,68727664812061),(1547,8389361723),(1548,68726255394893),(1549,29319956358351318570876972),(1550,56631425687559),(1551,56631627227183),(1552,59380540940324),(1553,1026936177184374916),(1554,454893802491289620),(1555,1459210814321369092),(1556,59380540940356),(1557,55531578957860),(1558,75264044846599172884177064),(1559,2515249074903823188992562502352900),(1560,33853944789819433645621292),(1561,37480832969660160073408558),(1562,75264044833085625088704680),(1563,136905372786872),(1564,121502545199136),(1565,1080973868242026528),(1566,3726683708984293662752),(1567,68725987065885),(1568,14429167637),(1569,56631627014151),(1570,120960709066900),(1571,981902929958609095),(1572,328780366661992455),(1573,68722698330144),(1574,8560226109437932347527),(1575,609136625549358428175966994566),(1576,8892375589155761168519),(1577,279253416621113366),(1578,463926291117498400),(1579,563005485335814217),(1580,3691397142),(1581,3691397145),(1582,1067478469435760772),(1583,12027664488512367419431),(1584,91882494582086001410482192),(1585,2089231806845254059076751080964100),(1586,56631426162767),(1587,110620845029337372616409126),(1588,1765472634030112814),(1589,53331683303456),(1590,68725651431484),(1591,68727664902197),(1592,4575229427274257440772),(1593,828762947890700311),(1594,4219246330294658346999938901147780),(1595,9335183030162929844424),(1596,828750302635163781),(1597,1139547611433017528),(1598,10201768023),(1599,74355800923858062894547094),(1600,1139547610023387289),(1601,139103322013844),(1602,9445872513900143747292),(1603,5192923331761425261500518847054021),(1604,6789217058628868055173),(1605,563012082606833717),(1606,74355727132375417971966087),(1607,633901773084934043534945067157),(1608,905307647540011140),(1609,1035950523265114246),(1610,74357424376962982666748038),(1611,9187514494832574906515),(1612,7932928701997742358663),(1613,1049447026616762533),(1614,828750302635262087),(1615,8412539555860442194052),(1616,68915560935102388437680260),(1617,53332488675408),(1618,8892375604550803300525),(1619,53332153073696),(1620,6510272592),(1621,1085497268072390820),(1622,1121526065091354820),(1623,8117472710526579810452),(1624,1121527164602982497),(1625,1842020078028251140),(1626,232759931426677612220204130308),(1627,463918595744276488),(1628,14765711556),(1629,1153058405952585881),(1630,125908847050953),(1631,5192923329040899391439697993859220),(1632,77380144848956865694474416),(1633,118210789040263),(1634,563003285842878496),(1635,4612194978516762697760),(1636,9224480049372071608498),(1637,563012082606710825),(1638,14765670533),(1639,6789163015433608175749),(1640,7268863942938726662278),(1641,29139004497942),(1642,436878302859436054),(1643,53327991848980),(1644,9445818456959444811977),(1645,120959769223301),(1646,9445872513349582594236),(1647,55528894382125),(1648,8302025743298712903840),(1649,75321446023236),(1650,463926291520200745),(1651,1040449725517054102),(1652,70126147096801536703266948),(1653,7416419872881677353108),(1654,125908175888532),(1655,8560329699926145007752),(1656,1139548160517439645),(1657,1062977070777835684),(1658,1121531560635736217),(1659,1108003719927685270),(1660,136904097587350),(1661,9187325324955051303060),(1662,139102650605716),(1663,140754200355017),(1664,14094540948),(1665,68723033915428),(1666,6510313559),(1667,34087612186641),(1668,56628540252201),(1669,1121531563320549560),(1670,140754200436967),(1671,140754200355045),(1672,123708817047700),(1673,135254830145734),(1674,1108007568553951367),(1675,1080994217999245484),(1676,999917328668999815),(1677,6510010416),(1678,136904097587335),(1679,349851650406160589487866149735316871102632),(1680,1121528813937500375),(1681,9335137996365948010660),(1682,9445872513349582594196),(1683,9335137999112780685444),(1684,77682818845547915690320020),(1685,9482765972356923302041),(1686,139102650998985),(1687,139102315061401),(1688,139102650605721),(1689,8892375592454497796232),(1690,1153060607928795284),(1691,8560329692229227577479),(1692,4161241113),(1693,4026982425),(1694,125908846977172),(1695,1031445274437263513),(1696,968373436022988947),(1697,14765162643),(1698,127008023060630),(1699,32988570296337),(1700,999917328669024391),(1701,138554573168781),(1702,125907571474579),(1703,1040457421158785193),(1704,9445872502354197823694),(1705,463918595274366998),(1706,62129789542417),(1707,1135039063399170237),(1708,1108007568822427783),(1709,136904701313193),(1710,62129789599785),(1711,1040449724912705683),(1712,564561413225786108994502443156),(1713,120960708747417),(1714,81917643251765),(1715,1044961021591625926),(1716,1085493418707771593),(1717,56630687899703),(1718,53329871110173),(1719,9150634525732254580777),(1720,8560329696078257004680),(1721,53330475188253),(1722,64987400661665223802036359),(1723,139104395993248),(1724,9187514498681872695496),(1725,120960708944025),(1726,125908847091913),(1727,1108007568822427798),(1728,828746454143139973),(1729,122060220588185),(1730,1139543212245459092),(1731,8892375602350102446216),(1732,125907571515539),(1733,7416419867933875028103),(1734,7416419880578728534151),(1735,9335137994716412084412),(1736,7932955736241568268438),(1737,1648379043718479911),(1738,9335174032860353724600),(1739,9076748448252428738710),(1740,139103322128580),(1741,596756922297743321426035941526),(1742,887310291930628229),(1743,123160269275341),(1744,136904768413849),(1745,62126433763345),(1746,1121528810648707225),(1747,1013430876397371487),(1748,1121522214787014809),(1749,454892702778163205),(1750,7416419872882147139734),(1751,117654254387232),(1752,98967322140813),(1753,846777347407683732),(1754,1031424932129874068),(1755,68723637919776),(1756,131957436039345),(1757,1121528813467402409),(1758,8523251547150365376678),(1759,72241878047169870420320452),(1760,1837528577726980174),(1761,71335183677961894102401192),(1762,76473450461726243993059496),(1763,88859848212345678522023942),(1764,1153058407294886057),(1765,8264961052936457592857),(1766,4612235519709502054470),(1767,1121496924677243037),(1768,99516138307731),(1769,423386197889835030),(1770,423386197889835033),(1771,53332622778385),(1772,8449626711987856973988),(1773,1139537711398584407),(1774,138551150149807),(1775,51683154124822),(1776,12027736547755672788998),(1777,563012082607079460),(1778,1121531563320352952),(1779,140754199961781),(1780,62128917241929),(1781,15944596504596),(1782,4161241117),(1783,8389115933),(1784,563012082607030308),(1785,100617462030469),(1786,122601385639958),(1787,116006664814642),(1788,633901773564567414846697013301),(1789,184665178586120209),(1790,1139534415212748953),(1791,950360688592978068),(1792,125908511432852),(1793,1139548159443050557),(1794,1153058410314768537),(1795,1121523862712123545),(1796,563003285104230429),(1797,14647138180724011712516),(1798,6752269527285920596103),(1799,53332488675353),(1800,74357498236005667703169159),(1801,8560320698774741164228),(1802,136904768413865),(1803,1153058409375260841),(1804,217710886092832),(1805,68009493705635181274251412),(1806,3800421132488084480025),(1807,29140413874205),(1808,12839492372788973019164),(1809,9335137996365679403184),(1810,9445818456959444263057),(1811,139103322169492),(1812,139103322169365),(1813,123709487816852),(1814,9224493560170953719986),(1815,463901001544704022),(1816,454892702778335252),(1817,3800484190580187258921),(1818,47833453633555),(1819,463918595274121235),(1820,1121528813467394217),(1821,152458630579993943351138045014268297945094),(1822,1049450876786745509),(1823,495452590436966473),(1824,495452590638293065),(1825,148568824826156048180530266118),(1826,391843405828882440),(1827,9445872508950931742893),(1828,423386199231766547),(1829,9335065931615553454105),(1830,120960373399686),(1831,47832447107091),(1832,88255274414892394825711620),(1833,463918595744276548),(1834,436899746758762513),(1835,463924093772177430),(1836,4612194980717128024093),(1837,7895670387641460269078),(1838,563012082741321764),(1839,117654254485536),(1840,563012082606768164),(1841,563012082606833700),(1842,122060220211335),(1843,279804977871408416812245041188),(1844,6107619353),(1845,30830486416546749686530052),(1846,53332622811168),(1847,1139547611097530583),(1848,240187571441019956135555612716),(1849,136904567087273),(1850,8560113505701406646407),(1851,1026925730481873028),(1852,30829305680793252013326340),(1853,123160269398222),(1854,6510067772),(1855,201761591705604),(1856,2271852729299684337516471455719470),(1857,136904701305001),(1858,51682885427219),(1859,9187550532426693943479),(1860,8892402627796626940069),(1861,21762140573662811898560516),(1862,508967237542551600),(1863,16712130662),(1864,1819487238497837088),(1865,495452587550883862),(1866,122060220588179),(1867,945868635180155013),(1868,1153060608667254963),(1869,8744747577974843482260),(1870,3542193746400837730332),(1871,67103316016415098771914884),(1872,103915929854108),(1873,1040432130579177619),(1874,1031427681043259561),(1875,8560329705974398263431),(1876,1783478785128718412),(1877,120959769190533),(1878,990906280721301637),(1879,1022421581635739802),(1880,391847256133115929),(1881,454892702644117512),(1882,45633759518756),(1883,963883583378350217),(1884,178674532204588),(1885,3210062261837581459476),(1886,30830929165428868883472390),(1887,74356870835014338048475289),(1888,828750302635253896),(1889,463901001410486280),(1890,13745371881480),(1891,1121522215726686392),(1892,37783101318059662709833774),(1893,463901001746030614),(1894,216195324652494865),(1895,905323042246492313),(1896,32946733884750297332498436),(1897,4827785482278566801817606686490711),(1898,391843405828792327),(1899,1062975421308764293),(1900,508960087763918877),(1901,1013431975908999325),(1902,7932928714642595979400),(1903,100617461989529),(1904,9335178530956784304160),(1905,391851654649405465),(1906,139103322169540),(1907,14765711493),(1908,139103322169477),(1909,3320765255824324354092),(1910,9076653869361651949734),(1911,68723637919792),(1912,31131795439656287464644612),(1913,53330475089945),(1914,68723033800724),(1915,37782252628212985899728942),(1916,1044962122512277637),(1917,120959433875613),(1918,17531343052985563626119172),(1919,463922444504735799),(1920,47833655091225),(1921,1112492474403037348),(1922,328789163828871193),(1923,4095636594410358423596),(1924,240188478467435059386320781341),(1925,34156250045217882449068076),(1926,1955571067137462280200),(1927,140754199961753),(1928,486445391383273513),(1929,34155954870289455863111705),(1930,255045269358156281734655688708),(1931,90713736257556),(1932,8412706204991989809284),(1933,454917443333464069),(1934,53330340872217),(1935,34156176249234388490338350),(1936,62126568210473),(1937,17114986961677228093904426061900455940),(1938,2089231806845364757556692634509333),(1939,563003286044237904),(1940,68723436593188),(1941,83019436843090),(1942,2545884884747247853574),(1943,3689691126247949647876),(1944,14942326625993236824068),(1945,463926292795170823),(1946,8302034753246343725201),(1947,143617668984422448746939432964),(1948,68726725271643),(1949,15053106176229332729888),(1950,68726724976693),(1951,596756922851208703378961391785),(1952,68727060545581),(1953,563003283896442905),(1954,162181857787948),(1955,563017031214809165),(1956,30829748429675369062522886),(1957,7268845915344198598789),(1958,125908846616709),(1959,851235859474063401),(1960,6510272567),(1961,14647106637931078631428),(1962,240187571441019947888413081617),(1963,29319771904421380357455889),(1964,1013398437112283152),(1965,53330475032593),(1966,391835709247488007),(1967,98531217785703672605704233),(1968,62126567923729),(1969,47830903496724),(1970,5838675988),(1971,15089828495700107870212),(1972,463918595878076423),(1973,633901773084934054531068035204),(1974,110620845065367270690504742),(1975,6612318099273657094433906786377750),(1976,2515254027570674695224633979879428),(1977,16577388646),(1978,88859811120683203371794438),(1979,391858250309730311),(1980,8389492795),(1981,77380587593330983257415708),(1982,56630687752233),(1983,62129655382033),(1984,6789226075724599967846),(1985,29139474292756),(1986,454892702174257172),(1987,3726512548007116963846),(1988,8892375602350102462660),(1989,8892371098750475092164),(1990,62125158727688),(1991,722987208006830026910370938884),(1992,74357498236005667501957255),(1993,26391030702085),(1994,1139510215151157272),(1995,252556090025577527100190015492),(1996,29140078370836),(1997,9335137992515777699993),(1998,1783487578738401321),(1999,9335137994714801275044),(2000,26575626284),(2001,68726725247027),(2002,77380587593330433837039669),(2003,71335072983970160288530573),(2004,238715522013962260),(2005,824242854582960260),(2006,9445872508950931742894),(2007,1085497268072390852),(2008,5132066198220934963634022787743912),(2009,680100174420918345),(2010,222105577119788),(2011,609138438975003871652071751702),(2012,14942101406429315481606),(2013,88859848212345678522023959),(2014,68726725247029),(2015,67623992074276),(2016,9664471073),(2017,222105442885678),(2018,756690507694317608),(2019,74357793388417197140197542),(2020,563000534983155748),(2021,8892344063958369771673),(2022,391858252457369607),(2023,68008829622846327498874908),(2024,77380144848953015792959657),(2025,348491185613324430968634531456452542521399),(2026,8892235968219517862033),(2027,68723637968928),(2028,633901773564549392750934925465),(2029,72845197060661489580671112),(2030,47832312815641),(2031,14315123785353289572356),(2032,1031433178601300070),(2033,508963388110798895),(2034,1040432131384615062),(2035,62126098341920),(2036,72846303919357355160314006),(2037,418877101442646084),(2038,10847144930335655264275),(2039,8523251547150365376681),(2040,42540427931314017452081764917200732213),(2041,15034138719),(2042,70126184003803232857030790),(2043,9335097462319832473769),(2044,391843406298685460),(2045,9335178533710396661980),(2046,9445872502353861918877),(2047,27204041026120535947534340),(2048,633901773896658352168423358678),(2049,1139547611097530552),(2050,1139547611097014425),(2051,463924093772226582),(2052,1139547610426384585),(2053,508963389318815791),(2054,139100570427549),(2055,2048746225472978488259036617703428),(2056,1112516666678870180),(2057,74356280539203979342659716),(2058,1035927981732978822),(2059,574473698252265855907775185030),(2060,7674777890300112265352),(2061,1121531562514907305),(2062,283750966988161028),(2063,62126433706001),(2064,9445818456959310471328),(2065,1121528813467279513),(2066,74355727132375418844422291),(2067,1153058407294771353),(2068,250091091644622525645818544165),(2069,31133160660864922755940356),(2070,255033179546521786635035754500),(2071,88255274419400942389723140),(2072,102266461036689),(2073,270245116042616837),(2074,633901772789619450735701172265),(2075,3726634149045816664105),(2076,436871705521192977),(2077,18135842856279375626797062),(2078,1085494517682479270),(2079,851279296895164548),(2080,70126220762173494508462216),(2081,74357498236005667501695111),(2082,9335174024612942626969),(2083,8560329707621518287023),(2084,184663529318678545),(2085,1085498917339742412),(2086,9445872508950931685533),(2087,454896551404675113),(2088,42041724011790269296778865151655116957),(2089,77380144848956864553672879),(2090,1008892084880678937),(2091,1139540462795194525),(2092,22541666254865),(2093,9445872513899338244253),(2094,391835709717291015),(2095,436889298781020180),(2096,27203708975707367282163756),(2097,9445872468810770341941),(2098,68009751991577410062631048),(2099,860291444757594268),(2100,55616380669045303128760456),(2101,1819516376025833504),(2102,9445872502354197463197),(2103,459401799561175046),(2104,270245118056177705),(2105,74357498236005668105797767),(2106,1139547610023649464),(2107,1121523314298626201),(2108,1121489220780081176),(2109,328780366661976081),(2110,40133852299281),(2111,136904834842696),(2112,5192893616968946864281896246386884),(2113,77380587588826834210087126),(2114,188188649182051792399852929030),(2115,8560226109437932413063),(2116,238718270792957957),(2117,85772108308513),(2118,574467049787519346382024679446),(2119,5903647236803349586053),(2120,3209981184398831304711),(2121,139104932995303),(2122,224857711657009),(2123,1040442028197036164),(2124,10469253145),(2125,14765744324),(2126,8855198339041673674776),(2127,33853243727976240702349328),(2128,53327991832584),(2129,29139474219027),(2130,900742467610157076),(2131,1139547611433074913),(2132,76473634933637040980099112),(2133,1677885448),(2134,40134926082068),(2135,10847144912193109417993),(2136,77380587588826833874542796),(2137,16980336836),(2138,633901773564567417593462587479),(2139,14647394889752002502660),(2140,75264155698159163523276841),(2141,77380144830941916288123055),(2142,120959433744517),(2143,1044961022799741061),(2144,1819487788119498793),(2145,1040433780786299047),(2146,141304224686176),(2147,727939572700690847966047551493),(2148,127008962584740),(2149,67405252188283597323616392),(2150,1139536614974398628),(2151,1967626491485638722245902460985348),(2152,3209981195944173215769),(2153,222105442828317),(2154,9335137992517053161673),(2155,32989308690452),(2156,29140078297108),(2157,47832447229977),(2158,423386197420032007),(2159,10805035068),(2160,9261256398290855673892),(2161,626473528497010444405973524628),(2162,116004785676310),(2163,108309143937125),(2164,22542404427784),(2165,508962286787174408),(2166,125908712800453),(2168,92368641335345),(2169,53330475188249),(2170,1747451636101980164),(2171,364833905914200072),(2172,391853301903335431),(2173,1139547610426384532),(2174,74357498236005664011919492),(2175,54432134520902),(2176,77380144857966262764306448),(2177,3579060193705750372372),(2178,1076416942568824873),(2180,9445872512250003816648),(2181,1153058410315260105),(2182,3726679199885497278493),(2183,9150485846461948174361),(2186,633901773564549394950024011798),(2187,633901773564549379004891062296),(2188,76472970819333440476086425),(2189,76472970819332340091920438),(2190,76472970819332340091109400),(2191,42540427928838137373569559407955992601),(2192,633901773564549379004891324441),(2193,9999933465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739531,get4 s2739531 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739531 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7941f98065003d 0x43be8698e908d33 0x13342bac5750b89 0x2f765ee90eea20f) (w 0xfa41f683cd094d 0x391c5e182a321a6 0x13142b5856f0f96 0x70c88385c30b7e)) (q (w 0x21b4295885714e6 0x228c05f88811212 0x144464840bf917a 0x40d25e1c52302be) (w 0x39b42df8c030ad6 0x391c6018f4e9c8f 0x2bec2998f77017a 0x16fc2b587ed01aa))) (q (q (w 0x2f0a57dc1e31cda 0x3aac64f4bc39d56 0x3d3e2958a729c8f 0x21b47a781b715f5) (w 0x31c281ac0bf087a 0x391c41f8f6501ba 0x3414484856b10ae 0x3d4439288931102)) (q (w 0x434a05fd035017e 0xb647ad83ed15ee 0x31c60e187cb17f6 0x31c423c847d0bd9) (w 0x12b481450358bc2 0x231a814c5e11842 0x3ad205fc8bd017e 0x29cc56888df047e)))) (q (q (q (w 0x233445184130892 0xfbc1ff886d0a56 0x1bb41878dc51bf2 0x37e64a58391190a) (w 0x2cf659e83330a4d 0xfb416382d92201 0x70c59e90ed0d36 0x21b44408fad1ef6)) (q (w 0x321438e86ed0cee 0x252e6fc894b0722 0x252c59ec56b1a09 0xb9c13e40bf817e) (w 0x2fe05f88bc9297 0x37e612690af048d 0x3ad641381c11015 0xb6c460903710f5))) (q (q (w 0x25427bdc3ed10da 0xb5c264856f079a 0x242415388671082 0x440616d88d2a15f) (w 0x16fc2e18e6d215e 0xe447bd83ed07d2 0x3dee0db85a5017e 0x215c2b787cb21a5)) (q (w 0xac457d88811212 0x1d3c33086ad118e 0x39b44ea856b0992 0xfac1f685bf0b86) (w 0x21b44698f4f05b6 0x215c4b4883e95f7 0x2bec0d281c90386 0xbc24b4c0bf1ef6))))) (q (q (q (q (w 0x30143a54afb851e 0x228c2b583ff180b 0x3dee2d289d50b7e 0x11d2857c5051e55) (w 0x2fc4695111845e 0xe44548886c817f 0x3dea889c1b7017e 0x2fc8898969036e)) (q (w 0xb5c7da40bf917a 0x382a4b4c3ed07d2 0x445b3cb670242 0x1ebc2be4e0b993e) (w 0x2f0a3d7cc2b0afb 0x1ff25e1c523215e 0x3dee0f189cb210a 0x3d9a842c0611965))) (q (q (w 0x240c86e4f679d0a 0x3a1674287711ece 0x52c0a7805d185d 0x1845d64f679966) (w 0x43760308a60975b 0x444e34784191239 0x7941bd8bf70be9 0x71c5fd8cb507e6)) (q (w 0x7962be85bf0b7a 0x40d47208d93164d 0x5c40b98698996b 0x70c2df8e911d0a) (w 0x4485b835882e3 0x224c64f835f0e02 0x5ce886888102e2 0x18e45be842d210d)))) (q (q (q (w 0x23340b988a31d56 0x1f3c23687f9196a 0x15ac73687ad0f96 0x170c26185bf0ade) (w 0x5ce88688810386 0x12842988505123d 0x253444081730d33 0x16fc2b585c3221a)) (q (w 0x22320b9c86d0386 0x443443d81711c16 0x15bc23687cf0f96 0x5c60e18e6d0b7e) (w 0x3d6c44683cf21dd 0x5c444e8bfb1c8e 0x15ac2e18e6d0f96 0x21ec0e185bf0ade))) (q (q (w 0x5cc43d8699221a 0x15ac2e1886d221a 0x1d7a0b8c1c30b7e 0x1c1c0b881738d4a) (w 0x34120b8c5b9017e 0x1a660b887250afa 0x9341c981a31865 0x78c3fb87fd0642)) (q (w 0x34147ca85511102 0x10fc22181b71ea2 0x32a4352813f0e4a 0xb6435e8ee08347) (w 0x3c3768825210e 0x155c69781a5039a 0x68c4518bc31d56 0x165c07c8ca90986)))))) (q (q (q (q (q (w 0x141c298840d10ae 0x21b42dc80bf0d32 0x6dc73641a382e2 0x7345e141a38346) (w 0x131426588a3104a 0x215c2cb80f91952 0x1d7c0b881a3087f 0x3d3c2dc80bf0e0e)) (q (w 0x68e7b3846c82e3 0x1efc3fa8c270511 0x131429885371966 0x15bc5d681a30942) (w 0x39b42df85c3107e 0x1b426f42898386 0x32cc2e28a2b029e 0x1e7c23681a30fae))) (q (q (w 0x1a9453982888347 0x5c4436852b0e4a 0x16e405f87070ebe 0x1c940f2883e8513) (w 0x1a94144817110da 0x15460e4883e83cb 0x7947348171107d 0x1284475883e83cb)) (q (w 0x15440f281710b86 0x154473641e582e2 0x2fe20f2c17103ca 0x1841bd815117ee) (w 0x1da444041a38346 0x17d234cc1db03c6 0x1ebc2e2847d08f2 0x215c0e481a30d32)))) (q (q (q (w 0x7942d1859f107e 0x21b438387250d4a 0x1c1c3af828902e2 0x23aa0b8c5b9017e) (w 0xb441f641a38942 0x5c446341e58746 0xa26674852082e3 0x14a234cc63308c9)) (q (w 0xebc224476981f2 0xebe46f84130a0a 0x13cc3d7c4e708e9 0xffc2cb876889e7) (w 0x1a4a3ebc8a310ae 0x2b4436d860f041e 0x32aa515c8df0826 0x1944668f7503b6))) (q (q (w 0x2d9c000886d1456 0x1f2c3e787950ffe 0x15bc262875f0cee 0x3d446828ca913aa) (w 0x441c2dc87070b4a 0x1b6c7dd85369457 0x434a568c8df0826 0x28ac05f4bc38592)) (q (w 0x16fa515c1710b72 0x228a5fbc59f0ade 0xb2447b4a2b9456 0x25325fccb5b21b2) (w 0x36140ed80d51f06 0x28ac1ff875f1f3e 0x5c42dc80bf0e0e 0x65404c90509457))))) (q (q (q (q (w 0x371407c81cd0c5e 0x3e5442b8825119a 0x19dc09f8f511126 0x13143f3850711be) (w 0x28ac0b8872509ae 0x16e405f87070ebe 0x170c2df856b1cda 0x29cc51581710fae)) (q (w 0x433c4514a2b8a56 0x2fdc436883f175a 0x39aa613ce6d0b86 0x35c250803b2056) (w 0x2fdc7b188eb09ee 0x170c4338839175a 0x31c264fc43d1cda 0x177c2f188cd095a))) (q (q (w 0x19dc322886d0bfe 0x309c21e83ff193e 0x28ac0b885c31cda 0x32cc0a74c2797ee) (w 0x1034297908c98e3 0x5cc2d28c268a5f 0x309e2dc80bf0e0e 0x76c25680611ee9)) (q (w 0x1b6c08d811d1966 0x14c429b83ff1f3e 0x12843c7883f1146 0x15f43f087eb098a) (w 0x39b42e187251c42 0x1e3c734883e8f1f 0x39a43f3478f8b7e 0x21b43c788390346)))) (q (q (q (w 0x309c51581710e4a 0x5cc2e185bf1cda 0x16942dc80bf0e0e 0x38c4b34171836e) (w 0x68e72189a682e7 0x1f3a3c7cd2f10ad 0x2fdc463817316ce 0x5ce2e184c51cda)) (q (w 0x141c3c887d11c41 0x41023e8c8df15a2 0x5cc3e888cd0c76 0x20941b182ef0112) (w 0x5c411d87251126 0x170c26b85bf1ea2 0x1fae56888cc82e7 0x1faa0b9c1b702e5))) (q (q (w 0x1f3c5b887931fca 0x1fae11d88931102 0x1fac2b7897d1101 0x32a46828e6d098a) (w 0x3d440b88173036e 0x3e1c60185ec82e7 0x14c409081270db6 0x231c74084a10a6e)) (q (w 0x1a9439283cd1866 0xa9c5fb8e6d0b86 0x5cc1cf83e916b6 0x1784256879e8243) (w 0x2d7a093ce210fc2 0x1e3a3f0c883011e 0x30823c7c3550dce 0xfac1888c1f1866))))))) (q (q (q (q (q (q (w 0xd8c3c783c907d2 0x103417a82f90fc2 0x14cc29886e10216 0x178409385070a9e) (w 0x16fc35281710e4a 0x49e2e184c31cda 0x170c392843f0fcd 0xc4609085bf1cda)) (q (w 0x42c2068fe91199 0xc4428385330a62 0x231c093889306c6 0x4847a8817302e2) (w 0x2dc46b04121836e 0x3fc44988a3060a 0x48411d89731102 0x4860b98f5102e2))) (q (q (w 0x1f2c4b48fe721a5 0x141c795815c824f 0x21442be80f9039a 0xc464ea88d282e7) (w 0x3a8c464443f8242 0x25947559029001e 0x2304446889d1866 0x132416b89508a9f)) (q (w 0xa9c1e483cd0a9e 0x153e1cf8b5b07d2 0x3aac5be813102c5 0x427444e887b129e) (w 0x8ec4b9813f111a 0x148c85781628f1f 0x8ec4b988a3011e 0x1c947368bf70a9e)))) (q (q (q (w 0x16fc2b58f51087e 0x1f862e181710242 0xfa41f58c1f21a5 0x25945aa83c910f2) (w 0x250c43b800f0f96 0x3fc07e80ef128e 0x25cc3c784c90fc2 0x8ec3928bf70a9e)) (q (w 0x15ac7a8843f1cda 0x5c409085c30b7e 0x1e3e4d081628a9f 0x21441b18eab01f2) (w 0x4fc446909d113a 0xd8c04490688fc3 0x1fae4418815108e 0xd8c4ba81cd1025))) (q (q (w 0x1fac047815f02c6 0x15f428385330216 0x30a442747eb8476 0x24d4426830f16aa) (w 0x14841f583ef0d52 0x25940988b770792 0x3c422884712ea 0x1fac07e80ef01f2)) (q (w 0x8ec3f084c909b6 0x16fc2b58e6d0b86 0x1c947a8843f0a9e 0x4860db812102e2) (w 0xfa418f82a718c1 0x10fe1cf8b5b01c6 0x25cc4378f3f10f1 0x10fc5b3454f8476))))) (q (q (q (q (w 0x1e5c3d58ad10a9e 0x135c2b7846d0f9e 0x170c2df8e6d098a 0x189c21e823b0a56) (w 0x4840b881c30d4a 0x70c188443f9ea2 0x366c4664311887e 0x141c299810b1126)) (q (w 0x39b426287d10afa 0x14ac39285c30b7e 0x5c40db843d0476 0x5ca21fc3111ea2) (w 0x223440f83630112 0x39b44ea84c509ae 0x224a0b9c5c30b7e 0x6dc0b9454f9fc2))) (q (q (w 0x1c947a88311087e 0x1934232417382e2 0x228c188c3ff011e 0x6dc2e184c302e2) (w 0x220a090c1730242 0x48c7a941739b6a 0x1eb41578c68887f 0x25a2313ce41164e)) (q (w 0x5c1fb46a9a1a6 0x1e623cbc44b088e 0x104c2a747ab8796 0x1bc44fd454f881a) (w 0x14ac53981208fa3 0x38406c87708243 0x170c22185368fc3 0x30ba221d1071d52)))) (q (q (q (w 0x39b429b84a10ade 0x15d23f5c5c30b7e 0x1bc3f58ea909a6 0x28a43b387770886) (w 0x68a221c01301ae 0xffc22f41a385ee 0x48441f445f8c9a 0x1b6c296860e89a7)) (q (w 0x15d61ae900c8a5b 0x39a447584190fcd 0x14245e247679fba 0x4c01d84430eef) (w 0x53c0a585330a6e 0x39b439287668887 0x220426985bf0b86 0x3d3c0908ddb119a))) (q (q (w 0xf244bf89e68243 0x1d9e1ae839121e6 0x1af43618b7504d9 0x1d2c3a680590ebe) (w 0x3cc0f88b1f02a2 0x1d9c6d98a3101aa 0x16e4383835d1be6 0x110c2b5810b1126)) (q (w 0x5c411d87250b7e 0x48418784d31ea2 0x76c1f789808243 0x1d343308c210bda) (w 0x19344e841718bc2 0x14ac53981208887 0x1182090c4d30392 0x23c6c483ff212e)))))) (q (q (q (q (q (w 0x1f445e944d39df2 0x42cc23084af08ea 0x1af61ff808f0622 0x1b0e7d682e52175) (w 0x5423b3c0df1421 0x7e46ed47d1a066 0x21d23f3d0c909a6 0x218444388b306f2)) (q (w 0x418c4634379916a 0x21c23f5c7551126 0x21bc43c88771c66 0x2e2441a487b90b2) (w 0x253e3aa89439052 0x4841bc87eb10f5 0x48486280be8fd7 0x34d40d28a2090f7))) (q (q (w 0x3fc6bb84e90d36 0x20d24b3c7551fb2 0x20a441688371c66 0x1d544b39121105e) (w 0x1d547d687eb10f6 0x1fae3f5887b0b16 0x33642ce90e52229 0x2e0c42048378b16)) (q (w 0x3df443c496790b2 0x21ba43cc9670fe2 0x1d5442d88891712 0x21e67cd887890df) (w 0x259e3aa811d106d 0x259c415c94f1055 0x4841bc886f10f2 0x421c21385b686f3)))) (q (q (q (w 0x3fc48f88050a1e 0x1d542c58cd909f2 0x1c1428e86f690df 0x3304368873f1b7e) (w 0xca450f84f90eaa 0xddc5ce8cbf0722 0x1d5449d81a510de 0x1fac1bc887b0b16)) (q (w 0xca62f287070a56 0x446c382c755222d 0x447c38247eb827e 0x20b2382c7550e0e) (w 0xde43f587052242 0x1d5438383290cb6 0x1d5485a432990f6 0x28b21bcc87b0652))) (q (q (w 0x23b41bc47058826 0xca6194887b0eaa 0x2b7c6958a491651 0xde6182835f01fe) (w 0x2fac0b881db21c1 0x31fa0b8c5e10e0e 0x1b8c38f815902a6 0x3fec74c890b1d42)) (q (w 0x206a437c6771b1e 0x20463aa88111712 0x301433e80fd0815 0xfb41c88af91a6a) (w 0x162c436881105b2 0x35dc0e981a50eaa 0x162c6bb81cf10de 0x1d547d2486f8eaa))))) (q (q (q (q (w 0x21e4780887090f3 0xca4437882b10da 0x21ec3aa90b510f6 0x21bc19f911c90df) (w 0x1d54890887b0652 0x21bc476887b10de 0x4202437c87b0eaa 0x21e633b83ff0c8a)) (q (w 0x1bbc0ac815306a9 0xf243a58d350dc6 0xb641f683eb0722 0x1d542c581d31022) (w 0x45c41b4153834a 0x24ec43681531056 0x43520a9c58b0eaa 0x448488e48118b16))) (q (q (w 0x13e443c81531057 0xcfc43d875510de 0x23c20a9c52b0652 0xfb41f381970336) (w 0x54c3af80be832f 0x35471840bf8e0e 0xfbc3338c831de2 0x78c6728f1b1842)) (q (w 0x231c44089e90bc2 0x2fc0a9886d11a6 0x3c0441f43299146 0x38cc44991190ccf) (w 0x2fc4368329118e 0x369c46f43299146 0x209436d84c303a6 0x20de6aa8e3f1aba)))) (q (q (q (w 0xfbc2ff86f11b31 0x21be4fc84470cc2 0x141c2848c1d13d5 0x237c47883af0db6) (w 0x20940e985d50b3a 0x21bc26184cf09b2 0x104c2c588370d1e 0x85400e8f2e875f)) (q (w 0x28541e3824d099e 0x104c71b806d0e0a 0x8541d7883e842b 0x8562f388d305b6) (w 0x21b21d7c0fd19d1 0x197419488a3042a 0x233405f870702a6 0xca636e8af6842b))) (q (q (w 0x1fb441f894d16a1 0x231c2c58b5101aa 0x19760a9886d017e 0x16485984ef08c9) (w 0x78c672824d07de 0x1d341c88906906f 0x1bb41f78c290cc2 0xde407f891f1906)) (q (w 0x220441f82db0b16 0xb6c05f8215106e 0x197446988c710da 0xde638381530cae) (w 0x1976232804908b5 0xfb2437c15311a5 0x21e61c883bb2132 0xe541d18af713c5)))))))) (q (q (q (q (q (q (q (w 0x37ac1f683eb0222 0x35408288570376 0x178409f887902e2 0x3ccc1bd88371102) (w 0x1c1c32b83790b16 0xb6c05f8153042a 0x5c6463886d10de 0xf9c18c832911ed)) (q (w 0x1f5c007839f006a 0x3e6421e883f1d56 0x20fa194c2db01aa 0x234c1948379929a) (w 0x162c65e85111a7a 0x5c469e80d51eca 0x54c43680bf0b16 0x11c1ad40bf842a))) (q (q (w 0x2fe05f88cc82a7 0x2c420b8c1a916b5 0x48445e4215977e 0x195e1cf8dec8653) (w 0x34d460280fd18b9 0xf441f4839115f2 0x35dc0d287550b16 0x10342ce8a9a8faf)) (q (w 0x1d543eb8fcb19b2 0x2fd40b147d78b16 0x8541b48c830216 0x228c44083790826) (w 0x2db4412483787a2 0x220476781a503a6 0x1fc441b83d111a6 0x1f5e19480bf0fae)))) (q (q (q (w 0x1ed63aa82930f69 0x20de3aa82931335 0x1ed23ebc7d7107d 0x1ed619480bf106e) (w 0x268c29a85051999 0x2c9c10583510216 0x2012437c8930826 0x21bc4518eab1376)) (q (w 0x224c1b1858b12ca 0x155c667800e90df 0x195c42b8fcf039e 0x1b9c1ac487b86c6) (w 0x22041bc891f16e2 0x21ba476c3630b16 0x224c476887b0792 0xca405f88d3118e))) (q (q (w 0x1ed641f87b50fae 0x24ec0d28e4b08e9 0x162c187867f1022 0x2202149c7550526) (w 0x1ed41948293106e 0x106c29b4293817e 0x1424724441b8236 0x37ac5ea86a88cff)) (q (w 0x38dc78a47d78376 0x37dc29348118826 0x30a413a83ef0e36 0x399c78f81e70626) (w 0x3d9473483cd01aa 0x162c39291130bc2 0x1ed419485e115ee 0x399a13ac29311a6))))) (q (q (q (q (w 0x39a41e680d5162e 0x444c1ae83051eca 0x9d446988931102 0x2fc2f08af707a2) (w 0x399a13ac7b50526 0xfa460f8393062a 0x6bc7b28e6907d6 0xa4c46991130bc2)) (q (w 0x3cd2189c2750f6a 0x209442b871b83a2 0x234c4518f610fae 0xd2410a859d042e) (w 0x162c08e877d1baa 0xe448918db2842b 0x15d442b81bb07d2 0xc4c10a88931102))) (q (q (w 0x1ed405f832904ea 0x3fea10ac8c70526 0x22f410bc58b082a 0x193435e4275a18a) (w 0x59407e89a28527 0xd8c04481d302ce 0x73c0c843139126 0x65c5ad839110ae)) (q (w 0xc4c41282df0366 0x224c14983631146 0x9d41e8883f11a6 0x162c05f82150242) (w 0x21ec44941918652 0x64441f88d3121e 0x2fc10a82750652 0x1b5471f41918242)))) (q (q (q (w 0x85e3aa8216832f 0x40341c888dd1095 0x3fc1b4833d131e 0x179c419887503f2) (w 0x48405f82150322 0x7e41b48dfe84eb 0x6441bc8881165e 0x64605f821504ea)) (q (w 0x9d665e86f10885 0x3da20c8c191107d 0x384293817f0a0a 0x3d9427b80d501b2) (w 0x20420bfc1af022e 0x38402f82938db6 0x45c7b284f71622 0x1192189c23b028a))) (q (q (w 0xffc0bf441584ba 0x162c18988d31146 0x64410a8329042e 0x354a0bfc0bf0476) (w 0x18c1494313823a 0x45c27b8b1100be 0x3fe2149c23b0626 0x228c69e80d5035e)) (q (w 0xc4e194858b0526 0x448c69e817310e1 0xca42c582930626 0x64405f821502fe) (w 0x42443eb40bf919a 0xa1c0d487b282e7 0xbf410683eb07ce 0x2d1c52c83d10dba)))))) (q (q (q (q (q (w 0x2f743e98bd482ff 0x434a0c8c1bb1bd6 0x2f541f683eb0556 0x15a10ac1bb1bd6) (w 0x23f202bc0bf0242 0x27f2090c5270a1e 0xa4e5a388dd05ea 0xc4e3fe8e030fed)) (q (w 0x1bc437386411c21 0xca43f580568887 0x234c16d817e8aeb 0xc3c392886d118e) (w 0x446444980570aea 0xcea0bfc32900ae 0x279a2bac74d1736 0x1df62ba88052222))) (q (q (w 0x1d54383911f107d 0x1ed602b817f0652 0x1ed419487551055 0x21e43d847b580ae) (w 0x1dba3d8c2db00da 0x2a423f5cbd514c6 0x6ec42347f78376 0x21be0bf883e9057)) (q (w 0x234c45187b110d9 0x5fc02b870718fa 0x1df23d8c86f0f6a 0x1bd4378850f07f2) (w 0x2cbc64186e70dda 0x1ed441f91230b16 0x1ec40bf8057017e 0x15c41b817f8652)))) (q (q (q (w 0x13e4361477d8652 0x224a361c6410eaa 0x27c47688570526 0xca441f80ff06d2) (w 0x27e0bf8057061e 0x234a149c39121bd 0x6ec0b9477d8efa 0x2f120b9c11d10ae)) (q (w 0x18c5dc8fe70fae 0x3d941e881af1daa 0x1df4451811d09ee 0x1df604f8057061e) (w 0x1ec61ae87011dd9 0xee41d98a351126 0x1ed41e48d388f6b 0x36cc44947b58722))) (q (q (w 0x15c05f877d0f6a 0x1ec23bec09f02fe 0x448c3be47b18452 0x110c402409f813e) (w 0xcc41344443965e 0x16d42718db9131a 0x10b4115807b08c6 0x3cc083800f0d86)) (q (w 0x27c320858b0886 0xca405f805702fe 0x5fe05e80e4813f 0x110e3a685fd0675) (w 0x279a271cf011065 0x43b4221800f045e 0x1bd4288850f0812 0x247c64186e70dda))))) (q (q (q (q (w 0x8be2c585e301fe 0x21b2361c2011dad 0xca402b822f0cce 0x37aa117c0bf013e) (w 0x8bc4514667823a 0x43b41159072845f 0x1b9c288850f001e 0x3be42f18b2f1906)) (q (w 0x9a23bec0ff0c6a 0x9f457f88f50572 0x5cc46947b5946a 0x224c15183bb107e) (w 0x1ed4007417393ce 0x1ed63748309060e 0x36d487181730885 0xca410b877d0b16))) (q (q (w 0x15c0fc8d4f0f6a 0x8bc31a8ef91fee 0x110e05f809f0bc6 0x1cfc0b987010ded) (w 0x3fdc0fc87b50c02 0xde20b9c5e30c6a 0x37ac42b473f861e 0x224c06a873f023a)) (q (w 0x41428e81731d4a 0x353c77c82170886 0x8bc02b877d0c6a 0x5ce05f809f0652) (w 0x3c277842d08b5 0x162c65790b301e6 0x1a0c02b82010652 0xffc31985ff0fce)))) (q (q (q (w 0x27c2f181732192 0x38cc4634057817e 0x27e451886d119a 0x224a05fc05711ad) (w 0x27c05f81739b42 0x3c3c04f8892842f 0x85c32d86590ea2 0x21b450e883e813f)) (q (w 0x85c2718860842f 0x3fc204fc8a3013e 0x21a443182179fa6 0x230a117c75500ae) (w 0x110e3aa83299712 0x8bc22182171479 0x1d544a1875500ae 0xed423785b6842f))) (q (q (w 0x420c80085d30dda 0x235a117c58b1726 0x14ac11784438ea6 0x4424386422f80ae) (w 0x27c10b822e89c7 0x21a44328862842f 0xca2117c75500ae 0x28f2194c75500ae)) (q (w 0x8bc19487551712 0x42a2117c217013e 0xca62c585b92212 0x15c46190eb119d) (w 0x15c19484e300da 0x8bc32c84430b16 0x85e04f8057042e 0x3f4c7f88865105d))))))) (q (q (q (q (q (q (w 0x1d4c88490a70cb2 0x15c10b889f1132 0x271a10bc09f0b16 0x429c32c8fd31e02) (w 0x21643a986872212 0x85c43e887710e2 0x85e02b809f0b16 0x1b9c49b87430a45)) (q (w 0x8be07f836d153a 0x44245a886bf214d 0x2fc3438cbb191e 0x27c2c582171212) (w 0x27e02b809f0886 0x85e05f87511a1a 0xca603681c917cd 0x135416d8bd7172d))) (q (q (w 0x1b446388d30887 0x138e451886d107e 0x2a4232dc8bd042e 0x2d3c42b46bf873e) (w 0x21b446982db1ada 0x196c65d88bd1102 0x2eca32dc217017e 0x1bd4580873f9a02)) (q (w 0x1df607f833d19f6 0x14a437a8c9b15bd 0x1df41dc8743123e 0x124c2ba47b581fe) (w 0x14a437686f519e2 0x165c08283bb179a 0x231c18988808aeb 0x34bc29486ed07de)))) (q (q (q (w 0xc4e2cb80f90aea 0x1ed61b687b5045d 0x1f9e0e186bf1101 0x1c941898a4310ae) (w 0x22f427187b510da 0x85e05f865b042e 0x43ec64790451bb5 0x27c29587530d0e)) (q (w 0xe4454f409f842e 0x27e04f80be842f 0x2cca189c43906a1 0x1a8c74444e38d2e) (w 0x196e13b846f09e2 0x91a402c2db10b5 0x2e044e34837802a 0xdb409f884310fe))) (q (q (w 0x21661068f369087 0x3c8242dc66118dd 0x234a432c843100e 0x21b443288bd0eae) (w 0xebc290486586de 0xf4443243af8a52 0x215a432c3671126 0x210c1b388931706)) (q (w 0x23144ec88a09087 0x128c87f486f9176 0xf44488487198ca 0x21de37289e490eb) (w 0x2cbc2b4838511f5 0x1d2c2c0871d0a1e 0x16062c085d70e3a 0x21e60a78ac90895))))) (q (q (q (q (w 0x2cba43dc4230a7d 0x21f62868ee90212 0x18b243dc5af10f5 0x20aa43fc5e32186) (w 0x20ae0a5814d00da 0x18b2461c0671d89 0x23b637f853f0de2 0x160247ac4af08e9)) (q (w 0x1b8c5d548fb8b5a 0x15142af85b291fb 0x1564623455f8a82 0x52a483cab9138a) (w 0x312a484c14f0026 0x1914297490f85a2 0xbb405c494387fe 0x3e40ec494f89fa))) (q (q (w 0x178c318862292cf 0x162429049738df2 0x25f61d5907092eb 0xf124bfc6f51a01) (w 0x39b484f4981870a 0x169473488eb1952 0x263e2b6846c931b 0x53c01c803b0c25)) (q (w 0xe44f1499b9886 0xd24484814f05fa 0xe65dc8c53068a 0x271e37486f50a7d) (w 0x11140a7872702a1 0x17844cd85f107e6 0x1c9e1e88e7c888b 0xcda268c4d11751)))) (q (q (q (w 0xc3c1c883a7126a 0x27f6318860293d7 0x284638c87171d91 0x2a5a510c0c50279) (w 0x216c3034a2b838a 0xc7c18c81db0db2 0x2b44b3485b8742 0x14c73a8d8d02c6)) (q (w 0x134c18884611fea 0x23c1b1864d07fe 0x259e3ab8d0c89a7 0x28c617b83a11395) (w 0x77c6108285048d 0x28f633b8caa946b 0x298e283854d0a61 0xa4254dc4811fd5))) (q (q (w 0x15ac39a429185b6 0x324c2a24a9f8a52 0x143438181351b06 0xfbc2f58a9e9593) (w 0x2a7e680840a8bd7 0x110a58bc5a70b79 0x317c3074b1f80da 0x2a8c6d5460f8c22)) (q (w 0x2cce0708aa383d2 0x344a5a7c58d0a51 0x18fc3864b558b5e 0x17740c08f6a96bf) (w 0x162c5a88b930212 0x16b42bf85d696db 0x2dd62c680c296e3 0x18a431182bf0d41)))))) (q (q (q (q (q (w 0x2dde32489e4857f 0x1aca5c4c58d0a41 0x7246534b9b85ba 0x356a5d4c4c3173b) (w 0x1a243024bab86d6 0x2b3e14a8ace9767 0x2c2a5dcce9b0c0a 0xeb453a4b0b851a)) (q (w 0x141c79c853094eb 0x2f5e2cf85bc977f 0x34525fac5af1a29 0x1b5c29a4c038b5a) (w 0x1bdc2b38474983b 0x542613c5e3085e 0x355a617c14f1e5a 0x1b0c5f586030c5e))) (q (q (w 0x178c6da84090402 0x3744288838a97d7 0x310e319910e9867 0x7ba625ce1313c9) (w 0x1dbc3c2879504e2 0x6408e81110ec6 0x9340a8814f007a 0x9c616d806d078e)) (q (w 0x3a3cac0fd0a49 0x307c1f24c5f80e2 0x2f121f2c5e115ee 0x3bf2630cbb71d62) (w 0xe045b182430502 0xc1f283ed07d2 0x27e463342438bc2 0x1e1460c81eb047e)))) (q (q (q (w 0x1db44a887291002 0xdf400187b30f46 0x178457b8c548007 0xc39485ee83d7) (w 0xdf414381eb0f66 0x30437085550486 0x17840a7814b01b2 0x8fe77d88808007)) (q (w 0x1d5c121ca9111a5 0x231a1bec86d050f 0x84c4d68ced164a 0x1b9c37e889306e2) (w 0x21b41be870d0e2a 0x193c121437d881a 0x109421388cd06fa 0x215c23a83a70376))) (q (q (w 0x21b42c6857f0b12 0xe9c39a437d907e 0xf9632388928703 0x1bf44a085559d1e) (w 0x340471e85248dc3 0x272a3d9c33d0e53 0x72c54b49b5936a 0x2d8e0d983ec964b)) (q (w 0x34945a84c5585b2 0x124c643870c96a3 0x14a448586e70dda 0x1cec19b490b8a46) (w 0x42c72d473b8dde 0x2334451816318cb 0x22f46ad865504c2 0x15c46b8687045e))))) (q (q (q (q (w 0xda43a18d7b1162 0x24bc32a822e98cf 0x164c2058b0098d3 0x319c702890b0dce) (w 0x7e40fb8c690efa 0x13023bec36d200a 0x58c4ce804b0b62 0x11642c184750d3e)) (q (w 0x25fc83b8455089e 0x29243da874d19a2 0x17ec13b83b90532 0x8bc6948c9b0062) (w 0x1df465d873b0ea2 0x231a117c36d0d0e 0xfbc2fd88d31cc6 0x1c4c58087b30c9e))) (q (q (w 0x76c57789370dea 0x113e11788d906da 0x23343278b111145 0x14144588c370e26) (w 0x2c14085875d0dce 0xc40b185cf0a4a 0xdb46508aa515ba 0x113c1938cbb045e)) (q (w 0x32742e7875c864f 0x1444389800f0c86 0xb6c12344558dce 0x9222d8c21311a6) (w 0x22f4632816300b2 0x224c10985b10eae 0x1c4c5a18da11282 0x2c046768c9b1146)))) (q (q (q (w 0x2bb410088cd08aa 0x8bc1b681db064e 0x113c14a8cbb10da 0x1b9c64d8712864f) (w 0xa5419385230a52 0x8e2193c36d089e 0x7647ea827b00a2 0x173c0c3875d078a)) (q (w 0x34042058a8d19d6 0x1b9c49b891f1602 0x356c47987131b42 0x2a7c580423986da) (w 0x19446f188d2889f 0x231c46685e10472 0x7e40fb81f11ab6 0xdb411788d9064e))) (q (q (w 0x8be44081db129a 0x14a426a83ef1ca5 0x23643438743117a 0xcdc45885ef0cc6) (w 0x1c442f086f50a1a 0x234c4518c230dce 0x233446386510caa 0x149211cc36b1ab6)) (q (w 0x1c4c37383278e92 0xdac6ad88cd0472 0x199c4494239918e 0x1aa222ac9410dfa) (w 0x22c2333c10f0fd6 0x170c2ce8d1d2206 0x22c2354c4d50376 0x1df6085873b9cb6))))))))) (q (q (q (q (q (q (q (q (w 0x1aa4449835712aa 0x378c46c8687117a 0x195412988d31146 0x76c22a87130ca2) (w 0x3c6ad88cd0bc2 0x414079832b10ae 0xdac0ed823901aa 0x8e60fc88c703ee)) (q (w 0x1156031805f1021 0x22020a4c0d50291 0x235c117883f0472 0x1aa65f380068473) (w 0x2d3c42b47b580da 0x1fae38981bb1936 0x1b9c29181bb14b9 0x326c29247eb8fd6))) (q (q (w 0x204638887150dce 0xa540d887eb1179 0x20423f5c333065a 0x22c2143c86d050e) (w 0x14a4286856b1c1e 0x204645e883f0a4a 0x2ca438986e11145 0xa1c43688111936)) (q (w 0xcb4199883f0fd6 0xa1e46b8391052a 0x1334199c5730b89 0x1fae2d28dd48dc3) (w 0x43b4466842f09c5 0x273c2ad82130eba 0x17dc38686f70692 0x14340fe85251936)))) (q (q (q (w 0x22c44a0800712c2 0x20fc08a8b6b0fd6 0xc8c2dc886d045e 0x22041b088930662) (w 0x412c2728e888647 0x191c45147eb88ea 0x34348858811919a 0xa3414c86ca91e7)) (q (w 0xb6c746428d84ee 0x25fe08e8a568d97 0x84c4bf89a5066d 0x228a4bfc881023a) (w 0x25fc4668ad5048a 0x25fe43688d7023a 0x1ecc83f80d5151d 0x2d0c28685e71d8e))) (q (q (w 0x30b23d9c8b1000e 0x21b482f88a30c92 0x35459688d71126 0x29143898337001e) (w 0x25fc44986fd060a 0x2564436883f0f66 0x8bc11c82870646 0x20fc0d888d71102)) (q (w 0x41fa143c8d7045e 0x224c32389231cba 0x1c446f388b11d1e 0xc8e34388d912a6) (w 0x2b543318c211199 0xb6c78288a320fe 0x2364191875711a6 0x3c12191c86d0d0e))))) (q (q (q (q (w 0x143445888f32202 0x1ece0ed843d0e52 0x2d44491ce5d11b1 0x33fc32788cd11a6) (w 0x224c3d988a320fe 0xd84198870b0e12 0xc8e43681db0646 0x33b41f78c09118d)) (q (w 0x1c263738e8f0a4a 0x16341c0c38110ad 0x143c27747b38ad6 0x1ecc4bfc5231006) (w 0x26963318c21119a 0xffc2e6837d08b5 0x234c4d288c71a7a 0x429c38688d90eae))) (q (q (w 0xdf60ed83310e12 0x3a3c46980a91125 0xdf43898b450dfa 0x20fc191886d03b6) (w 0x22c437e855486fb 0x3a3a2aacb430e26 0x234a384c9410c8e 0x273e3ab89a59f1a)) (q (w 0xd8444987090e1a 0xdf4451806d0aaa 0x21b414388bd0646 0x2204117883f0472) (w 0xc72117c8d703b6 0x163442b80df075a 0x18c410380310a52 0x191c5a888cd11b2)))) (q (q (q (w 0x1ca428688b111e6 0x10f418781db0e1a 0x8e6436870905ee 0x81c3188c0d1199) (w 0x273c3868239005a 0x1b418781db0e12 0x190c4d2423990da 0x81c4e786fd0e1a)) (q (w 0x21b418781db005a 0xc7603689ce850f 0xc8e01885fb040d 0x14a42c68a8910ad) (w 0xa1c18e870d0646 0x1b411c88930dfa 0x8e6436830f03b6 0x14a469e8031040d))) (q (q (w 0xffc6748cbc850f 0xa1c01682070c92 0x37c1d6831e850f 0x162c42b88d9063b) (w 0x8e445182870b1a 0x8e641f830f03b6 0x3c5a1beca911485 0x20fc42b80df073e)) (q (w 0x1c261d08fc88aab 0x76c2aa859711b2 0x35485048f38ad6 0x1b45a590a0934b) (w 0x20fc4368239117a 0xc485e49cf91ae 0x2a361ff8ce8948b 0x1474544816d10ad)))))) (q (q (q (q (q (w 0x5b641f85110a1e 0xa240b689a50a45 0x1b44e788d30c86 0x9e414a82971146) (w 0x29141038203050e 0x20fc436830f11e6 0x5b646b8239117a 0xdf211cc6790bfd)) (q (w 0x1c942cb8857073e 0x6942dc86a50eba 0xa1c3848a42850f 0x59c2b586e70e22) (w 0x8c0188a450a4a 0x33b2143c1db01fa 0x228c83f8289951a 0x323456c437d8bce))) (q (q (w 0x1bf46d087290dea 0x58c02c8c0d1126 0x76c1be843d0efa 0xa1c1038aed119a) (w 0x215a1bec30f10da 0x354384c0f91f06 0x302a1bec1db06fa 0x12d4290875d0ab2)) (q (w 0x151467c83230c86 0x267428686fb1686 0x21b4143837d040e 0x27ca1bec30f0b72) (w 0x23ce449877d8742 0xa541be8f0f1242 0x76c14382030532 0x215a143c86d061e)))) (q (q (q (w 0xe841cf88d9170e 0xdf40ed89f286fb 0xc3c1018299052a 0x16c62d8886c86fb) (w 0x16c4352877d1485 0x340c3658a428b63 0xffc451889305ee 0x23346588cad0d1a)) (q (w 0x80c14c837d0b62 0x21b418781db040e 0x16c614383671126 0x22c2365cccb11b1) (w 0xc4292850d168e 0x224c17b85b101fa 0xdf2143c28706ce 0x22f43a9858b148a))) (q (q (w 0x2c74522437d850e 0x365a2d8c0fd0046 0x15942e78521155a 0xb6c2d882031346) (w 0xd9c3ab832311a6 0x224c37e8f0f1b42 0x22f4436830f03b6 0xb6c7774287850e)) (q (w 0xdf43be88d88647 0x235c0ed816d050e 0x23646d088f282db 0x231a143c36f0d0e) (w 0x2364143864b1cba 0x76c6dd868711a6 0xa1e1b78d5b119a 0x228c5398eff1125))))) (q (q (q (q (w 0x254c4ab837d9282 0x23343ae8711124e 0x22f4392836f1ab6 0x15946d288f28acb) (w 0xbdc5a389408acb 0x22c45398efe9243 0x228c70f88571a62 0x224c17b892119ea)) (q (w 0x249e1b78d5b119a 0x1cee08581350e75 0x58c1a880fd1ced 0x41e432582530e76) (w 0x2364493833f1b42 0x4fc18781db0aca 0x22f41b78d5b119a 0x94e0b688d7050e))) (q (q (w 0x36843898b4306f9 0x23341298261011e 0xa1c45e836f1ab6 0x2362129c8d702da) (w 0xbdc0ed896f1a06 0x76c49e42878dce 0x15962d1853686fb 0x192c70a89f31125)) (q (w 0x356c4668e5d118e 0xb4292473b8742 0x14344abc031124f 0x273e7a88892934b) (w 0x395c45186551c2a 0xc3c08b8ddb119a 0x2a363a988bd107e 0x3544a4893d1125)))) (q (q (q (w 0x34742ce8c0f12c2 0x22c44d28557001e 0x1d4c52188bd151a 0x6bc2cb872503b6) (w 0x97c5a04949907e 0x395c45e4a8d92a6 0x195412f88a30d0e 0x224c5b58eb084bf)) (q (w 0x376c466825f1c2e 0x252454688b1022e 0x5b446b883f061e 0x2e7441f425f84a6) (w 0xa1c449494989aa 0x35432a8dc90e1a 0x45c4a4814b1146 0x1a943ae8a8d1162))) (q (q (w 0xa1e2dc883f035e 0x2ac4104854f11d5 0xf247d0827f13fe 0x3640708a291e86) (w 0x228c08b814b1892 0xd945a1895d1162 0x1944479833f0dfa 0xc3c0ed828711a6)) (q (w 0xa1e46c883f035e 0xd9471c873b11a5 0x236414388bd11e6 0x5b446b81db04be) (w 0x8bc129855504a6 0x8be06f893c82db 0x23644698e61118d 0x29142b58fc884a7))))))) (q (q (q (q (q (q (w 0x299418f425f83b6 0x4ea143c3a11f92 0x11740628703008a 0x11d4277854710f6) (w 0x1434496857f188e 0x43b44ba84748a9f 0x155628685af0b5a 0x6f44728bef0295)) (q (w 0x3c5f988928e77 0x20fc1bc8d89127a 0xb406a850d03b6 0xeb446c48e59c02) (w 0x3c448388570b26 0x1c0c5f9800f018a 0x143418f893d1126 0x10ac39d490781aa))) (q (q (w 0x4140798857001e 0x153c45e89071102 0xffc0ed88e5027e 0x380401680d51afa) (w 0x228c0d38a8e8a9f 0x41443688570a9e 0x3a52472c0d503f2 0x11d40848abb096a)) (q (w 0x25262c985830b2e 0x3c23a84311985 0x215c07885950b0a 0x22044a488d9075a) (w 0x1bdc2b084749293 0x330c2fb84050862 0x1c0c28685211a2a 0x24f44498949001e)))) (q (q (q (w 0xc7c18d82f5005a 0x10c60ed80d51102 0x10c4078839f10ad 0x20fc4728881063e) (w 0x2532218c0d503b6 0x76c06a84310e12 0x17de5c088568863 0x224c59788d90b1a)) (q (w 0x10c42aa85231b06 0x28ec4a847098a1a 0xe541d185a107d6 0x256c466885707a2) (w 0x360c30b81cd1126 0x135c266859d104a 0x6942e285bf0946 0x2674291856b02be))) (q (q (w 0x228c28685250062 0x1c2445e854f0862 0x12ec2ac847491cb 0x103436685411293) (w 0x112416388d30986 0x21b41268b97089a 0x1ca4680852303b6 0xc44ce85fd07de)) (q (w 0x10c4451850d0a4a 0x16438488bd0a9e 0x17a4412495b91ca 0x14941f7895b0112) (w 0x153c21888a30a1a 0x239402c8709117a 0x156425a90ec8bd3 0x1bfc28686170a8a))))) (q (q (q (q (w 0x188c25d853e8e13 0x36444048e58dfe 0x21b43e781f91452 0x1b402f84cd0b42) (w 0x53c48485c50b7e 0x148c2b588a30296 0x14340d8810b0a9e 0x256e2f4883f0862)) (q (w 0x25760fc806d10d9 0x8bc0d38881029e 0x148c0ed858d10ae 0x256c26285c492eb) (w 0x25d445e81b10ad6 0x148c0858abf1126 0x1494018854f1146 0x17a441f84310a1a))) (q (q (w 0xbbe177886c92b7 0x12dc22486cd00da 0x16744698541081a 0x17142df8a050986) (w 0x165c8768857037a 0x2ed4412856b0b06 0x1d6c364497587de 0x12dc25d854093ff)) (q (w 0x111c5e785bc94cb 0x28473280b2888f 0x9dc17382c31d3e 0x11d435185850ab2) (w 0x135446989ff14ca 0x20944ba84470986 0x228c38385b9176a 0xfbc68085e9107e)))) (q (q (q (w 0x153c394856b0bfa 0xc44ad870902da 0x10c428685250a46 0x11244ae8880888f) (w 0x1c0c206889314fe 0x27142a0885711b2 0x22f42aa858d165e 0x148c1f7895b088e)) (q (w 0x228c218850d0a4a 0x10c62f4883f0a9e 0x53a223c58510ad 0x313a2a7c05f007a) (w 0x255c10345e9a086 0x21b4286852b000e 0x20fc4ab899c8e13 0x2ad2384c50d0e12))) (q (q (w 0x11d24adc6ff085e 0x29144aec5890afe 0x30c06a882a92eb 0x14342c4892d1a02) (w 0x15fc78c40c38216 0x20fc0618475156e 0x256c4ba899d040e 0x21b42868709117a)) (q (w 0x14343a485208187 0x295c1934709918e 0x1c242c68857034e 0x14340ed899d107e) (w 0x30c466810b118e 0x20fa061c50d12ae 0x26944ce8207000e 0x21b429580c3117a)))))) (q (q (q (q (q (w 0xc9e60488cc8187 0x2c1461183ef1256 0xc3c0038379107e 0x143429581db040e) (w 0x10c4061886d118e 0x14344934709934a 0x3c2d78d188e93 0x16242bf80f308ea)) (q (w 0x1d2410385210a4a 0x185c193482b8a1a 0x69c49690a4924f 0x249c2d785ad08ea) (w 0x3541bc810510ae 0x21b4463850d03b6 0xc4103830f07de 0x30c38488bd1056))) (q (q (w 0x151c23a42078862 0x148c6808c230afe 0x22f44158031040e 0x10c428680c30e12) (w 0x1ba4069800e8187 0x15742a085430856 0x2ff419340d38ab2 0xc9a103c8c70ab2)) (q (w 0x16d2384c8c703b6 0x12c425d846304a2 0x11d43848bfd0c82 0xfe42918207188e) (w 0xfbc28681db0e7e 0x8a41ec8d90840f 0x9dc13c822f1126 0x2204104883f10ae)))) (q (q (q (w 0x26b407780f10192 0x1bfc2a28435001e 0x81c018850d03b6 0xfbc46381db064e) (w 0x231a117c4310186 0x295c1034251864e 0x22040828857034e 0x2674449883f06fa)) (q (w 0x354117810b157e 0x30c2188031040e 0x3540698528834f 0x71c0a781510216) (w 0x13e42788475117a 0x34e286845b09ca 0x81e13b89911d11 0x114c10380ab0411))) (q (q (w 0x209400780d30852 0x23c046807b107e 0x194c28680590046 0x8243ad828c81a7) (w 0x81e383800f0156 0x1ef47e483a910ad 0xfd4440856b0b0a 0x81c00881f7148a)) (q (w 0x184c48e8483055e 0x42cc46c85f10bde 0x13c446684750bc2 0x103421184290856) (w 0x34c23084651b0e 0x231c28681db0ca6 0x5b421880c3034e 0x37c446c40d3887a))))) (q (q (q (q (w 0x3c55c8524840f 0x10a4320846100f6 0x234a117c50d0dfe 0x1cec1bc428d9246) (w 0x311c2cb8857120e 0x42cc5e98521117a 0x149406a828d1dca 0x34c3a4822f119a)) (q (w 0x69c463850d03b6 0x1712069c4310186 0x135442b822f8356 0x148445e856b0b2e) (w 0x76c466828d1dca 0x20fa146c8d30a1a 0x17142a281bd133a 0x215c23a84d5085e))) (q (q (w 0x42cc2cb8593117a 0x1bfc469850d1dca 0x15ac46982070ad6 0x76c2928521005a) (w 0x3bd2103c28d0a1a 0xf3c71d428d81aa 0x41f40a883ed021e 0x6ec1d38deb0316)) (q (w 0xd44aa866f1126 0x15ac0078857172a 0x3cc198832b020a 0xa3444083790a42) (w 0x14340ed80d5005a 0x228c10386a50476 0x231c06181a701a6 0x69c28685250862)))) (q (q (q (w 0x81e2c490208187 0x1674007810b1a31 0xde42df862b0296 0x11d47c181c31102) (w 0x15ac2cb859310ae 0x148445e80d5005a 0x236477290b30a4a 0x34c28681db0186)) (q (w 0xfb2061c431034e 0x2952069c28b050a 0x397c45e41a780be 0xa362f18b488517) (w 0x2aa193cff30cfd 0xe6c42c40ab8a22 0x27cc4be80d901c2 0xcae17b8347127a))) (q (q (w 0x30440308e7f0d25 0x393c12382491d26 0x4742a982130832 0x14d42548ebc86fb) (w 0x19b42a58bdb0a66 0x17d43f586dd0db6 0xfbc59483f90be2 0x18e4304843d03b6)) (q (w 0x19a475484dc8753 0x1f6c34a86ad0d62 0x3d7c3e387c50ffe 0x14d410982410952) (w 0x19fc2848e4f0556 0x17408e8bc518c2 0x17c4463424180c2 0x1b6c2928ced07de)))))))) (q (q (q (q (q (w 0x3d4445844318a0a 0x231a2a5c0c309bb 0x23347c583ff0752 0x23640ed86a506fa) (w 0xdf611d811d00ae 0x93412382150481 0xdf44698b8505b6 0x10c429a8f77081a)) (q (w 0xcac06a854b117a 0x76c02b88d9023a 0x10f40b680c31162 0x9060d7814a842b) (w 0x30c458811d042a 0x1cc43d18dc0842b 0x240420782fd0e66 0xf846e98ee3068a))) (q (q (w 0x53c16483e305a2 0x854451806d1e0a 0x5b402b88d903b6 0x85606188b1023a) (w 0x15c46c872d1a75 0x1b540fc8bde8657 0x76c4f987311102 0x17bc36e8c5a86fb)) (q (w 0xe8444081f9118e 0x23640ed832b06fa 0x2202195c86d00ae 0x3ef446383a983f2) (w 0x39121f0c1db172a 0xd240208441178a 0x10c608e8ee3176e 0x1dbc3c88e371fd9)))) (q (q (q (w 0xf7c7da8799034e 0xf7e1f98431079e 0x3f341e78f450439 0x1b7436d8345068e) (w 0x231c12885f10c12 0xf7e1d383de8863 0x1c5c480840f1dd5 0xf7c63687330a6a)) (q (w 0x231c337866d0862 0x4740ed830f03f2 0x21b419583e1182e 0x22c402b88d9042a) (w 0x2204451816d0186 0x22c402b88d90efa 0xcae0ed816d0186 0x39140dd8fed01d1))) (q (q (w 0x8740008ed5029e 0x3ed43cc87830f22 0xd141e783cb068e 0x6c462940e9823a) (w 0x1f2c74e89511f6a 0x3ce424083a5074e 0x231c7d187310be6 0x76c3be888103f2)) (q (w 0x1b7436c821510da 0x1b7c29a84a905fa 0x15c46c811d1206 0xf7e0b680c31162) (w 0x361c6df825b0d99 0x13e4304825107de 0x19bc46980e90ca6 0x7e446386610cc6))))) (q (q (q (q (w 0x15c46c877d1102 0x76c0b680c31162 0x152c45e821510da 0xe9407443e18656) (w 0x231c1f0837d1842 0x23643be888103f2 0x5b406188b100ae 0x3a610a886d03b6)) (q (w 0x103446986531f11 0x17c429a866307de 0x3a436e86df07be 0x231c195854b117a) (w 0x21b43be888103f2 0x23640ed811d042a 0x5b406188b100ae 0x3c288852481d3))) (q (q (w 0x194c6c3807b135a 0x1f7c1d38856842b 0xcae16382e507da 0xcac36984c31b5d) (w 0x85445e875b0362 0x15c46c87070ca6 0x856440835d1162 0x42c29a844109ed)) (q (w 0x228c29386e706b2 0xbd42f883ef042a 0x15ac1ae86df0dba 0x448c6d983910e66) (w 0x15c36c88d91102 0x76c44081f71162 0x46c02d82e08657 0x1e843cc876f0f4e)))) (q (q (q (w 0x16e1f683e9054e 0xbe418f80e1035e 0x21b419583a105f6 0x22c402b88d903b6) (w 0x3c147bd432b91a6 0x3ae21bec3a1206e 0xdec1fa82ab06fe 0xf7e782824707ce)) (q (w 0x1edc3b683010ec5 0x6c855430187ea 0x22c47bb830100c2 0x3c0436f81db0186) (w 0x1b742f883df0592 0xf7e0ed80c31162 0x30bc3de806d17d9 0x3dba1f0c3e3094e))) (q (q (w 0x83c088867f0f82 0xfd418083030f6e 0xf84782824706f6 0xdf41ef8397074e) (w 0x19b419585f11eee 0x23640ed86630cde 0x5b406188b100ae 0x1b7c36e80e91126)) (w 0x20f8cc2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17115859204334154003709892784011001875),(3,8412530502476195242009),(19,66800826099900788803485832),(21,544759511011474145549174849669),(28,2287643987310893277206),(43,16979533911),(45,18610956659194675678103867431114129412),(72,138555311235258),(74,68726255132717),(75,9335092916379678318617),(79,1139536063473451095),(84,508963386433019940),(85,13154820243),(88,594274089346039146732810502280),(95,16980574295),(97,1761445),(99,108312298430598),(105,7315234848),(114,1033125766064871882756),(116,11073413145),(123,8301940156211544694937),(144,66498151923143760728440972),(147,34155475169369097972744221),(162,3691421721),(164,671053938342150152),(169,74355948493304302285168775),(182,1351800),(184,3557163037),(185,136904768167990),(186,37782953708079925550268453),(187,9187550532977523703905),(189,136901614051380),(191,1033125767164584837124),(194,138551150149788),(196,1035950524204638342),(197,68723637747741),(198,68723167985693),(200,247720521440108566),(203,554003234219024457),(208,1153060609605869629),(209,18135916674773720695455750),(211,328793011515498503),(218,85771571437601),(220,130618134431408136),(235,33853944789827131569438764),(242,24741763350557),(245,56631627210784),(259,1153054010859167904),(263,743153868678258713),(266,2687561058538239591369207387334103609383485465),(267,103907070287897),(269,10846928735012546469897),(270,10847144917140509089798),(274,8892371076208741654664),(279,53332488618013),(284,8892375604550803497156),(286,2287666511357753573417),(287,120959433678900),(288,1677901844),(289,131945422200864),(290,328785314934104086),(295,7674552683927042113669),(296,126459138572324),(297,1135039062794010660),(298,9187564042126064279705),(303,743167064428478517),(312,2292164855207008528108036498391065),(314,1031445274437165220),(323,115457109958692),(324,70126147051756743531069572),(325,123159664361504),(326,8560329707622524969126),(328,563012083211083817),(329,12684894270),(336,626470504595802700874704461969),(342,222855504012178968679329153063),(346,105015844151468),(347,436900846203306001),(351,74357793388417197140459718),(375,132503030603816),(377,4868352777064123154445460496023688),(392,1031438677367398553),(393,569514685130579030131716055190),(398,562979092895604761),(400,454892702174330888),(401,563012079989465129),(402,62129655521297),(403,1008923970113839123),(404,3579060203603099983897),(409,563003285104599072),(417,56628540227631),(424,855785096552431766),(428,9076626847213997441172),(444,9999646744),(445,454889953395154949),(448,85770296459356),(453,1108009767241474203),(454,563017031214342189),(468,125905424130100),(471,70126147137333933349601433),(474,9335079445721226248392),(481,1153058409375260853),(483,328789163828887577),(490,27203708975712865108738092),(491,1564854),(493,1157548812446998676),(498,6715078761425551040537),(513,8560320698774204096645),(520,508963389319012425),(522,70125372288514444963946661),(525,463922444504342535),(528,563009333827764284),(537,6641530511650326749316),(540,1035941177416278183),(543,1787976884513071108),(545,4169419077551936315400),(546,2089338277547499006520072868167705),(547,14832853020),(551,68916520251364262515212420),(554,255045269985431156331758428169),(559,8449545644995675234440),(565,436892599463755784),(566,224306412503116),(575,1121531562716111001),(584,1153060606586691772),(595,222105241526313),(598,463924644199129120),(616,508967237811183693),(617,69219268278163375589236889),(622,14362091575),(625,74357830281905344760897734),(629,123709689569425),(631,123709689569481),(633,119860794826897),(635,5838675976),(645,3320801288470640820242),(662,495452590235639891),(663,4706034071859284243751928628248601),(672,122060220711062),(675,1013428127551529110),(679,328784215422476295),(680,10201341985),(682,125909182701783),(683,16979828883),(687,9076807008792956420246),(690,436896997912920086),(698,1139542662422372509),(702,4575211414528572620828),(704,1153060607929073883),(711,139103322218702),(728,9482639864969011863685),(730,1071984270166769830),(733,508963389318750249),(748,9445746397715199426717),(756,609136625549358428175966994583),(757,5460799251301416796197),(763,10470006839),(775,98531513046213137300832328),(779,1040453574142902404),(783,75264709141079201391853767),(787,277329702366427932968436203593),(789,125357748822163),(803,3800421132487614603289),(811,4161183773),(813,72846340956972236735357093),(814,1044949476249731207),(815,131954214576272),(819,2292093041082801687713239770783750),(826,1153045214430617760),(831,51682885181459),(835,139104932864184),(844,8523427200731180466312),(852,564555365386387038145450549256),(855,4169450593401734242312),(860,563012082606932009),(862,9335097462318154719385),(863,508935897702727709),(865,1062975421308903557),(869,1134969235282763817),(880,563003284903239712),(898,3800421132488487018521),(909,8302034753246343700625),(915,6510051383),(916,1049454175321366676),(924,118210990350469),(945,213856219611140),(946,436900847075696665),(947,9076622334259930308633),(948,120959433679001),(949,1121500773102297238),(950,213858904293420),(951,222652312633348),(952,224851335888900),(953,7748447747163028619411),(955,26297198970336995530817540),(956,3252489),(957,68725651120160),(958,68723168157732),(959,143614948827469272595363414020),(960,122602056712224),(961,3318037),(963,3219749),(964,3252517),(966,3350821),(967,6789226061979496546436),(969,3252519),(970,115461875507333),(971,11953940563712092479558),(972,216057927548972),(973,14646976032994075500562),(974,217707194990636),(975,213861052039244),(976,222105241501740),(977,224854020571180),(980,18610672678221916912980718385530798089),(981,1769949291864244268),(982,216060075294796),(983,981899631423725713),(984,1040435979809628329),(985,123709890207852),(986,564555365386468110635928649753),(988,8389091360),(989,3320765255824928448516),(990,3318085),(995,3318087),(997,222657145061452),(998,3187055),(999,217709342736460),(1000,2213847997219260760069),(1001,247720521641435143),(1002,3318097),(1003,34154183753142909691674630),(1004,8892375605650314944687),(1006,22542538678277),(1007,828761849185288349),(1008,1842001386330562566),(1009,569517405582540486678446145689),(1011,810710061843554333),(1012,4422080338314117699579800034803847),(1014,77380587498685011130130452),(1016,5838921781),(1019,508939745993400345),(1022,454900949786730537),(1025,9187519001181518635156),(1026,819747498741907505),(1027,138548934582325),(1028,18135842856281024290144260),(1032,8486403041664314974233),(1051,216195324652363781),(1057,1135044007711441049),(1068,17531453724441157293981700),(1069,8560320682276428357652),(1074,77682782190751096599945312),(1079,76171218578922891765350472),(1080,463918595811434566),(1082,3691380761),(1083,76171440408285519812329668),(1084,4990022472863264430258459691393032),(1085,9076811512392852299977),(1086,76472860093831350999777426),(1087,609138438938101360918879723692),(1121,22541666271249),(1133,4026982432),(1134,4026982429),(1135,463922444504809545),(1136,463924093772251215),(1137,76473782579684608089497653),(1138,70126220951342273326080198),(1139,110511187443849),(1140,108313439240333),(1141,53332152991769),(1142,8781690632659889864870),(1143,463909248217432086),(1144,463922444504735766),(1145,100063947169828),(1146,119860794851527),(1147,18135842856281025699545094),(1148,1044961021591625864),(1149,1153060607929049303),(1150,138003139313814),(1151,40133852315665),(1153,51682885394454),(1154,86321663099012),(1156,17593863946245),(1157,9445872513350320750740),(1158,34088551882774),(1159,68722496970784),(1160,4161142809),(1161,6936791021115222950025),(1162,115462211010693),(1163,115462211281029),(1164,30240126771225),(1165,1153060609405583580),(1167,120960373399705),(1168,136905773998133),(1170,64987179143083960426365063),(1172,8707894651363880632489),(1173,1040449725517078678),(1174,123709152665801),(1175,1153058407294869673),(1176,1153060607929073872),(1177,9187509996730573037737),(1178,84122639171612),(1179,1112492474403037332),(1180,120960038019220),(1181,9445818456959310438560),(1182,30240126828564),(1183,1139548159443697773),(1184,16712130646),(1185,4888627753889603915305337804292121),(1186,1004356049392238624),(1187,819739254820618292),(1188,131406606606540),(1189,1085469776657350801),(1190,10268876852),(1191,72845197002109745213046920),(1192,3320765255823988736044),(1193,140754200223928),(1196,103366442524819),(1197,1040455223410835663),(1198,15101305038),(1199,968384434159108228),(1200,14765711508),(1201,70125040170545079710187655),(1202,855784545856987271),(1203,136905372786913),(1204,1819516375891632160),(1205,31131979875570177766735876),(1206,563003284902903825),(1207,139102315061396),(1208,14832746653),(1209,1121527164602982598),(1211,9187518998432538239112),(1212,105015844151461),(1213,69822882502625414171771012),(1214,562979093835259945),(1215,9187519003931103010964),(1216,1135011021490192539),(1217,1153058410315161801),(1218,8301741982433502462088),(1219,136901614051368),(1220,7932991765588678590617),(1221,9445872500154973159629),(1222,33853502009412668692307984),(1223,15053106167432971141196),(1225,77380144857964063808397509),(1226,119860861976724),(1227,122609641046164),(1228,9445746390018014355616),(1229,3800484196624749502471),(1230,118207768879236),(1231,7932928714643804045462),(1232,100615582834820),(1233,84122774044726),(1234,14429757573),(1235,32989040254996),(1236,130306960736462),(1237,454896551270359060),(1238,12147925126),(1239,9076816019291618558130),(1240,3691421734),(1241,112713432014996),(1242,4612140932571314167849),(1243,636377351301034339092345258160),(1244,563000534983155732),(1245,84122639843460),(1246,10268876934),(1247,9298280544712867446968),(1248,11879587900),(1249,574464933982412659306904363028),(1251,122060220711091),(1252,990847447385677865),(1253,454896551270432809),(1254,6789122481387425824901),(1255,12214607959),(1256,1044961022799585444),(1257,14161658060),(1258,508960090515644448),(1259,83023128215684),(1260,1085493419378811016),(1261,53332488675360),(1262,436900846203641888),(1263,34088551882790),(1264,4612194984565687418948),(1265,2140029502323630850052),(1266,76171182117838041390874820),(1267,139100905971886),(1268,508962286787174438),(1269,6789217068524472606781),(1270,76171182117838041390874757),(1271,135804451463325),(1272,508960089106333764),(1273,32989040255012),(1274,67627213692964),(1275,828762948898160788),(1276,62129655382057),(1277,9335097462319832735945),(1278,9187519006130528878756),(1280,9335160511064878760114),(1281,8855464076159572877366),(1282,508960090381426720),(1283,633901471333153050184327495884),(1284,140754200363239),(1285,14430011540),(1286,68723033899040),(1287,53332488560657),(1288,4612240023311276949550),(1289,4169401049959085973529),(1290,360328107062009881),(1291,423386198426705945),(1292,30240126844950),(1293,68727664943149),(1294,436896997510029337),(1295,11878760480),(1296,963853893275656326),(1297,391853302507372569),(1298,563012079385387040),(1299,436900845800595473),(1300,218254266122244),(1301,32988100501521),(1302,328801260268757017),(1303,563017029805252677),(1304,563005482449936425),(1305,53332622934041),(1306,463926289976598566),(1307,1121496924677243028),(1308,436899746758729745),(1309,56628540219439),(1310,1139543212379906212),(1311,103915996954781),(1312,563012082607030325),(1313,141303955292272),(1314,14765301893),(1315,68723033915412),(1316,828761849185280148),(1317,1121499673590669476),(1318,756683907134595081),(1319,9335097462319832473764),(1320,391858252256043033),(1321,83019436843078),(1323,81915763957782),(1324,5838921766),(1325,1135011022027194523),(1326,15101304860),(1327,42540427923880029064611990147150610582),(1328,238708374114467845),(1329,51133398310982),(1330,131406069620886),(1331,16980353230),(1332,1121531562716225717),(1333,508960090515644441),(1334,72542928378963724721266713),(1335,562979093835128857),(1336,391851654179504153),(1337,14362091615),(1338,563000534513197081),(1339,563003283292266521),(1340,1044961022799282309),(1341,9298280544712867512544),(1342,47833453846550),(1344,108312969494662),(1345,72542928378932934704570390),(1346,238708374114582547),(1347,609122116668293272103112933396),(1348,29139004497928),(1349,125908846542981),(1351,328785314934104084),(1352,62126433837088),(1353,3726571094801937383449),(1354,1126035161940942995),(1355,32988100558865),(1356,67623992074260),(1357,51132458672198),(1358,1121531562716209305),(1360,68722698199065),(1361,486444288650149893),(1363,60480052420678),(1364,495452589698629654),(1365,508946894765105169),(1366,1564845),(1367,9187519006128649724039),(1369,1135012122142802076),(1371,1040455223679312073),(1372,1108003719121903763),(1373,118210789040275),(1374,135254360244374),(1375,118209782145156),(1376,680061137596874760),(1377,60480052568102),(1378,563005484933161020),(1379,1121531562515046584),(1380,8486470657789723353222),(1381,9076694401758298259591),(1382,131957435981998),(1383,8117346605888185802900),(1384,88859848194340627136561192),(1385,8781695141208258961583),(1386,136904701452472),(1387,8892362091551219982469),(1389,828754151395762311),(1391,828761849185206425),(1392,9445818456958974943392),(1393,7416419867934143488133),(1394,563017031214735420),(1395,9076870067985174544455),(1396,576949881706115761722038304918),(1397,828750302635278469),(1398,136904701681848),(1399,846777897163571353),(1400,508946894630821896),(1401,508946894631018513),(1402,12214526005),(1403,56631426015279),(1404,1153060608667295932),(1405,1080967826297438376),(1406,8855401035659521876039),(1407,9076843046387410083975),(1408,115461875736729),(1409,1085493418036633764),(1410,118210654806169),(1411,1013430327111630998),(1412,8892371100950437871782),(1413,1031448572636569773),(1414,8523224525002509566087),(1415,131951059410985),(1416,463918595878494230),(1417,131957436063918),(1418,1135011021691650204),(1419,53332488618063),(1420,1031424932129742981),(1421,9076874545743393079471),(1422,77681785940469776760602760),(1423,4169419077551936315417),(1424,508966136420106257),(1425,66497856797758229383905413),(1426,53330340814865),(1427,463926292795432998),(1429,905324692319305875),(1430,1121500773102297223),(1431,139103322128532),(1432,8892375604550803497161),(1433,486444288650190853),(1434,9445872504553489531099),(1435,1135007172124975158),(1436,1135033560404377661),(1437,1135017067729715261),(1438,14831853655),(1439,125355601207437),(1440,140754200363223),(1441,136904768676024),(1442,1121528813467541688),(1443,5838921778),(1444,8560329705973257527462),(1445,34155733401255486446313493),(1446,77380587633869427754893516),(1447,123708212748436),(1448,9445872513350320791700),(1449,131406270963909),(1450,1108009217821368518),(1451,828761848245551251),(1452,900821092691943571),(1453,29140279623709),(1454,563012082606874641),(1455,1153058410315178153),(1456,8892344063958369771656),(1457,4026925073),(1458,14647106647829904506884),(1459,1787980734951661572),(1460,222657480679500),(1461,1491007),(1462,42540427909027167736175302459104837764),(1463,828761849185247365),(1464,1153045214363574432),(1465,98966516506685),(1466,123709488013469),(1467,623997044287571273169042481348),(1468,9445818456959444811983),(1469,14161068164),(1470,990891434092576900),(1471,109963377180735),(1472,8389058589),(1473,3691421725),(1476,123709152592029),(1477,4612194978515151822873),(1478,4612194980714644938793),(1479,508960090381426713),(1480,12683968544),(1481,77380587588826834210005192),(1482,563009333827960868),(1483,508960089106317320),(1484,508960090381459488),(1485,508966136889810961),(1487,7674638256168252833801),(1488,17531453733450004876681220),(1489,1837530776884428881),(1490,626470203840285498541820240044),(1491,680083678659084313),(1492,114905475375129),(1493,136904701288617),(1494,184665178854596613),(1495,495452590638030889),(1496,53332488708128),(1497,623994323798635247737742131364),(1498,436889300592959505),(1500,567044850418962585529831628948),(1501,120960373399709),(1502,360328106927792153),(1503,563009333156831302),(1504,136904701190297),(1505,1819487787850997789),(1506,1918587496001439842308),(1507,108313439338637),(1508,70126220933327874010955926),(1509,990910128676315293),(1510,139102315258013),(1512,7674777890300112208007),(1513,139102315454665),(1514,1823973793681547270),(1515,436899747497435216),(1516,385041),(1518,1819484488779169821),(1519,125351574126628),(1520,34088551882777),(1521,563012082741321796),(1522,68725651243067),(1524,564567156582745544208336289949),(1525,41875712476804072290849526162107039877),(1528,68723436609568),(1529,968389382095954055),(1530,9076811512392852299911),(1531,436899197472735261),(1532,18135842833756429687619590),(1533,33853243727977340482420752),(1534,127008492937417),(1535,9335115471767049961629),(1536,2804229396311381688324),(1537,9076811514592211124359),(1538,1153060607593316540),(1539,56629546868774),(1540,56631627382820),(1543,900782054391398432),(1545,132505782591689),(1546,68727664812061),(1547,8389361723),(1548,68726255394893),(1549,29319956358351318570876972),(1550,67625804152854),(1551,56631627227183),(1552,59380540940324),(1553,1026936177184374916),(1554,454893802491289620),(1555,4990044760015396988735327860834459),(1556,59380540940356),(1557,55531578957860),(1559,20855888993866601973481478),(1560,33853944789819433645621292),(1561,9076816000597370257555),(1562,75264044833085625088704680),(1563,136905372786872),(1564,121502545199136),(1565,1080973868242026528),(1566,3726683708984293662752),(1567,68725987065885),(1568,14429167637),(1569,614088687937968320844409413657),(1570,120960709066900),(1571,981902929958609095),(1573,76171182117838041390915780),(1574,8560226109437932347527),(1576,8892375589155761168519),(1578,4026867729),(1579,563005485335814217),(1580,3691397142),(1582,1067478469435760772),(1583,689131017068421252),(1584,215420307215128157227577294852),(1585,2089231806845254059076751080964100),(1589,53331683303456),(1590,68725651431484),(1591,68727664902197),(1592,15089828483055858286596),(1593,828762947890700311),(1594,4219246330294658346999938901147780),(1595,9335183030162929844424),(1596,828750302635163781),(1597,1139547611433017528),(1600,1139547610023387289),(1602,9445872513900143747292),(1604,6789217058628868055173),(1605,563012082606833717),(1606,74355727132375417971966087),(1608,905307647540011140),(1610,74357424376962982666748038),(1611,9187514494832574906515),(1612,7932928701997742358663),(1613,1049447026616762533),(1614,828750302635262087),(1616,68915560935102388437680260),(1617,53332488675408),(1618,8892375604550803300525),(1620,6510272592),(1622,1121526065091354820),(1623,8117472710526579810452),(1625,1842020078028251140),(1627,463918595744276488),(1628,14765711556),(1629,1153058405952585881),(1630,125908847050953),(1632,77380144848956865694474416),(1633,118210789040263),(1634,563003285842878496),(1635,4612194978516762697760),(1636,9224480049372071608498),(1637,563012082606710825),(1638,14765670533),(1640,7268863942938726662278),(1641,29139004497942),(1642,436878302859436054),(1643,53327991848980),(1644,9445818456959444811977),(1645,120959769223301),(1646,9445872513349582594236),(1647,55528894382125),(1648,8302025743298712903840),(1649,75321446023236),(1650,463926291520200745),(1651,1040449725517054102),(1652,70126147096801536703266948),(1653,7416419872881677353108),(1654,125908175888532),(1655,8560329699926145007752),(1657,1062977070777835684),(1658,1121531560635736217),(1659,1108003719927685270),(1660,136904097587350),(1662,139102650605716),(1663,140754200355017),(1664,14094540948),(1665,68723033915428),(1666,6510313559),(1667,34087612186641),(1668,56628540252201),(1669,1121531563320549560),(1670,140754200436967),(1671,140754200355045),(1672,123708817047700),(1673,135254830145734),(1675,1080994217999245484),(1677,6510010416),(1678,136904097587335),(1679,349851650406160589487866149735316871102632),(1680,1121528813937500375),(1681,9335137996365948010660),(1682,9445872513349582594196),(1683,9335137999112780685444),(1686,139102650998985),(1687,139102315061401),(1688,139102650605721),(1689,8892375592454497796232),(1691,8560329692229227577479),(1692,4161241113),(1693,4026982425),(1694,125908846977172),(1695,1031445274437263513),(1696,968373436022988947),(1697,14765162643),(1698,127008023060630),(1699,32988570296337),(1700,999917328669024391),(1701,138554573168781),(1702,125907571474579),(1704,9445872502354197823694),(1707,1135039063399170237),(1708,1108007568822427783),(1710,62129789599785),(1711,1040449724912705683),(1713,120960708747417),(1714,81917643251765),(1715,1044961021591625926),(1716,1085493418707771593),(1717,56630687899703),(1719,9150634525732254580777),(1720,8560329696078257004680),(1721,53330475188253),(1722,64987400661665223802036359),(1724,9187514498681872695496),(1725,120960708944025),(1726,125908847091913),(1727,1108007568822427798),(1728,828746454143139973),(1729,122060220588185),(1730,1139543212245459092),(1731,8892375602350102446216),(1732,125907571515539),(1733,7416419867933875028103),(1736,7932955736241568268438),(1738,9335174032860353724600),(1740,139103322128580),(1742,887310291930628229),(1743,123160269275341),(1744,136904768413849),(1745,62126433763345),(1748,1121522214787014809),(1750,7416419872882147139734),(1751,117654254387232),(1752,98967322140813),(1753,846777347407683732),(1755,68723637919776),(1756,131957436039345),(1758,8523251547150365376678),(1761,71335183677961894102401192),(1763,88859848212345678522023942),(1765,8264961052936457592857),(1766,4612235519709502054470),(1767,1121496924677243037),(1768,99516138307731),(1769,423386197889835030),(1771,53332622778385),(1772,8449626711987856973988),(1773,1139537711398584407),(1774,138551150149807),(1775,51683154124822),(1776,12027736547755672788998),(1778,1121531563320352952),(1779,140754199961781),(1780,62128917241929),(1783,8389115933),(1786,122601385639958),(1788,88859811120687052333850660),(1789,184665178586120209),(1790,1139534415212748953),(1791,950360688592978068),(1792,125908511432852),(1794,1153058410314768537),(1795,1121523862712123545),(1796,563003285104230429),(1798,6752269527285920596103),(1802,136904768413865),(1804,217710886092832),(1805,68009493705635181274251412),(1806,3800421132488084480025),(1809,9335137996365679403184),(1810,9445818456959444263057),(1811,139103322169492),(1812,139103322169365),(1813,123709487816852),(1814,9224493560170953719986),(1815,463901001544704022),(1816,454892702778335252),(1817,3800484190580187258921),(1818,47833453633555),(1819,463918595274121235),(1823,495452590436966473),(1830,120960373399686),(1831,47832447107091),(1832,88255274414892394825711620),(1834,436899746758762513),(1835,463924093772177430),(1836,4612194980717128024093),(1838,563012082741321764),(1840,563012082606768164),(1842,122060220211335),(1844,6107619353),(1845,30830486416546749686530052),(1846,53332622811168),(1847,1139547611097530583),(1848,240187571441019956135555612716),(1849,136904567087273),(1852,30829305680793252013326340),(1853,123160269398222),(1854,6510067772),(1857,136904701305001),(1859,9187550532426693943479),(1860,8892402627796626940069),(1861,21762140573662811898560516),(1862,508967237542551600),(1863,16712130662),(1866,122060220588179),(1867,945868635180155013),(1868,1153060608667254963),(1869,8744747577974843482260),(1870,3542193746400837730332),(1872,103915929854108),(1874,1031427681043259561),(1875,8560329705974398263431),(1876,1783478785128718412),(1877,120959769190533),(1878,990906280721301637),(1879,1022421581635739802),(1880,391847256133115929),(1881,454892702644117512),(1882,5756068777312087449624),(1883,963883583378350217),(1885,3210062261837581459476),(1886,30830929165428868883472390),(1887,74356870835014338048475289),(1888,828750302635253896),(1889,463901001410486280),(1891,1121522215726686392),(1892,37783101318059662709833774),(1893,463901001746030614),(1894,216195324652494865),(1896,32946733884750297332498436),(1897,4827785482278566801817606686490711),(1900,508960087763918877),(1901,1013431975908999325),(1902,7932928714642595979400),(1903,100617461989529),(1905,391851654649405465),(1906,139103322169540),(1907,14765711493),(1908,139103322169477),(1911,68723637919792),(1912,31131795439656287464644612),(1913,53330475089945),(1915,37782252628212985899728942),(1920,47833655091225),(1921,1112492474403037348),(1922,328789163828871193),(1923,4095636594410358423596),(1924,240188478467435059386320781341),(1925,34156250045217882449068076),(1926,1955571067137462280200),(1927,140754199961753),(1928,486445391383273513),(1929,34155954870289455863111705),(1932,8412706204991989809284),(1934,53330340872217),(1936,62126568210473),(1937,17114986961677228093904426061900455940),(1938,2089231806845364757556692634509333),(1939,563003286044237904),(1940,68723436593188),(1944,14942326625993236824068),(1949,15053106176229332729888),(1950,68726724976693),(1952,68727060545581),(1953,563003283896442905),(1955,563017031214809165),(1956,30829748429675369062522886),(1957,7268845915344198598789),(1958,125908846616709),(1960,6510272567),(1962,240187571441019947888413081617),(1963,29319771904421380357455889),(1964,1013398437112283152),(1965,53330475032593),(1966,391835709247488007),(1970,5838675988),(1974,110620845065367270690504742),(1976,2515254027570674695224633979879428),(1977,16577388646),(1979,391858250309730311),(1980,8389492795),(1981,30528181174660752589791238),(1983,62129655382033),(1984,6789226075724599967846),(1986,454892702174257172),(1991,722987208006830026910370938884),(1992,74357498236005667501957255),(1993,26391030702085),(1995,252556090025577527100190015492),(1996,29140078370836),(1998,1783487578738401321),(1999,9335137994714801275044),(2000,26575626284),(2003,71335072983970160288530573),(2004,238715522013962260),(2005,824242854582960260),(2007,1085497268072390852),(2008,5132066198220934963634022787743912),(2009,680100174420918345),(2010,222105577119788),(2011,609138438975003871652071751702),(2012,14942101406429315481606),(2013,88859848212345678522023959),(2014,68726725247029),(2015,67623992074276),(2016,9664471073),(2017,222105442885678),(2018,756690507694317608),(2019,74357793388417197140197542),(2020,563000534983155748),(2024,77380144848953015792959657),(2027,68723637968928),(2029,72845197060661489580671112),(2030,47832312815641),(2031,14315123785353289572356),(2033,508963388110798895),(2035,62126098341920),(2039,8523251547150365376681),(2041,15034138719),(2042,70126184003803232857030790),(2044,391843406298685460),(2046,9445872502353861918877),(2047,27204041026120535947534340),(2049,1139547611097530552),(2051,463924093772226582),(2052,1139547610426384585),(2053,508963389318815791),(2054,139100570427549),(2055,2048746225472978488259036617703428),(2056,1112516666678870180),(2057,74356280539203979342659716),(2058,1035927981732978822),(2059,574473698252265855907775185030),(2060,7674777890300112265352),(2061,1121531562514907305),(2062,283750966988161028),(2063,62126433706001),(2065,1121528813467279513),(2066,74355727132375418844422291),(2067,1153058407294771353),(2069,31133160660864922755940356),(2070,255033179546521786635035754500),(2071,88255274419400942389723140),(2072,102266461036689),(2076,436871705521192977),(2077,18135842856279375626797062),(2078,1085494517682479270),(2079,851279296895164548),(2083,8560329707621518287023),(2084,184663529318678545),(2085,1085498917339742412),(2086,9445872508950931685533),(2087,454896551404675113),(2089,77380144848956864553672879),(2090,1008892084880678937),(2091,1139540462795194525),(2092,22541666254865),(2093,9445872513899338244253),(2094,391835709717291015),(2095,436889298781020180),(2096,27203708975707367282163756),(2098,68009751991577410062631048),(2099,860291444757594268),(2101,1819516376025833504),(2102,9445872502354197463197),(2103,459401799561175046),(2106,1139547610023649464),(2109,328780366661976081),(2114,15089828488003660734473),(2116,238718270792957957),(2117,85772108308513),(2119,5903647236803349586053),(2121,139104932995303),(2122,224857711657009),(2125,14765744324),(2128,53327991832584),(2129,29139474219027),(2131,1139547611433074913),(2133,1677885448),(2134,40134926082068),(2136,77380587588826833874542796),(2137,16980336836),(2140,75264155698159163523276841),(2143,1044961022799741061),(2144,1819487788119498793),(2146,141304224686176),(2147,727939572700690847966047551493),(2148,127008962584740),(2149,67405252188283597323616392),(2150,1139536614974398628),(2152,3209981195944173215769),(2155,32989308690452),(2156,29140078297108),(2157,47832447229977),(2158,238713322386694149),(2163,108309143937125),(2164,22542404427784),(2165,508962286787174408),(2166,125908712800453),(2168,92368641335345),(2169,53330475188249),(2170,1747451636101980164),(2171,364833905914200072),(2172,391853301903335431),(2174,74357498236005664011919492),(2176,16106528809),(2177,3579060193705750372372),(2178,1076416942568824873),(2179,436891499951816733),(2181,1153058410315260105),(2185,508963389520404559),(2193,9999933465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739531 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e843b780c11ec9 0x184488837f0556 0x76c7bb824d048e 0xdfc69c43018dbe) (w 0x19cc3f7876d072e 0x30c458805711b2 0x14d2181c20f02da 0x1914088867f0a5e)) (q (w 0x228c3cd83ff09fa 0x2ef43ce83a107c6 0x120c23e8c170e66 0x20944698303090a) (w 0xc0416c82db0592 0x30c458805711b2 0x231c36f86d901d2 0x22f2181c16d041e))) (q (q (w 0x724451805913b2 0x34c782824d11a6 0x76c18182d11436 0x30c458805711b2) (w 0x83c46386d902da 0x46c5b489028607 0xfa415387a10ede 0x12140d780d307da)) (q (w 0xbe418f8fc901c2 0x7e444083a105f6 0x83c463830310da 0x22c402b88d903b6) (w 0x52a107c16d0186 0x1e743cd81110182 0x21b418082c907c6 0x220442b81051b66)))) (q (q (q (w 0xe441d28397074e 0x1b64107873118de 0x30c458805711b2 0x306074889302da) (w 0x7f47828caf1145 0x215c0828db310da 0x22044498391074e 0x15c46c81db1a06)) (q (w 0x1edc155876c841f 0x91c2fa83f51222 0x231c1bd8c2b1e0a 0xe94397856b041e) (w 0x4146d9886d072e 0x224c1c883a710ae 0x304681888101d2 0x22c402b88d903b6))) (q (q (w 0x34f2107c16d0186 0x341445e83018b1a 0x21b40ed8f051146 0x83c36a872b17be) (w 0xe9c42b81051b66 0x220407488930722 0x23640ed80c11a06 0x5b406188b100ae)) (q (w 0xc0e0d783ec841f 0xe44181420f841e 0xc9a181d1231b66 0x1e844a7876f03a2) (w 0x17403382ab104a 0x93412388d300b2 0xa5c463866306f6 0x3c1445188b103fa))))) (q (q (q (q (w 0x32ba193c1db10da 0x1cb4682432b8b1a 0x6bc19583ed117a 0x76c4368f051146) (w 0x15c46c88930606 0xfb41cb832686f7 0x24440d7837b01a6 0x2a8442b88930606)) (q (w 0x414458805711b2 0x3a41078aa110ae 0x76c0608d031102 0x30c458805711b2) (w 0x128c26f420f82da 0x652181c5c50b7e 0xc0c45e858d03a2 0x7f414b88c70cda))) (q (q (w 0xc0a193c825020a 0xcac45e85c508fa 0xc0e082843d064e 0x153c10f8c2f0e09) (w 0xc0c451806d0492 0x129c3cc87d50f22 0x21b416c82db0592 0xe5c39683e31b66)) (q (w 0x5bc07488930722 0x3046818881020a 0x22c402b88d903b6 0x83c142816d0186) (w 0x111422a8cb6843f 0x1ec446388cd0bc2 0x3a4449886d03f2 0x76c0608d031102)))) (q (q (q (w 0x30c458805711b2 0x3dca181c8a302da 0x42c617835b0e0a 0x9240a7820b0a9e) (w 0xc14451830300da 0x76c0608d031102 0x30c458805711b2 0xc0e074889302da)) (q (w 0xc3368e691d79 0x14d44a184a9118e 0x52c5e2867f0a12 0x13dc02e8061022e) (w 0xb6c41288d309fa 0x76c0608d0305b2 0xf24181843d041e 0x15c46c821f07d2))) (q (q (w 0x5bc0b680c31162 0x9441f782148007 0x7e40fb87b104a6 0xf24181800310da) (w 0x340c440830507d2 0x15c46c81db0182 0x224c0b680c31162 0x87c330816f01d2)) (q (w 0x7442ea4003835e 0x22f42ce82158b1a 0x228c4c6867f09fa 0x1740368061178a) (w 0x234c27b81af1eca 0x21b416c82db104a 0x23640ed80c11a06 0x5b406188b100ae)))))) (q (q (q (q (q (w 0x89210fc16f041e 0x94c27b88cd00b2 0x231c3ef83911842 0x87c0fc835d1b66) (w 0x220418281050006 0x23640ed80c11a06 0x5b406188b100ae 0x16a001c0e91126)) (q (w 0x231c12986a5012a 0x23640ed823b03f2 0x1745ea84a6812b 0x242406b809510da) (w 0x45c27b87b91eca 0x25646c83a70376 0x215a074c9811ba1 0x22041078003012a))) (q (q (w 0x23640ed80c11a06 0x5b406188b100ae 0x2da420c85308007 0x12142b887a112a2) (w 0x1cc439988cd050a 0xbd436c86df1fde 0x268c074800e812b 0xc140f881f715de)) (q (w 0x1ee404a8d031102 0x76c449836312ca 0xf240b78003107e 0xe9c1f683e9054e) (w 0x30c458805711b2 0x63446c409582da 0x5b406188b100ae 0xc7c1bc4095812a)))) (q (q (q (w 0x30600181db01aa 0x2762074c24310d9 0x7e66c48ad71922 0x20940e9808b0171) (w 0x2cfc1f682c705b2 0x3a443684f903f2 0x168c23e8bfa83f3 0x1c5c39a8c3f0b8a)) (q (w 0x15dc1f6873305b2 0x21b421e81f9117a 0x23641d380e90d4a 0x128c4a841f980ae) (w 0x441c5fb8c3f182e 0x14c2107c5770b8a 0x11f427084a10946 0x112c59f8b9e843f))) (q (q (w 0x2544339840f0bce 0x31d2112c7a30fea 0x113410081fd00b2 0x11dc62b8483118e) (w 0x129c3ea821f044a 0x1cd436a87171102 0x1ccc7e48c6d182e 0xb4416482c703b6)) (q (w 0x87e43682d9104a 0x2202112c297178d 0x11245be82ad0efa 0x2e402c80710492) (w 0x291429483ef044a 0x87c2b585790ae2 0x83c45e81d309fe 0xb2416888250182))))) (q (q (q (q (w 0x228c1f682c705b2 0x21b407486a503f2 0x76c0b783a7012a 0x15c001883f11b2) (w 0x2560b680c31162 0x3062b5858d0515 0x3c28880f90a46 0x21b2074c02300e2)) (q (w 0x22020fcc05921d2 0x83e2888b59050e 0x3a10fc4d71b5d 0x23c12e8077041e) (w 0x8c074882503f2 0x22c402b88d903b6 0x22043be89a281d3 0x73c48f815f041f))) (q (q (w 0x236410f88bd0b1a 0x144407c88b100ae 0x33ac1b188f2843f 0xa5414b8193019a) (w 0x76c48f88810412 0x3046c4851101f2 0x23640ed821f1146 0x33607488b100ae)) (q (w 0x224c4d1836312f5 0x22020c9c2511ea2 0x3dc107420991e6 0xfbc0c988bd1c36) (w 0x15c46c8d3d0ed2 0xda410440f781f2 0x3e40e781671c1a 0x22f45398dd68327)))) (q (q (q (w 0x30407b88a30326 0x23640ed80cd001e 0x30607488b100ae 0xb54166877f063d) (w 0x340c1f682f905f6 0x440fb88810742 0x20fc46c81db0182 0x30c45880570006)) (q (w 0x30604a885702da 0x7dc44083a104bd 0x30c458805711b2 0xd8c0ae40cd82da) (w 0x59a07bc8931346 0x23643be888106d2 0x33407bc0f700ae 0x76c0608825039a))) (q (q (w 0x215c07480f91162 0x30c001883f012a 0x17ec2f440c182da 0x6541098b3f119a) (w 0x296402986e70de2 0xdcc5be891f065a 0x57c29489a31342 0x21b407c858d02ce)) (q (w 0x22c41af89ce819b 0x268a0c9cdb1117a 0x64c0ae42099ea2 0x3e445888bd0412) (w 0xa5419683c08327 0x64c0c78195070a 0x22c445e820902ba 0x33445e8b3d01f2))))))) (q (q (q (q (q (q (w 0x15b47aa415d9162 0x32a47368bd9074a 0x209462a87b91a0a 0x73c0e688bd14e6) (w 0x15ac09041939162 0xa4018800b1a0a 0x22f42c68a448243 0x21b40c9815d0242)) (q (w 0x215c07c80e90182 0x20fc46c8707012a 0x30c45880570006 0x6dc45e409582da) (w 0x2914074c58d0183 0x1c1c06680c08243 0x3064588121034a 0x39c2418487003d))) (q (q (w 0x127c3c187cb0ede 0x11d425387171eee 0x3f2439a873318da 0x15ac2ca8585182e) (w 0x9341f1816f0006 0x30c458805711b2 0x148c04a81db02da 0x1c400780bb0a22)) (q (w 0x30402c81f9104a 0x20fc0ed80f90242 0x2540b680c30006 0x6a442b401f90da) (w 0x7e04a801f00e3 0x3e40d281db01ed 0x296c0ca40c180e2 0x7dc0f980cd831e)))) (q (q (q (w 0x69402b80c10052 0x1c4074807101f2 0x2240d9882480e3 0x5b404a801f00e2) (w 0xc41f80c31162 0x7e23c83f68007 0x2db2038c3a71a8d 0x2d04328863f192e)) (q (w 0x3ba41ba83710ea6 0xd6c12b8092812b 0x2ab400680a70166 0x21f475081d5051e) (w 0x266438f8181077e 0x162c3a3874f1d32 0x11bc7748c5d165e 0x3b941da84950912))) (q (q (w 0x143404a87030a8a 0x3062d68d7e812b 0x1e52061c5e313f9 0x3e442b40e78802) (w 0x3de2c2852281d3 0xe7c42b8d2f11b1 0x3e45a741218742 0x5b61b3816082bb)) (q (w 0x63e28880f30a45 0x25ca0c9c64f1cdd 0x7ce2f18e8f0c3e 0x7e601680c9001d) (w 0x2404286990875 0x14942e78f4a8413 0x945bd420f999a 0x57464e81670a46))))) (q (q (q (q (w 0x2b7a10fc1cf0b1a 0x3c22c80cf0e52 0x173c0b08c9d02ce 0xf6a067c5231602) (w 0x292456f8c9d1936 0x33c37a8511001e 0x16c46ff820e819f 0x6cc68340cf819e)) (q (w 0x11bc239859a841f 0x94e3248d6684a3 0x2dda12ec4051a21 0x1b9c372892d07fe) (w 0x29e16180a684bf 0x344a107c3d1041d 0x162423a42878df6 0xab638e84748517))) (q (q (w 0x93a038c2df00e1 0x93e04284e72032 0x422161c7512215 0x10cc61142cd8012) (w 0x2db4078843285ab 0x1d4c774809516a2 0x44145034095a0ea 0xc9e17e88588607)) (q (w 0xcae06a83ef1415 0x24d2169c2d30d65 0x158437b437b82de 0x314064854306fb) (w 0xdfe33c8fae8193 0x28a2053c4bf014d 0x23721dac06300be 0x1bc45bb43bf96e6)))) (q (q (q (w 0x35e21e0cced07fe 0x116a1edc4730b5a 0xf7e69683ff188e 0x12721f0c46f1b3d) (w 0x28204ec3fd013a 0x10d467343e38536 0xc3409b835687ef 0x109c22f43fd8e06)) (q (w 0x1e042a1443180f6 0x111607c89848883 0x102a22cce7b0a45 0x275c67c445f87c2) (w 0x3416644799a3a 0x14840638568859b 0x120e14183ea818f 0x53a26fc4091889))) (q (q (w 0xa0c01c44e1876a 0xfb41e98ef68507 0x13fe0e487b91de6 0x1434666847912c1) (w 0x152e2628c6a8a5f 0x2cc05b81cd0141 0x158616086a08aa7 0x15c62008abf1a89)) (q (w 0x178460f899b13c5 0x21ac1b7883c8b63 0x17ce25088708bd3 0xad61c1828f0569) (w 0xe0e50d86d912f9 0x298407080151279 0x12767d3849c8beb 0x184e41880df1091)))))) (q (q (q (q (q (w 0x5c1fa461f90e6 0x14c436d8fba87eb 0x44c80e46998a6e 0x53c16886b1821a) (w 0x1b4e0d783e907da 0x1b5608681131451 0x1c161e983cd0ed9 0x3e42384c0df1f09)) (q (w 0x26ba395c701085a 0xd343b945178a2e 0xd6a19bc305066e 0x8b456982c18582) (w 0x2cc421b472f8e02 0x12dc566813708ea 0x345a4862506b6 0x144437b83890e42))) (q (q (w 0x9ec38085e3060a 0x1c8407983368e43 0x144437b838b070e 0xcde18285e30e02) (w 0xa741c5c0f30675 0x8b413e81fd0c02 0x1c8619b83050bc6 0xcc4300867b0ac1)) (q (w 0x1cbc1ad835704fa 0x12dc19b8305018a 0x178c39086251692 0xa7419d467b8e02) (w 0xab239dc1fd0c02 0x24472642ad93f6 0x34421b86f7055a 0x1cec13e872f026e)))) (q (q (q (w 0x2d2431284b70cf6 0x1c0400683370e42 0x11d2068c3050bc6 0x1bdc28790ed0472) (w 0x10dc029835b0712 0x329413e83050c42 0x1a5c38085e30fb2 0xab653c800e8473)) (q (w 0x8e431482310006 0x8e638085e301a2 0xab600782010559 0x3442f186250462) (w 0x1cbc56643378e02 0xab41188b4900a6 0xcdc06883050bc6 0x1cac201800e8713))) (q (q (w 0x178c19b83890472 0x344156423981a2 0x10d47c840d18bc6 0x8e406883378e02) (w 0x144c50040d18bc6 0x2934548885c8473 0x141c29a4389829e 0x1edc3df879f1966)) (q (w 0x7400f84cf098e 0xb6c5168f05142a 0xd7c81290128c43 0x21a2314c3051632) (w 0x18c4456883b1886 0x28b444a467b8c6a 0x20e2390c85f1062 0x1c0430d86291e02))))) (q (q (q (q (w 0x18bc44e863510ce 0x18bc45580d10c66 0xb6c436472f81a2 0x3b4a39dc3c907ce) (w 0x178c1f383ed0336 0xc14068861b0c32 0x12e416282c70e7f 0x1cec1ad8053086e)) (q (w 0x186431a8633060a 0x1cbc068861b0e02 0xa6c05942c58722 0xe1c39f827d21e2) (w 0x2fac0078093152a 0x10dc23784b9095e 0xd4c1ad832f00a6 0x18c431983050bc6))) (q (q (w 0x18a457d83910e5e 0x279c31a861b0e02 0x12e6068862f058a 0x20a442081bb0315) (w 0xf241f382db10d6 0xb1451f89e70972 0x1c0431486350722 0xb1639780d10c36)) (q (w 0x12e631481af1051 0x13dc29a85090769 0x10347eb879d022e 0x15c43586291052) (w 0x127c768473b8972 0x1ccc398805f0a12 0x53c29a8909086e 0x3b4c0858053183a)))) (q (q (q (w 0x1cec1e483dd06b6 0x20a402b886b0972 0xb5c167886910ba 0x18cc18285e305b6) (w 0x186420686350c62 0x1c04068861b0c52 0x17c3bb43dd8e5e 0x53c0a585351212)) (q (w 0x2a841e4835b0216 0x20a425c886b07d6 0x1034182830f10ba 0xcea25cc62900ae) (w 0x26b428285098e52 0xc1408580530a6a 0x34431982c5081a 0x1cc619887288c33))) (q (q (w 0x188441e83a7104d 0x1cc419d81051676 0x15c20685e70a0a 0xf9c1ab82c50972) (w 0xc1430c835b0792 0x186c314872f07ba 0x34431a86330e02 0x14d40cc8530858b)) (q (w 0xd6c1e483eb058a 0x186c20683050c32 0xb161ee870101a2 0x186c38086290cf5) (w 0x1a52162c2c501a2 0x19843e686ad055e 0x131c00f86050f6e 0x3c1450a81db003a)))))))) (q (q (q (q (q (q (q (w 0x1c8416d83ef078e 0xb1442f8831112a 0x18cc2f186090bce 0x1c04314840d0c6a) (w 0x7639780d10c36 0x137c361855b1351 0x149c2ca816a855f 0x30cc6138567080a)) (q (w 0xabc00781371ba2 0x10bc28689ad0dee 0x178c380801d086a 0xabe55d801d860a) (w 0xcec39e84971aad 0xb1626f82010d86 0x18b46c884bb0ac1 0x1c0409c82310a92))) (q (q (w 0xb1608382c487bb 0xf7416282af001d 0x178c380850d0dee 0x74068862f060a) (w 0x7f41dc833a855f 0x21fc11682c0858b 0x74182870104fa 0x219c515881e845b)) (q (w 0xcec1db816a8583 0x30cc2b3822d03fa 0x2a5407983051ba2 0xb021dbc5e30e02) (w 0x202a160c1af0712 0xb06160882918aa 0xe1c13e8b1b10fd 0x7418289591492)))) (q (q (q (w 0x178c3808a9501e6 0xe1c048818e8713 0xf7686684748773 0x9f434e83b90e3a) (w 0xedc00e834d0c5a 0x178c3808a95070e 0x2ca1dcc389065a 0x9dc147829b1626)) (q (w 0x29c00580930772 0x1c041c4834d0c5a 0xb04006801d0bc6 0x18d41db810b025a) (w 0x142406886330c5e 0x3443198511060a 0xe44284409381e6 0x18cc28883050126))) (q (q (w 0x1a82049c0f301a2 0x148a053c72308e6 0x178c18286f70122 0xe1c28440918e02) (w 0x1bdc06886330122 0x24638085e3060a 0x43b423a85930a4d 0xb1443f827d0d3a)) (q (w 0x74048871d0e3e 0x1c042f183050dee 0x355c2ca85288123 0xcb430283dd078a) (w 0x1d3214dc50f21da 0xc19d42c18b26 0x9f458d869d0536 0xc142f1870110fe))))) (q (q (q (q (w 0x24400e80d10c5e 0x219c780889c8123 0x125c294429b9156 0xb1620281db0c0a) (w 0x15c83783a51141 0x934123889500ba 0xb6c5488f0507d6 0x20fc14d886d035e)) (q (w 0x18cc2f18609058a 0xabc068862f0c6a 0xa6e15780d10cf6 0x18b20fec1fd1bb1) (w 0x18bc38082310d42 0x9ec237801d01a2 0x178c20281fd0122 0x3c58c829a858b))) (q (q (w 0x1a8214dc093058a 0x90441f42c584f6 0x18b4162822d0216 0x41c07f800f0462) (w 0x18bc380829b01aa 0x11bc049801d01a2 0x7f62f1840503fa 0x69445e85d910ad)) (q (w 0x1d6446c84d51542 0x15c6ae82db04e2 0x22c443688d31146 0x12ec25988d7045b) (w 0xc3c30485e70ac2 0x18b4346862f0c6a 0x742f187010462 0x3443198631055e)))) (q (q (q (w 0x2c4c25d822c84e3 0x1a3446b830f0d42 0x24406a8240845b 0x179c116827704f6) (w 0x18b431a862f0c12 0x18c4157801d0bc6 0xd6c08580d10c66 0xc14380823104e2)) (q (w 0x4c4586401d907e 0xc1400e835f045b 0x1a0c1d98090803b 0x8043618beb0676) (w 0x7400781071632 0x18c418285e303fa 0x206200ec09301a2 0x762048c1b50366))) (q (q (w 0x123c24e40938166 0x34624c849b092a 0x149429085850599 0xc2c4bc41fd8a1e) (w 0xfe427884648403 0xa9c23e89508483 0x305c1f683e90e6a 0x37c0dc42718ef6)) (q (w 0x2eb482e8a288373 0x7ce31881f284f7 0xd24484804118c1 0x10608e8ee31ff2) (w 0x16fc2e1856d1ce1 0x8741a3429b9cda 0x177c573421d868a 0x7ce30481f2855f)))))) (q (q (q (q (q (w 0x3372162c7531a49 0x18bc271432d8ea6 0xe262898c02870f 0x2cd21dbc75316a1) (w 0x10bc47243b98b06 0x113e07f844e87bb 0x428a23ec40f0ac9 0xbc015448f81b2)) (q (w 0x115603684548057 0x118a24ac06d0da5 0xa540ca4499811e 0x33224dcdb1019a) (w 0x33225ccd4b1d36 0x4747db44e391d2 0xdfe1fd837e8a13 0x281a01cc3a50071))) (q (q (w 0x13a426045139326 0x158613b8b148a6b 0x1cca2b2cce5118d 0x116a2b3c7170a9a) (w 0x5dc212869d1626 0xa042f745d98c7a 0x1866099800e8bbf 0x350a30dc75515f1)) (q (w 0x190c690462181e2 0xaac15886148c5b 0x112c00f84488c5f 0x19ee7028880803f) (w 0x12ec34582770d45 0x94c1318a071fa2 0x24b427c8d0d16c2 0x94e328870d0dce)))) (q (q (q (w 0x27a2341c64f1a41 0x122c2ed46958426 0x5642ee45db8bae 0x1b4e2c68cda8d87) (w 0x282a37bc3ef19c9 0x15fc65e471d8812 0x2644a7471f8a1e 0x2dbc37a89168133)) (q (w 0x143c2bf891e8e43 0x1cc60998d8a8e5f 0x2f2a39dc305133d 0x16843e7473d8b2e) (w 0x52c84281508e7f 0x11b45d183328e8f 0xcce79d85a30b3e 0x112a3a4c0f902cd))) (q (q (w 0x1fec3d683b521ee 0x31323a7c6930ff2 0x30642264773885a 0x103c235477787e2) (w 0x1dee53e834488d7 0x281a176c2ed1295 0x11e4611477f896e 0x8450547838a1a)) (q (w 0x33a401189d08f2b 0xe9c72c479b8de2 0x1ec60e18e088f5b 0x1ede37c8c37137d) (w 0x423a3e0d0f90ee1 0x17cc23647c581ea 0x9c613885c48f9b 0x18523eac577074e))))) (q (q (q (q (w 0x18bc1f582a50552 0x19fc484902a8c2b 0x16940d888eb022e 0x1f6e08b85368fb3) (w 0xb4a3b6c3cf0ed9 0x168c2de42d38cd6 0x70c3ea45bd8992 0x4540d780388cd7)) (q (w 0x120451740399a76 0x1fbe0878c628fd7 0xe261c48bf508e9 0x208a00dc01b0f75) (w 0x1d544c547f59186 0x58404483728ff7 0x15c423047ff82be 0x20ae1fb800e9017))) (q (q (w 0x14345978ee91375 0x21c609983f690b3 0xc9a0aac1551911 0x3b400742ff85fe) (w 0x40c48243279942 0x21f6868888090e7 0x335a43fc39b17c9 0x15ac4da48e5822a)) (q (w 0xd1c155902c91d3 0x24e2479c2f7121a 0x116a480c0ff0b12 0x1f647354903884e) (w 0x170c73684a10076 0x53c2d28cc511d6 0x1f8a250c1b11212 0x3c1868d5f0a2a)))) (q (q (q (w 0x4d43988dad15d6 0x154023845c8e63 0x1f8e2c686208fb3 0x1302483c4970d15) (w 0x24b2260c4230b5e 0x108c5aa49118a1a 0x2aec0608c46923b 0x3a491c703026e)) (q (w 0xd62493c18f148a 0x24d63738511027a 0x22a249cc021001d 0x15c452494380ae) (w 0x253e3ae8d0e9297 0x3e425c849b0c01 0xdc443281cf0b1a 0x1ad400186008937))) (q (q (w 0x18c42f181771a1e 0x255e85c885e92ab 0x27b420484971959 0x259631885e3217e) (w 0x178c37c8a95001e 0x16e44aa894e92e7 0x1a263448dc2929f 0x255673989571129)) (q (w 0x3a4abce731f61 0x1cdc3a08a95217e 0xf7435082771b86 0x39cc5a083370a1a) (w 0x1be42f18631003a 0x376c4aa88aa87bb 0x255c1ee801d129e 0x5dc00e86f91b42))))))) (q (q (q (q (q (q (w 0x224c4a786310bc6 0x38b21eec94f2126 0xcdc540830d0a2a 0x80a28ac6310bc6) (w 0x32b40618299134a 0x102455f46a1803a 0x3043ae47378d42 0x2bb41a590ed0472)) (q (w 0x189439b86a11a1e 0x18c437c8623085e 0x2b3447e42398bc6 0x18046e1851504ee) (w 0xd2e00e86310bc6 0x1a2415f82771599 0xd2c24988bd0ea6 0x1cdc11c8d0f14ca))) (q (q (w 0x18c42f186f90d42 0x8e644983dd003a 0x2b340538aaf12e5 0x1a24053c27704f2) (w 0x7431885e30ea6 0x376c3ae42bf9a1e 0x124c15f434b914a 0xafc0538dc2857f)) (q (w 0x343c2f1834b0ea6 0x29e00e86311b42 0x80a15fc6d918dd 0x74656829912ca) (w 0x1d4c452434b8186 0x1c8c4b944939bb6 0x11bc239868904f2 0x18c400e85e3086e)))) (q (q (q (w 0x188c118834b07fe 0x124c1a580a70c4a 0x178c37c8da11a1e 0xf7411c801d0c62) (w 0x259c45e401d9126 0x224c73983dd003a 0x38406c87c0803b 0x11f4053c46d0296)) (q (w 0x8e674188928463 0x204a1a5c7810a5d 0x188400743dd9b46 0x16344bf443799b6) (w 0x26ec6114493820a 0x3f450545158a1a 0x741fb85151b3a 0x33a28ac50d15aa))) (q (q (w 0x1c4c41f80cf81fe 0x8e41b08de70df2 0x332c43640ff9126 0x8e407f88810c47) (w 0x1a261d287a281ff 0x3fe07f801d118d 0xe84350c2bf0631 0x2a4239bc6630e47)) (q (w 0x218c3c0c3a1035e 0x3fc11c801d0c46 0x4145228ca08c47 0xc141b08dcf0b1a) (w 0x7431188810f83 0x4f24a7c2391126 0x2acc61a413d934a 0x24d24aacb2d155a))))) (q (q (q (q (w 0x41c51b8729134a 0x18ac3898955001e 0x2b5409f87250df2 0x3fc11c801d06c2) (w 0x2a8207fc893129e 0x332c426493585b6 0x3fc3118880929f 0x4024640809481ff)) (q (w 0x229a311c7531bce 0x2204311885f0fda 0x162c04f8de701aa 0x23648048753076e) (w 0x8e4449801d01fe 0x376c31188aa81ff 0x23a44e446239902 0x23641d0886711d3))) (q (q (w 0x2304440862312af 0x28dc09e83588c47 0x2554067800f020e 0x1f0431587110e26) (w 0xd8456a86f90d0e 0x8e400e80ff0c46 0x27c3db40cf9126 0x4d445580ff95aa)) (q (w 0x8b419380fb06b2 0x20e437c8361060a 0x72456a8a82827b 0x1c1b08117116e) (w 0x4f609e8867116e 0xa6a193cad5013d 0x1ee41f682d10592 0x1f061d088e88c47)))) (q (q (q (w 0x4f444088671182 0x25564688893019e 0x259600e8239064e 0x188e2d281b70c45) (w 0x14524b9cabf1055 0x1f044684515826a 0x7411c895492eb 0x145628a889292ab)) (q (w 0x165c2ab8ccd12e5 0x1b4544885112f3 0x227428685151072 0x2204433895515aa) (w 0x8e444980cf027a 0x14564b288ab003a 0x2afc4b9830d15d1 0x3a1c74b894892ab))) (q (q (w 0x1434666842917fa 0x21442cb89749293 0x252444e806d1512 0x252628688c1199a) (w 0x1b40788a8910a1 0x25cc495889d1846 0x24ae2868949157e 0x255a395c6f10e55)) (q (w 0x20e449588ab012e 0x4f4440851506ce 0x8e400e88c110ce 0x228209ec0cf1126) (w 0x14565c588c5163e 0x376c44a8b1f114d 0x4f428ac8810a2a 0x74449836106ce)))))) (q (q (q (q (q (w 0x332c6ed883c90cf 0x219c495c8351062 0x22041b3813d003a 0x403a433c89306c2) (w 0x3640a3446b88d6 0x13540e4846b0222 0x29042b686631666 0xed423e87ce88d7)) (q (w 0xcca4a4c0d90286 0x2ccc0e4814b1966 0x15b423589490cc6 0x21ac235ca41198e) (w 0x217442f81c9012e 0x7443388631052 0x22041b3813d0472 0x35c2433c89306c2))) (q (q (w 0x16144a4c47509e6 0x203c7458035086e 0x26cc80f8059087a 0x38406c80df1082) (w 0xcca4abc3a101aa 0x3844ab81c918e2 0x217c04b886b0e6e 0x8e400e88631052)) (q (w 0xd844408367027a 0x255e433863d1126 0x25963b8805d0499 0x170c2b584c31005) (w 0x30ac2e249738b7e 0x167c2d18ba308da 0x72416d896512e6 0x78c06c80e101aa)))) (q (q (q (w 0x1cac29149659102 0x22bc30f8597086e 0x18f41b38ccb12ca 0x187e1b0888101aa) (w 0x2312395c7710665 0x187c4538097144a 0xd8444081c906ce 0x25965d487728c3f)) (q (w 0x10dc2c285951291 0x201c411805912ca 0x23144d590592142 0xd9c44080970c7a) (w 0x1d1c199494986c2 0x220451289488e8f 0xfaa4a4c3610392 0xe7416d814b0d62))) (q (q (w 0x428403081c91356 0x7430f8949114e 0x224c1b08881027a 0x255c495895710ce) (w 0x22041b3813d003a 0x209a30fc89306c2 0x332c41e839f19fa 0x187c19587fd106a)) (q (w 0x7441a83611102 0x224c1b38829027a 0x209a195c0d50472 0x14344bc48679f0a) (w 0x20f419588671257 0x7441488351996 0x22041b3813d0472 0xcae30f889306c2))))) (q (q (q (q (w 0xd3423a84bb0b69 0x231a1a6c5450a7e 0x14fe440839f1356 0xd3431e8b8f108d) (w 0x15ac2c98a67085e 0x17c41f790b30a42 0x21340f18e310dba 0x4f400e86f90a7e)) (q (w 0x187c28683611102 0x211a1a6c32b1126 0x37c50585711696 0x220409e834d01aa) (w 0xcac30f889306c2 0x187c495823910da 0x332c450434d9126 0x2e9c220453f9132))) (q (q (w 0x72429f84d50883 0x7437c850d19fe 0x187c1b08881027a 0xd34067875d0656) (w 0xcae11c886d1126 0x21b21a6c75d12a5 0x39ec666461f8472 0x2d0c67c8cf712aa)) (q (w 0x33c44986f90a1a 0x4d441f48678656 0x2202433c89310ce 0x1434220492b800e) (w 0x1be445184d50392 0xcac56a8867027a 0x4fc28a461f8c3e 0x74187861f027a)))) (q (q (q (w 0x225404f853e8a2b 0x219e04f88b08a7f 0x1ac0b381cd1045 0x1ae07c844300b2) (w 0x2154221c1c31521 0x332c41e806b100e 0xcac30f853f10ce 0x145409e801d0472)) (q (w 0x4b403e800e80d7 0x7340b68167193a 0x2c9440d416d81f2 0xe843d8884d02da) (w 0x20d4453809f118a 0x145429f84d500d6 0x8e4449832b0c3e 0x2a42035c13d003a))) (q (q (w 0x2b540354515836e 0xc9c42f406b8656 0x5b45ae880e864f 0x11aa29fc7ad1082) (w 0x217429f88290392 0x21ac42f889315aa 0x4f4195861f064e 0x8e400e806b10c6)) (q (w 0x4f607f885e80d7 0x3c3c3db8743124d 0x20c41168edf15de 0x4f407f8305000e) (w 0xcac30f806b1102 0x33c4498239003a 0x3fe04f86ca80d7 0x1ae03580cf1179))))))))) (q (q (q (q (q (q (q (q (w 0x1244d6815b06e1 0xc842a78f96819f 0x3434035413d80da 0x8b64b88ccc82b7) (w 0x8e634b842f0b69 0x54406c80e10279 0x4f603681c903c6 0x290c70a87c110d9)) (q (w 0x1c4c1b088810d4a 0x231c44986370df2 0x76035815b003a 0x1f52035d01f1049) (w 0x3f6c6dc415b8ace 0x3a9c75782690b6a 0xc6400783910456 0x158c4b080d51572))) (q (q (w 0x12c423a83d70ab2 0x33bc4bb84630802 0xbdc37c863d067e 0xc5d58881003a) (w 0x265a190c42917fa 0x3c2da8ab90976 0xc8403d808704ae 0x1c4c5fe850d0852)) (q (w 0x20fa12bc6f90c7a 0x95c4588321a1b6 0x18f45d5888108fe 0x309212bc01d0df2) (w 0x63c291888101aa 0x48418b43278a22 0x22041b882f703c6 0xcae288886d067e)))) (q (q (q (w 0x26da14ec29d0d15 0x11d428b857f0c3a 0x2092235c463084a 0x1d740e484fd152e) (w 0x215a25dc5cd117a 0x11d42c285179542 0x118c2358425058e 0x1d0c46c829d0976)) (q (w 0x20fc19d8d010722 0xcac54e830901e6 0x95c43683270a22 0x1c4c00190c9118e) (w 0x7467f86f90c7a 0x198c2498380853b 0x231c67f88d30eba 0xcae46c80032192))) (q (q (w 0x259c45e81c90d51 0x15ac54e883f0656 0xc9c3a1829d00b2 0x1be431e825710da) (w 0x43244638cff003a 0x40f423a432b8006 0x8cc2c2859511a6 0x22046ee81851996)) (q (w 0xcfc3a188d90656 0x95c4368327001a 0x33fc00190c9118e 0xc241c54233803a) (w 0x209416c8eb2864f 0x1c4c19f83710116 0x432446386f90c7a 0xa7402c825710da))))) (q (q (q (q (w 0xc11983271102 0x1d40074233803a 0x440c42b40818102 0x22041bc8575000e) (w 0x160c29180d5184a 0x13ec28788bd0eba 0x10b43b98c5109e6 0x231c31e8cff003a)) (q (w 0x95c43680032192 0x13ec859875c853b 0x100423284fd09e6 0x33fc31e829d001e) (w 0x41c1b8429d8466 0x22f2195ceab0a52 0x17341c0c4c30f62 0x215c23a90b311b2))) (q (q (w 0x3c19589710916 0x1194230842d084a 0x11d41c084468717 0x173446c875d09ca) (w 0x1bcc19d87e6884b 0x290c5a9885702ee 0x1c942c185970e86 0x173428f88bd084a)) (q (w 0x118c1fc886d0006 0xe2c200800f085a 0x33fc37c871304ae 0x18f4119801d067e) (w 0x30947668378888f 0x1bc4105852301aa 0x140c25981770b6a 0xc86488c70586)))) (q (q (q (w 0x118c1fc886d05b2 0xe2c200800f085a 0x33fc37c871304ae 0x18f4119801d067e) (w 0xa7441288bd088e 0x3e4082837082ef 0xe0428788570a46 0x23643ae84e508ea)) (q (w 0x10b423183f902ee 0x95c1c58401001e 0xcfc67f86f90e26 0x111c31e8233003a) (w 0x236435c88d282ef 0x130c0bb900912ce 0x1004007842d08c6 0x1c4c00e833f0716))) (q (q (w 0x231c67f86f90c7a 0x95c43680032192 0x426c27741778466 0x1bc487e429d8b9a) (w 0x7419f85210656 0xcae37c863d0e26 0x16d429280471271 0x140c2ec84b30de2)) (q (w 0xcac24584250586 0x114c22b829d117a 0x20437c863d19fe 0xa7612b823302ee) (w 0xcae19d8391152d 0x1bd441f8371038a 0x33c0078525010a 0x7419f845b085a)))))) (q (q (q (q (q (w 0x1be431e87130006 0x204412825710da 0x21614e823302ee 0x21b4001851f0655) (w 0x1c4c12b833f06e2 0x1be431e8aff0de6 0x20fc0408825038a 0x214200800f00f2)) (q (w 0x33e00e81770466 0x47406781491005 0x20fc6a281c51162 0x10040078079008a) (w 0x204412829d010a 0x74119817700b2 0xc3c82f83788103 0x35445e80811146))) (q (q (w 0x33e82f88a2810b 0x1ad412141498102 0x18c40f98d0f0c02 0x70c4e488c70bc6) (w 0x20fc09080f910ae 0xc04288810292 0x269a042c0d5117a 0x220400e81498742)) (q (w 0xd2c45841779756 0x2364521809709aa 0x220441f81c902ee 0x18fc5d5847f1412) (w 0x35428e808510da 0x22f404088a30df2 0x8ac57f8268810b 0x1aec8258407001e)))) (q (q (q (w 0x143c6ed85090eba 0x282428286f10a22 0x22c400185231756 0x11fc41f808512c2) (w 0x8ae00e86f90c7e 0x43f2119c059029d 0xe8450f4243804a 0x8cc13442578392)) (q (w 0x236412b83470416 0x8ce4408ddb05ee 0x20fa115c22b10d9 0x412c7db42578652) (w 0x234c4a8863708ee 0xfb437c82db05a2 0xfa466283cf0796 0x7404088a308fa))) (q (q (w 0xa7600e81290742 0xcae0af87c518bd 0x220446c81b70539 0x148c28786f10a0a) (w 0x22f44b088b10456 0x154c412429d810a 0x1a7425f8af305e2 0x293c876824316a6)) (q (w 0x18c40f98a79080a 0x424c04f890b1486 0x1444287829d0e4a 0x1be412b85230de2) (w 0x22c41f78003003a 0x228c45e808512c2 0x90e115823b0102 0xa761b68dff0a45))))) (q (q (q (q (w 0x95a178c59f1bbd 0x22c41158243053a 0x7445e808512c2 0x21604088a30006) (w 0x13ac2ee8d1f0ba9 0xfb42068825034a 0x1b41c88449203e 0x143c6ff883f0676)) (q (w 0x148c14e86f50de2 0xc00e833f0df2 0x21b416d80811146 0x8ae4b388d31756) (w 0x2044518ebb0039 0x2b041fb424390da 0x1b40dd82431162 0x4141bc800f10ae))) (q (q (w 0x8ac06a851d005e 0xc3c5d5818f10da 0x2141f780811146 0x1d4c3618094805f) (w 0x122466588d90d0e 0x16b48768475118e 0x234c040852f12b6 0xbc440808512ce)) (q (w 0x3fc463422b8a3a 0x429c24d40ff8476 0x178c3188aed1a1e 0x8ec11588b101fe) (w 0x20400e833f0df2 0x2144b388d30b72 0x2362115c02f1102 0x21b431f90a7148e)))) (q (q (q (w 0x21437c80d50456 0x74017888105ee 0x18fc23f83208457 0x2584458801d0df2) (w 0x90e115802f1102 0x18c4576849b1a1d 0x1bc4121886d01fe 0x258429183b71162)) (q (w 0x234c01788810456 0xcfc04285b912ce 0xa1a017c081003a 0x215c21781c3128a) (w 0x1d742c18597132a 0x20445185b909aa 0xbc28f85190ad6 0x256c4ca408591a6))) (q (q (w 0x22f2121c57f0457 0x146428f8243010a 0x290446c4085805e 0x11fc5d588811bb6) (w 0xbc2b586f90c7e 0xa7633189e08487 0x23643ae83a714b9 0x27c14e88d88643)) (q (w 0x231c04288b10486 0xbc2b583ef0102 0xc8439a408591a6 0x1d0446c82438ad6) (w 0x178c31886010cc2 0x2160178003010a 0xbc2b583ef0539 0x3b6433d429d91a6))))))) (q (q (q (q (q (q (w 0x13540e18441107e 0x27c45e88571162 0xa7446c83b70b2e 0x18fc463886d053b) (w 0x234c0428a091a1e 0x146404088a30df2 0x20fa190c02f0a3e 0x524440836d20be)) (q (w 0x22f4521817710da 0x18dc4b38d0d0e26 0x7437c83210d4a 0x18020bbc0811146) (w 0xc2f181f30d6a 0x7243da41f38c6e 0x28c4440836d107e 0x3ed41f44321918e))) (q (q (w 0x19bc33687170f96 0x127c1d08fbd0e66 0x72406f885712e2 0x11fc5d5883f1102) (w 0x7cc463832110da 0x343438988bd1486 0x1be4352863712ce 0x15ac04088a3003a)) (q (w 0x20fa0bbc177005e 0x5dc04241f3930e 0x20414e88a2810b 0x5dc469851f0a32) (w 0x21b468788c70df2 0xbc0428a090c7e 0x1ecc11f8516805f 0x198c41f8b1f117a)))) (q (q (q (w 0x27c44088d91976 0x228c11d82db01fe 0x21b2042c8d3118e 0x20437c808516be) (w 0x3434001802f0186 0x3c2c48388810b 0x1c0558107117a 0x143419f813f06e2)) (q (w 0x20aa003c86d1162 0x5de07780fd133a 0x32e431f8007107e 0x14345058b4112a6) (w 0x7437c80851162 0x1e001802f0186 0x28ca042c50d02ed 0x171c45e859d0ad6))) (q (q (w 0x21441f80071972 0x2043c1802f1416 0x5de01780030186 0x16742e387651179) (w 0x335214ec56b19f2 0x40c42b829d0216 0x20fc0bb81071102 0xbc65c8a0b010a)) (q (w 0x256c4ae4085800e 0x143465c8085117a 0x90c2904085805e 0x23644b388d30cc6) (w 0x30c46380070ea6 0x22020bbc003005e 0x21944368adf01fe 0x30c0408bc102ba))))) (q (q (q (q (w 0x2144588003005e 0x234c00387530b72 0x5de0bb86f512ce 0x24d44368bab10f9) (w 0x23644b388d30376 0x20fc04288b10ea6 0x1e003801d02ee 0x215c2c690db047d)) (q (w 0x740bb883f000e 0x1e04288b1005e 0xc31f8bab0465 0x7408e81c9027e) (w 0x2144588007117a 0x5dc12b886c82ef 0x22c400388bd003a 0x4fc04088a3010a))) (q (q (w 0xe84827886c82ef 0x23643db836d1102 0x1c5e088b1013e 0xc06188c7010a) (w 0x20fc00e8081005e 0x8b4611400782ee 0xbe3388734803b 0x1dba040c3a10e4d)) (q (w 0x337c7da812b0032 0xd1c72783170632 0x2a42042c2f713be 0xbfc1a4409f834a) (w 0xbdc11e40c3868a 0x162c5c985dc82ef 0x5de1d08176845b 0x185a119c6190c2d)))) (q (q (q (w 0x1452119c233025e 0x143c07b423d8742 0x10842f58e6081ef 0x27d4637423f8cc6) (w 0x95e1e88db68487 0xa762e1854d0af9 0x21aa17fc5971091 0x167c79343219f8a)) (q (w 0x4160828880868f 0xd262c3859908e9 0x43d21a5c3931e91 0xdac440436d8f3e) (w 0xe2e70a88928703 0x118a1fbc8a30caa 0x63c007807b12c6 0x17242e380030e42))) (q (q (w 0x101632a836b125e 0x10960478a6f107d 0xe9c23283ef0841 0x1724490870c8843) (w 0x220417b84250842 0x101632a8663080a 0x108647c871f09dd 0x24cc44082f7084a)) (q (w 0x195442b8405118e 0x234c1fb88d91146 0x1c4c2e389ee87ef 0x1954440836b125e) (w 0x13427d9064880b 0xb1c16f8269104a 0x11ec785404d80f6 0x1c5c02686ad0d66)))))) (q (q (q (q (q (w 0x10dc63787351ef2 0x39740ed81e70b1a 0x19540038663119a 0xc13a404d8742) (w 0x231c12f89830b8e 0x23644698405009a 0x2d32026c8a307ee 0x162c13accbd17a6)) (q (w 0xfde38686e30dce 0x1343a988a30caa 0x2d8404681d4809b 0x24ec0c082cd0312) (w 0x1b9c2c585230e96 0x1c737870d0dc6 0x1d5c49786512046 0x9dc3458cc0880b))) (q (q (w 0x98c6c344258572 0x98e27c86d10a26 0x276413184250d45 0x62425a892d00f6) (w 0x1c345a082530dce 0x19440038b45080a 0x136451804d0eae 0x2b6c02a85d10931)) (q (w 0x3684001826b202e 0x23c1b78655000e 0x94e451883f204e 0x13bc131c57f2135) (w 0xdbe451865508ca 0x162c202c77f08e9 0x13e45b08cd90afe 0x24c2212c6550eae)))) (q (q (q (w 0x23345f188d90ea6 0x1602216c8d3000e 0x2f8c46c44418ea6 0x234c2778441088f) (w 0x10942168007119a 0xfbc1fc83ff118e 0xdbe451804d06de 0xdae1b580f316ad)) (q (w 0x42c08e8cf91161 0x1f8c42b80df028e 0x714001836b1102 0x23403d8825001e) (w 0x1341b78059010e 0x19541c588a304a6 0x407c409404d9146 0x1054581408d911a))) (q (q (w 0x1db20a3c4f107f6 0x165c66d41c58796 0xdbe37d891c86d7 0x17121c5c4712161) (w 0x160c1c544159746 0x10968768cb88717 0x3e44d9442d94ce 0x19fc08b84a08883)) (q (w 0x11ae5ea87a088af 0x115a238c4231ae9 0xffc1d744578b4a 0x11ee5ba8880875f) (w 0x1fea01cc3d10071 0x15ac4dc447d89ea 0x12262d189dc88ff 0x124e1d085771371))))) (q (q (q (q (w 0x1cd224cc76b1101 0xc24440449b8cd2 0x12861b38c8c8613 0xa9c86c90610631) (w 0x16fa259c3e907da 0x19f430d44bb8ada 0x6ec06f90d8897f 0x31bc1408fbe8a13)) (q (w 0x144e1ce80d307da 0x11363f584cf0899 0x9b228ac1331a89 0x2202198c2690662) (w 0xcd444041f183e2 0xce619c8880866b 0x22021b0c3611101 0xcf4440433b8676))) (q (q (w 0x4261878108867b 0x2202080c1011101 0x3cc44040ed81da 0x3ee07d888081e7) (w 0x2202197c32f1101 0xda44404107820e 0x7de0fb888086d3 0x220228bc9131101)) (q (w 0xd7c440435d86ba 0xc16182888086bf 0x2202183c3071101 0xecc44043b18762) (w 0xdc618783708767 0xdca1bac30f06e9 0xc3c1014373861e 0x61618781848407)))) (q (q (q (w 0x22021ddc3bb1101 0x292c4404519923e 0x14fe51b88808a3b 0x22021e1c3c31101) (w 0x2c14440454f9602 0x158e52488808aa7 0x22022bac9e71101 0x2f34440435986b2)) (q (w 0x161e5e588808b03 0x22022cccbe91101 0x2cac44045b58c56 0x173648b88808b93) (w 0x22022e8c7df1101 0x2cb444045d9935a 0x186669f88808c2f 0x220230eccd11101))) (q (q (w 0x37f4440461f9a82 0x18c656f88808c57 0x220231bc30f19d1 0x27dc440463d8e72) (w 0x19c66bd88808c7f 0x220233ece071101 0x3a94440469d9e06 0x1aa649b88808d47)) (q (w 0x220235ad00d1101 0xc3c52f44038806 0x1aee18790668d73 0x376a361c9eb1101) (w 0xc3c21946cb861e 0x113e22788808867 0x3320c7c18f1101 0xc3c81f40cd861e)))))))) (q (q (q (q (q (q (w 0x1be665088808da3 0x2202055c0ab1101 0xc3c16a472192b2 0x256187809485ab) (w 0x342156c2ad1101 0xc3c27140d1861e 0x1276187849c89c7 0xb320fec30f03f9)) (q (w 0x18a444042cd861e 0x12e618784b88c53 0x22021dfc30f077d 0x1cec440472f8e5e) (w 0x1cee39e88808e73 0x220239ec30f0f35 0x3b7c44047419bfe 0x1dae53488808ecb))) (q (q (w 0x22023b6c30f0ffd 0x5544404327864e 0xa26187828882ab 0x22023b9c9011101) (w 0xc3c1d7477f9776 0xcc61988880861f 0x42221d7c1dd063d 0x1c440d478381c2)) (q (w 0x129460c895080e3 0x198c14889f90562 0xc1c1d8833a894b 0x5ae2ae816a8f37) (w 0x176415686f119d9 0x2ac22d84650092 0x1a261cb8688855b 0x241224dc5730935)))) (q (q (q (w 0x1b44302479f99b6 0x148429486f101fa 0x3f607e8a8a8da3 0x34f428882cd1271) (w 0x248a210ccbd0842 0x3b9c00747ad9222 0x1eb63d6850d17e6 0x23323d8cab71199)) (q (w 0x11d23d9c50d12b6 0x143449687b30f62 0x151c06384748f63 0x14343718ccd0866) (w 0x89419a40c79222 0xddc36380b307c6 0x15045b08c510096 0xe242158e650dd2))) (q (q (w 0x311c2a240b389f2 0x8961c4813b0182 0x10ac2a38b0708e9 0x175405981d48713) (w 0x24443d684f919b2 0x2ce2868521199a 0x174c2eb84fb03a9 0xe1468b874d0eb2)) (q (w 0x7520b4c16904f2 0x1a7c13b82b90fd2 0x11d42778ce10982 0x12c05981690ad2) (w 0x3c1c4853d008a 0x1bec66685210212 0x35f428682250dc6 0x24443d886090f5a))))) (q (q (q (q (w 0x16b40638d7e8167 0x63c062854708ea 0x2ce0598911001a 0x3bc00781330711) (w 0x232063c9111d56 0x1984448874d0722 0x22244468c2917c6 0x111c49f8c28811b)) (q (w 0x269c1c888c711a6 0x1c6c37180d5011a 0x24441c4883f0a7a 0x11ec286852107de) (w 0x1eb43d880c70166 0x14d423a408d9afa 0x118c0be86b70ad2 0x23427c8cd90baa))) (q (q (w 0xe2429e80450096 0x2cc488850d0856 0x336c00786e3018e 0x89406380b301e2) (w 0x143406380b301e2 0x143429189110f5a 0x269c1cd88f28097 0xbdc18d81e703d2)) (q (w 0x23406f8856811b 0x23646388d9107e 0x2242059c3ad1371 0x234422882d14ea) (w 0xe4446e8856811b 0x2344e38b610a2e 0x2ec62385af0216 0x314700856b0b1a)))) (q (q (q (w 0x15fc23a8547025e 0x12c2c585891246 0x31c1bb85c8818f 0xdbc085812f011a) (w 0x15ac2c680bb1246 0x11d42a380c51c02 0x12c2c585890afe 0x12c2c489231126)) (q (w 0x15fc23a895b119a 0x236286804b0b12 0x2ee463844711a5 0x149404688cd07de) (w 0x151c4ad80c51c02 0x15fc2c5850d08ea 0x24e2046c04b0b12 0x33b4062c45d1cca))) (q (q (w 0x312063c50d07fe 0x31c05d40c58a3e 0x2334286852507de 0x311c2d7895b018a) (w 0x162c286847509de 0x23402585890afe 0x3b2c1bb86f88177 0x3145b0889310da)) (q (w 0x12c09d8009008a 0x35a434184f9011a 0x16bc2a3810b0176 0x21ec38186e90846) (w 0x3a063c7b30a1a 0x108c28680c5122a 0x12c2d780c71a92 0x11d405d84f9011a)))))) (q (q (q (q (w 0x12e025857f0b12 0x3b92046c2850bbd 0x12c30d8ee91a4e 0x33dc06090ec8177) (w 0x1b3a062c50d1dca 0x1ba419c40c785ce 0x19e432285fe8277 0x4cc0af416987f6)) (q (w 0xa64101417d80f2 0x40442ff8525005a 0x22ba0eac6e50dce 0x79e1d0839f05fe) (w 0x181a112c4850ce5 0x1192142c64d0752 0x19ea15cc6451826 0x1ca2173c17b0276))) (q (q (w 0x3f7a173c2e70dce 0xdec0b341c5838a 0x3cf40f1822485ff 0x33b2112c2731e52) (w 0xa7c019431b81f2 0x2eca019c1ff0c0a 0x235c458800300ae 0x1bc4019846f0c8a)) (q (w 0x192421389bd001e 0x239c1ff845d08ca 0x2a42019c50d1b12 0x56a0ffc0a9166e) (w 0xc8442085bf0b46 0x1f2a0adc85f10c2 0x2f741d385a30ace 0x223445b88510b7e)))) (q (q (q (w 0x2ce4548429f9156 0x76c0ad829f03fe 0x57c46c8605034a 0x15ac2ca8593092e) (w 0x18a430c894d0ee6 0x191418886f10dce 0x1f64287847508ee 0x1434019843b00a6)) (q (w 0xffc22e84650c66 0x24a0adcd8911ce 0x57c30282031616 0x146c2ca8589092e) (w 0x10ec02780530412 0x117423286330a1a 0x56c06888e707fe 0x3624287803308ea))) (w 0x49c3110de2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,165),(3,2040039),(13,3320765255824928448533),(14,8412661166796424061076),(15,11953940559863398596612),(19,66800826099900788803485832),(21,66498963746517840032841861),(23,563000536124063789),(25,8449559159643452285081),(28,8389058585),(32,3210012722241076428825),(37,15101255881),(38,136904298537032),(43,16979533911),(45,18610956659194675678103867431114129412),(53,79172420993049),(56,8412363884684957745181),(64,68725986746421),(66,3726634149045950914598),(70,55531914272813),(72,123155772473377),(73,8449604197289060540569),(74,5132066196407398642239043458498613),(75,9335092916379678318617),(76,72845197002109746018394248),(78,71334740861516989435453573),(79,88518269829161),(83,1825632289472343710699469825843222),(84,508963386433019940),(85,13154541620),(88,594274089346039146732810502280),(89,563000534513197076),(93,1139543211977138364),(95,16980574295),(96,1108009218089869462),(97,2287643987311497232388),(98,9335160512714548895894),(99,77380144857966262831407249),(100,74357276821027540949966995),(102,623988277066311086771828523061),(103,900773254539714580),(104,8449626711985977663541),(105,7315234848),(114,1033125766064871882756),(115,115462211051653),(116,10268876828),(118,84122639949876),(121,10000425012),(123,14698127508),(125,84122639835188),(126,125908846583941),(127,8412616079665275510825),(128,86321663090740),(130,10537312308),(131,10000310324),(132,5756068780064155664437),(144,115458989072437),(147,34155475169369097972744221),(157,1112490274037334068),(158,252570296970159988228904787993),(162,3691421721),(163,72846340952468637108084905),(164,68723168157716),(169,74355948493304302285168775),(170,6789090952890425581620),(173,8449559159643049238580),(174,123708212748441),(180,1085493419445952713),(181,121508518396059),(182,9187307311654644162705),(184,3557163037),(185,136904768167990),(186,37782953708079925550268453),(187,562984041973194793),(189,136901614051380),(190,7933005263191407755399),(191,1033125767164584837124),(194,138551149953077),(196,1035950524204638342),(197,68723637747741),(198,68723167985693),(199,14765154356),(200,247720521440108566),(201,1139547611097391305),(203,554003234219024457),(208,1153060609605869629),(209,18135916674773720695455750),(211,328793011515498503),(218,85771571437601),(220,238706724847099912),(226,30225470027841188217004036),(234,9113736533433304547381),(235,33853944789827131569438764),(242,24741763350557),(243,995413171164913717),(245,56631627210784),(248,95119098552372),(249,136901613125656),(251,92919806599220),(252,98417364869254),(254,986396080735313973),(256,860288146155643045),(257,774711505958502453),(259,1153054010859167904),(263,3691323409),(266,1013431975908974737),(267,103907070287897),(269,10846928735012546469897),(270,88859811125191751070040070),(271,1013411081765462164),(274,110016861775403971802210345),(277,8523409191831168762004),(278,77380587588826834209931424),(279,53332488618013),(280,1967616587058224210081665622679574),(281,1040453574142926980),(284,8892375605649576943782),(286,563012082338275369),(287,666601471911698492),(288,1085495067304075400),(289,563009333827641380),(290,328785314934104086),(295,62569327638966539927036037),(296,1135030266232430748),(297,1121520013615366168),(298,9187564042126064279705),(299,68723168157728),(302,125909182554260),(303,76171514226791410088812745),(305,15101288644),(312,37782510945688110338900000),(314,77380587633869427217940681),(317,119989097514885949906165778),(321,18740600954528664461189142),(322,8707894637619649519668),(323,136904097587398),(324,70126147051750145118994485),(325,123709890969806),(326,8560329707622524969126),(328,563012083211083817),(329,12684894270),(333,309514329740787404001386004512),(334,307038449625354691498689691676),(336,626470504595802700874704461969),(342,8560320688878599569460),(343,9076870067981147463751),(346,12819341489),(347,436900846203306001),(348,8892362087702929637512),(351,68726724927539),(352,1139548160517578940),(353,1139547611433148617),(354,1139547610292166804),(358,702645114753835061),(361,563012081197359145),(362,564564133899063447984381394997),(371,633900564860126732501604532276),(374,132503634845841),(375,132503030603816),(376,53332421566486),(377,4868352777064123154445460496023688),(383,6789122481387425824820),(384,1031448023216136340),(385,348491019297543399011219538910851975536681),(386,12282388532),(387,12550823988),(388,12013690932),(391,70126147137336681323241525),(392,1031438677367398553),(393,569514685130579030131716055190),(397,1031439776878928025),(398,562979092895604761),(401,563012079989465129),(402,62129655521297),(403,103365100068916),(404,3579060203603099983897),(405,48362825751357528080531601),(406,1139547610292166844),(407,103916265185332),(408,70124191552762044386181172),(409,15053106176229332672544),(410,846777896962129972),(411,8560329705974398378119),(412,828760198978109492),(413,846774597487591476),(414,846777896022474804),(417,56628540227631),(419,563003285842878544),(420,139103053660317),(421,252558206088528760762347610118),(422,9298280541413258748088),(424,855785096552431766),(428,9076626847211917049908),(430,101717107875892),(431,101717107744820),(432,136901614297140),(436,101716168220724),(437,139101711081605),(438,3689754181594427990020),(440,833265997897203765),(441,1116994424628641845),(442,1116994424628510773),(444,9999646744),(445,86321931657268),(446,9076816020391130185906),(447,1085494519158907081),(448,136901614182452),(449,563012079385419817),(451,9076883578784258318534),(453,1153060608935755995),(454,563017031214342189),(468,125905424130100),(471,270245117720600596),(472,103916399468596),(473,139100906020916),(474,1787969185918369801),(475,1139547611030364308),(476,1153060608466002139),(477,139100905775156),(479,702630265037955101),(480,76171514195260163705348244),(481,1153058409375260724),(483,328789163828887577),(490,27203708975712865108738092),(491,1564854),(493,9187514500331408646344),(494,6715263423303052083232),(495,76473118411319672397496521),(496,15034212557),(498,6715078761425551040537),(506,1459208065542299657),(507,77380587629365828395999433),(510,968375087236694163),(513,8560320698774203703348),(514,5192920853160968408161230264041671),(520,508963389319012425),(522,15053052124237375684640),(525,463922444504342535),(528,574473397533615120672154124341),(530,1031445275578392782),(534,1139536614437609678),(536,8449545648294411444359),(537,5756068781163868618805),(539,120959769223302),(540,1035941177416278183),(543,1787976884513071108),(544,112713432015001),(545,508960088233680925),(546,1013396238090027144),(550,4612235519709502054408),(551,8412661163494734856244),(554,31133455808768451700531209),(555,563003285574320153),(556,1008928926172037268),(559,8412724226537056411780),(565,17531121683041232512786438),(566,224306412503116),(568,7933032307332046069895),(572,1121518367435563140),(573,123709487816756),(574,1139543211977195725),(575,995364241152581652),(577,34088954470432),(580,436896997912944672),(583,29139474259987),(584,1153060606586691772),(585,563003283292266516),(586,328795760898547716),(588,1121500773102043188),(589,563012082338471996),(590,4787215711312213236697871265628213),(592,75264708893351529837396103),(594,309519165702396843493268226089),(595,222105241526313),(598,463924644199129120),(601,27203708975711215706963988),(604,623994324093756107127457480757),(605,563003286044237856),(607,1139543211977056444),(616,508967237811183693),(617,69219268278163375589236889),(622,14362091575),(623,1031445275376517253),(624,14647043574892045975570),(625,5111711973283449530799767854121013),(629,123709689569425),(631,123709689569481),(633,119860794826897),(635,5838675976),(639,37782510936674313880076313),(644,29140078272537),(645,3320801288470640820242),(649,68723033874464),(650,1040449724912705671),(652,120960373170228),(654,1121499673590530100),(662,495452590235639891),(663,136904097628375),(666,72846562295392469364818062),(671,1121496923536261172),(672,122060220711062),(677,53331616145440),(679,115461875507252),(680,10201341985),(681,118210654576692),(682,125909182701783),(683,16979828883),(687,9076807008792956420246),(688,138551150108828),(689,828760199582089268),(690,1026877344453140521),(691,68725852823612),(696,1040449724913066167),(698,139100905914420),(702,4575211414528572620828),(704,139102315061300),(707,990910128676118580),(711,139103322218702),(716,564567156582745544206926979124),(728,2089338270595290063989420543066116),(730,125357748543540),(733,508963389318750249),(734,508960090381541455),(742,115462210887732),(744,828760199649271860),(748,10000318516),(749,1153045214564819104),(756,9298280511169976664088),(757,5460799251301416796197),(761,56630687965263),(762,247727118711201797),(763,10470006839),(775,98531513046213137300832328),(777,7895909108658213396501),(778,56629546836000),(779,1121500773101920308),(780,1031445274437034036),(782,7268863942936511954996),(783,968358592548855860),(784,14765236371),(785,4612122915424898089001),(787,277329702366427932968436203593),(789,1139534415212519476),(790,1121528813736173783),(791,56629546967087),(792,828760198978150452),(795,70126147096801535897665589),(798,118210989957172),(799,828762947757178932),(803,3800421132487614603289),(811,4161183773),(813,72846340956972236735357093),(814,1044949476249731207),(815,131954214576272),(819,2292093041082801687713239770783750),(821,563003285775695901),(824,120960708714548),(826,1153045214430617760),(829,1153058410314539060),(830,1121523861571182644),(831,51682885181459),(835,139104932864184),(836,224858516987950),(842,4169428086949006450729),(844,88859848194340626935234600),(846,1112492474402897972),(848,563009331076177940),(849,1031427681043161140),(852,1112492474402766900),(855,4169450593401734242312),(856,283750967458062340),(858,139100570230836),(860,42540427923880029064611982449898078261),(861,860291444220592181),(862,9335097462318154719385),(863,508935897702727709),(865,6789203543979815575604),(869,1139537709519003701),(872,584376917663322629146930257973),(873,123708548292741),(874,218254736023556),(880,563003284903239712),(891,887265758219247657),(898,26105864236),(900,454892702174257177),(910,125908510998661),(911,125909182669001),(912,103366442246196),(913,68726724927508),(915,6510051383),(917,309519165554809363059594805252),(919,123709756219444),(920,7933005276387560652953),(923,563012082606710804),(924,7932928714642998607924),(925,1139528916379344948),(926,574473397017020715467392753717),(927,1783478785128644684),(928,950360687451996212),(931,309519165554809368008336810004),(932,828750302903738504),(935,2271904725501417404109033662783506),(945,213856219611140),(946,100616321048628),(947,9076622334259930308633),(948,120959433679001),(949,1121531562716225588),(950,614073271513988318780764332085),(951,222652312633348),(952,224851335888900),(953,1013422629590343732),(955,563005483926495240),(956,3252489),(957,391851654649405462),(958,68723168157732),(959,120960373202996),(960,563012079385387033),(961,238718270792998917),(963,3219749),(964,3252517),(966,3350821),(967,6789226061979496546436),(969,3252519),(970,118210654445701),(971,11953940563712092479558),(972,216057927548972),(973,842263300809064500),(974,217707194990636),(975,990902429477412998),(976,222105241501740),(977,224854020571180),(980,18610672678221916912980718385530798089),(981,1769949291864244268),(983,981899631423725713),(988,8389091360),(989,3320765255824928448516),(990,3318085),(992,68726255165481),(995,3318087),(997,222657145061452),(998,15053007084392475664460),(999,217709342736460),(1000,2213847997219260760069),(1001,247720521641435143),(1003,34154183753142909691674630),(1004,936859236566360199),(1005,51682885550105),(1006,22542538678277),(1008,1842001386330562566),(1009,15100780691),(1012,4422080338314117699579800034803847),(1014,77380587498685011130130452),(1015,2089231806845254059076751081005060),(1016,5838921781),(1018,9297807599668427956246),(1019,508939745993400345),(1022,454900949786730537),(1026,819747498741907505),(1027,138548934582325),(1028,18135842856281024290144260),(1029,70126220901794980038107272),(1032,8486403041664314974233),(1051,216195324652363781),(1057,1135044007711441049),(1068,1139534415212519558),(1069,8560320682276428357652),(1075,1139536064413237416),(1079,76171218578922891765350472),(1080,1040449725516685447),(1081,10537312390),(1082,3691380761),(1083,76171440408285519812329668),(1084,4990022472863264430258459691393032),(1087,68725651234869),(1121,22541666271249),(1133,4026982432),(1134,4026982429),(1135,463922444504809545),(1136,463924093772251215),(1137,76473782579684608089497653),(1138,53330005139476),(1139,110511187443849),(1140,563005482785480745),(1141,53332152991769),(1142,8781690632659889864870),(1143,463909248217432086),(1144,463922444504735766),(1145,255033179546553311831286497284),(1146,119860794851527),(1147,18135842856281025699545094),(1149,1153060607929049303),(1150,138003139313814),(1151,40133852315665),(1153,8560226112736668975239),(1154,86321663099012),(1155,1135037413527888044),(1156,17593863946245),(1158,34088551882774),(1159,68722496970784),(1164,30240126771225),(1165,1153060609405583580),(1170,64987179143083960426365063),(1172,8707894651363880632489),(1173,8412152194057900466201),(1174,123709152665801),(1178,563012078579982361),(1182,30240126828564),(1184,16712130646),(1185,1139537163924217958),(1187,819739254820618292),(1189,1139533865389334624),(1190,10268876852),(1191,68914527665196939723743260),(1192,3320765255823988736044),(1193,140754200223928),(1199,968384434159108228),(1200,14765711508),(1204,1819516375891632160),(1205,31131979875570177766735876),(1206,563003284902903825),(1207,139102315061396),(1208,14832746653),(1214,562979093835259945),(1217,1153058410315161801),(1219,136901614051368),(1220,7932991765588678590617),(1223,15053106167432971141196),(1226,119860861976724),(1229,3800484196624749502471),(1230,118207768879236),(1232,100615582834820),(1235,32989040254996),(1237,454896551270359060),(1240,3691421734),(1241,112713432014996),(1242,4612140932571314167849),(1244,563000534983155732),(1246,10268876934),(1248,11879587900),(1249,574464933982412659306904363028),(1253,454896551270432809),(1254,6789122481387425824901),(1257,14161658060),(1258,508960090515644448),(1260,1085493419378811016),(1261,53332488675360),(1263,34088551882790),(1266,76171182117838041390874820),(1272,508960089106333764),(1273,32989040255012),(1277,9335097462319832735945),(1281,8855464076159572877366),(1282,508960090381426720),(1283,633901471333153050184327495884),(1285,14430011540),(1286,68723033899040),(1287,53332488560657),(1288,4612240023311276949550),(1289,4169401049959085973529),(1290,360328107062009881),(1291,423386198426705945),(1292,30240126844950),(1294,436896997510029337),(1296,963853893275656326),(1297,391853302507372569),(1299,436900845800595473),(1300,218254266122244),(1302,328801260268757017),(1306,463926289976598566),(1308,436899746758729745),(1309,56628540219439),(1310,1139543212379906212),(1312,563012082607030325),(1313,141303955292272),(1320,391858252256043033),(1321,83019436843078),(1323,81915763957782),(1324,5838921766),(1326,15101304860),(1329,51133398310982),(1330,131406069620886),(1331,16980353230),(1333,508960090515644441),(1334,72542928378963724721266713),(1336,391851654179504153),(1338,563000534513197081),(1339,563003283292266521),(1340,1044961022799282309),(1341,9298280544712867512544),(1344,108312969494662),(1346,238708374114582547),(1347,609122116668293272103112933396),(1348,29139004497928),(1351,328785314934104084),(1352,62126433837088),(1353,3726571094801937383449),(1356,67623992074260),(1357,51132458672198),(1360,68722698199065),(1361,486444288650149893),(1363,60480052420678),(1364,495452589698629654),(1365,508946894765105169),(1366,1564845),(1373,118210789040275),(1374,135254360244374),(1375,118209782145156),(1377,60480052568102),(1378,563005484933161020),(1379,1121531562515046584),(1380,8486470657789723353222),(1381,9076694401758298259591),(1383,8117346605888185802900),(1384,88859848194340627136561192),(1392,9445818456958974943392),(1393,7416419867934143488133),(1394,563017031214735420),(1400,508946894630821896),(1402,12214526005),(1403,56631426015279),(1406,8855401035659521876039),(1409,1085493418036633764),(1412,8892371100950437871782),(1415,131951059410985),(1416,463918595878494230),(1419,53332488618063),(1422,77681785940469776760602760),(1424,508966136420106257),(1425,66497856797758229383905413),(1426,53330340814865),(1427,463926292795432998),(1431,139103322128532),(1435,1135007172124975158),(1440,140754200363223),(1441,136904768676024),(1442,1121528813467541688),(1443,5838921778),(1453,29140279623709),(1457,4026925073),(1458,14647106647829904506884),(1459,1787980734951661572),(1460,222657480679500),(1461,1491007),(1464,1153045214363574432),(1468,9445818456959444811983),(1471,109963377180735),(1472,8389058589),(1473,3691421725),(1476,123709152592029),(1478,4612194980714644938793),(1479,508960090381426713),(1480,12683968544),(1482,563009333827960868),(1483,508960089106317320),(1484,508960090381459488),(1485,508966136889810961),(1488,17531453733450004876681220),(1489,1837530776884428881),(1490,626470203840285498541820240044),(1491,680083678659084313),(1494,184665178854596613),(1495,495452590638030889),(1496,53332488708128),(1498,436889300592959505),(1500,567044850418962585529831628948),(1503,563009333156831302),(1505,1819487787850997789),(1508,70126220933327874010955926),(1512,7674777890300112208007),(1513,139102315454665),(1514,1823973793681547270),(1515,436899747497435216),(1520,34088551882777),(1521,563012082741321796),(1528,68723436609568),(1529,968389382095954055),(1532,18135842833756429687619590),(1535,9335115471767049961629),(1536,2804229396311381688324),(1538,1153060607593316540),(1539,56629546868774),(1540,56631627382820),(1543,900782054391398432),(1545,132505782591689),(1546,68727664812061),(1547,8389361723),(1549,29319956358351318570876972),(1550,67625804152854),(1552,59380540940324),(1553,1026936177184374916),(1554,454893802491289620),(1556,59380540940356),(1560,33853944789819433645621292),(1564,121502545199136),(1565,1080973868242026528),(1566,3726683708984293662752),(1567,68725987065885),(1568,14429167637),(1570,120960709066900),(1571,981902929958609095),(1573,76171182117838041390915780),(1578,4026867729),(1579,563005485335814217),(1580,3691397142),(1589,53331683303456),(1590,68725651431484),(1591,68727664902197),(1593,828762947890700311),(1595,9335183030162929844424),(1596,828750302635163781),(1597,1139547611433017528),(1600,1139547610023387289),(1602,9445872513900143747292),(1605,563012082606833717),(1608,905307647540011140),(1610,74357424376962982666748038),(1611,9187514494832574906515),(1612,7932928701997742358663),(1614,828750302635262087),(1617,53332488675408),(1620,6510272592),(1628,14765711556),(1630,125908847050953),(1633,118210789040263),(1634,563003285842878496),(1635,4612194978516762697760),(1636,9224480049372071608498),(1637,563012082606710825),(1638,14765670533),(1641,29139004497942),(1642,436878302859436054),(1643,53327991848980),(1645,120959769223301),(1647,55528894382125),(1649,75321446023236),(1650,463926291520200745),(1654,125908175888532),(1657,1062977070777835684),(1658,1121531560635736217),(1659,1108003719927685270),(1660,136904097587350),(1662,139102650605716),(1664,14094540948),(1665,68723033915428),(1668,56628540252201),(1669,1121531563320549560),(1677,6510010416),(1678,136904097587335),(1680,1121528813937500375),(1681,9335137996365948010660),(1686,139102650998985),(1687,139102315061401),(1688,139102650605721),(1689,8892375592454497796232),(1691,8560329692229227577479),(1694,125908846977172),(1698,127008023060630),(1700,999917328669024391),(1702,125907571474579),(1704,9445872502354197823694),(1708,1108007568822427783),(1710,62129789599785),(1711,1040449724912705683),(1713,120960708747417),(1714,81917643251765),(1716,1085493418707771593),(1717,56630687899703),(1719,9150634525732254580777),(1721,53330475188253),(1726,125908847091913),(1728,828746454143139973),(1729,122060220588185),(1730,1139543212245459092),(1732,125907571515539),(1736,7932955736241568268438),(1738,9335174032860353724600),(1740,139103322128580),(1744,136904768413849),(1748,1121522214787014809),(1751,117654254387232),(1758,8523251547150365376678),(1763,88859848212345678522023942),(1765,8264961052936457592857),(1766,4612235519709502054470),(1769,423386197889835030),(1771,53332622778385),(1776,12027736547755672788998),(1778,1121531563320352952),(1780,62128917241929),(1783,8389115933),(1786,122601385639958),(1788,88859811120687052333850660),(1789,184665178586120209),(1792,125908511432852),(1804,217710886092832),(1806,3800421132488084480025),(1809,9335137996365679403184),(1810,9445818456959444263057),(1811,139103322169492),(1812,139103322169365),(1813,123709487816852),(1815,463901001544704022),(1817,3800484190580187258921),(1818,47833453633555),(1819,463918595274121235),(1823,495452590436966473),(1832,88255274414892394825711620),(1834,436899746758762513),(1835,463924093772177430),(1838,563012082741321764),(1844,6107619353),(1846,53332622811168),(1847,1139547611097530583),(1852,30829305680793252013326340),(1853,123160269398222),(1854,6510067772),(1860,8892402627796626940069),(1862,508967237542551600),(1866,122060220588179),(1870,3542193746400837730332),(1876,1783478785128718412),(1877,120959769190533),(1878,990906280721301637),(1880,391847256133115929),(1882,5756068777312087449624),(1883,963883583378350217),(1885,3210062261837581459476),(1887,74356870835014338048475289),(1888,828750302635253896),(1889,463901001410486280),(1891,1121522215726686392),(1892,37783101318059662709833774),(1893,463901001746030614),(1894,216195324652494865),(1900,508960087763918877),(1901,1013431975908999325),(1902,7932928714642595979400),(1906,139103322169540),(1908,139103322169477),(1911,68723637919792),(1912,31131795439656287464644612),(1913,53330475089945),(1920,47833655091225),(1922,328789163828871193),(1923,4095636594410358423596),(1924,240188478467435059386320781341),(1926,1955571067137462280200),(1927,140754199961753),(1928,486445391383273513),(1929,34155954870289455863111705),(1932,8412706204991989809284),(1934,53330340872217),(1936,62126568210473),(1937,17114986961677228093904426061900455940),(1938,2089231806845364757556692634509333),(1940,68723436593188),(1944,14942326625993236824068),(1950,68726724976693),(1952,68727060545581),(1953,563003283896442905),(1955,563017031214809165),(1958,125908846616709),(1960,6510272567),(1963,29319771904421380357455889),(1964,1013398437112283152),(1965,53330475032593),(1966,391835709247488007),(1970,5838675988),(1974,110620845065367270690504742),(1976,2515254027570674695224633979879428),(1979,391858250309730311),(1980,8389492795),(1981,30528181174660752589791238),(1983,62129655382033),(1984,6789226075724599967846),(1991,722987208006830026910370938884),(1993,26391030702085),(1996,29140078370836),(1998,1783487578738401321),(1999,9335137994714801275044),(2000,26575626284),(2004,238715522013962260),(2005,824242854582960260),(2007,1085497268072390852),(2009,680100174420918345),(2010,222105577119788),(2012,14942101406429315481606),(2014,68726725247029),(2016,9664471073),(2017,222105442885678),(2019,74357793388417197140197542),(2027,68723637968928),(2030,47832312815641),(2033,508963388110798895),(2035,62126098341920),(2041,15034138719),(2042,70126184003803232857030790),(2044,391843406298685460),(2046,9445872502353861918877),(2047,27204041026120535947534340),(2049,1139547611097530552),(2051,463924093772226582),(2053,508963389318815791),(2056,1112516666678870180),(2058,1035927981732978822),(2061,1121531562514907305),(2063,62126433706001),(2071,88255274419400942389723140),(2072,102266461036689),(2076,436871705521192977),(2077,18135842856279375626797062),(2083,8560329707621518287023),(2084,184663529318678545),(2085,1085498917339742412),(2086,9445872508950931685533),(2087,454896551404675113),(2089,77380144848956864553672879),(2090,1008892084880678937),(2091,1139540462795194525),(2093,9445872513899338244253),(2094,391835709717291015),(2095,436889298781020180),(2101,1819516376025833504),(2102,9445872502354197463197),(2109,328780366661976081),(2117,85772108308513),(2122,224857711657009),(2125,14765744324),(2128,53327991832584),(2131,1139547611433074913),(2133,1677885448),(2134,40134926082068),(2137,16980336836),(2143,1044961022799741061),(2144,1819487788119498793),(2146,141304224686176),(2147,727939572700690847966047551493),(2148,127008962584740),(2149,67405252188283597323616392),(2155,32989308690452),(2156,29140078297108),(2157,47832447229977),(2158,238713322386694149),(2163,108309143937125),(2165,508962286787174408),(2166,125908712800453),(2169,53330475188249),(2176,16106528809),(2179,436891499951816733),(2181,1153058410315260105),(2185,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739531 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa40da86a11175 0x16dc3ac85db100e 0xd6c0ac83c90162 0x35421d80531596) (w 0xfb4402888c8163 0xdcc0b281a5134e 0x10ec02988070162 0x1984342868101aa)) (q (w 0x24c69e849d0ed2 0x10ec3ec815b01a2 0x1914319803308ea 0xc44232845d0c92) (w 0x1bc437a86e707fe 0x3624473850d0a1e 0x24e245859a8067 0x6ac058c5a50b81))) (q (q (w 0x56e1d6844281a3 0x205a0d5c1cb0b89 0x18120d5c1ab1946 0xb7435986610006) (w 0x6ac43088b71032 0x122c23a84e509ce 0x143437883ff0ad6 0x143c01984ef0986)) (q (w 0x23dc36e85ba8357 0x212c1d68fa90632 0x7fe43088b5116e 0x78436e85bb1011) (w 0x78618f831903ba 0x3b22104c2cb1fc5 0x1eba14fc72d17ae 0xb744a8880d08ee)))) (q (q (q (w 0x82414f86b3068e 0xe6c1d5884911c2 0x130c28281e1075a 0x124c427884110a2) (w 0x15bc78442cb83fe 0x8241cc822f0643 0x22ec7d488e103c2 0x234443588cb10aa)) (q (w 0x18cc01a82cb115e 0x1da400780d50c8a 0x6ac7558d3d061e 0x130c286850507fe) (w 0x3624287803309de 0x118424688f48357 0x1bc41ff864d1252 0xcc6c488e70a1e))) (q (q (w 0x11844fd88f4845f 0x1b4416042cb8de2 0x1bb423a8a67091a 0x1b443a642c18a1e) (w 0x70416e8b5a861f 0x217c4558849102e 0x2c920e0c0571296 0x22e441086ed11c6)) (q (w 0x165c28681c110d2 0x205a0e0c6ed061e 0x15c42f88ab1736 0x233c5cd8820861f) (w 0x704330830f10d2 0x192432282c109ce 0x14341ff81ab0596 0xcc27784c311ce))))) (q (q (q (q (w 0x6ae1178d890a1e 0x130c45e8fc10b89 0x122c23a84e70ad6 0xcc27781ab0c32) (w 0x79c0f040338a1e 0x15c4a1885f1156 0x6ae245850304a2 0x22944248493115d)) (q (w 0x82414f86b28383 0x20342de84db05ba 0xe6c427884110a2 0x39520f0c9b90926) (w 0x2344411885509b6 0x7fc45d41e183c2 0x299c0e081e103cf 0x15ac0d5845d084e))) (q (q (w 0x2f4423a41ab806a 0xffc38f858909de 0x36240078079197a 0x2f420f0c03301ce) (w 0x6944ed41ff89ce 0x117402780268413 0x8be1d089b8804f 0x82401384c31945)) (q (w 0x7fc53381c103ce 0xd42b580d50356 0x18cc69b402780f2 0x299c2ac80928357) (w 0x10ac238854108ba 0x9c0e0c0790266 0x594056826c804f 0x2bc0fa80a0815b)))) (q (q (q (w 0xf5c1c7903104d2 0x1bcc0c280ad02b2 0x140c4f2855d0ab6 0x24c0298055009e) (w 0xc4423082510916 0x9c32684d30d7a 0x1e40d58ced0a9e 0x362400781e10382)) (q (w 0xcc18d8cbd01ce 0x33d446b402787fe 0x1af4188848b10ee 0xffc0198cbd0c9a) (w 0x260c46b404f804e 0x22e4068885280a7 0x2b645888430143 0x2b4563876100a5))) (q (q (w 0x11442578a6710ee 0x3c0f081c10ad6 0xffc18d80e71b12 0x32f424584c3004e) (w 0x15ac05040538066 0x14c23086490986 0x70401388b100f2 0x39c6c4800f03c2)) (q (w 0xffc019831b197a 0x299c0ad88d480a7 0x22e4467885310d2 0x119422e8649084e) (w 0x784013804f00a6 0x153c6c4800f00f2 0x32f4073831b07fe 0x324423240278066)))))) (q (q (q (q (q (w 0x14e0da85c4809f 0x14c43780b31095 0x179c03c84750b06 0x33b406a831b087a) (w 0x32f424584c30ad6 0x13c27284fd09f2 0x9c6c480e70c8a 0x3c1ff80330a9e)) (q (w 0x9e6c4803301ce 0xce4138a391019 0x13e41181b91079 0x212c40c81b91065) (w 0x2b675a85c48143 0x9c027802714ee 0x160c050803300b2 0x13e427e84e508ea))) (q (q (w 0x116c02c84c30916 0x191401383ff08c2 0x124c42240338ad6 0x3324380893d1122) (w 0x156c67680d503f2 0xdfc0ed859b0a1e 0x15c128843b2192 0x13e2dc80330a56)) (q (w 0xffc533885b10a9 0x380406a8d690c8a 0x2be06a84928143 0xffc69690b308e9) (w 0x6f44e140b39ad2 0x2bc059883d01a3 0xffc70080d50142 0x2862b58645004e)))) (q (q (q (w 0x184c42480d11061 0x9c1ff804f0142 0x252a027c56b0c8a 0x76c18e40a18b16) (w 0x94421d90c9015f 0x9c45d884b1066 0x34602780a10066 0x353406a80592155)) (q (w 0x39e06889d9001e 0x21c010873d19d9 0x35442d415b87fe 0x3c0738d4d107a) (w 0x28406889d902b6 0x13c322802707fe 0x34602588bc8143 0x2c0a073c25b0405))) (q (q (w 0x2be2ac859b015e 0x13e02780d10141 0x181c3608b4111ad 0xffc010802d08ca) (w 0x235a010ce010c8a 0x86700802108f2 0x28602580b3015d 0x1c4c32d81470405)) (q (w 0x214a057cb030c8a 0x2bc41d88d50142 0x24c58184650046 0x842ac853b0b36) (w 0xffc02584290166 0x13c0198645004e 0x9c18e883a8043 0x13c46a81db10a6))))) (q (q (q (q (w 0x3a2407386cc8047 0x304c01684b71fea 0x361433b8a67012e 0x19141ff80232166) (w 0x22b4013883b0066 0x11fa011c021009e 0x3e7c46a83ad01be 0xffc41d88530046)) (q (w 0x442a011c04f004e 0x10f4026875703aa 0x1b22016c64507fe 0xb412886770ea2) (w 0x3fd421d8453096e 0xcc0108023000e 0x166a010c64507fe 0x1bc403d816913b2))) (q (q (w 0x7f46768d850512 0xffc0108009059a 0x422010c645004e 0x14a43788511217e) (w 0x9c1ff80210a42 0x34cc23a40218c8a 0x18dc007816900f6 0x3d3431086f10a1e)) (q (w 0x8432283ff0a42 0x3c27284308047 0xffc28884750c6e 0x1394481402d8c8a) (w 0x2414676403388ea 0x16542c28033005a 0xffc32280210046 0xb40ad82b8805b)))) (q (q (q (w 0xffc01080230b0a 0x100c00740218c8a 0x33b407b86f10066 0x2ac32281051366) (w 0x3a011c3ff0042 0xffc010802d8156 0xcc278865c809b 0x100c37885cc8067)) (q (w 0xffc019804c809f 0xce3228021009e 0x2182026c0ad1065 0x14c42588192092) (w 0x8c01384c3009a 0x15ac67680d50e3e 0x13c007865d09fa 0x8429080ab0c8a))) (q (q (w 0x14e019850f07fe 0x24e08b81151109 0x14c14286c50661 0x3c32e804900aa) (w 0x143c67680ab009e 0xffc32280210066 0x6b40da881880a7 0x164261804d02a2)) (q (w 0x8c013805308c2 0x15ac67680d50e3e 0x197427e850f0a42 0x2ac0278033001e) (w 0x861ff86450042 0x8e3a190530ae9 0x3532019c69b0d99 0x1d40ff404d81e2))))))) (q (q (q (q (q (q (w 0x18f4079800e809f 0x2a9c29840539c02 0x1d62d1868f0832 0x25e20d89090e55) (w 0x30fa050c4f91db5 0x1c5c2e2866b0946 0x21e2055c5770e66 0x23c2056ca270b3a)) (q (w 0x1bf43b540af822e 0x39e24183e88167 0x24320a3c00707b5 0x183a01ec9df007a) (w 0x56e3e187f90d26 0x22c20b4c3810d0d 0x22c20b4c169017e 0x5a60b481858fe2))) (q (q (w 0x24343c883cf0f55 0xbdc00280bd043a 0x1d2c2488c76800b 0x219a05ec58b180a) (w 0x22c20b4c169087a 0x199460041ab80ae 0x5e2f885ef002e 0x306a0d6c6a310d9)) (q (w 0x1d8a0dac29b0a96 0x1c3208cc10f0232 0x6e633b86010dca 0x70630b8a210931) (w 0x21b20eac4d91efd 0xea443641e784de 0x3b4184833883eb 0x7f680d886c81db)))) (q (q (q (w 0x31b450885ab0a65 0x21b20ffc7330e6a 0x4bc64b407780ee 0x9c4414209800e) (w 0x2e34436421d9112 0x3e410f425184a6 0x94e135886c843f 0x39e212dcd5f001d)) (q (w 0xf2c5d0426b854a 0x78c121426f879e 0x142415388088487 0x52c1f6803707d2) (w 0xde06f839f02a2 0x26820bfc01902fd 0x6bc419415582aa 0xa2609a8285836e))) (q (q (w 0xa6e84590551065 0x6cc007807d1019 0x32740b3812d0352 0xd7c4a681a502c2) (w 0xd7c0d2816080fb 0xd7c0aa807d06f6 0x1f41bd81a502ce 0x6bc41f407d86be)) (q (w 0x16343bf407d80fa 0xa7e02b884882ab 0x234c4638be31199 0x12c45142b991b2) (w 0x37424a42c1917a 0x15c44240dd951e 0xb762b384ba8597 0xc3e06a8a670a4d))))) (q (q (q (q (w 0x97a188c65310d9 0x841e0425f8042 0xa861de82a08637 0x12820b6c36702d9) (w 0xe8436143318dfa 0x32606580c8868f 0xaa065c16f077d 0x734195400b8016)) (q (w 0x8e3a280228057 0x266a04ac04b0129 0x261c38a432b8bc2 0xdbe328886c86bf) (w 0x21b2174c2e910d9 0x7c443642eb85d6 0xdee325886c83e3 0x21b21bfc65510d9))) (q (q (w 0x193443643898c6a 0xe6631d886c871f 0x21b21d4c64110d9 0xb94436436586ca) (w 0xb8e171886c85cb 0x21b2044c08910d9 0x20c436408f811e 0x1fe03f886c8107)) (q (w 0x21b2039c07310d9 0x7dc436407b80f6 0xd8e1b1886c83ef 0x21b21aec35d10d9) (w 0x88c43642218442 0x8a6114886c8447 0x21b20fdc1fb10d9 0x9644364087810e)))) (q (q (q (w 0x986130886c84b3 0x21b2113c22710d9 0xe04436436986d2 0x99e133886c8703) (w 0x21b2132c26510d9 0x9a4436426d84da 0x8d611d823484d3 0x81211bc23b046d)) (q (w 0x8ec10142058476 0xdde11d83768407 0xdc21dec23b0cb1 0x8ec1b943718476) (w 0xfac14183e88477 0xdce2b68bb08507 0x17fc30182990405 0x1bec4c387128533))) (q (q (w 0xf060478460877f 0x3dda15fc2bf1a05 0xf5e18b8f7b0dbe 0x9a2017c573005d) (w 0xf6e17782290732 0xd8c04183fd001d 0xd8c047825287c7 0x1c0c1b18ebe87f7)) (q (w 0xe7c3e880368807 0x10660dd803781be 0xbae17582e504f9 0x118a20dc2271311) (w 0x1e7a218c08f0622 0x14342cb896f17e6 0x101c08185268877 0x2da43d044078a1a)))))) (q (q (q (q (q (w 0x2e402180b48887 0x29443058a188087 0x59205ac6db023a 0x20ba05ccec11f56) (w 0x1948634447822e 0x63c98b670002 0x3ca418c801903d9 0x1e1c3cc839b05f2)) (q (w 0x116e0418d8088a7 0x143455e8cf70625 0x2240b243138e06 0xb631e802c88bb) (w 0x1794186837d188d 0x15c42a1800f157a 0x1c0c20083f9157e 0x336a1bec50d17e6))) (q (q (w 0xdec1df446392e2 0x11be1bf8712877f 0x1bc43004471930e 0xc4a241c5230972) (w 0xcc40074313826a 0x2532198c6f50a22 0x8fc57280d51532 0x58404481d88917)) (q (w 0xbbc0f3448d82c6 0x178c0fd8a788923 0x10a440541fb8712 0x11455e44938752) (w 0xdf401644978856 0x9b418582ea805b 0x154a175c3630806 0x8ec07d437d8812)))) (q (q (q (w 0x2e207dc15f02ca 0xb9c38a423b98f2 0xb9e0bd867b129a 0x368221cc4b50871) (w 0x1d0c28c449986f6 0x2fcc029802c893b 0xd94237402d8a1a 0xa6637882988943)) (q (w 0x1e52251c50d1929 0x8a41f144af804a 0xc240fa83388983 0x8da269c3690b6a) (w 0x4dc1fe83550576 0x20c0b34237861a 0x79c80a825289b3 0xd5c100826c89cf))) (q (q (w 0x7d431f420186a2 0xe6e1cd90d689e3 0x1aaa27dcf071e8d 0xf52169c2d31e0e) (w 0x301c18b43d59b9a 0x984076800e89fb 0xfa2130c0770106 0x2c4446f819f0332)) (q (w 0x8a41c4828c8333 0xa361b78d94833f 0x99a100c20104a5 0x12821a9c353056a) (w 0xa6429045038dfa 0x79a14cc64907fe 0x88c023827d03e2 0x2aec21c8e9483e3))))) (q (q (q (q (w 0x1dc04183e3001e 0x10e62d78b7887c7 0x352447682bd0149 0x16bc21785351c4a) (w 0xaf60188202814b 0x11d20f8c1f104cd 0x81c23a442f89d2 0x3a103cae116e2)) (q (w 0xc34284c0770106 0x89c03982648a1f 0x1ac43b7906a8a2f 0x89c09c87388a37) (w 0x1b74817413986ba 0x149e84a846c8a3f 0x12b44a8452989fe 0xf4408a82828a63))) (q (q (w 0xa0e86c87ee822b 0x23ca262c4c5162d 0x3b720e2c1c51e62 0x6bc08a453586c6) (w 0x26c0518474822b 0x10e2758043016e 0x52c16b80630d61 0x6bc1f483ed02a2)) (q (w 0x1e7435884e08137 0xf4c28980d901c2 0x26e0d7809b079a 0x141c63784111d91) (w 0x6641e686d70db6 0x38fa051c4130c5e 0x1b6c7778c6f0d4e 0x28e0cc80a30dae)))) (q (q (q (w 0x2aa430a85ab0e9d 0x45c0d787db1cd2 0x23ba05bce370826 0x86620b81250432) (w 0x1ba270c4c918d5 0xc7c0a580150226 0xec27e401582a2 0x16c40a781ed0436)) (q (w 0x364070876f0daa 0x1de43c48793002a 0xa9c1e68fa10f42 0xb5c7914015a03e) (w 0x43cc78e89a70796 0x7242fa8fe705ee 0xe6c61887228437 0x1e240f682be89fb))) (q (q (w 0x144c3dc8fa11862 0xb844b684fd01c2 0xfa415384530f4e 0xe840e485131e3a) (w 0xd8c57180b883db 0x3ef205cc1cf011e 0x1e9417042bf8cda 0xcac20e8dc689fb)) (q (w 0x73c17f441d8bc2 0x99217fc08f06d2 0x139a15ac34f056a 0xd2a02ac25300aa) (w 0x1c9c152803d01ce 0x26c40db83d11a36 0xd8c26082008697 0x178c19b8229026a)))))))) (q (q (q (q (q (q (q (w 0x13bc2ee43378712 0x13061838334869f 0x2a6c61e868d055d 0x15cc29342af89a2) (w 0xfb41e6854d0b4e 0x135473e89d50b8a 0x26c1f444d1836e 0xfa204dc3a1035e)) (q (w 0xcea29dc3eb2182 0x3e82080c1011646 0x14f61f683eb074a 0x112c255c4ab1ab9) (w 0x6d22a0c06d098e 0x15cc5cc45438dc2 0x50c3c28e508a8b 0xb4a08cc7dd0232))) (q (q (w 0xa447c741438d5e 0x1a247c982b10556 0xccc3a383a50f1a 0xb6c77981c91e3a) (w 0xb4e76486ac8563 0x84c25485a91e0e 0x1dec6e982fd041a 0x4a45a38a591e82)) (q (w 0x92a17ec2db07a2 0xcce1a0843f106e 0x37e42d5860d05a5 0x7bc33f8e35048e) (w 0x12943c487931452 0x39a429e83d31212 0xb6c1f5905d022e 0x7be5488397074a)))) (q (q (q (w 0x91e6f084ab083d 0x14e42d584fb16d1 0x1a243d087c9048e 0x1b7c10682130422) (w 0x4a45a38a590db2 0xbdc4be4247872e 0xd06164854285a7 0xf5a0dac3cd0369)) (q (w 0x243c1a043a583c6 0xd060db8d1b0f72 0xbc43e585a3056d 0xf3c7da879d0666) (w 0x2c947ad896d072e 0xade0e5890f05b2 0xbdc1a1828319ad 0x1a43d442838392))) (q (q (w 0x1cc03f800e8667 0x1fe3de879680e7 0xc4a10dc3a10435 0x3f0c404439786c6) (w 0x434031876f07af 0x43640a581510226 0xb5c7d0906a883f 0x52c086851a887f)) (q (w 0x44c03184a5a1b2 0x6d2089c14b02a2 0xfa45bf82a70dc2 0x12ae1d08a0d0a26) (w 0xa0a055c3a70155 0x7242fa89a70726 0x2ae0e180aa8507 0x3c1f780f11889))))) (q (q (q (q (w 0x1524206843513e2 0x150a27dc50d157e 0x164132451b8a26 0xa742e24539858e) (w 0x14f633387d6853b 0x39f41e683d30a35 0x40c26f451b836e 0x9cc0eb8f3c8207)) (q (w 0x1ac4199814e84e7 0x107c28980e101b2 0xe8450683e9054e 0x1b47868a8e8667) (w 0x1dbc7da853a89bf 0x9143e982d1021e 0xbdc3c181c909be 0x14ee86e8494821f))) (q (q (w 0xfb41f583d30d11 0x152c23687cb094e 0x150e37083730f72 0xb6c2a284e109fd) (w 0x6bc19944e186e6 0x14344a68d008667 0x151634483ec89ff 0x906188808f0481)) (q (w 0x8a417583fd0a11 0x1c0c25042eb8732 0xdfc0f987128a8f 0x20b20f9c6fb1146) (w 0x2d022a4c88308e2 0x15763a8855b86de 0x1674607456991ae 0x514449456f8a5e)))) (q (q (q (w 0x15bc21e854703e6 0x34c446981f38aa2 0x15462b588d70ad2 0x15a61f683cd0a4d) (w 0x32623a85e50191 0x128c67b8d2d1afa 0x143421982cd0212 0x261c237845e8adf)) (q (w 0x2584666856f077e 0x1bec286852f1972 0x15ac2a888d7000e 0xe24300445f8b72) (w 0x14bc2ce8c3a8aa3 0x258407c85b9050a 0xdfc53d457f90ae 0x15dc2bf45898df6))) (q (q (w 0x15fe2dc856b0b12 0x234453585e90699 0x16742c4857f1142 0x15fe2dc856b0a5e) (w 0x3d0c2d383cd0a51 0x64791452993aa 0x27cc0a483cb05ae 0xe847a183ed0686)) (q (w 0x117c2bf42d785ee 0x524449457f91ae 0x25845a180d506ca 0x235c2bf856b06de) (w 0xd9447288908b27 0x15ac4b08b4301aa 0x17a45a1459b86de 0x15fc2c9836f0b36)))))) (q (q (q (q (q (w 0x33a22fc45f11ae 0x15ac22f896101aa 0x3c45f9800e819f 0xe844d388571126) (w 0x258466680d50a1a 0x15ac2bb80cf0a1a 0x3a6074883e819f 0x15ac2bb80cf12c2)) (q (w 0x3c600388cc819f 0x3094449457f91ae 0x228c6be8bf3118e 0x258443980e920be) (w 0x164e2b5816f0a1a 0x166e42b8ed911a5 0x1c1de8da11111 0x31042c9859a8b4f))) (q (q (w 0xacc11a459388be 0xfbc32185648567 0x1a945218cb91682 0x348c15e85fe8b37) (w 0x32e215ecc850dd6 0x166c2c945b18dee 0x117c06788d70afe 0x33342b740cf8ad6)) (q (w 0x1bec003850d12c2 0x190c33b82bc88bf 0x60405d42bd8ea2 0x16c44598e27040e) (w 0x1d448268277057a 0x1c46687510ab6 0x10b425a8cc2857b 0x254c1de83b906e2)))) (q (q (q (w 0x22f225ac0071682 0x21cc06884b50ea6 0x12d66b1852f12c2 0x1bec1bd90a71179) (w 0x156c04a88bc8ab7 0xaf425a8d63012b 0x231a15ec0cf0ad6 0x3544d588bd0c5a)) (q (w 0x22f225ac3a112c2 0x12d42adc36f1a42 0x16b487682b8896b 0x32e41f788bd0b5e) (w 0x236425a80070a5e 0x33c2b582bd0573 0x1c0068236857b 0xfe4064400d8df6))) (q (q (w 0x4242518cf71afa 0x258466682cd0866 0x1bec003850d1972 0x1592064c2bd0ad6) (w 0x16bc2d683ef21da 0x1c466852f1972 0x142464c4237917a 0x1c44077800f0b96)) (q (w 0x14342978961199a 0x8dc15ec9870df6 0x33c2b580c9117a 0x1d540c082068193) (w 0x1aea067ce270176 0x10e423a4237955a 0xfe63aa847d11f6 0x235a219c1d308b9))))) (q (q (q (q (w 0x71c83d40c98192 0xeae1d583ae8873 0x432a1d7c2131199 0x16bc212445d897a) (w 0x162c1fc84258b5a 0x3be077850887f3 0x10d40b181f904c9 0xbaa0fcc5090cbe)) (q (w 0x1a5c05242eb86c6 0x5840758508814b 0x47c514443582ca 0xdec386411f824a) (w 0x234c0648b8e824b 0x12d652088c688fb 0x11f6451847d107d 0x25623e809511ad))) (q (q (w 0x35406f8a5d12c1 0x1d7444985658292 0x1bec0fe812506ca 0x234c41f88d9096a) (w 0x25646b80c9012a 0x11e20fec36503f9 0x2cbc774858b084a 0x109223cc50d117a)) (q (w 0x2112145c5af0516 0x354117442594ea 0x15942128abf0e3a 0xa2c2978cf90b1a) (w 0x11e446c88bd028e 0x8be46b847d0192 0x1b445b90eb1165 0x12d666588c6884b)))) (q (q (q (w 0x109485388d911a6 0x11f437d822f077a 0x20fc46b8007012a 0x42c62c40959146) (w 0x8bc6b28162845f 0x14244c3889305ee 0x25428681210412 0x8dc5d2422f91ae)) (q (w 0x2b2c5338aad07c2 0x2b246c18abd19ee 0x14346978135072e 0x261c1df8007045e) (w 0xd3446b86fb012a 0x8be46b8095130e 0x173c68e89bd02cd 0x1bec38882bd0b8e))) (q (q (w 0x8bc1048509130e 0x33da104c09511ae 0x3c2117c00f0266 0x17e43a642bd9a12) (w 0x299c37782372136 0x1d745658d2f085a 0xc4c55e8cf7077a 0xd9c5648da11e1e)) (q (w 0x143415e8893026a 0x822189c0070df6 0x360a1a6c8d7057a 0x332c463828b8516) (w 0xd344498c8111b2 0x2541048313028e 0xa1a04ac8d311ae 0x299c1ef8c470962))))))) (q (q (q (q (q (q (w 0x2f4c1ff8d7d2166 0x165c0f942098a1a 0x235c41f891910ae 0x235c04a8589117a) (w 0x235c2a3889283e7 0x25402581f3012a 0x236c44641f391a6 0xa1e0e483a10a06)) (q (w 0x234c189c695118d 0xcfc1b88ec7119a 0x8243ae434d800e 0x16e437d89830c92) (w 0xefe21d88568413 0x231c665870911b2 0x20fc46988930412 0x235c04a81f3069a))) (q (q (w 0x11c2068c09501a2 0x9c06841f38df6 0x60c0b14209812a 0x108c47e88e70e9a) (w 0x114404e895e8307 0x60c2af834908ea 0x3684610866120ae 0x231c46c885703c6)) (q (w 0x2a441c883a1073e 0xd9c398800d034a 0x1bec2dc8893026a 0x360f980f10626) (w 0x3c4189804b110d 0x344104800d03e6 0x22f204ec8d7012a 0x2a441d088d918f6)))) (q (q (q (w 0x2741b38731034a 0x8240f986fb001a 0x234c46b809501a2 0x72412b88d8801b) (w 0x15741b288bd1126 0x20fc321862d1686 0x33dc2c285b2812b 0x42c4b0885719f2)) (q (w 0x26e412280d501be 0x18b437d88d90742 0x7243218e6f0a1a 0x18b445e80951146) (w 0x95c4494095907e 0x15741b288d9013b 0x156c0e4836f1686 0x2e9c67b40d1907e))) (q (q (w 0x2a2406a8857003a 0x1434451806d151e 0x3406880950df6 0x760e480c911ae) (w 0x60e067858b08bd 0x82646b858d0571 0x2364104831d10ad 0x22f4463818303c6)) (q (w 0x235c00680d1012a 0x265200ec01d0192 0x7441f409599ee 0x22445b58be0803b) (w 0x140c04e85030326 0x231a04ec55b0392 0x8446c83a1136a 0x74064809d0326))))) (q (q (q (q (w 0x7641f88d7001a 0x1bec4c3836f0e25 0xf8473d8f18813b 0x2b246c18cf70012) (w 0x4d437d80070a1a 0x342444940c984aa 0x16e400380c9119a 0x56404a409d813a)) (q (w 0x1d5c1038d0b02ae 0x22f428686fb028e 0x3260f9809d813a 0x322068c64f1b41) (w 0x2740688893057a 0x3646b800d003a 0x18145dc80290199 0x21cc00784b90812))) (q (q (w 0x6c55187ba803b 0x25a00dc66317c6 0x30a2014c14b01b2 0x15f204bc4850902) (w 0x335404b809d85e2 0x1f8420a4097823a 0x1542064c1c919ae 0x1f8485040cd8bc6)) (q (w 0x168c754846d076a 0x2720a3c1c9198a 0x7242df8cd5200e 0x16a42d580a6813b) (w 0x8a41c48624814f 0xed470c41578bc6 0x23c3a441838896 0xd5c28782008327)))) (q (q (q (w 0xd8c38083990452 0x8260e18a0483e7 0x95644f8de9119d 0xae64a887191829) (w 0xaa15ec12d0a11 0x11cc00589a10fc6 0x2e07c815d039e 0x3446984d51b5d)) (q (w 0x22f442b81c31146 0x1b8c37382748057 0x2e0c44942758e1a 0x20f401388c485e3) (w 0x231c6d4883e863b 0x234c35f85028693 0xac17881b711ae 0xd361bf835e8057))) (q (q (w 0xae45e802b10ad 0x24e006809319a5 0x22c20fec6fd03f9 0xd94343435f801a) (w 0x178422a8a8886cf 0x3c419f81fd118e 0xd7c46b839f0fee 0x3f7445543df9146)) (q (w 0x24e04983df001a 0xee46a8809f0ce9 0xd9c2c5870d077a 0xe7c00388d90ea6) (w 0x8ea1b3c8d70dfa 0x20921efc1d30112 0x231c33183df03aa 0x235c1b281fd107e)))))) (q (q (q (q (q (w 0x94424c889883ab 0xe7c46b81d5105e 0xe7c0d48a9083ab 0xac178836703aa) (w 0x2e0c44640938126 0x24e04988d283ab 0x235c3a9837f07ed 0x5641c5834e85e3)) (q (w 0xedc13a83710c92 0x5663a9858b0d0e 0x235c01588d905e2 0x27c2ee42f18126) (w 0x260c2c5838b09de 0x235c37e84a10ea6 0xe7c46c82f10056 0x3ab4084409f8126))) (q (q (w 0xb346cc81890a22 0x13bc64083ef0ba6 0x23041c5815919ca 0xedc13a864906fe) (w 0x1d4c04f88c90b16 0x24c003800d11b2 0x108204fc02b11ae 0x231a084c13f08fe)) (q (w 0xeb406f81090e6e 0x231c0f0883e8213 0xac21e810904a2 0x24c46b837f075a) (w 0x24c28181d5013e 0xdc4389410991ae 0x56632481e104be 0x223446082130109)))) (q (q (q (w 0x56425a88c91156 0xac46b8007001a 0x27c1d687250126 0x24d41a4402b8212) (w 0xac46b80931996 0xae4698109013e 0x215a042c37f04e9 0x13c23a402b8056)) (q (w 0x1b9c697404fa166 0x3ff417182688127 0x37a4458409f86f6 0x42645e88a3001a) (w 0xffc30186f10a41 0x167c234809c82b3 0x56446380970192 0xc449811d200e))) (q (q (w 0x10dc01a850306fe 0x3445888bd0b2e 0x1bc4625409791ae 0x2761ff84650a42) (w 0x21cc2e284c30cb9 0x2362064c3ff0636 0xac0788109012e 0x24c2a4409791ae)) (q (w 0x228c28187f1105a 0x235c01588b11bd2 0x24e0068097117a 0x20f40acc75d0699) (w 0x6244ea88a08313 0x22f404981b70b4a 0x3446b88b1012e 0xfd423b804e8127))))) (q (q (q (q (w 0x1dc467287bf07de 0x9340338061104a 0xb6c46381e3091e 0x10dc14c80351e26) (w 0x3c4c2cb88a306d6 0x34458802b01e2 0x932030c09311ae 0x17840f1848f002e)) (q (w 0x336c01a8299118a 0x3c4c45082db086e 0x322033c0071196 0x17400b40978c92) (w 0x17840f1848f049a 0x15ac2ca8097118a 0x72416d802b00ce 0x1c4658f131142))) (q (q (w 0x5e46b800d1162 0x5a02eccdb0531 0x5e45e809300c2 0x224c69780fd0661) (w 0x235c41f80e901fe 0x3b2c030c59702de 0xcc46974067887a 0x165c02e8312812f)) (q (w 0x3a404b88928193 0xdac064816f107e 0x5c2bf802b1146 0xf5a04bc8d70126) (w 0x1a44072876f1f32 0x3b0c0918e8d00ca 0x184032c2db0256 0x15fc04b843d00ce)))) (q (q (q (w 0x24c458802b02de 0x1860068017117a 0x19e0038e571195 0x5b441185a51bad) (w 0x5bc03380651122 0x19641e80071196 0x3e42918cdb0661 0x19c2b580b080cf)) (q (w 0x5b441181cb09b6 0x228446b800d1162 0x25c0548890812f 0x194450831d03c6) (w 0x22f403088cb107a 0xac0038093002e 0x5e00688d71162 0x234a030cafd11d5))) (q (q (w 0x3f41de4017802e 0x1c6d080670662 0x604116406581f2 0x1cc04f4067817a) (w 0x416c5c485010bfa 0x1b9c48d86750bba 0x4940c082230dc6 0x214033832d20da)) (q (w 0x21cc2ab87530b22 0x19d46a84067876e 0x164419683b90302 0x1fb446340858ea6) (w 0xdc437e90a7010a 0x1a1c09f87530b22 0x236403383b701aa 0x24e46b802b002e))))))))) (q (q (q (q (q (q (q (q (w 0x429c04287ed1069 0x35407c83710dfa 0x164434383b700ce 0x5c04988d90ea6) (w 0x3a00bc02b11ae 0x25c2033c08700f6 0x2742308ff5084e 0x1c1ff804d00ce)) (q (w 0x1684294404d86fe 0x5c0068895198e 0x12ec294407b8392 0x5c44a8cc700f6) (w 0x25a203dc00d0392 0x169403d40858742 0x226c08b82308127 0x126c03d88d7000e))) (q (q (w 0xe840e480930976 0x111c0144097802e 0x1ec049809713aa 0x1ee0e48017027e) (w 0x3445482d71109 0x24e0e488d7000e 0x25e0e482571115 0x1f2c042801b1111)) (q (w 0x167c1d081c90936 0x7a47ff401b8b46 0x222472e80750052 0x25c00d84bb0436) (w 0x140c02680930936 0x340e4807b087a 0x1c9401588d7000e 0x29a00dc0170742)))) (q (q (q (w 0x6c00688a5022e 0x45c54281828053 0x5c1d08029099e 0x22d400688a50826) (w 0xa1446b80070036 0xa600d8897027e 0x235c00380af1169 0x225c014800d114a)) (q (w 0x140c6e540298036 0x3400d88a50052 0xbc3ce401b91ae 0x38406c8a29028e) (w 0x3fe40d3834317e2 0xa60e483a105ee 0xbe00685a51155 0x235c00380611191))) (q (q (w 0x6c45b800d1156 0xbdc66f895080c3 0x1ee2b982be80eb 0x6c45b828700c1) (w 0x17200dc01711ae 0x1e0400d40619872 0x29b44554085802e 0x23a44604093801a)) (q (w 0xe840e4802f00c2 0x6c04288b70126 0x6e00b802b11ae 0x224a017c00d1fe5) (w 0x42428180618102 0x20645e801711ae 0x22f4040823d002d 0x15ac03285228103))))) (q (q (q (q (w 0x21610e882c80cb 0x18842848a5302c5 0x6dc2d285bf0ad6 0xac41c80f9130e) (w 0x235c00388c915fa 0x6c45e88b10102 0x1942df4093801a 0x342444681b70b4a)) (q (w 0x22c400388c90126 0x20e407c800d117a 0xac00d88d70102 0x2304474815880cb) (w 0x20e41d08065004e 0x1c9446b801b0102 0x436c1af401b802e 0x224c0fe88c680cb))) (q (q (w 0x98c275806a8103 0x2092035c5ed07de 0x1f6a049c2151556 0x104c03580930b3a) (w 0x3c404086630bc2 0x19401583a106be 0x228c00b88d70036 0x20fc4c3821e80d7)) (q (w 0x6c01588d700d6 0x1ac3c0801680d7 0x180456782028103 0x3d3487686750e16) (w 0x163429186f101ee 0x24c18988be8127 0x73c0ae821f0972 0x1634392883f01f2)))) (q (q (q (w 0x24a04bc0071996 0x57410f85a70972 0x20fc2c680f9039e 0x1ac0408ccb012e) (w 0x6c46b80170e4a 0x194449406b8056 0x1ac46b850300cb 0x231a040c0170f02)) (q (w 0x1c94015800d009a 0xe8421e801b04a2 0x235c040806b002e 0x13402e88c6809b) (w 0x10f404083a104a2 0x163446b801700d6 0x5e469802b0036 0x6e5ca83150e69))) (q (q (w 0xae37e83650e1d 0x22f42098029142d 0x127c03a4029919a 0x1b840a3404d80f6) (w 0x1f84244846c80bb 0xdbc015806480d7 0x11d2015c8d7002e 0x26cc07b88c7009a)) (q (w 0x215c06a8021079e 0x33144518bf107d2 0xa40e48cd519ae 0x224c45e83a1023a) (w 0x1d5c35280071486 0xd7c00b88d70056 0xac3ab802e8053 0x104c29b801711ae)))))) (q (q (q (q (q (w 0x233401485031146 0xbe1af88d7000e 0x2092026c1c900b9 0x428421c80590922) (w 0x16fc2b9806b0006 0xbc088811b009a 0x72428188a3198a 0xa41b28a43117a)) (q (w 0x235c1b7802b0eae 0xa61af80170d4a 0xae4518021118d 0xa2017c7572215) (w 0x2362026c35f1e02 0x228c01582c30f82 0x19437e804d0052 0x228a014c8d7002e))) (q (q (w 0x2bd2017c8bd005e 0x5c1b7883f1b42 0x3401488b111ae 0x1760b9883e809b) (w 0x38cc46386430371 0x290c46c8f0f1126 0x3445880170d4a 0x20fc0018007119a)) (q (w 0x3ed2032c8d70052 0xf3c169903b1f72 0x68c10983a113be 0xbdc71781230256) (w 0x22c446b8007119a 0x1941d0800d0052 0x23a4463400d809a 0x3402e864300d7)))) (q (q (q (w 0x235c02680650742 0x20fa006c029002e 0x1bf41b8405d8052 0x193c3a882c30e2a) (w 0x5c014882f107a 0x684827406591ae 0xaa03acf110dc6 0xb0a03dc017001a)) (q (w 0x1d4403d88a300ea 0x13446b857f002e 0x224a03ac8d9001a 0x13403287511e1e) (w 0x235c00b800d00ea 0x2284068889080f7 0x235c032807500f6 0x196026800d002e))) (q (q (w 0x5c1d0904f0055 0x190c327889880eb 0x17447480851b42 0x235c03280750742) (w 0x134014800d002e 0x5e0a2883e801b 0xa72014c70102ad 0xe2c1578475093e)) (q (w 0x13ec0818407118e 0x135446c86cb1162 0x215c2b582290e02 0x26c46989d50b3a) (w 0x1d7c0e48b8f0ece 0x233444987010452 0x3400b870711a6 0x105c02f844a809b))))) (q (q (q (q (w 0x28a421f86b280bb 0xa7406c84850ede 0x21e4031854b094a 0x2e3c26a850d0e06) (w 0x234c0e489d50b3a 0x26c00688d90356 0x135402e81c9006e 0x5c02688d31126)) (q (w 0x137a00bc83f117a 0x22f400b81c92202 0x250c4654017907e 0x13614f8854806f) (w 0x17620784c71429 0x1044283838d07a9 0x2d45288c1d15ee 0x196209811d1d62))) (q (q (w 0x236471380d50225 0x1d64588017035e 0x28b4085840d1579 0x3b9406a83ef029a) (w 0x1ee37f806d1c4e 0x28a203ac09b00e9 0x2362040c793218e 0x3403a809380ae)) (q (w 0x233406688c6812f 0xc7c330866303b6 0x3bba04dc3a10e46 0x1e747ce83c70556) (w 0x3d740a681110102 0x26c03683ab1d76 0x1b6c22a40818736 0x19408b8b11029a)))) (q (q (q (w 0x20603a80970102 0xdb43e78b650891 0x112a04ec44d0137 0x1ddc74e840f098e) (w 0x133c3348142813f 0x1b404e809b0e32 0xed43f2405d80ba 0x3ef438b857b013e)) (q (w 0x322c3318ae507e2 0x159c299409b8742 0x2a4402e81410a0e 0x12e404d88c7019a) (w 0xe8480f882503a2 0xc46688570b1a 0x38406a80170b72 0x25c39280d901be))) (q (q (w 0x27202ec0750102 0x30742d586db08aa 0x104c08b87db1622 0x3a72032c0651cd2) (w 0x444c62b801b177e 0x19420985e10cc6 0x37c06c809700ba 0x5c2dc808101c2)) (q (w 0x334444401780ea 0x198433181db1116 0x6e1d08723063e 0x5e41f801711a5) (w 0x1c0c7748abf0189 0x66c0008fa080bb 0x71c26b80ac80cb 0x206177826680eb))))))) (q (q (q (q (q (q (w 0x1ae204bc1151125 0x162c77482d5046e 0x1d5402e80cf0176 0x26e2868017087a) (w 0x544412805907b5 0xf845e4409d8872 0x112455f840b081a 0x20941ed8059004a)) (q (w 0x27418783ef176a 0x22f40018a3d0392 0x10f4286823911b2 0x233445882290732) (w 0x22c404d88d8804b 0x9446687010452 0x340498017012e 0x82c2068b08804b))) (q (q (w 0x76c1f78249145a 0x1b433b8a3d1f5e 0x231c087813c8137 0x233400b809b117a) (w 0x276458802511b2 0x236404e807b1161 0x947808025119a 0x2762858174804b)) (q (w 0xcca034c06900e9 0x6bc29d40758d4a 0x9400b83a100ea 0x82c0408824804b) (w 0x20617b8f2480eb 0x21fc2b6809d04e5 0x27617c8f291e7a 0x7a04fc4f5085d)))) (q (q (q (w 0x1dbc1da84170656 0x7a053c79d0f7a 0x7e3de876f082e 0x1842053c0a70f41) (w 0xa94154878b0a3e 0x4340f583eb0ede 0x17c031841f0d62 0x17e0d7814b02a2)) (q (w 0x9402f81af21b1 0xa9c1e680a680bf 0x18e0e48f1d21e6 0x3024463867717fd) (w 0x311417782a107de 0xc0348597104a 0x1a6381850d10ae 0xc5405382a31162))) (q (q (w 0x72406a80630726 0x38406c81151126 0x3642031c41911b2 0x8842cb8103157e) (w 0x22c40348857118e 0xa0418b8c2105ea 0x34c0738f1d0792 0x10640e48063073a)) (q (w 0x45444988d901aa 0x22f471488b080c7 0x17c19988d900c6 0x17e01280170d4a) (w 0x2da031c2cb1121 0x9400b805f0d4a 0x7a02fd0ad002f 0x1b44b587a11526))))) (q (q (q (q (w 0x3c1200fc0d901c2 0x92a034c1dd05a2 0x1b400f896b0592 0x125200fc0d901c2) (w 0x1a4070801f0726 0x20fc00b802500be 0x1e5c5df87cc802f 0x1e8c3df84131862)) (q (w 0x1fcc2f9807e803f 0x2a6c531822503ae 0x96209887f1e7a 0x20043998693032d) (w 0x7c3d184671536 0x3bc2012c413004a 0x339459389cb07e6 0x33f442b4025804a))) (q (q (w 0x2afa02fc0d51162 0x1a66a28493010e 0x295a03fc6cb1161 0x15c4292810b0512) (w 0x224c2868d450096 0x45400b88cd1146 0x21c03f8036810f 0x299a01bc8d9001a)) (q (w 0x17c141407f99ee 0x107202fc52b1232 0xefa043c5e1095a 0x17c45188930832) (w 0x20201bc037002e 0xbdc1a1839d0726 0xa041e5808080bf 0x17c1f683e913e6)))) (q (q (q (w 0xbdc1a181c90506 0xdc0d5800c80bf 0x3416081aa806f 0xde46c8017006e) (w 0x3d0c2fa826f029d 0xb1c14081e700b2 0x1df41ba8f1d03b6 0xe840068707067e)) (q (w 0x22c2040c1c9006e 0xea4040889300d2 0x115c00b88cd1146 0x33ca034c037002e) (w 0x12b404e4081871e 0x20446385e10cc6 0x3642b981db0cc2 0xe6c43f8f291e7a))) (q (q (w 0x5404381ec8103 0x1e843cc87c70f22 0x17c15388a30102 0x7247a18f1d0a26) (w 0x1a401b80170742 0x17e2b9898e802b 0xdc00b84570029 0x1a60258884802b)) (q (w 0x30742d58ec918dd 0x1dd4037803b0a6e 0x144c1f482cf0e0a 0x45c7348013141a) (w 0x13dc0d787b91eca 0x16a009c3a1203e 0xe840d787b90a26 0x4c7b280d901c2)))))) (q (q (q (q (q (w 0x22c2009c017006e 0x4c00a80170582 0x5602588b08027 0x234c1d0802100d5) (w 0x5c4518013006e 0x4e00980370f02 0x90c4da84850749 0x4c41f40178742)) (q (w 0x8fc06a87228027 0x8ca01bc3a10cc6 0xee00981fb0aaa 0x26c401e826b07cd) (w 0x27cc00281e916d6 0xbdc66f83a10292 0x17741c889c0800b 0x163c27a84bf1c46))) (q (q (w 0x431447d80a508ea 0x231c449800511b2 0x234c00982eb0732 0xf645e88cd1162) (w 0x10d44d080831399 0x16e0e7801306c6 0x100c4c481f906a1 0x8a409a83fd0866)) (q (w 0x2162037c01306c6 0x1446c850d10e2 0x233403788930026 0x22c401e88c70d4a) (w 0xec4664005917a 0x1645e80051162 0xc096850904a5 0x4c1b1822903e6)))) (q (q (q (w 0x234c449803b8732 0x222201ec0050fe2 0x342958063006e 0x206c16f8b6280df) (w 0x132040c3a1006e 0x208c16f8171043e 0x14ac1b183df0102 0x136006801300ae)) (q (w 0xf402687f100dd 0x9b201ec005117a 0x3f1c25b8eb7208e 0x1c041148029033e) (w 0xa62f1838906c6 0xf72026c03b15e9 0x20600981a503a6 0x164041caf11025))) (q (q (w 0x34383815f0eda 0x22404140878026 0x6cc506408380b2 0x15e4221408985be) (w 0xf4c7d081ff16ce 0x37bc07185130f72 0x10a04ec3a10352 0x3dc241801d04b2)) (q (w 0x274422858d0fc6 0x20c0b380891026 0xfbc04080870216 0x6c06a825d13ca) (w 0x18c10e888d0742 0x15c2f183890bce 0x22f40268029001a 0x14295803d004e))))) (q (q (q (q (w 0x1600287f10026 0x4c0b080ef02c9 0x1600288cc8037 0x14541e0840104b5) (w 0x4c45883a90852 0x234c1d084d0803b 0xe7c2b48656807b 0x17142d082af0afa)) (q (w 0xf40db854b0b86 0x13541148701118e 0x224c451803b11a6 0xcdc014401d803a) (w 0x4c449803b0e02 0x14009801d004e 0x6dc255401d8c12 0x1824002852b00c6))) (q (q (w 0x2272014c00d003a 0xa9c0da87a31746 0x283428982dd07d2 0xf60db83a10f72) (w 0xf445089d511a1 0x6dc2d28ca91cda 0x182400280290076 0xa6006801d00ae)) (q (w 0xa9c01dc70509f9 0xb7428983e91eae 0x32a43dc8e6d141a 0x1bc1d081b70b4a) (w 0x1824002852b00c6 0xa4013800d003a 0xc1fd401d8026 0xea4009801d0452)))) (q (q (q (w 0xd2c002401d8052 0xc6200ec01d0c12 0x4c09f831702fe 0xf600181e68053) (w 0xf4410c80290689 0xa61d082f70196 0x4c11d82bd0035 0x17ac67182648087)) (q (w 0xc6418b80d503b6 0x1428d889a809b 0x3eca002c3a1003a 0xf2402683510dbe) (w 0x69450683e9058e 0x82c44983630086 0x104c00983a1164e 0x144c2bc801e809b))) (q (q (w 0x6a43dc82a718da 0x5c432b80a30332 0x1a4c296401f8742 0xe8405181990b56) (w 0x114c3c887f915a2 0x10c0d285130c2a 0x104c026889306c6 0x61400288a30026)) (q (w 0x16006805711b2 0x1e3a026c1851125 0x15cc75584b301aa 0xe8400982710ad6) (w 0x1324265803a80df 0xa9c03785a30b86 0x331450683e90a26 0x10c0d283a1011e)))))))) (q (q (q (q (q (q (w 0x215a01dc01306c6 0xc4401e406f8172 0x1c201ec363011e 0x1bc01e88d3006e) (w 0xe8401383ed058e 0xd8c1ef8043034a 0x134002803b117a 0x3402b88d90026)) (q (w 0x7143d040059162 0x36c1f683cb0502 0x34c442b81c31ae6 0xbdc1a1806111b2) (w 0x27cc4d38019119a 0x7428680130242 0x236200cc0051126 0x22f41608e270052))) (q (q (w 0x269c06a88cd0032 0x224c28680130242 0x106a00cc01d000a 0x3ac07a800f12be) (w 0x4d41b1808f02c6 0xb8c2fd85168053 0x3e41ec840b03b2 0x80418583e10a42)) (q (w 0x89c5658e7b0f1e 0x2af422d8cf707c6 0x6c56483971b06 0xd8c00e85b90a1a) (w 0x4c00c81350e06 0x354543401b800a 0xd8c29a8163034a 0x4c00c81350e06)))) (q (q (q (w 0x16c45e401d800a 0x1400980290036 0x142400e401b8032 0xe7c00c8013061a) (w 0x22f42198824803b 0xf241f48d73037e 0x215c1cf801d06aa 0x4d438183630036)) (q (w 0x1600280130032 0x224c28681210e4d 0x4a00cc8bd0026 0x33dc22c401b81f2) (w 0x4d4381850d1b06 0x6e00d801d8026 0x144de803517f1 0xa61cf80d50026))) (q (q (w 0x6dc00e801b10ae 0x38ac00cc019117a 0x1aa00dc01301f2 0x1c0c06080050516) (w 0x23744498013026a 0x389a00ec857073e 0x6a400e88d90052 0x6600d801910ae)) (q (w 0xbdc5a3801b9162 0x66006801900c6 0x6400283d102ed 0xfcc7bb80e48033) (w 0x1ff418f86df05f6 0x4c09f81e31396 0x64449401d800a 0x228c01388c68033))))) (q (q (q (q (w 0x100412784628053 0x34049801a806b 0x2e2c6800a806f 0x10f401380171035) (w 0x6c1d08b250026 0x188c40a403b800a 0xdc1d08b250076 0xee002801b117a)) (q (w 0x188c00980271145 0x6c45e80370742 0xd4007403d800a 0x22c0af812d0262) (w 0x6400280171132 0x4c0e680f90036 0xdc1d0803d0c46 0xec002801b117a))) (q (q (w 0x1400e8016806b 0x213200bc3a10036 0xdc00b8035007a 0x941c3881c802f) (w 0xb641648b0f102a 0x9fc1ad83c907ce 0x11142718049008e 0x3c00586e70dea)) (q (w 0x102487685231342 0x5742c687e301ee 0x1400c80f9039e 0xe84006801b00ae) (w 0x4c0138017006e 0x143e088c710ae 0x54c222400b806e 0x268400786e70dea)))) (q (q (q (w 0x3e420487e30a46 0x362c6801302ba 0x1401b83a118a9 0x22c4d08444803b) (w 0x192012c0130da6 0xe0c00c833f0146 0x141d08a910646 0x9444c80358036)) (q (w 0x64006801d1036 0xc8c1e480170f82 0x3600280370016 0x253c0138035108d) (w 0x4c01b800b001a 0x23a4014400b800a 0x140058037075a 0x121c7de400d8026))) (q (q (w 0x2da40ce857902f2 0xb44253879d0002 0x5c40d483cd07a6 0x6419f801f1bde) (w 0x2c1d688e9001a 0x601b801b000a 0xcec3a180c70ae9 0x130c26b86e9104a)) (q (w 0x70c2e28cf714ca 0x215c0148003133a 0x15ac698850d129a 0x446c867114ce) (w 0x23641be85e70cee 0x4ec11740058002 0x25340fa836909a6 0x41be850d004e)))))) (q (q (q (q (q (w 0x18ac00288bc8017 0x234a002c00111b2 0x34c442b80290412 0x4338856b11b2) (w 0x18ac2f38005117a 0x2362002c00111b2 0x4e002800d8356 0x235c000875105cd)) (q (w 0x9c12a4017804e 0xcf200bc8b1002e 0xb9c0018741093a 0x9c4a6801702f6) (w 0xb1446b40178002 0x44a68017117a 0x1646c80050026 0xfa40a5822718e5))) (q (q (w 0x13c41c880d50bb2 0x4e03e835d035a 0x13c200bc005107d 0x661ae81390bb2) (w 0x6e1c887271179 0x6200ec115002d 0x6600e88930002 0xeec2c086f50675)) (q (w 0x52a00fc001020a 0x1f411083e918e6 0x13c41c8857501aa 0x74031835d035a) (w 0x446c80170032 0x962f3802a803b 0x228c70080d511c9 0x20640488dfa8053)))) (q (q (q (w 0x14c06a8105009e 0x12c7008d2d07fe 0xa4160402b8002 0x2fcc0294029802e) (w 0x14342f3882f010a 0x40e440940358002 0x3545f9804f0056 0x380469683ff00a6)) (q (w 0xd445180010a1a 0x236400e8029000a 0x2a3c08c82448053 0x233410981b10002) (w 0x37442b402b8bce 0x35419d83910776 0x224c182807d151e 0x236404d802b0006))) (q (q (w 0x400e8029002e 0xfc2548f708057 0x2a3c12289d5140a 0x215c0de8bad220e) (w 0x284c5cb83ef0e76 0x1b446c802b11a6 0x400e8029002e 0xac1fc88bc8057)) (q (w 0xebc449403591b2 0xb6c02e807b078e 0xac01a88d3117a 0x7446c8029002e) (w 0x125c230401d801a 0xffc029842b0c92 0x235a014c0010df6 0xa4451401d803a))))) (w 0x53 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,165),(2,15369183356),(3,2040039),(5,1031442526060617768),(6,14362312825),(9,1031424923471773721),(10,15101141078),(11,15368945688),(12,125908510801960),(13,15033933879),(14,16644874364),(15,16979886237),(16,16175112393),(17,626470506219318860588716105780),(18,16175112264),(19,15369576601),(20,136904567349320),(22,118210990366772),(23,1121531563319492680),(25,72846488539933675336630447),(28,8389058585),(32,3210012722241076428825),(37,15101255881),(42,574473698805677192465142054952),(43,16979533911),(47,1837537373954220110),(49,963870384137904182),(51,110510717607976),(52,1013420429291470902),(57,80274080735272),(58,72846340749784103082319888),(59,84121834545192),(62,12281348129),(63,9335160508315831255190),(70,55531914272813),(71,110511187370024),(73,8322490455),(74,9076779987195460239508),(75,1490969),(76,72845197002109746018394248),(79,132506252427473),(80,8892344075503443116189),(85,8389402653),(89,136904768413748),(93,1139543211977138364),(95,16980574295),(96,1108009218089869462),(97,2287643987311497232388),(110,2693494873281372856345),(115,4161118240),(118,828752501658509364),(121,10000425012),(123,14698127508),(125,614073271513988318779958927401),(128,66497856856305024539598900),(130,10537312308),(131,10000310324),(138,450585),(143,218256749289476),(147,34155475169369097972744221),(156,968374534258720808),(157,1112490274037334068),(170,123709152272436),(173,970578844523158024369690181678),(180,9335079445721493610551),(181,121508518396059),(189,136901614051380),(190,7933005263191407755399),(197,68723637747741),(198,68723167985693),(199,14765154356),(200,247720521440108566),(201,7416419867934143488040),(211,328793011515498503),(214,1031427681042202664),(224,75263528333258758529654836),(242,24741763350557),(243,8560118009300698333224),(245,56631627210784),(247,309519165185725873794360541209),(248,574460400068223070638363279400),(250,125905154768936),(251,90718635196456),(258,1026915284114505769),(259,1153054010859249824),(263,3691323409),(266,1013431975908974737),(267,103907070287897),(271,123707407442073),(273,96218475716648),(275,100616522227752),(276,127005875298344),(277,8523409191831168762004),(282,1035927981531652137),(287,666601471911698492),(288,1085480223628271656),(290,328785314934104086),(291,309519165185806943536395157545),(297,8560118003803140194344),(302,125909182554260),(304,8597011484801921089576),(306,6789194543930004275240),(310,8560118009300832550952),(317,119989097514885949906165778),(326,9335174032860353331240),(328,563012083211083817),(329,12684894270),(333,123155772538913),(342,8560320688878599569460),(344,37783101264014816168976409),(345,1035927981732978729),(346,472950223541218124266982146088),(347,4612122915423689973777),(348,309514329593235979305451094045),(352,14429192264),(354,1139547610292166804),(369,97318524297256),(370,132503030849576),(372,97318390079528),(374,132503634845841),(377,4868352777064123154445460496023688),(382,563012081667203113),(383,8301940143016330559528),(384,1031448023216136340),(385,348491019297543399011219538910851975536681),(386,12282388532),(387,12550823988),(388,12013690932),(392,132506789158952),(400,29319882571365127322697757),(402,62129655521297),(403,103365100068916),(404,3579060203603099983897),(406,1139547610292166844),(407,103916265185332),(410,846777896962129972),(412,828760198978109492),(413,846774597487591476),(414,846777896022474804),(416,563003284634656809),(419,828760198239723581),(425,4990047223805073543605530114949160),(428,9076626847211917049908),(430,101717106917416),(432,136901614297140),(436,101715093651496),(439,136905372803112),(441,68725987041312),(443,1116994424628510761),(444,9999646744),(445,136904835899432),(446,1031442522436575284),(447,136904835670056),(448,136901613223976),(472,103916399468596),(473,139100906020916),(475,1139547611030364308),(478,8855486620552901754921),(481,1153058409375260724),(498,6715078761425551040537),(514,5192920853160968408161230264041671),(520,508963389319012425),(536,8892267502764704342056),(544,112713432015001),(551,8412661163494734856244),(555,563003285574320153),(558,8228180198765087563912),(565,17531121683041232512786438),(567,1121531560635858984),(572,1139547610292084832),(573,123709487816756),(581,689119470048550972),(582,67706635002884023475404840),(593,9076834030390317596806),(598,463924644199129120),(599,14429528197),(608,846779546632224820),(610,53332488609865),(620,6789122479188067000360),(622,14362091575),(624,4612194978514346442777),(627,574473698252265853157117050920),(629,123709689569425),(632,8449437548705657290792),(633,119860794826897),(639,118211258556468),(650,1040449724912705671),(652,120960373170228),(654,1121499673590530100),(659,4169369527510876241969),(664,2089330854743593870093932921454624),(668,6789149506826500636681),(670,279796513804052940394682589190),(671,1121496923536261172),(672,508950193501446169),(673,563003284634542112),(674,1842040970292871200),(677,53331616145440),(679,115461875507252),(681,118210654576692),(688,138551150108828),(689,828760199582089268),(698,139100905914420),(707,990910128676118580),(716,564567156582745544206926979124),(742,115462210887732),(744,828760199649271860),(763,10470006839),(779,1121500773101920308),(782,7268863942936511954996),(783,968358592548855860),(787,277329702366427932968436203593),(789,1139534415212519476),(792,828760198978150452),(798,118210989957172),(803,3800421132487614603289),(824,120960708714548),(829,1153058410314539060),(830,1121523861571182644),(835,139104932864184),(844,88859848194340626935234600),(846,1112492474402897972),(852,1112492474402766900),(858,139100570230836),(873,123708548292741),(912,103366442246196),(919,123709756219444),(927,1783478785128644684),(928,950360687451996212),(946,100616321048628),(953,1013422629590343732),(959,120960373202996),(972,216057927548972),(973,842263300809064500),(976,222105241501740),(988,8389091360),(1009,15100780691),(1012,4422080338314117699579800034803847),(1018,9297807599668427956246),(1032,8486403041664314974233),(1082,3691380761),(1121,22541666271249),(1134,4026982429),(1139,110511187443849),(1151,40133852315665),(1155,1135037413527888044),(1159,68722496970784),(1170,64987179143083960426365063),(1173,8412152194057900466201),(1174,123709152665801),(1178,563012078579982361),(1184,16712130646),(1187,819739254820618292),(1190,10268876852),(1193,140754200223928),(1200,14765711508),(1208,14832746653),(1230,118207768879236),(1257,14161658060),(1258,508960090515644448),(1281,8855464076159572877366),(1283,633901471333153050184327495884),(1285,14430011540),(1287,53332488560657),(1294,436896997510029337),(1297,391853302507372569),(1306,463926289976598566),(1309,56628540219439),(1326,15101304860),(1331,16980353230),(1336,391851654179504153),(1344,108312969494662),(1351,328785314934104084),(1352,62126433837088),(1360,68722698199065),(1377,60480052568102),(1378,563005484933161020),(1415,131951059410985),(1422,77681785940469776760602760),(1424,508966136420106257),(1426,53330340814865),(1431,139103322128532),(1435,1135007172124975158),(1441,136904768676024),(1442,1121528813467541688),(1443,5838921778),(1460,222657480679500),(1471,109963377180735),(1472,8389058589),(1479,508960090381426713),(1480,12683968544),(1495,495452590638030889),(1505,1819487787850997789),(1514,1823973793681547270),(1528,68723436609568),(1547,8389361723),(1552,59380540940324),(1553,1026936177184374916),(1556,59380540940356),(1566,3726683708984293662752),(1567,68725987065885),(1579,563005485335814217),(1580,3691397142),(1634,563003285842878496),(1638,14765670533),(1659,1108003719927685270),(1677,6510010416),(1700,999917328669024391),(1708,1108007568822427783),(1717,56630687899703),(1719,9150634525732254580777),(1758,8523251547150365376678),(1769,423386197889835030),(1778,1121531563320352952),(1783,8389115933),(1786,122601385639958),(1792,125908511432852),(1806,3800421132488084480025),(1811,139103322169492),(1877,120959769190533),(1894,216195324652494865),(1920,47833655091225),(1923,4095636594410358423596),(1936,62126568210473),(1952,68727060545581),(1960,6510272567),(1964,1013398437112283152),(1970,5838675988),(1974,110620845065367270690504742),(1980,8389492795),(1984,6789226075724599967846),(2000,26575626284),(2027,68723637968928),(2049,1139547611097530552),(2053,508963389318815791),(2056,1112516666678870180),(2085,1085498917339742412),(2094,391835709717291015),(2131,1139547611433074913),(2137,16980336836),(2163,108309143937125),(2185,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739531 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x354085807f12c1 0xa40368151048a 0x11e428686fb0392 0x6446c8017003a) (w 0x82c02c82528033 0x400a014ca710896 0xae000837b0702 0xb14343832f0659)) (q (w 0x404423740358002 0xdec1c081f507fe 0xaec1a940378002 0x6b427881c10aea) (w 0xe040fa86fd060a 0x233201dc00106f6 0xac45183c307ca 0x1c01087510c86))) (q (q (w 0xdc451402b8002 0x2c3c7668824806f 0x192415690b309e6 0x84c451800107fe) (w 0x224a01bc0370056 0x228c00086490166 0xf401b88cc807b 0x13540144037800e)) (q (w 0x7d41c0837b11a6 0x4209802b0c8e 0x287401d88928053 0x5c01b80050052) (w 0x7400c88b111b2 0x7446c8035117a 0x1600e8007119a 0x11d400785591ab1)))) (q (q (q (w 0x19c41be813b01da 0x7d44a683690016 0x2e00084ff0002 0x1dc132805102c5) (w 0xf14204828f001e 0x87c076854f060e 0xda419e87410672 0x7d40028725129a)) (q (w 0x137445e40178002 0x228a005c00b002e 0x5e00280270682 0x215c00cc47b1161) (w 0x22f400ecb810002 0x2a013c005002e 0x91c7904017802e 0x1752014c3d11e82))) (q (q (w 0x374c7ac859d14ba 0x4a45c083d1041e 0x11d427480050057 0x4397894d04ba) (w 0x16742758214806b 0x83c6e9881f10a2 0x4a417e8b8107a2 0xd4002872f006f)) (q (w 0x2c0138017117a 0xce2005c83f0002 0x2a00bc30901e6 0x102005c0050072) (w 0x9e5c081af07a2 0x37d200bc001002d 0x6dc2a140358a0a 0x2c449403b917a))))) (q (q (q (q (w 0x40828300807b 0x40018764807f 0x10e01e8041907e 0x1f4550853902a1) (w 0x4a023c00106ba 0x380445540138002 0x13844524049913a 0x228c01f8e0100fa)) (q (w 0x4c00280250092 0x12024c001020a 0xf400980490076 0x6600080190086) (w 0x444e802d1155 0xee49a8856805b 0x4c0128005005a 0x215c1d380dc805b))) (q (q (w 0x64016800100fa 0x10c01e8013000a 0x6422b80048033 0xfc45b402d8086) (w 0xc19d403f913a 0x9401f8a910722 0x4c182807d005a 0x40828043007a)) (q (w 0x3d943dc846a804b 0xfe55082c9005b 0x243c82e8021108e 0xfc4284021800a) (w 0x14010890f20ba 0x14009807d03de 0x2c01e80250002 0x4c78080190086)))) (q (q (q (w 0x160218019007a 0x2e000847b1179 0x17a009c00102a9 0xec426040198a8a) (w 0x419a40218002 0xf60008338804b 0xcf201fc0010675 0x408240438002)) (q (w 0x13600080f28093 0x41a027c001065d 0x418240518002 0x166000830680a7) (w 0x146202dc0010765 0x44a3405d8002 0x186000851c80bf 0x154a032c0010a7d))) (q (q (w 0x42b1406b8002 0x1c6000857480df 0x166203bc0010b0d 0x42e6407b8002) (w 0x206000892a80ff 0x185a041c0010ba1 0x430e40858002 0x226000861e810f)) (q (w 0x18f2048c0010c61 0x4338409b8002 0x28e000867c813b 0xd62052c0010d39) (w 0x435440a78002 0x2b600083788153 0x113a057c00108f5 0x40c740b18002)))))) (q (q (q (q (q (w 0x2de0008720816b 0x1d9205cc0010e81 0x405940bd8002 0x31600083268167) (w 0x1dfa063c0010ee5 0x435a40c98002 0x336000862a8197 0x2532067c0010e5d)) (q (w 0x433d40d18002 0x366000836081a7 0x1e6a06dc00102f5 0x401140dd8002) (w 0x37e000813a8047 0xda2070c0010701 0x40fb40e38002 0x1f6000807c81cb))) (q (q (w 0x982074c00106b9 0x417f40eb8002 0x3be00081f081db 0x402078c0010271) (w 0x40f740f38002 0x3e600082b081eb 0xfa000c00109fd 0x47c06140fd83b6)) (q (w 0xacc13b87e88187 0x1e449281d9046a 0x814062407982fa 0x2240b58279070a) (w 0x1e2044c005013a 0x3c0998d49097a 0x34404d84e50112 0x13b401140018002)))) (q (q (q (w 0x3ec37481d9007e 0xc40048d6f0946 0x461184af00d6 0x143404e858314ce) (w 0x9b2000c00501a2 0x144007400980ce 0x39401e4023809a 0x4dc053403180a2)) (q (w 0x3c4018800f009a 0x136381805301d2 0x220a028c0e30919 0x24404d82f518b2) (w 0x4cc0978a81001e 0x1ac06880510216 0x61c054405181c6 0x136203cc16119ee))) (q (q (w 0x4bc043800f030e 0x14344b880790266 0x38c035809d01a2 0x8a028c05100d7) (w 0x3a03cc357044e 0x17405a89d3084e 0x1761208eab0862 0x25c448384e50065)) (q (w 0x3240378c2305ca 0x1401880490106 0x38423786e70dd2 0x1bc102403386de) (w 0x36c054871280df 0xa5403f82048107 0x1c4c05180830dce 0x193c00280d101b6))))) (q (q (q (q (w 0x18e031888e80ff 0x29a041c0850045 0x8aa03cc05300f2 0x21628680d1019e) (w 0x22c405d8293040d 0xa5c10240a78eaa 0x1240ca80f3007e 0x1ec37a80a9800a)) (q (w 0x14037803c80f7 0x162c027874a80df 0x24b4181404f965e 0x2ee2028430816b) (w 0x3440478b1d00b9 0x33c06380bb09f2 0x2ee002831109f2 0x231a062c0e30325))) (q (q (w 0x38c41f40c9800a 0x3967b68ac281a3 0xc82004c3110011 0x244518a0f0a96) (w 0x1fe417080e50416 0x7ac16387990f4e 0xe541d180b71a36 0x234c42b88dd0722)) (q (w 0x22f2004c1b71126 0x234c00483d1014e 0x32406880cb1126 0x20fa004c8d9017e) (w 0x14621e88b100a2 0x10442e2854d024d 0x228c26a89d5187a 0x3242f088bd00a2)))) (q (q (q (w 0x2b471340a79126 0x6a405388b1016f 0x2fc06880cb10ae 0x2604b88d90012) (w 0x69c0e4900b0a79 0x16e402840a78392 0x39c51d853080a3 0x346c0db83731fae)) (q (w 0x1444518c5707a2 0x32444980090bc2 0x22f410f85f680a3 0x2441f889300a2) (w 0xe4449405181a2 0x56a028c0510012 0x305c0f584ad0f32 0x439c03b40bf8bc2))) (q (q (w 0x1b3a03bc56b0e5a 0x109c04340e58d16 0x1742188465030e 0x23c07b847509ca) (w 0x1240718441018a 0x3b441f405d8622 0x21e0288f51117a 0x38c10f8f511179)) (q (w 0x35ac0288087105e 0x122c428408780a2 0x209c07180bb068e 0xf445a38def05ea) (w 0x2e04423408f8e4a 0x3d4445e808f1ad6 0x3240288009010e 0x280c1928812810f))))))) (q (q (q (q (q (q (w 0x31402e81cd111a 0x2754313405d800a 0x16940db854b06e6 0x22f402e888318ae) (w 0x14400485e1043e 0x21c41680e30192 0x1e445b4869880bb 0x1e643d0841318ae)) (q (w 0xfb43dc8b7f011a 0x6a46f780bb03d6 0x2ac45e823f111a 0x38c02e8845166e) (w 0x1784043882d00be 0x14406480090e4a 0x174013889280bb 0x30fa004c0510012))) (q (q (w 0x19bc39a40278b46 0x2b142bb83a70572 0x62c1e78577074e 0x22013c027198a) (w 0x13400640518082 0x89c023400d8012 0x354024802310ae 0x3a40298003007a)) (q (w 0x235c0288009001a 0x3608a80d08013 0x2b4066801b0085 0x224c00688b10006) (w 0x1ac2fb400d907e 0x22c441f800d11b2 0x3644981151126 0xc04882f5168d)))) (q (q (q (w 0x236200dc83f01c6 0x3400d80570072 0xfa006c8d71126 0xfa400180d50722) (w 0xf24085807d0296 0x14c1148f811b7a 0x2402088cd01d2 0x11415a4009801a)) (q (w 0x14c00b8025001e 0xc051400d81d2 0x20fc004836f0037 0x173c3a1875c8073) (w 0x34c1bf80b1199a 0x59c05c80df0086 0x38400180ad0036 0xe4002883f0012))) (q (q (w 0xe4075801a8073 0xe600480e1107e 0x94c052822300e1 0xdfc237806709ce) (w 0xf60708017000e 0x1c402d82e501dd 0xa3406f80a50046 0x29a011c0e106de)) (q (w 0x32c42b88c70bc2 0x1a1c45e8007119a 0xe4449800901c2 0x228c01188d3000a) (w 0x8e00488d9007a 0x22f442b829b004d 0x4fc4518b450066 0x8c39280391126))))) (q (q (q (q (w 0x2d0c45888c70006 0x1400480e106de 0x29c447f8074804f 0x22c408e80270826) (w 0x2334070836f1686 0xe44498009000e 0x158417940278006 0x79c3ae8049051e)) (q (w 0x1c5406f80a500aa 0x1c1bf846f00ce 0x1c9400480e1002e 0x149c00c40338046) (w 0x33145f88b8f079e 0x254c45891131c3a 0x16e40e4875d18ae 0x178401c889301c2))) (q (q (w 0x2400388cd0e4a 0x6600288c711a6 0x2bc42b81bb0319 0x9410b8856807b) (w 0xba413e80590042 0x1cc13282c705c6 0x23fc53888250416 0xf4458811d0826)) (q (w 0xcc4518019117a 0xc00b8023004e 0x3840038893119a 0x234a00bc0390012) (w 0x20a00cc8bd168a 0x1e40188065001a 0x1bf402980e10006 0x10a004c009002e)))) (q (q (q (w 0x8fc610839103b6 0xd410a400d8cc6 0x145400040178026 0x26c044899d001e) (w 0x2f402b801f1162 0x6004807f11ae 0x72c4588077017d 0x2ac42b82b7164a)) (q (w 0x244638213146a 0x264072400f800a 0x20940e6808b05da 0x11045d7868d001e) (w 0x234c46380ab10ae 0x3e00480051146 0x233431c904b140d 0x3dc23a84e5001e))) (q (q (w 0x2ac42b844101ba 0x224c00088d90eb6 0x234c05680bd00fe 0x20fc45e88a30006) (w 0x1172000c009000a 0x239c050882505da 0x1f8c0e780dd041e 0x224c06780c708ea)) (q (w 0x24c2fb8009017a 0x1fc458889311ae 0x234c056804b017a 0x441f88a30006) (w 0x1bd403740018012 0x12400986d306ee 0x115c46c400f8012 0x14004808100ae)))))) (q (q (q (q (q (w 0x47a880808027 0x379200fc0050012 0x4c46b80d90dfa 0x228c000801f1126) (w 0x644004401391a6 0x4fc383800f10ae 0x12c4588893023a 0x13c05a400f9146)) (q (w 0x193c46686e30dce 0x1c00c802f0eae 0x4449800f11ae 0x22f446984f9118e) (w 0x1400488a30026 0x230c00b8824801f 0x12c45884f9022e 0xa9c01640178012))) (q (q (w 0x5c42b818b1542 0x24c03e890f20ba 0x228c02588b111a6 0x36400c40178012) (w 0x22f4007801711ae 0x600088a30026 0x3e841f48bc307d5 0x3d9406b8bd504f6)) (q (w 0x1f482e885503ca 0x133439f400f8012 0x39c2e285bf0186 0x441e881b7098a) (w 0x143404e8c230ad6 0x13740028009087a 0x2b441f8893117a 0x4419480808023)))) (q (q (q (w 0x140048893117a 0x20403e8a228023 0x1400480bd107e 0x4600188bd0022) (w 0x1403d40138002 0x7446c40178012 0x224c41f88b1019a 0x33c04f802a8033)) (q (w 0x14ac0b488d90012 0x441f88930032 0x6602080050026 0x1c0c28680c10129) (w 0x7478088b0803b 0x54406a814f0216 0x25c004807d00da 0x234c00c80130002))) (q (q (w 0x416d8d1a8003 0x4e45e88930012 0xa404940198082 0x402088931162) (w 0x2400c85b90582 0x236400688cc803b 0x235c1db800701b6 0x1a94463883f015a)) (q (w 0x6400e80050002 0x20407c8092801b 0x18200cc0050012 0x72400c88d71722) (w 0xb6c00188bd0026 0xe004800d0002 0x2a40e881170fe9 0x3c00480530b1a))))) (q (q (q (q (w 0x5402b83ed0722 0x3404b807d05b6 0x235c00480030002 0x236406c8686801f) (w 0x4c00788a28027 0x3e001800d012e 0x416d887500d1 0x6bc07a40138012)) (q (w 0x240008013022a 0x4e001800f001a 0x2402580f51161 0xc006833f00fa) (w 0x228c0098001001e 0xef400d883e8007 0x44001400d800e 0x140b48062801f))) (q (q (w 0x2332008c8d9016e 0x282c04283ef1852 0x32441f80ad1162 0x562c680168027) (w 0x4406486630025 0x4e0008003001e 0x222441a80cf006d 0xc00780110d4a)) (q (w 0x1400480130002 0x2417e8010802f 0xe4400a8b368033 0x20b440981d30916) (w 0x10f416d8b210032 0x2400886630e4a 0xc0008013002e 0x6ec29e4011801e)))) (q (q (q (w 0x92c42b8211041a 0xb6c46c88930196 0x2409f837700da 0x150478382908027) (w 0x77c109820d1ef2 0xb6c449824d0496 0x324004866300da 0xc00080110026)) (q (w 0x3f2009c0410023 0xfb412680d50722 0xb6c004806d151e 0x44009807d00a6) (w 0x4600480010006 0x1a94002800d0011 0x44001843d0002 0x250485388d8801b))) (q (q (w 0x22c4005803a8027 0x1c1de80130b72 0x400280090d4a 0x440078003087a) (w 0x2cc449400b801a 0x2400383bd1022 0x44006800b000a 0x43528003087a)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h63 h64 h79 h96 h106 h108 h122 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3980 u63 63) u79 79) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739531 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,(R u106 Z1753 106),(R Z2589 u122 122)⟩,⟨⟨Z180,(R (R Z4049 u63 63) u127 127),Z180,Z180⟩,(R u21 Z1077 21),(R u37 Z1910 37),Z2796⟩,⟨Z502,(R u57 Z1254 57),Z2060,(R u121 Z3040 121)⟩,⟨Z709,(R u21 Z1462 21),Z2358,Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3915,(R u65 Z63 65),(R u65 Z63 65)⟩,Z967,(R Z1791 u33 33),Z2639⟩,⟨⟨(R Z298 u69 69),Z4112,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R u37 Z1959 37),(R (R Z2856 u117 117) u127 127)⟩,⟨(R u15 Z525 15),Z1315,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3150 121)⟩,⟨(R (R u15 Z746 15) u143 143),(R u32 Z1513 32),(R u15 Z2386 15),Z3524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3943,(R u1 Z104 1),(R u1 Z104 1)⟩,Z995,Z1822,Z2683⟩,⟨⟨(R u1 Z414 1),Z4144,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1170 85),Z2009,Z2899⟩,⟨Z566,Z1358,(R Z2218 u108 108),Z3198⟩,⟨Z792,(R Z1548 u96 96),(R (R Z2459 u64 64) u176 176),Z3642⟩⟩,⟨⟨⟨Z155,Z4025,Z155,Z155⟩,Z1031,(R Z1868 u108 108),Z2753⟩,⟨Z473,Z1205,Z2035,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z614 u108 108),Z1424,(R u101 Z2316 101),(R Z3316 u96 96)⟩,⟨Z897,(R u32 Z1614 32),(R u57 Z2490 57),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3870,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z934 u81 81),(R u106 Z1758 106),Z2594⟩,⟨⟨Z184,Z4057,Z184,Z184⟩,(R u21 Z1083 21),(R u101 Z1932 101),(R Z2803 u117 117)⟩,⟨Z506,(R u121 Z1271 121),(R u57 Z2080 57),Z3087⟩,⟨Z715,(R u85 Z1488 85),(R u106 Z2366 106),Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3922,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,Z1799,Z2644⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,(R u21 Z1133 21),(R u37 Z1969 37),Z2875⟩,⟨(R u15 Z531 15),Z1320,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3167⟩,⟨(R u32 (R u15 Z780 15) 32),Z1517,(R u15 Z2395 15),Z3547⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2687⟩,⟨⟨(R u65 Z440 65),Z4150,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1187 32),Z2019,Z2906⟩,⟨(R (R Z587 u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2222,(R Z3206 u122 122)⟩,⟨(R u32 Z796 32),Z1553,Z2469,Z3651⟩⟩,⟨⟨⟨Z159,Z4031,Z159,Z159⟩,Z1038,(R u37 Z1875 37),Z2767⟩,⟨(R Z484 u42 42),Z1220,Z2045,(R u121 Z2938 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1434,Z2325,Z3321⟩,⟨Z903,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2548,Z3747⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,Z944,Z1771,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z188,Z4063,Z188,Z188⟩,(R u85 Z1105 85),(R u101 Z1936 101),Z2813⟩,⟨Z516,Z1293,(R u121 (R u106 Z2100 106) 121),(R (R Z3101 u108 108) u122 122)⟩,⟨Z720,Z1500,Z2371,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3930,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,Z1809,Z2675⟩,⟨⟨Z401,(R (R Z4132 u63 63) u127 127),Z401,Z401⟩,(R u21 Z1144 21),(R u101 Z1986 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z546,Z1328,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z784 15),Z1532,(R (R Z2431 u79 79) u127 127),Z3598⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1018,Z1850,Z2691⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1193 32),Z2025,Z2910⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1388,(R u37 Z2285 37),Z3301⟩,⟨Z818,(R u32 (R u15 Z1559 15) 32),Z2481,Z3666⟩⟩,⟨⟨⟨Z172,Z4038,Z172,Z172⟩,(R u21 Z1044 21),(R u101 Z1891 101),Z2773⟩,⟨(R u106 Z492 106),(R Z1230 u96 96),Z2049,(R u121 Z2942 121)⟩,⟨Z690,(R Z1441 u96 96),Z2339,Z3327⟩,⟨Z920,Z1724,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,Z1782,Z2626⟩,⟨⟨Z287,Z4106,Z287,Z287⟩,(R u85 Z1109 85),(R u101 Z1940 101),Z2839⟩,⟨Z520,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2148 106),(R u57 Z3112 57)⟩,⟨(R u15 Z731 15),Z1506,Z2375,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3936,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z988 u81 81),(R Z1814 u97 97),Z2679⟩,⟨⟨Z405,Z4138,Z405,Z405⟩,(R u85 Z1159 85),(R u101 Z1997 101),Z2893⟩,⟨Z558,(R Z1338 u122 122),(R (R Z2196 u59 59) u171 171),Z3187⟩,⟨Z788,Z1544,Z2435,Z3633⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,Z1026,Z1860,Z2696⟩,⟨⟨Z462,(R (R Z4167 u63 63) u127 127),Z462,Z462⟩,(R u32 Z1199 32),Z2030,(R u57 Z2925 57)⟩,⟨Z603,Z1392,(R u101 Z2304 101),(R (R Z3312 u96 96) u127 127)⟩,⟨(R (R Z827 u79 79) u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),Z2485,Z3690⟩⟩,⟨⟨⟨Z176,Z4043,Z176,Z176⟩,(R u85 Z1062 85),(R u37 Z1906 37),Z2791⟩,⟨(R u106 Z498 106),(R u57 Z1242 57),Z2054,(R u121 Z3027 121)⟩,⟨(R Z695 u142 142),(R u21 Z1449 21),Z2349,Z3353⟩,⟨Z924,(R u106 Z1749 106),Z2579,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z930 u81 81),Z1754,(R Z2591 u122 122)⟩,⟨⟨Z181,Z4053,Z181,Z181⟩,(R u21 Z1078 21),(R u37 Z1911 37),Z2797⟩,⟨(R u106 Z503 106),(R Z1256 u17 17),Z2061,(R u121 Z3041 121)⟩,⟨Z710,(R u85 Z1475 85),(R u106 Z2361 106),Z3418⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,Z1796,Z2641⟩,⟨⟨Z333,(R (R Z4113 u63 63) u127 127),Z333,Z333⟩,Z1129,(R u37 Z1960 37),(R (R Z2858 u117 117) u127 127)⟩,⟨Z528,Z1316,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3155 u117 117) u127 127)⟩,⟨(R (R u15 Z748 15) u143 143),(R u32 Z1514 32),Z2387,Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3944,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1001,Z1825,Z2684⟩,⟨⟨(R u1 Z417 1),Z4145,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1171 85),Z2011,Z2900⟩,⟨Z567,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2219 u108 108),Z3200⟩,⟨(R u32 Z793 32),(R Z1549 u96 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨Z156,Z4026,Z156,Z156⟩,Z1032,(R Z1869 u108 108),Z2764⟩,⟨Z476,Z1214,Z2042,(R u121 Z2935 121)⟩,⟨(R Z615 u108 108),Z1428,(R u101 Z2317 101),Z3317⟩,⟨Z898,(R u32 Z1620 32),(R u121 Z2516 121),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R Z1761 u97 97),Z2610⟩,⟨⟨Z185,Z4058,Z185,Z185⟩,(R u21 Z1085 21),(R u101 Z1933 101),(R Z2804 u117 117)⟩,⟨Z512,(R u121 Z1274 121),(R (R Z2086 u33 33) u42 42),Z3096⟩,⟨Z717,(R u85 Z1490 85),(R u106 Z2367 106),Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3923,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,Z1800,Z2645⟩,⟨⟨Z396,Z4129,Z396,Z396⟩,(R u21 Z1140 21),(R u37 Z1970 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z532,Z1322,Z2170,Z3168⟩,⟨(R u15 Z781 15),Z1518,(R u15 Z2400 15),Z3551⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3952,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2688⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1189,Z2020,Z2907⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1369,Z2276,(R Z3207 u122 122)⟩,⟨(R u32 Z797 32),(R u32 Z1554 32),Z2471,Z3661⟩⟩,⟨⟨⟨Z160,Z4032,Z160,Z160⟩,Z1039,(R u37 Z1879 37),Z2768⟩,⟨Z486,Z1221,Z2046,(R u121 Z2939 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1435,Z2329,Z3322⟩,⟨(R Z904 u17 17),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2560,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3902,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,Z1773,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z191,(R (R Z4064 u63 63) u127 127),Z191,Z191⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R (R Z2830 u53 53) u63 63)⟩,⟨(R u15 Z517 15),Z1296,(R u121 Z2102 121),(R (R Z3102 u108 108) u122 122)⟩,⟨Z722,(R u32 Z1501 32),(R u106 Z2372 106),Z3501⟩⟩,⟨⟨⟨Z87,Z3931,Z87,Z87⟩,(R Z983 u81 81),Z1810,Z2676⟩,⟨⟨Z402,Z4133,Z402,Z402⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z547,Z1331,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u32 (R u15 Z785 15) 32),Z1533,(R (R Z2432 u79 79) u127 127),Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3958,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1019,Z1851,Z2692⟩,⟨⟨Z455,(R (R Z4164 u63 63) u127 127),Z455,Z455⟩,Z1195,Z2026,Z2911⟩,⟨Z592,Z1389,(R u37 Z2287 37),Z3302⟩,⟨Z821,(R u32 (R u15 Z1561 15) 32),(R Z2482 u108 108),Z3668⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,(R u21 Z1046 21),(R u101 Z1895 101),(R Z2776 u53 53)⟩,⟨(R u106 Z495 106),(R Z1232 u96 96),Z2050,(R u121 Z2943 121)⟩,⟨Z691,(R Z1442 u96 96),Z2343,Z3328⟩,⟨Z921,Z1728,(R (R Z2566 u58 58) u178 178),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3910,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z957 u17 17),Z1785,Z2630⟩,⟨⟨Z288,Z4107,Z288,Z288⟩,(R u85 Z1110 85),(R u101 Z1941 101),Z2842⟩,⟨Z521,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2150 106),(R (R Z3129 u53 53) u63 63)⟩,⟨(R u15 Z734 15),Z1507,Z2379,Z3519⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3937,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,(R Z1817 u97 97),Z2680⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,(R u85 Z1166 85),(R u101 Z1998 101),Z2894⟩,⟨(R Z559 u79 79),(R Z1339 u122 122),Z2213,Z3188⟩,⟨(R u32 Z789 32),Z1545,Z2450,Z3635⟩⟩,⟨⟨⟨Z146,Z4018,Z146,Z146⟩,Z1027,(R Z1865 u108 108),Z2697⟩,⟨Z465,(R u32 Z1200 32),Z2031,(R u57 Z2926 57)⟩,⟨Z605,Z1393,(R u101 Z2310 101),(R (R Z3313 u96 96) u127 127)⟩,⟨Z883,(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z2486 u108 108),Z3691⟩⟩,⟨⟨⟨Z177,Z4046,Z177,Z177⟩,(R u85 Z1066 85),(R u37 Z1907 37),Z2792⟩,⟨Z499,(R u57 Z1245 57),Z2055,(R u121 Z3028 121)⟩,⟨(R Z697 u142 142),(R u21 Z1455 21),(R Z2351 u42 42),Z3380⟩,⟨Z925,Z1750,Z2583,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z932 u81 81),(R u106 Z1755 106),(R Z2592 u122 122)⟩,⟨⟨Z182,Z4055,Z182,Z182⟩,(R u21 Z1080 21),(R u37 Z1913 37),Z2798⟩,⟨(R u106 Z504 106),(R u121 Z1265 121),Z2064,(R Z3050 u127 127)⟩,⟨Z712,(R u85 Z1481 85),(R u106 Z2362 106),Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3917 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,Z1797,Z2642⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4124,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u21 Z1130 21),(R u37 Z1961 37),Z2859⟩,⟨(R u15 Z529 15),Z1317,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3158⟩,⟨Z777,(R u32 Z1515 32),(R u15 Z2389 15),Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3945,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1010 u28 28) u148 148),Z1831,Z2685⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1180,Z2016,Z2901⟩,⟨Z576,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2220 u108 108),Z3204⟩,⟨(R u32 Z794 32),(R Z1550 u96 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨Z157,Z4027,Z157,Z157⟩,Z1036,(R Z1870 u108 108),Z2765⟩,⟨(R Z481 u42 42),Z1215,Z2043,(R u121 Z2936 121)⟩,⟨(R Z616 u108 108),Z1429,(R u101 Z2320 101),Z3318⟩,⟨Z899,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,Z941,Z1765,Z2613⟩,⟨⟨Z186,Z4061,Z186,Z186⟩,(R u85 Z1103 85),(R u101 Z1934 101),Z2806⟩,⟨(R u15 Z513 15),(R u121 Z1277 121),(R u121 (R u106 Z2093 106) 121),(R (R Z3099 u108 108) u122 122)⟩,⟨Z718,(R u85 Z1493 85),(R u106 Z2368 106),Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3924,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,Z1801,Z2646⟩,⟨⟨Z399,Z4130,Z399,Z399⟩,(R u21 Z1141 21),(R u37 Z1972 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z541,Z1325,Z2181,Z3178⟩,⟨(R u15 Z782 15),Z1519,Z2409,Z3557⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3953,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2689⟩,⟨⟨(R u65 Z443 65),(R (R Z4153 u63 63) u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1190 32),Z2022,Z2908⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1375,(R u37 Z2278 37),(R Z3209 u122 122)⟩,⟨Z814,(R u32 (R u15 Z1556 15) 32),Z2475,Z3663⟩⟩,⟨⟨⟨Z161,(R (R Z4033 u63 63) u127 127),Z161,Z161⟩,Z1040,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2770⟩,⟨Z488,Z1224,Z2047,(R u121 Z2940 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1436,Z2332,Z3323⟩,⟨(R Z906 u17 17),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3906,(R u1 Z38 1),(R u1 Z38 1)⟩,Z946,Z1774,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z270 u5 5),Z4104,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R (R Z2832 u53 53) u63 63)⟩,⟨(R u15 Z518 15),Z1305,(R u121 Z2106 121),(R (R Z3104 u108 108) u122 122)⟩,⟨Z723,(R u32 Z1503 32),(R u106 Z2373 106),Z3505⟩⟩,⟨⟨⟨Z88,Z3932,Z88,Z88⟩,(R Z984 u81 81),Z1811,Z2677⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,(R u85 Z1157 85),(R u101 Z1995 101),Z2887⟩,⟨Z548,(R Z1336 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z786 15),Z1536,(R (R Z2433 u79 79) u127 127),Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1020,Z1856,Z2693⟩,⟨⟨Z459,Z4165,Z459,Z459⟩,(R u32 Z1196 32),Z2028,(R u57 Z2923 57)⟩,⟨Z596,Z1390,(R u37 Z2290 37),Z3304⟩,⟨(R (R Z824 u79 79) u96 96),(R u15 Z1565 15),(R Z2483 u108 108),Z3670⟩⟩,⟨⟨⟨Z174,Z4041,Z174,Z174⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2777 u53 53)⟩,⟨Z496,Z1235,Z2051,(R u121 Z2944 121)⟩,⟨(R Z692 u142 142),(R Z1443 u96 96),Z2344,Z3351⟩,⟨Z922,(R (R Z1734 u33 33) u42 42),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3911,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z959 u17 17),(R Z1787 u33 33),Z2632⟩,⟨⟨Z291,Z4110,Z291,Z291⟩,(R u85 Z1111 85),Z1957,Z2851⟩,⟨Z522,(R (R Z1313 u58 58) u154 154),(R u106 Z2152 106),(R u121 Z3137 121)⟩,⟨(R u15 Z740 15),(R u32 Z1511 32),Z2382,Z3521⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3938,(R u1 Z102 1),(R u1 Z102 1)⟩,Z990,Z1818,Z2681⟩,⟨⟨(R u1 Z408 1),(R (R Z4140 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1167 85),(R u101 Z1999 101),Z2896⟩,⟨(R Z560 u79 79),(R Z1340 u122 122),Z2215,Z3192⟩,⟨Z790,Z1546,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3639⟩⟩,⟨⟨⟨Z149,Z4022,Z149,Z149⟩,Z1029,(R Z1866 u108 108),Z2698⟩,⟨Z470,Z1201,Z2033,(R u57 Z2927 57)⟩,⟨Z612,Z1422,(R u101 Z2311 101),(R (R Z3314 u96 96) u127 127)⟩,⟨Z894,(R u32 Z1608 32),(R Z2487 u108 108),Z3694⟩⟩,⟨⟨⟨Z178,Z4047,Z178,Z178⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1908 37),Z2793⟩,⟨(R u106 Z500 106),(R u57 Z1248 57),Z2056,(R u121 Z3029 121)⟩,⟨Z698,(R u21 Z1456 21),(R Z2354 u42 42),Z3412⟩,⟨Z927,Z1751,Z2586,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3868,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z933 u81 81),(R u106 Z1756 106),(R Z2593 u122 122)⟩,⟨⟨Z183,Z4056,Z183,Z183⟩,(R u21 Z1081 21),(R u37 Z1915 37),(R Z2802 u117 117)⟩,⟨(R u106 Z505 106),(R u121 Z1268 121),(R u57 Z2076 57),Z3052⟩,⟨Z713,(R u85 Z1482 85),Z2365,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3918,(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,Z1798,Z2643⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4125,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1131 21),(R u37 Z1962 37),Z2863⟩,⟨(R u15 Z530 15),Z1319,(R (R u106 Z2168 106) u122 122),Z3166⟩,⟨(R u15 Z778 15),(R u32 Z1516 32),(R u15 Z2391 15),Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3949,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2686⟩,⟨⟨(R u65 Z437 65),(R (R Z4147 u63 63) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,Z2017,Z2903⟩,⟨(R (R Z586 u28 28) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2221 u108 108),(R Z3205 u122 122)⟩,⟨Z795,(R Z1552 u96 96),Z2464,Z3649⟩⟩,⟨⟨⟨Z158,Z4030,Z158,Z158⟩,Z1037,(R u37 Z1873 37),Z2766⟩,⟨(R Z482 u42 42),Z1218,Z2044,(R u121 Z2937 121)⟩,⟨(R Z617 u108 108),Z1430,(R u101 Z2322 101),Z3319⟩,⟨Z901,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2541,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3900,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z943,Z1770,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z187,Z4062,Z187,Z187⟩,(R u85 Z1104 85),(R u101 Z1935 101),Z2812⟩,⟨Z515,Z1288,(R u121 (R u106 Z2096 106) 121),(R Z3100 u122 122)⟩,⟨Z719,Z1496,Z2369,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3928,(R u65 Z70 65),(R u65 Z70 65)⟩,Z981,Z1808,Z2674⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R (R Z2882 u52 52) u184 184)⟩,⟨Z542,Z1326,Z2188,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u32 (R u15 Z783 15) 32),Z1525,Z2413,Z3560⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3954,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1017,Z1847,Z2690⟩,⟨⟨(R u65 Z446 65),Z4162,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1191 32),Z2023,Z2909⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1384,(R u37 Z2284 37),(R Z3210 u122 122)⟩,⟨Z816,(R u32 Z1558 32),Z2477,Z3665⟩⟩,⟨⟨⟨Z164,Z4034,Z164,Z164⟩,Z1041,(R u101 Z1889 101),Z2771⟩,⟨(R u106 Z489 106),Z1227,Z2048,(R u121 Z2941 121)⟩,⟨Z671,Z1440,Z2333,Z3325⟩,⟨(R Z908 u17 17),Z1712,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,Z1775,Z2623⟩,⟨⟨Z284,Z4105,Z284,Z284⟩,(R u85 Z1108 85),(R u101 Z1939 101),Z2838⟩,⟨(R u15 Z519 15),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨(R u15 Z730 15),(R u32 Z1504 32),(R u106 Z2374 106),Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3933,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z985 u81 81),(R Z1813 u97 97),Z2678⟩,⟨⟨Z404,Z4137,Z404,Z404⟩,(R u85 Z1158 85),(R u101 Z1996 101),Z2890⟩,⟨Z554,(R Z1337 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3186⟩,⟨(R u32 (R u15 Z787 15) 32),Z1543,(R (R Z2434 u79 79) u127 127),Z3632⟩⟩,⟨⟨⟨Z139,(R (R Z3960 u63 63) u127 127),Z139,Z139⟩,Z1023,Z1857,Z2695⟩,⟨⟨Z460,(R (R Z4166 u63 63) u127 127),Z460,Z460⟩,(R u32 Z1197 32),Z2029,(R u57 Z2924 57)⟩,⟨Z597,Z1391,(R u37 Z2291 37),Z3307⟩,⟨(R (R Z826 u79 79) u96 96),(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z2484 u108 108),Z3689⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,(R u85 Z1060 85),Z1905,Z2790⟩,⟨Z497,(R u57 Z1239 57),Z2052,(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z694 u142 142),(R Z1445 u96 96),Z2345,Z3352⟩,⟨Z923,(R (R Z1737 u33 33) u42 42),Z2577,Z3818⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3914,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z962 u17 17),(R Z1788 u33 33),Z2636⟩,⟨⟨(R Z296 u69 69),Z4111,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1112 85),Z1958,(R (R Z2854 u117 117) u127 127)⟩,⟨(R u15 Z524 15),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2161 106),(R u121 Z3138 121)⟩,⟨(R u15 Z743 15),(R u32 Z1512 32),Z2383,Z3522⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3939 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,Z992,Z1819,Z2682⟩,⟨⟨(R u1 Z411 1),Z4141,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1168 85),(R u101 Z2000 101),Z2898⟩,⟨Z565,Z1341,(R Z2217 u108 108),Z3193⟩,⟨(R u32 Z791 32),(R Z1547 u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨Z150,Z4024,Z150,Z150⟩,Z1030,Z1867,Z2699⟩,⟨Z471,(R u32 Z1202 32),Z2034,(R u57 Z2928 57)⟩,⟨(R Z613 u108 108),Z1423,(R u101 Z2313 101),(R (R Z3315 u96 96) u127 127)⟩,⟨Z896,(R u32 Z1609 32),Z2488,Z3703⟩⟩,⟨⟨⟨Z179,Z4048,Z179,Z179⟩,Z1076,(R u37 Z1909 37),Z2794⟩,⟨(R u106 Z501 106),(R u57 Z1251 57),Z2057,(R u121 Z3039 121)⟩,⟨Z708,(R u21 Z1458 21),(R u106 Z2356 106),Z3415⟩,⟨Z928,(R u106 Z1752 106),(R Z2588 u122 122),Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
