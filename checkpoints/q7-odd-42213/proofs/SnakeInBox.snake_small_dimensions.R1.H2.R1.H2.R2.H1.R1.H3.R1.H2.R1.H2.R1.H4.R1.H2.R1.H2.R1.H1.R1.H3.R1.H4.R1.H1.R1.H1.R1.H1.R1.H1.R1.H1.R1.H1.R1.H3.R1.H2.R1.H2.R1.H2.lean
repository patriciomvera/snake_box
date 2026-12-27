import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2504911 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228243495) (lf 14698569875) (lf 9372063017957162926262)) (node (lf 1216014783430647814) (lf 1107989974220062870) (lf 68725987057693) (lf 3211529)) (node (lf 118757524684936) (lf 35738356260897) (lf 1013431976446263456) (lf 3277139)) (node (lf 25841275035655) (lf 1679437) (lf 15906676909) (lf 1572928))) (node (node (lf 13221798021) (lf 1450033) (lf 51682885648454) (lf 16980598971)) (node (lf 945853788618670227) (lf 68723839311931) (lf 123709890928845) (lf 3293473)) (node (lf 103914654638235) (lf 6778626117) (lf 1044961022799544484) (lf 3309933)) (node (lf 127005875364007) (lf 15906611405) (lf 16040911023) (lf 138549740404776))) (node (node (lf 13355901063) (lf 106114751766673) (lf 136903762043033) (lf 139104999932092)) (node (lf 10182981046451145162756) (lf 106115557073053) (lf 69825498701911) (lf 3326251)) (node (lf 53330676293649) (lf 5302181895) (lf 8781695141208057757862) (lf 117657408552976)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 1071986469257216176) (lf 136352327729216))) (node (node (lf 84122371432583) (lf 499763) (lf 4501428942933745877018) (lf 1148555360443547838)) (node (lf 118209782161559) (lf 96114251527134608856891438) (lf 1843297) (lf 3227973)) (node (lf 3020234789) (lf 7047094343) (lf 128108608659625) (lf 138548666662936)) (node (lf 7315267629) (lf 123709085556881) (lf 2056403) (lf 126458870415456)))) (node (node (node (lf 1204357) (lf 7449600047) (lf 6241820741) (lf 16712122584)) (node (lf 2951695242168969052172) (lf 4094124083) (lf 68725718491165) (lf 3293461)) (node (lf 1270064574820999186) (lf 35738289143840) (lf 194620404039779) (lf 3293533)) (node (lf 56627600613383) (lf 6241755205) (lf 139104127590605) (lf 1867876))) (node (node (lf 2617319431) (lf 26941055115281) (lf 122609976533143) (lf 2072701)) (node (lf 5704491027) (lf 4362575901) (lf 123709890863261) (lf 3309861)) (node (lf 990895282651873420) (lf 6778560517) (lf 61029942616135) (lf 3285391)) (node (lf 1035927981531652230) (lf 6376005711) (lf 140203773452495) (lf 117659958689846))) (node (node (lf 1140924423) (lf 11879653521) (lf 136904298930329) (lf 69827243663423)) (node (lf 30238247673863) (lf 864795044787617948) (lf 12913153249393756520526) (lf 3260721)) (node (lf 88521223381137) (lf 56630687948871) (lf 1908841) (lf 139647641436176)) (node (lf 385069) (lf 16040714383) (lf 1007715) (lf 123159530176596))) (node (node (lf 92919001325701) (lf 1499191) (lf 1810525) (lf 3162371)) (node (lf 963853893275631750) (lf 11732696719070832541742) (lf 53332555735073) (lf 3293511)) (node (lf 55528088969221) (lf 43985163288584) (lf 16712016101) (lf 100066027552796)) (node (lf 11879686309) (lf 1728595) (lf 1728691) (lf 126459138850916)))) (node (node (node (lf 73733) (lf 11879702671) (lf 118761551708356) (lf 8389615707)) (node (lf 7674638256168252850316) (lf 4501284810151336230938) (lf 105181121517887267174711324) (lf 3293463)) (node (lf 102265051635858) (lf 869299194305052832) (lf 59930162520101) (lf 3318163)) (node (lf 10846928735012546469894) (lf 3984911095072614285324) (lf 1957999) (lf 2080894))) (node (node (lf 4765048839) (lf 11215908654132681342992) (lf 9076770979996205891734) (lf 68727664902236)) (node (lf 5704491033) (lf 68723839311901) (lf 139103053717661) (lf 3260711)) (node (lf 35736342732825) (lf 117111747289221) (lf 61029808136231) (lf 3187075)) (node (lf 26940786647049) (lf 5302181903) (lf 16040960233) (lf 136351656640566))) (node (node (lf 1140924421) (lf 483379) (lf 1117015867454554264) (lf 69827176546366)) (node (lf 47832446984199) (lf 35738356244535) (lf 140202833862875) (lf 3277117)) (node (lf 123705863938193) (lf 118211393151111) (lf 8121032807) (lf 100065759117336)) (node (lf 1433773) (lf 6510223437) (lf 811059) (lf 139652204838996))) (node (node (lf 756688309476966532) (lf 34088551858214) (lf 68725718605909) (lf 3227907)) (node (lf 1677910025) (lf 140200686117047) (lf 53332622835744) (lf 3244363)) (node (lf 10773348923201055662084) (lf 647245) (lf 1117020816129425576) (lf 123155772080156)) (node (lf 15906218149) (lf 6107619411) (lf 16712130775) (lf 136354877866086)))) (node (node (node (lf 9463472261) (lf 12819226767) (lf 52232641470535) (lf 8255135803)) (node (lf 417811) (lf 16845873339) (lf 123709890977949) (lf 3178785)) (node (lf 6241361947) (lf 106115624206496) (lf 468429893160960036) (lf 3309923)) (node (lf 127005338443943) (lf 14027432077) (lf 1648378493358686254) (lf 123156577386536))) (node (node (lf 13355786375) (lf 12953460911) (lf 136903762043093) (lf 139105067180253)) (node (lf 237573) (lf 95509714830349899919622172) (lf 1826911) (lf 3195179)) (node (lf 53330676293661) (lf 125358017388676) (lf 495453140528185382) (lf 83572547584016)) (node (lf 468400752277356552) (lf 14027448519) (lf 15906709681) (lf 117660629778496))) (node (node (lf 1677860873) (lf 12550856883) (lf 6241869851) (lf 140204578824383)) (node (lf 100615582834835) (lf 69823350956079) (lf 140202699612375) (lf 3277119)) (node (lf 123708011454617) (lf 126458200121478) (lf 66527500738601) (lf 123155503644696)) (node (lf 1417261) (lf 15101206735) (lf 2023651) (lf 136353804124246))) (node (node (lf 112710479126669) (lf 855784546461073558) (lf 68725987057749) (lf 3318163)) (node (lf 119307817394313) (lf 864796144299327662) (lf 1013431976714764496) (lf 3211601)) (node (lf 94569275629700) (lf 1695949) (lf 1639370194458083372) (lf 138548935098396)) (node (lf 1433647) (lf 14698586323) (lf 17114783927) (lf 139654889193596))))) (node (node (node (node (lf 155655) (lf 3154436111) (lf 1744981) (lf 2039929)) (node (lf 113811198713999) (lf 9076653868811560468630) (lf 68725718556749) (lf 3244303)) (node (lf 972865490711134344) (lf 35738356162593) (lf 1013430876934635680) (lf 3178845)) (node (lf 56628003282983) (lf 5436448837) (lf 16980484301) (lf 1736788))) (node (node (lf 882795696314450053) (lf 35737416622121) (lf 51682885648406) (lf 17114816731)) (node (lf 204819) (lf 4094124061) (lf 139103322218709) (lf 3178789)) (node (lf 846764701413228684) (lf 5167947781) (lf 1062975421309026468) (lf 3342701)) (node (lf 127005875298439) (lf 15906480269) (lf 17114718415) (lf 139649252048936))) (node (node (lf 13356032135) (lf 12953460909) (lf 136904298930389) (lf 1139548160517701820)) (node (lf 1237015) (lf 139101174472877) (lf 69825498701903) (lf 3178801)) (node (lf 10625612834976674545680) (lf 6912925767) (lf 9076843046387410583718) (lf 125353990062096)) (node (lf 1044928033423917192) (lf 13893165199) (lf 130857723101360) (lf 138551351017536))) (node (node (lf 92919001325703) (lf 417829) (lf 14967087323) (lf 1148555359906676926)) (node (lf 118209782145171) (lf 11732696719620923932726) (lf 53332690051153) (lf 3293509)) (node (lf 55528357437477) (lf 5436399625) (lf 16712016103) (lf 139648178307096)) (node (lf 4094009381) (lf 14027432081) (lf 2056371) (lf 136354475212896)))) (node (node (node (lf 1204359) (lf 4058562945784431820814) (lf 50583239802948) (lf 16712007896)) (node (lf 6493974569610265067656) (lf 8254890043) (lf 105180088500219139439820828) (lf 3326229)) (node (lf 120407060603027) (lf 35738289045536) (lf 15504023779) (lf 3342685)) (node (lf 56628540203047) (lf 7315497029) (lf 139104127590573) (lf 1884262))) (node (node (lf 4764803079) (lf 35737416605713) (lf 9076798002144061571270) (lf 68727732019293)) (node (lf 696339) (lf 8389140541) (lf 139103322218653) (lf 3326245)) (node (lf 990895282853224588) (lf 55531042086981) (lf 57731273252903) (lf 3309935)) (node (lf 1384489) (lf 7449747535) (lf 140203773452463) (lf 123157516910646))) (node (node (lf 22541666164743) (lf 12953460881) (lf 1008925627905638552) (lf 69827243532351)) (node (lf 47830433718279) (lf 1135012671898730668) (lf 12913288357932669026382) (lf 3309873)) (node (lf 106113677893785) (lf 56630687883271) (lf 66527500755045) (lf 85772107743256)) (node (lf 483373) (lf 8781650092566125265038) (lf 1007699) (lf 126458065109076))) (node (node (lf 92919001391241) (lf 34638307680295) (lf 53332555817045) (lf 3187075)) (node (lf 963870385950048390) (lf 106115691405495) (lf 53332622934096) (lf 3342663)) (node (lf 3020201989) (lf 57179302821896) (lf 15638241449) (lf 105563585773596)) (node (lf 12685025453) (lf 5839167571) (lf 1126035161941164210) (lf 136354743648356)))) (node (node (node (lf 4630585349) (lf 16040468655) (lf 120960574963908) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 105181121531399715324264476) (lf 3326231)) (node (lf 119859250954395) (lf 106115624304816) (lf 59930162274341) (lf 3342687)) (node (lf 10847144907794660253702) (lf 14027432133) (lf 69826438291535) (lf 100066832859176))) (node (node (lf 9597689991) (lf 106114751783081) (lf 9076798002144061472918) (lf 68727664902204)) (node (lf 204805) (lf 4094009373) (lf 139103053652125) (lf 3309863)) (node (lf 53328528777241) (lf 125907840311429) (lf 495453140528414790) (lf 3219847)) (node (lf 468400752277372964) (lf 7449862223) (lf 16040960209) (lf 138550679928886))) (node (node (lf 22541666164741) (lf 417811) (lf 6376104027) (lf 69827176415294)) (node (lf 10256632912558071889926) (lf 69823350956091) (lf 123710025162959) (lf 3162431)) (node (lf 123708011454621) (lf 127008023044231) (lf 66527500754985) (lf 105563317338136)) (node (lf 1532077) (lf 5436448785) (lf 679987) (lf 123159664394326))) (node (node (lf 86321394720901) (lf 34088551858198) (lf 51133398294557) (lf 3252619)) (node (lf 2214797321) (lf 140200686117039) (lf 53332488618016) (lf 3260747)) (node (lf 125905692598437) (lf 745549) (lf 1941613) (lf 125354795368476)) (node (lf 15906349229) (lf 5839151123) (lf 16712130743) (lf 138553901154406)))) (node (node (node (lf 11074084997) (lf 16040583343) (lf 52232641470487) (lf 13946306041455445753914)) (node (lf 679955) (lf 12819325083) (lf 139103053766869) (lf 3211553)) (node (lf 4093911069) (lf 106115489988768) (lf 486445941139210276) (lf 3342691)) (node (lf 100616656707719) (lf 14832738501) (lf 1648386740299874350) (lf 125355600674856))) (node (node (lf 11208351879) (lf 11879702673) (lf 119311441764505) (lf 139104127525053)) (node (lf 5704491013) (lf 106115557187741) (lf 53332690034775) (lf 3244331)) (node (lf 35736342700049) (lf 1630279) (lf 128108608413863) (lf 85771570872336)) (node (lf 97318121824421) (lf 14966989007) (lf 15906513073) (lf 123158187999296))) (node (node (lf 2751602697) (lf 12282388627) (lf 6376087635) (lf 140203773386943)) (node (lf 118207768879251) (lf 69823216705591) (lf 140202699579599) (lf 3309887)) (node (lf 123708011454609) (lf 5436399685) (lf 7047258153) (lf 125354526933016)) (node (lf 3288703013) (lf 123709085573265) (lf 2023635) (lf 138552827412566))) (node (node (lf 112711552966797) (lf 1107989974220161190) (lf 53332555767837) (lf 3326211)) (node (lf 87971199107208) (lf 1144019321196298414) (lf 8302034753247350751392) (lf 3293521)) (node (lf 125355869642884) (lf 1794253) (lf 1639378441399271468) (lf 139648446742556)) (node (lf 3288719399) (lf 14295916691) (lf 16577781975) (lf 3288719399))))) (node (node (node (node (lf 141838207991812) (lf 7449468967) (lf 6241820755) (lf 136905708339416)) (node (lf 95667176464518) (lf 1531963) (lf 51132995575837) (lf 3178773)) (node (lf 118757994471560) (lf 35738221944865) (lf 1859683) (lf 3195229)) (node (lf 30239321546759) (lf 6241787981) (lf 16980484269) (lf 1753174))) (node (node (lf 1105927) (lf 26941189333009) (lf 47834259308566) (lf 17114816699)) (node (lf 5704458259) (lf 8389107771) (lf 123709890928797) (lf 3195173)) (node (lf 990879889489084556) (lf 6778691653) (lf 1062977070777794724) (lf 3211631)) (node (lf 819750800968704134) (lf 1695823) (lf 17114718383) (lf 105565330604086))) (node (node (lf 1122313) (lf 11879686289) (lf 123709622493337) (lf 139104060407996)) (node (lf 30238247673875) (lf 139101174472861) (lf 69825364451415) (lf 3211569)) (node (lf 10625756967207516209176) (lf 5839052807) (lf 9076870068535266164902) (lf 126453501706256)) (node (lf 1044931881915957384) (lf 16040845519) (lf 130857454665904) (lf 139650862661696))) (node (node (lf 84122371432581) (lf 499749) (lf 14967070875) (lf 1148553160883421374)) (node (lf 118209782145159) (lf 11732696719620923932718) (lf 53332690051105) (lf 3342661)) (node (lf 2751766533) (lf 5436383241) (lf 15638257833) (lf 1277980)) (node (lf 7315234853) (lf 15101206673) (lf 1859795) (lf 138553498501216)))) (node (node (node (lf 9798992004) (lf 11879702695) (lf 990910679573217476) (lf 2056315)) (node (lf 7674566190327676371080) (lf 4228341811) (lf 105181121531399715726983196) (lf 3211543)) (node (lf 120409073885339) (lf 35738154827808) (lf 15436906723) (lf 3211615)) (node (lf 56628003266567) (lf 7315628109) (lf 130307497500845) (lf 2031736))) (node (node (lf 2617434119) (lf 35737416572945) (lf 8191327264458147414166) (lf 68727732019261)) (node (lf 1946361861) (lf 35738221912093) (lf 139103053717709) (lf 3211559)) (node (lf 1318945) (lf 11953940565911115702276) (lf 61029808365607) (lf 3342703)) (node (lf 26940786663461) (lf 6375989319) (lf 131407143362735) (lf 125356540198966))) (node (node (lf 1677795335) (lf 1466419) (lf 1117012018962530456) (lf 69826438225983)) (node (lf 47832447000599) (lf 1135011022429847708) (lf 12913288357382577635406) (lf 3326257)) (node (lf 123705863938201) (lf 12027736550504854511622) (lf 7047274597) (lf 1245208)) (node (lf 483375) (lf 1712209) (lf 1007667) (lf 136353669906516))) (node (node (lf 684626317392527492) (lf 34638307680279) (lf 68725987057755) (lf 3195139)) (node (lf 1253401) (lf 140200686117051) (lf 436900847076114464) (lf 3162443)) (node (lf 6778363941) (lf 57179973926920) (lf 136904835899561) (lf 116558702215196)) (node (lf 15906250925) (lf 6107603027) (lf 17114800375) (lf 138553766936676)))) (node (node (node (lf 303109) (lf 12819226791) (lf 120960776315076) (lf 8523833435)) (node (lf 1204243) (lf 12685107379) (lf 123709890978005) (lf 3195163)) (node (lf 119859250946194) (lf 106115624304800) (lf 486445941139456068) (lf 3162467)) (node (lf 10847144912193109417990) (lf 14832771277) (lf 69826438291503) (lf 105564391079976))) (node (node (lf 10134560903) (lf 11879702697) (lf 9076798001593970114710) (lf 68727664771132)) (node (lf 5704458245) (lf 8389107757) (lf 8265136760400524181660) (lf 3326247)) (node (lf 35736342732817) (lf 125908377182341) (lf 495453140528414758) (lf 3309947)) (node (lf 468396903785332744) (lf 7449731087) (lf 16040960177) (lf 139650191573046))) (node (node (lf 1677795333) (lf 3959873587) (lf 6241869907) (lf 69826371108926)) (node (lf 10256777027746147745798) (lf 35738356211759) (lf 140202833862871) (lf 3211583)) (node (lf 106113677861009) (lf 117661570228358) (lf 7047274537) (lf 116558433779736)) (node (lf 1532079) (lf 6510223377) (lf 67076786634802) (lf 125358687682646))) (node (node (lf 95117487743109) (lf 30239925518358) (lf 68725718605853) (lf 3260675)) (node (lf 17593863946248) (lf 140200551866551) (lf 123709890961617) (lf 3293515)) (node (lf 125905424130181) (lf 745551) (lf 68726792429645) (lf 126454307012636)) (node (lf 15906218125) (lf 12470404365078758055954) (lf 17114783975) (lf 139653412798566)))) (node (node (node (lf 13221568645) (lf 16040452239) (lf 47834326425623) (lf 17114833147)) (node (lf 10403111059) (lf 1548349) (lf 121510733455517) (lf 3244321)) (node (lf 6241394717) (lf 1613893) (lf 1062977070778040516) (lf 3178861)) (node (lf 127005875314855) (lf 15906480325) (lf 17114718439) (lf 126455112319016))) (node (node (lf 13355835527) (lf 106114751766697) (lf 136904298930391) (lf 139105000063196)) (node (lf 696349) (lf 139101174472891) (lf 69825498701915) (lf 3260715)) (node (lf 53328528744465) (lf 5839118407) (lf 9076870068535266394310) (lf 1179664)) (node (lf 792726454291169416) (lf 16040730831) (lf 130857723298000) (lf 125357211287616))) (node (node (lf 2751668233) (lf 12550824083) (lf 8255168603) (lf 1148555360443678942)) (node (lf 100615582834823) (lf 69823216672815) (lf 1008928926708973774) (lf 3350935)) (node (lf 864779649611399312) (lf 7047012421) (lf 8121032745) (lf 126454038577176)) (node (lf 4094042157) (lf 14027448465) (lf 2023603) (lf 139652339056726))) (node (node (lf 918828891648401540) (lf 1107989974220161174) (lf 68725987057741) (lf 3350935)) (node (lf 972865490711134344) (lf 1581121) (lf 1013431976714764448) (lf 3162451)) (node (lf 1368103) (lf 1794255) (lf 16980484325) (lf 1376296)) (node (lf 4228259887) (lf 14698602707) (lf 16577781943) (lf 4228259887))))) (node (node (node (node (lf 1106053) (lf 4228243471) (lf 5704933445) (lf 16712122600)) (node (lf 113261375774854) (lf 4228358203) (lf 68725718556701) (lf 3227925)) (node (lf 1270046982634954770) (lf 35738289143856) (lf 6913040483) (lf 3277149)) (node (lf 56628540153895) (lf 7315529805) (lf 15906480301) (lf 1835104))) (node (node (lf 1543577607) (lf 35737416605737) (lf 51682885550102) (lf 16846119099)) (node (lf 237587) (lf 4362575917) (lf 139103322218701) (lf 3227941)) (node (lf 990895282853224602) (lf 5704818693) (lf 1892455) (lf 3244399)) (node (lf 1035923583082487942) (lf 5436465223) (lf 16040714415) (lf 116560447045686))) (node (node (lf 22541129293831) (lf 12953460905) (lf 136903762026649) (lf 2089087)) (node (lf 47830433718291) (lf 139100905906333) (lf 69825364418639) (lf 3244337)) (node (lf 10625756967207516209168) (lf 6912794631) (lf 9076870067985174806694) (lf 138548129792016)) (node (lf 1044931881915941000) (lf 14966972559) (lf 129757943038128) (lf 117661971955796))) (node (node (lf 92918464454789) (lf 4026941476) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 819738705199775878) (lf 11732696719620923899950) (lf 53332689952801) (lf 3211591)) (node (lf 6778331173) (lf 57179973926980) (lf 136904835915945) (lf 92369446043676)) (node (lf 7315365933) (lf 1008921229322190992) (lf 1859763) (lf 139653010145376)))) (node (node (node (lf 1089541) (lf 12819243183) (lf 120960776315090) (lf 8523849851)) (node (lf 7674638247921714299016) (lf 8254906427) (lf 105181121531399715726917660) (lf 3277079)) (node (lf 120409073868947) (lf 106115691421857) (lf 1876069) (lf 3244383)) (node (lf 56628540137479) (lf 6241755149) (lf 1135037413527748780) (lf 2064508))) (node (node (lf 4764917767) (lf 11215841098488869093392) (lf 9076798002144061571222) (lf 68726792364093)) (node (lf 237593) (lf 68723839311917) (lf 121510330736797) (lf 3227943)) (node (lf 18143888220177) (lf 125908377247941) (lf 56631493189671) (lf 3252619)) (node (lf 22542605918217) (lf 7449731143) (lf 1144045712428351662) (lf 126456051843126))) (node (node (lf 2751537159) (lf 450611) (lf 1117015867454570648) (lf 69827176546398)) (node (lf 47832446984211) (lf 1564735) (lf 123710025195735) (lf 3244349)) (node (lf 106113677893777) (lf 127008023109831) (lf 57731273498665) (lf 92369177608216)) (node (lf 163831125229612) (lf 6510223439) (lf 811091) (lf 138552693194836))) (node (node (lf 756683911430455428) (lf 34638307581975) (lf 53332555816989) (lf 3219847)) (node (lf 2214797335) (lf 106115691372719) (lf 53332622934048) (lf 3195211)) (node (lf 6778298373) (lf 57179973910536) (lf 16712016041) (lf 117658213859356)) (node (lf 12684992677) (lf 5704933395) (lf 16712130791) (lf 139653278580836)))) (node (node (node (lf 565253) (lf 16040452263) (lf 1761367) (lf 8523833403)) (node (lf 188435) (lf 12685107355) (lf 139103322218715) (lf 3244315)) (node (lf 1286173) (lf 869299194305052832) (lf 486445941139456036) (lf 3228003)) (node (lf 100617059377319) (lf 15906513101) (lf 1648386740300070990) (lf 117659019165736))) (node (node (lf 11208302727) (lf 106114751783057) (lf 123709622509781) (lf 68726725247036)) (node (lf 696345) (lf 8389107741) (lf 9298154428528259072156) (lf 3162411)) (node (lf 53328528777233) (lf 116561924366468) (lf 468430992672604198) (lf 3342715)) (node (lf 468400752277372936) (lf 4058707078566841466894) (lf 15906709713) (lf 116561118134336))) (node (node (lf 2751537157) (lf 3691405331) (lf 8255152219) (lf 572024230268092478)) (node (lf 10256777044238822162438) (lf 69823350956087) (lf 140202833862863) (lf 3244351)) (node (lf 123705863905425) (lf 126457663250566) (lf 8121032805) (lf 117657945423896)) (node (lf 12483674284) (lf 12396644407632502292496) (lf 2056439) (lf 126458199326806))) (node (node (lf 95118293082253) (lf 34088551759894) (lf 53332555767885) (lf 3293443)) (node (lf 88520954929289) (lf 140200551833775) (lf 123709890896033) (lf 3342667)) (node (lf 125905692565637) (lf 181425459019852) (lf 68726792429613) (lf 136349911810076)) (node (lf 8707709976289488437388) (lf 14430150867) (lf 17114783959) (lf 139654620758136)))) (node (node (node (lf 13221601413) (lf 8781505959783715618958) (lf 52232641372183) (lf 16980599003)) (node (lf 12013756563) (lf 4362575931) (lf 139103053766813) (lf 3277089)) (node (lf 6241624093) (lf 5704884293) (lf 1062977070778040484) (lf 3244397)) (node (lf 127004935774343) (lf 13758931085) (lf 16040911055) (lf 136350717116456))) (node (node (lf 11208417415) (lf 11879686313) (lf 123709622509721) (lf 139105000063164)) (node (lf 696325) (lf 139100906021021) (lf 53332690001999) (lf 3309867)) (node (lf 53330676293657) (lf 6912860231) (lf 9076870068535266394278) (lf 105562780467216)) (node (lf 1044931881915957412) (lf 14966972615) (lf 130857723297968) (lf 126456722931776))) (node (node (lf 79790579942186610048679940) (lf 102266796662930) (lf 6376087579) (lf 1148555360443678910)) (node (lf 118207768879239) (lf 11732417495893935570990) (lf 1144037465621479630) (lf 3178821)) (node (lf 1351717) (lf 4765294601) (lf 15638257893) (lf 136349643374616)) (node (lf 3288702989) (lf 15101206733) (lf 2056419) (lf 125359358771296))) (node (node (lf 918828892453707908) (lf 1107986125593821334) (lf 53332555702301) (lf 3178761)) (node (lf 118757994471574) (lf 35738356260913) (lf 1013431976714698912) (lf 3227987)) (node (lf 30239724216359) (lf 14631420108) (lf 15906676941) (lf 1490998)) (node (lf 7449485359) (lf 14430134419) (lf 16577650871) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10823fdc3430841 0xa023fec349097e 0x194a13cc2790bba 0xfac21142818c1e) (w 0x18c42e5840a8fff 0xbb417981d69003 0x200e2e5865285db 0x10aa402c39f00f9)) (q (w 0x109a403c5f709b6 0x5fc13848098686 0x1aec0b881cf05ba 0x19c433586730d46) (w 0x14fa405c0050cd2 0x1972406c5dd0bce 0x103a407c5db0bc2 0xa5c08a481187f2))) (q (q (w 0x108a409c1250256 0x178420748158ba6 0x93c13948178c7a 0x206e30e863c9033) (w 0x10ca40ec5f7085d 0x1ac2216c42d0bb6 0x175c31e44338e52 0x207e28385328d63)) (q (w 0x206a410c61d0c81 0x1e843cd88238afa 0x1ccc37748258f46 0x20a60ac8786904f) (w 0x1462415c1590f01 0x172c327482d8b9e 0x18fa418c421105f 0xb5c32948338c3a)))) (q (q (q (w 0x1a563998694906b 0x52c3b248378e1a 0x34a41dc7811073 0x1a3406a483d8d1a) (w 0x20fe11e81d68d1b 0x80e103820304e1 0x1a42420c57d0c89 0x1c4437a46798cf2)) (q (w 0x1a460e783770d7e 0x1822421c5f10c11 0xed441848458be6 0x91c18943b18762) (w 0x73c33e86c0876b 0x20c61fb840e8d83 0x1082423c5f904f9 0x174428c48499006))) (q (q (w 0x213631081d69097 0x103a427c2cf0615 0x12bc1bf48518962 0x19f43494853893a) (w 0x7a40eb469381a6 0x215e2c1864490ab 0x65c13c48598966 0x217617a81d690b7)) (q (w 0x1eea42fc5ed0c0d 0x1e1a430c14d0296 0x15cc3224863829a 0x219e0a680fc90cb) (w 0x119a434c6150ca5 0x11a4320486b8c3e 0x21be126827e90db 0x73a438c49f06fd))))) (q (q (q (q (w 0x17b430446bf8d7e 0xa4c10a82fa90e7 0x21de1cd837e90eb 0x42e200810b08cd) (w 0x3243cc8030845 0x41243dc0df01b6 0x21ec3c2487d8296 0x37406c800c90ff)) (q (w 0x52c162831a9103 0x120415b86349107 0x221e19a8410910b 0x18d2444c22d0e79) (w 0xb5c185488b8c1e 0x223e16b8270911b 0x1c92313c6270bd5 0x1664448c377104e))) (q (q (w 0x22562e688349127 0x197244bc4c1111e 0x16c39c48998c3a 0x227639786709137) (w 0x1bc244fc1670365 0x22761bb8005113a 0x14336866f1079 0x20f612782668cdf)) (q (w 0x1082450c5c90a2d 0x93c13848a38982 0xafc16381d6914b 0x22a62598870914f) (w 0x19ea455c1670a31 0x173c28a467b8cfa 0xc7428e467d8816 0x9640eb48ad8816)))) (q (q (q (w 0x22c61f58420915f 0x17aa459c2d71149 0x160c1bf48b58c3e 0x22e61758314916f) (w 0x181a45dc13f09dd 0x14ee29d88bd8bde 0xdfa45fc3250f79 0x17142df83b90b0e)) (q (w 0x17140f685bc9183 0x23162de858f1187 0x75a463c3bf06a9 0x18940eb48c99182) (w 0x2336155830c9197 0x1304467c0cd084d 0x234e1dc85c491a3 0x6d246ac0c301e9))) (q (q (w 0xc9420548d78ab6 0x236e1e684f291b3 0x18d246ec60f0c61 0x237e30784790556) (w 0x19cc35dc6bb039d 0x12470c0050ce2 0xc4a338c6730ce2 0x75a339c215041a)) (q (w 0xc941b548e38486 0x239e1f588a291cb 0x1cb2474c02102f1 0x1ccc33648eb8d82) (w 0x23b62cc80050e4a 0x18c2477c3250f59 0x22bc13e48f18716 0x1740db48f38342)))))) (q (q (q (q (q (w 0x23de0cc81d691eb 0x17aa47cc3d509e5 0x174413848fb84ba 0x23fe2e4851491fb) (w 0xdda480c05d06d5 0x172c31a46f18de2 0xbe2482c40b1207 0x15f428f490783a6)) (q (w 0x242e03b81f69213 0x194a486c58b0a3d 0x11dc205490f8b9a 0x19ac33480049223) (w 0x11ee23d84ee8cd3 0x109a335c0cd0849 0x12e427749138186 0x245e06480f4922b))) (q (q (w 0x23aa48cc61d0cbd 0x194c104859905a6 0x93c13a491b8c9e 0x235e0b388d6923b) (w 0x9d248fc3fb0019 0x1482490c4250ba6 0x17407a4923866a 0x249e03b8090924b)) (q (w 0x242494c5cd0c69 0xcd420a4245848a 0x24b602e88d69257 0x1e5e3cb84c10f45) (w 0x24be3d2819d0f29 0x232498c71d0af5 0x30c07d493380ca 0x24de2238604926b)))) (q (q (q (w 0x1e0249cc0c304e9 0x23ac2cc493b906a 0x24fe1fb842e927b 0x209e1bb88270e19) (w 0x1cc49944cd899a 0x250614b82ca9267 0x1daa4a1c22d0619 0x172c2104945856e)) (q (w 0x2526224860a928f 0x252e234812d09fd 0x10524a6c4d50f0d 0xfdc208494f863a) (w 0x254e098830c92a3 0x16fa4aac5d10a2d 0x14ca4abc5c5072e 0x181a4acc4250b9e))) (q (q (w 0x10f4421495b8ad2 0x257611c83189087 0x181a4afc4430c11 0x75a4b0c5ef0ac6) (w 0x3a24b1c2eb05de 0x10aa074c009000e 0xaec0eb496589a6 0x259e18c831503d6)) (q (w 0x25a61fe84cf0855 0x17fc07183ff0861 0xbc426a866092d7 0xb040eb496d8bfe) (w 0x54c18d42bb8576 0x104021827e92df 0x164c2ca869092e3 0x25d62e7853692e7))))) (q (q (q (q (w 0x14fa4bbc5630c15 0xbbc15d49798a16 0x22e24bdc3190636 0x90c11c81d70576) (w 0x15a43d648b992f6 0x25f61ec850092f7 0x25fe1ec84d30a01 0x2606267849909f9)) (q (w 0x260e2c8833b0a8d 0x238a4c2c20d0631 0xc5418d82eb05de 0x261e4ba842491c7) (w 0x9ea4c4c2eb03ad 0x24fa4c5c5f905e2 0x15f431f498d886e 0x26461a18424931f))) (q (q (w 0x197242ac20f10a9 0x84c32f49938b3a 0x140a109c2ed0632 0x19ec0024995872e) (w 0x157c2fd85428cf7 0x16c1b749978a16 0xbbc4c2827a9333 0x266e0d1827e930b)) (q (w 0x21724cec3430a71 0x141c29a485d85ee 0x207626a881c933f 0x3ae004800701d5) (w 0xd0c4d0c5070a6d 0x2696465865e9347 0x25724d3c4a3081d 0xb0c15e81d705de)))) (q (q (q (w 0xb0c15e81d692bb 0x7440ea82cc9353 0x26b62f1865e9357 0x10424d7c50b0a79) (w 0x26c62ed8105003a 0x232a4d9c60f0ca1 0x26d633286610b4a 0x19924dbc5df0a45)) (q (w 0x1fb2331c6630bae 0x7c4024665864a 0x26e62f98606900b 0x268a499c1491265) (w 0x17f447949a38a9a 0xec626383b091e7 0x1233bc6770009 0x19d4002466d8cda))) (q (q (w 0x19d635b81ce800b 0x73a35bc6b9039d 0x1bb41bb41cf8d7a 0x1af637783768d73) (w 0xdda376c6f306ed 0x1bdc1bb46ef8dea 0x1bce37f83f486ef 0xfd237ac70107e9)) (q (w 0x1c5c28443f58dfa 0x1bf638d85088def 0x142237fc7190a11 0x1cdc30d45098e2a) (w 0x186e39a861a8e03 0x19d2369c7310da5 0x1cc435c46758e62 0xfd639883f48d73))))))) (q (q (q (q (q (q (w 0x1a92284c7310a11 0x1ccc38246a58e66 0x19b6399866c8e0b 0x1af235bc7330d6d) (w 0x1cbc34346bd8e66 0x1a9e39786a68d0f 0x1b82357c72f0d5d 0x1cbc37946e18e5e)) (q (w 0x1bde39786f68de7 0x12364c7290d91 0x1ca40e740058e52 0x1bb639486ec839f) (w 0x1a82344c7110d11 0x1c4437146a18e22 0x1ba638886e88dc7 0x1c2237dc7110df5))) (q (q (w 0x1c4433b47098e22 0x1bbe38886ee8cef 0x1ad2355c6dd0d55 0x1b7434546b58dba) (w 0x1b3636e86cc8d17 0xdfa36ec8f304f1 0x15cc29147118b46 0x104423485e50c6e)) (q (w 0x59c28d4715882a 0x59c42582668e2f 0x1c6e26b837e8e33 0x1ca615482ab0ef1) (w 0x674397c5fd0a85 0x188411f82c88e63 0x15f4322863d0b8e 0xf7c2de47338ad6)))) (q (q (q (w 0x134438d47358afe 0x1cde42e88468e37 0x1a42425c2a90619 0x145c28c81e10716) (w 0x15942ce85be91e7 0x198410d82f89377 0x19c24dec61d1132 0x109c1f989bf868a)) (q (w 0x155c3f749c18846 0x27162ab87889387 0x13e24e3c5570f59 0x272e26b89c987b2) (w 0xc624e6c4b10c89 0x9044c449cf85e6 0x90618d8315046e 0x8dc4c4c2ef0631))) (q (q (w 0x104a120c2411352 0x172431849d1863a 0x7b442649d38a2e 0x1822426c6450c82) (w 0x238221cc5f10872 0x19824eac1830312 0x31433849d78c3a 0x276e167831093b3)) (q (w 0x267a434c4bd10d1 0x193427849dd830e 0x2786002868e93bf 0x32433d40d781ae) (w 0x278e07a80b5014a 0x278c029804b0cf5 0x95c1394053814a 0x1aea4f2c0c513c7))))) (q (q (q (q (w 0x11ac20549e782fe 0x27ae25e84ee93d3 0x17dc4eb49ed88d6 0x2196234886493df) (w 0xb8e17181cd05cd 0xb9e3bf82f10f21 0x1b424f8c5d304e5 0x11bc4f546d1839e)) (q (w 0x1fe1cf807e93d7 0xdfa4f9c1870a6d 0x173413849f58936 0x27e6192836e93ef) (w 0x1cf24fdc18504e9 0x3244ec49fd829e 0x1b624ffc27513b3 0x280e1728a01839e))) (q (q (w 0x184c31a4a05850e 0x282633b86a8940f 0x1942505c5f70ccd 0x1952506c1fd03fe) (w 0x8c4507c1fd03fe 0x284e41987909423 0x285617685851065 0xbb250bc6bd0df1)) (q (w 0xc9433e4a198b0a 0x286e07782768cfb 0x784498c6b91261 0x7ec4fb8a0c943b) (w 0x19d436149f783fa 0x5c28d46c38462 0x28860f0857a943f 0x14da511c59d1131)))) (q (q (q (w 0x1b341bb4a258ba2 0x7f40fd8276944f 0x28ae0fe82709453 0x281a516c1dd0c6d) (w 0x23fc3184a2f8542 0x1b2a518c5750706 0x14442ea4a338dc6 0x28de0178536946b)) (q (w 0x28e60ff81fb133d 0x28ee331859d0fe5 0x14ca51ec5070a2d 0x28da51fc3ad0766) (w 0x19c43634a37805a 0x290e16782709483 0x1452522c59d0b89 0x5a450f4a478a0e))) (q (q (w 0x287e1e786f082d3 0x29261c4838d0a35 0x1c8a525c2df0ca1 0x1a42510ca210d82) (w 0x185c3294a4d879e 0xe3428a4a4f85a6 0x294e2ce866294a3 0x104a52ac507146d)) (q (w 0xb4435d4a5787ee 0x296e2b9863c94b3 0x193a52ec05d06d9 0x297e26184f10756) (w 0x29862bb81dd0c65 0x28d2531c2d30611 0x23fc319462b8c56 0x2996010800c946b)))))) (q (q (q (q (q (w 0x2982533c3d506dd 0xa0a450c5771142 0x12c48b4a618342 0x29ae00a81b494d3) (w 0x199a516c1e11459 0x5f40db4a6d8b3a 0x29c61e784f094df 0x29ce09480090229)) (q (w 0x1e0253ac23903ad 0xb3c3294a77827e 0x29ee393859894f3 0x1d9253ec6170ca1) (w 0x168c44c4a7f8962 0x2a0e0be82829503 0xe1c4004a858186 0x1c842bc48018706))) (q (q (w 0x2a260f38a878dde 0x1a42545c72d0b31 0xa845314a8d870e 0x88c11386be94c7) (w 0x16840d0853e951f 0x2a4e17783129523 0x199a174c6d905d1 0xfdc21a4a958bbe)) (q (w 0x2a6601780d6952f 0x190a54dca4f0d21 0x19dc5474a9d8c42 0x225644a8272953f) (w 0x2692550c2ed1369 0x2696121823905da 0x1462551c34f0a8d 0x61c0da4aa58a0e)))) (q (q (q (w 0x2aa61f4840a954f 0x75a555c5910c9d 0x18842a1853d042e 0x191432085850bbe) (w 0x2abe2cf837e955b 0x103c208839b0671 0x2ace310863e9563 0x151255ac2d70501)) (q (w 0x161431f4ab78b42 0x2aee18e836a9573 0x104255ec46909dd 0x1bba43bc40f10ee) (w 0x1bc255fc4c3097a 0x1952560c4c3097a 0xfb44f44ac38b22 0x2b1612a827093d3))) (q (q (w 0x2b1e23b83d109e5 0x13ba564c61f06fd 0x90c53a4acb8902 0x30c19d843494eb) (w 0x10d42f28542959b 0x2b4623c87b2959f 0x2252569c24b0635 0x183c327489585ae)) (q (w 0x23162d188c495ab 0x206a56bc0790255 0x8ba56cc583095a 0x1645334a27944e) (w 0xd9c1d684f094cf 0x15d428a4adb879e 0xe7419c4add8642 0x2b862838a3e95bf))))) (q (q (q (q (w 0x13c2571c33b06d1 0x62c1384ae5947e 0x63c13a4ae785aa 0x1aec33b89d915d3) (w 0xe9c2994aeb8d7e 0x2b965728aed8756 0x10aa577c7250b35 0x164429a4af189b2)) (q (w 0x18d430685c90cce 0x14f429d853e95e7 0x2bd615586328a77 0xdfa57bc3c106ad) (w 0xd5257cc4a1092a 0x10a602083bf0852 0x182257dc09d0229 0x1e6a57ec5f10882))) (q (q (w 0x1c742bc4aff8ad2 0xf542784b018cea 0x3440c94b03827a 0x11ee09c847a960b) (w 0x9e2583c2d70611 0x2462584c17d0186 0x11244224b0b8bf2 0x2c3e2518414961b)) (q (w 0x238a588c57d0c79 0x17f44cd48e392ba 0x266e224860892bb 0x2c4e2fa859d1349) (w 0x10c4269803906ad 0xf7c1bf4b15885e 0x2c662248872962f 0x10ba58dc5730a29)))) (q (q (q (w 0x16d44194b1d81c2 0x24642d289a90626 0x2c862c28644963f 0x84e16082130575) (w 0x10bc591c3bf06ad 0x2c9e2a8879c964b 0x2ca607f80350209 0x5f44bac9750ff5)) (q (w 0x202416780c304f2 0xd0c2a882811657 0x2cbe2d8865c965b 0x1fea598c50b0a3d) (w 0xfdc2184b3387d6 0x69e01f81a6966b 0x208259bc5ed12b5 0xc4a59cc2c50962))) (q (q (w 0x7944984b3b8b72 0x31c065867a967b 0x1bc41bb89c1167f 0xec61d883b69683) (w 0xede2be86b112b5 0x20c25a1c3250a31 0x128c3224831886e 0x56e0ad8240968b)) (q (w 0x90623684bb09dd 0xabe1578a2d0619 0x13f25a3c50b0bd5 0x130423d4b4982b2) (w 0x2d36222840e9697 0x29b25a7c3e509fd 0x17d44c94a6d8bea 0x2d461ec837e9327)))))))) (q (q (q (q (q (q (q (w 0x168c5a9c4d70cc5 0x2d5e2fd843096ab 0x220a5acc2c50c89 0xb143204b5b848e) (w 0x2d7e258864296bb 0x66095801901f9 0x2d8621783bf0861 0x2d8e224815901fd)) (q (w 0x2d96207839b0821 0x17525b3c34f100d 0x128420a4b69849e 0x2db62b4860496d7) (w 0x2dbe2158041085d 0x18121a8c3510859 0xcdc2904b718be2 0x2dd61ef850296e7))) (q (q (w 0x225a5bbc05901e9 0x130455a4897830e 0x99c0af871496f3 0x2df603181c496f7) (w 0x2dfe1fb843b10a1 0x2dba5c0c5e10c81 0x19125c1c5d70bc2 0xf7c27d4995932a)) (q (w 0x2e1e12385c6970b 0x103a5c4c4d509f1 0x15f45594b8b87f6 0xd4606f83509567) (w 0x133c4354b8d89a6 0x2e3e02280fc90d7 0x119a5c8c2d7060d 0x198a233c4d10c46)))) (q (q (q (w 0x182a5c9c3bb077a 0xb5c1394b958ade 0x2e661fe8b6e972f 0x2e6e1f180790125) (w 0x16fa5cec15f0a49 0x6ac2b84b9f8b4e 0x2e8e1ab842a9743 0x10ba5d2cb930b85)) (q (w 0x16042924ba787fa 0x2eae1e684fe9753 0x18225d6c2050b35 0x11a452d4609888e) (w 0xbc413c4a5b8a2a 0x2ec6251881a975f 0x4025d9c19d04fd 0x17cc49b4bb5803a))) (q (q (w 0x24fe2ff893e976f 0x2a025dcc3930b81 0xaac1844a8189ae 0xde41ec88c49777) (w 0x2ef640a8274918b 0x9d4168809711c1 0x20fa5dfc27115ce 0x8d42df483f8466)) (q (w 0x2f0632288a70b42 0x10925e1c5fd04f5 0x17d429e4bc587d6 0x15042fd8354978f) (w 0x114c1bb4bc98a7e 0x17d42a24bcb871a 0xb743484bcd8b3a 0x110c3024bcf85b6))))) (q (q (q (q (w 0x14dc102819097a3 0x142c3984bd38a66 0x2f5e0a0873c97ab 0x2a725ecc13f0e99) (w 0x19ea54ec1d7114e 0x24125edc0ab017e 0xff44354bdd88f2 0x2174585486b892e)) (q (w 0x2f7e40a82729617 0xa4c0eb4be1819a 0x2f8e320863d03e6 0x18cc00a867b1795) (w 0x2bc25f2c2670c6a 0x2212578c5f707fa 0xad431a4be78c1e 0x38421f842c97d3))) (q (q (w 0x2f562b08bd497d7 0x2fb62ef82c50c7d 0x1a9c06889fb02e1 0x2fbe35f86bb0cee) (w 0xad413381e50c6d 0x84c2f1898497e3 0x17e417883150576 0x9d401884248427)) (q (w 0xfac4c8498581a2 0x2fd6234888a97e7 0x25e25fbc4b90845 0x15cc28b49798342) (w 0x20be417842297f3 0x24625fdc5831065 0x2ffe2ce8bfd8bea 0x1bd2600c38b06cd)))) (q (q (q (w 0x1c19c4c038dda 0x301e25c8662980b 0x15bc3034c098b22 0x30362f084349817) (w 0x56418c4c0f8cce 0x183c260864e9823 0x2ade0cc8ab69827 0x2f2260ac0c30869)) (q (w 0x13aa60bc5410772 0x22442cd435b86b6 0x14fc1e083549123 0x37403180fa9833) (w 0x306660c87309837 0x190260ec14f062d 0xd0c4674c1f8956 0x104a610c4c1119f))) (q (q (w 0x16944d44c238bc2 0x128c5c089a6984b 0xeec2814b81888a 0x30a630a85d4984f) (w 0x22ea615c3850921 0x172c45148bb8982 0x25e2616ca5f074e 0xf3427849798bfa)) (q (w 0x109c4c1882e985f 0x9e413d80c30bce 0x2192618c4c10bfa 0x8419b4865853a) (w 0x160c1ef85c69867 0x26562538994986b 0x30de0ab83e50a01 0x269e1fb8437134d)))))) (q (q (q (q (q (w 0x268261cc2c510b1 0x152c52a49a18a96 0x14ee2f7853a9877 0x204255bc565156d) (w 0x152c51e48118936 0x30fe1ec8b16987b 0x2282109c14b0425 0x15945e048a183b6)) (q (w 0x15042ec85449783 0x15162a789dc8a83 0x20024eec3851461 0x11dc1bb48018906) (w 0x141c4554a3188d6 0x2c9e2ae8b269157 0x22aa44dc05d1135 0x219438b4c418a96))) (q (q (w 0x155c432c71911b2 0x25c51b88e09887 0x6cc13381fd050e 0x61c12788a504ea) (w 0x6cc0ee8266988b 0x440c3824f188a 0x61c2a78c45836a 0x166a623c1670a0e)) (q (w 0x1bf42ea4c498e4e 0x33c136867b1897 0x108c14083450686 0xfac19283270842) (w 0x6d2136c3eb0816 0x9d2626c1890096 0x3343ff4c4f830e 0x314e255876a98a3)))) (q (q (q (w 0x31561bf859f0a75 0x191262bc3eb11b1 0x12b44fa439d873a 0x316e1cd8c3298b3) (w 0x15f41db851d0a3e 0x31765ed8a30876f 0xd0c1f980c70849 0x31862b789b898bf)) (q (w 0x14d2631c44d09f9 0x7fc0fe88fd91fa 0x319e1a1853298cb 0x17e42f54c698a0e) (w 0x129c1bf4c6b8c3a 0x10fc61b4c6d892e 0xb429c4c6f89aa 0x31ce014819098e3))) (q (q (w 0x227263ac5590f45 0x1c342654c778692 0x95c13a470d8d7a 0x23c42054c79819e) (w 0x3345de4c7b8906 0x11140ac810498fb 0xf5409b84f298ff 0x13043c84c818902)) (q (w 0x1d92642c7851907 0x13f2643c73d026e 0x135421a4c27984e 0x12a427f4c898bee) (w 0x116c2754c8b87be 0x116c37a4c8d88aa 0x9c401680d488b7 0xe421640d584e6))))) (q (q (q (q (w 0x131432746f5806a 0x131c3484c8f8c2a 0xf6c1bf4c91898a 0xe1427743e187c2) (w 0x2dfc3ba4c9389e2 0x19dc3598192992b 0x1bb63768706992f 0x14da383c46309bd)) (q (w 0xd144764c99868e 0x23b63fd88a3075e 0x14fa64dc80d04fd 0x3276285819d0ac2) (w 0x188413f819703ad 0x5c264fc5d70bc6 0x1abc0c84a099412 0x17b444c4ca18d76))) (q (q (w 0x329609c8aca9947 0x268a4b7c2bb12dd 0x174429a4ca7830e 0x38c2174ca984ea) (w 0xe72655c3ff0bfe 0x309448c439b8736 0x71400d81be873b 0x32b62f1863c984b)) (q (w 0x32be05b80af0ed9 0x32c60ac843f0a05 0x7d60fa81f30255 0x3f2659c8f70a81) (w 0x24fa37ac0df0dea 0x1c0c245493f81c2 0x116622c8cb58d72 0x282613380151411)))) (q (q (q (w 0xc942ab82650a35 0x32e619e8420996f 0x2f6c37e4cbb898e 0xb2265ec343068a) (w 0xba265fc1d103aa 0x5b413342e9839e 0x12fc25d86f09983 0x1cdc0cb88ae9987)) (q (w 0x21743334cc584f2 0x332618f889c998f 0x9ca5d9c5fd1765 0x3272665c24f019a) (w 0xe41aa4c9d8bfa 0x333e2af853e999b 0x9fa668c1670371 0x14b41384cd381c2))) (q (q (w 0x183c260826c8a5b 0x33560c388a484db 0x1afa66bc187036d 0x69c13e4cd9854a) (w 0x17d432f41a784f6 0xa0c19d891299b7 0x33762fe85471227 0x337e13a85d30cd5)) (q (w 0x338628f88e90a39 0x108a671c3f30ba9 0x11a42794ce5819e 0x33a6337842499cf) (w 0x9c2675c4a509fd 0x27c43354ced921e 0xb543484cef819a 0x78c0f3851699e3))))))) (q (q (q (q (q (q (w 0xa7c15386c099e7 0x33de40187fa99eb 0x33e6128825313a9 0x22aa67dc13f0615) (w 0x19b43464cfd864a 0x25d61a189748d1b 0x261e1a580d1130d 0x33fe30884710c61)) (q (w 0x28960c38a2504e1 0x19ba680c05d0371 0x10c1ab4d038156 0x341e0af82669a0b) (w 0x18ca684c2650619 0x173c6334d0b8c1e 0x13042754d0d8ff6 0x34462e987fa9a1f))) (q (q (w 0xd5a689c16704cd 0xb3c665403d807a 0x2cc0518aea9a2b 0x2cb62608b2c9a2f) (w 0x99a68cc0a31139 0x164c3274d1b84a2 0x30ec33b4d1d8986 0x228645088e09a3f)) (q (w 0xd0c1f884c50841 0x58c11381b89a43 0x285e50b83d682c7 0x348e0c4834b1341) (w 0xf441b7838909e5 0xc8452884f29a4b 0x1345204a5187a2 0x29f2520c22f00aa)))) (q (q (q (w 0x1741b74d2785a6 0x1aec0c286709a53 0x34b630b86909a57 0x34be30884530c61) (w 0x34c630982a50c65 0x2eea699c04106a9 0xc841b34d35827e 0xac0148cde9a6f)) (q (w 0x1adc3564d39819a 0xb4c35f4d3b8326 0x30ec5e24d3d85b2 0x35061f58c7a9a7f) (w 0xc1c0dc81611a79 0x2d626a1c22d00b6 0x76c1334d458956 0x352619287189a8f))) (q (q (w 0x14d26a5c22d1095 0x12ec1bb4d4d8b92 0x354606886709a9f 0x354e18381ad1149) (w 0x14d24c3c18f130d 0x32626aac2010412 0x278406a4c998312 0x27862b5817a81ab)) (q (w 0x31160b385071889 0x19c2416c3251059 0x46c1834d57817e 0x34433d4d598616) (w 0x19ec1a584249ab7 0x115c2ea4d5d967e 0x3586376848e9abf 0x10846b1c3af15a9))))) (q (q (q (q (w 0xd2c69f4d65898e 0x288e2fe8a229a7f 0x18d26b3c375091d 0x102a6b4c4710c22) (w 0x7ec0ca432b8656 0xdfa6b5c1b50372 0x35be24c8d6d8952 0x318a6b8c0310369)) (q (w 0x18ca631c1530956 0x54c3c34d738c26 0x35de1c5840a9aeb 0xdda6bcc52f0ba9) (w 0x4fc4924d7b863e 0x35fe26283769afb 0xae26c0cd7b0815 0x15ea368c1dd0da2))) (q (q (w 0x35041bb4d8383ce 0x361626284c70c1e 0x1d326c3c13f09e5 0x2b0c2a04d89816e) (w 0x1acc33c80d29587 0xa861508d728cf3 0x35ce193833d1139 0x150a6c5c2f104f9)) (q (w 0x121444e41a38346 0x29aa05dc0bb08e6 0x540dc44738022 0x55c39e44858022) (w 0x36363568d6a94d7 0x1aea6c7c02f0cdd 0x2fc6814d91844a 0xfac210802f1a07)))) (q (q (q (w 0x18541bb4d938ffe 0x365632a8653075e 0x30a26cbc1e10371 0xc9418f8d73197a) (w 0x16626ccc0ab07d6 0x195c0c38d9b875e 0xb6c12a861704e2 0x238c3d64657839a)) (q (w 0xd7c1a18d6a9b3b 0x310e1928c429b3f 0x59c12781611015 0xad416e86ba9017) (w 0xa1c3294da18502 0x7740d94da38c2e 0x369616b826f0572 0x229432a817f1b35))) (q (q (w 0x99c6d08da519aa 0x1cb436786571016 0x33c05f8bdb0ce2 0x2dc05e8d93049e) (w 0x1ffc1f58421005e 0x1ed441188ee8caf 0x16742858bc69b27 0x17e46c54d9b8abe)) (q (w 0x368637786fe9b17 0x36962ea833d0686 0x369e3b482c50f49 0x36a624184710de1) (w 0x1dca114c2291b21 0x1dd26c8c7df0956 0x263c291850b114e 0x12ac4114dab8afa)))))) (q (q (q (q (q (w 0x314e62987ba9b5b 0x1d6c3b982130f79 0xa9468d4daf8f5a 0x359e1b88d669a37) (w 0x25c05b80bf0cdd 0xfac2108db1805e 0x25c3374db38ffe 0x36de210802f1b6b)) (q (w 0x22946dcc1af06dd 0x123c16883851b77 0x32f42ea84570e02 0x1c2c12783eb02ce) (w 0x279c0d94dbd8812 0x5fc101820a93cf 0x18645f78a8f05aa 0x102c2ea831f1ae6))) (q (q (w 0xd0c2cb8dbd197a 0x1cb433b83eb067a 0x59c12780bd0cf6 0xa2c380459782c2) (w 0x1d926dfc4571b7b 0x6ca6e0c78f0956 0x2fc2cb4dc382fe 0x279a2cbc0cf01a2)) (q (w 0x99c153829f151e 0x35dc1bb49e7849e 0x165c6b48da90c6e 0x19ec1f589e704ca) (w 0x34405f86770ce2 0x36ea2cbc33d019e 0x123c3808385051e 0x2f4385840908ae)))) (q (q (q (w 0x22940fe81b693cf 0xddc30c8bef02fe 0x279c205835f063e 0xcf412783eb02c2) (w 0x7741af81b88c33 0xa2c6df82b90816 0x93c1f5861904ce 0x18446c0428b817a)) (q (w 0x32f42ea828b1b52 0xcf436783eb049e 0x36a45248d828517 0xc9446c8d490e2e) (w 0xcf42cb828b02ce 0x19c433d872307d6 0xa2e06780d1017e 0x18da040c2070101))) (q (q (w 0xa2c21042078716 0x195c1f58db30ffe 0xae61ad840a8517 0xbc15c833d18b9) (w 0xae61f587ff0842 0xa2a1adcd9d0f79 0x52c45c428b8572 0x1d8c3bd87b50b2f)) (q (w 0x195e41187888c33 0x229c32246cf88d2 0x226427f85a50b66 0x1dcc6c885f9029a) (w 0x279e3ef875b0f5a 0x317618f83451ae5 0x16442d285331b55 0xf3429185c30a0a))))) (q (q (q (q (w 0x6d41b6822102be 0x19bc0168027036e 0x35ce2be861d083e 0x175435682631b3d) (w 0x32f41a2845d0cda 0xfac6b9842518ba 0x2f418e80ab017e 0x279e05e84b913ce)) (q (w 0xfac6b98c5d0849 0x279c25d8789063a 0x2f41f586cf0816 0xa2c3c780ab017e) (w 0xf6456446cf816e 0x53464584ff0c7a 0x32143f349e78956 0x1fbc3bd857d13ce))) (q (q (w 0x2f436787630ff2 0xa2c25c80b7082e 0x279e0158d708d9f 0x21961f5832510c9) (w 0x288e3bf8a230f15 0x1e3a6b8c0270369 0xb46b8486590ca 0x1b3a4f3c9e7084a)) (q (w 0x350c1eb46cf90ca 0x13c4f3836d04ca 0x1af45ed86f918ba 0x2ac1f583770dde) (w 0x350e0a687648df3 0x2c4237cc31f0df1 0x13fc3a183d91592 0x12e44cc8a6b169e)))) (q (q (q (w 0xfac20584690516 0xe041c2874d0f0e 0x2f437c840b1ac2 0xa2c26084c5098e) (w 0x1e3c1f580b70d9e 0xddc524832a8df3 0x279c05f80ab0cf6 0x131426386f902ce)) (q (w 0x1b3e14583eb0d9e 0x275c41985f91b4d 0x1e2417386190afa 0x1e3c05e84b90f02) (w 0x1d9416288408c33 0x1dd237cc7810f12 0x14142858bed146e 0x10944f3815f0a46))) (q (q (w 0x15f41bb8c5d17b6 0xfac37c8d9118a6 0xc7c18e80ab017a 0xfac37c84690816) (w 0x1314263878f017a 0x1b3c43286190982 0x1fba291c0b70516 0x94c33d46199b5e)) (q (w 0x1be61d68ce88d9f 0x166a432c0cf0849 0x61c66a85390412 0x11742ea8cbd0dfe) (w 0x1cb41f5824f06ea 0x1754147870094d7 0x93c45285390dfa 0x99c6de85d4851f))))))))) (q (q (q (q (q (q (q (q (w 0xa3c0c381af0dfa 0xeb41d483b306da 0x1c06389824f0996 0x2ac33b8bdb14d6) (w 0x193429c4bed87d6 0x35ea629c18719aa 0x2f6c5f684c5098e 0x2f6c1f5870097db)) (q (w 0x61c3258c4a8e03 0xd9a625c27504e6 0xe143808c4b083e 0x2fb42058453091e) (w 0xa2c5ed870b017a 0xfac1278985017e 0x167466d47018a46 0x28c418f840a97db))) (q (q (w 0x19c438084bf1986 0x2fc14580ab17b6 0x148c1f5824f130a 0x2924229848e8e03) (w 0x2f40b383eb11b2 0xcaa247cbdb0e16 0x123c25f8cc31462 0x1c040558bdb0ce2)) (q (w 0x148c12780bf130a 0xdb2195c28b07d6 0xea4212848f804e 0x367c2124523875a) (w 0x279c33686ad0cde 0x2ac05f83eb04c6 0x19c437c8da88e03 0x2ac05f83eb13ce)))) (q (q (q (w 0x98c380840b0df3 0xe2c2bc470187d6 0x2fc4674c6371897 0x17526b8c7230556) (w 0x109462e8cbd08ba 0xfac05580bf0cde 0x142c2ce8cce8cdf 0xbc43304ccf8bea)) (q (w 0x1c043374d738bf2 0x1c062bc86368cdf 0xfac291c5230e19 0x9944458d69040e) (w 0xfac204866f13ce 0x35de05b828b0656 0x12ec31b838b150d 0x5841328d77097e))) (q (q (w 0xcac204866f13ce 0x19be1f580b70516 0x1a3c1d680d30849 0xfac5ed800506ee) (w 0xdaa069c0ab017e 0x34c347c345009e 0x19bc20584530906 0xfac195828b016e)) (q (w 0x59c37c88d88cdf 0xa2c05b83eb0cde 0x61c29c466f8656 0xeb41d483668df3) (w 0x19c42048da91aef 0xfac12789850156 0x19dc5354d7b817e 0x2f6c6c280bf0156))))) (q (q (q (q (w 0x29ae1f5824f130a 0xa941148dc30d7d 0x2fc431b814304ca 0x132c1c1838b09e6) (w 0x8a6389824f06ee 0x93c13381610e01 0x7f40d9470186e2 0xad435f817f114a)) (q (w 0x1754309870104ca 0xeb41d986f90dfa 0x102c6b88a6b0452 0x1c8c6c286991af6) (w 0x2f6c33486770ce2 0x2f414580b70156 0x93c4c280bf0656 0x2292114c66f07d6))) (q (q (w 0x1afc0bf889f03fa 0x2ac15282b50cee 0x2614114816704ce 0xcac337824f017e) (w 0x2a041bf422987d6 0x1472145c497094e 0x2a405d432b8bbe 0x17d42d588988153)) (q (w 0x19be2af851c8177 0x198a380c0cf13c5 0x14dc2c885d11486 0xc224f1c1870df2) (w 0x19ba08fc11f023a 0xe141b3466f8a16 0x35c612a85d494d7 0x35ee06883450849)))) (q (q (q (w 0x35c26c0cccf0eb9 0x5643b84d718c26 0x30c4c84d838296 0x364616a86be9b0b) (w 0x367610282011365 0x2f326cfcbcf0e19 0x1d4a5e6c19d0aca 0x8a43be4dab816e)) (q (w 0x36ee6bd8bda9b5f 0xc6418d82c105d9 0x35d43b24dbd848e 0xc6c11e82ec9aeb) (w 0x2fc45044dbf862a 0xa74173824f1af6 0x1d940a5831b0632 0xfac3c780bd0156))) (q (q (w 0x36246d782470452 0x5cc5d44dc398ae 0x2fc43484ba98ad6 0x370e6e187809b8b) (w 0x371e2fc885d1369 0x37261b883730995 0xaf4176883f0631 0x20e46dfcdbf0586)) (q (w 0x36246d780bd1b97 0xa6c41f4daf9b86 0x12ac4418315024e 0x56405e877b058a) (w 0xbac41f4dcd8fce 0x26226e7c31b062a 0x373c15e89a9107e 0x1e8c6418dcc9313)))))) (q (q (q (q (q (w 0x370c1148d891b5e 0x2dc3a84daf8f02 0x36ee1f58dba9b87 0x8a6e6ca3717a5) (w 0x144c0b8402380e6 0x330c1338bf10d4e 0x18dc31a838b0b9a 0xaac31b4dcf8556)) (q (w 0x10926e9c7b31ba3 0x2cfc07a867b0056 0x37561f5813f014a 0x99a6ebc8d90f11) (w 0x373c3c74dd98b9a 0xfac20580170452 0xe0c1bb4dcf9b5e 0x102c00b8d871baa))) (q (q (w 0x15843d74d8787d6 0xeb41d985250a66 0x57c289870d0f5a 0x35a42e685c904ce) (w 0x374c15585730c6a 0xc746e782290f26 0x374e1f58daf0816 0x2fc413385131411)) (q (w 0x35ec1278dd10556 0x37561f5840b0156 0x374e6d782291ba6 0x102c6e9838b1ba1) (w 0xc1a6e9c3eb1b5e 0x376e1338a0903b6 0x1aec2ea818b0dfd 0x376c14f82a70c36)))) (q (q (q (w 0x1994287828f04de 0x1c341d683b3084a 0x19dc338822907d6 0xa3e389824f1b92) (w 0xb546e4c52f0325 0x377620f827304ea 0x376c137859b0a71 0xa9c35f4ddf849e)) (q (w 0x2b9c6ef8de1853e 0x1094332850f0dfe 0xdd422e85d51bba 0x1cb433b86b3051e) (w 0x2ac6dd8d7b049e 0x373c1148dd30f66 0xfac6d7840b002e 0x117662b8788851f))) (q (q (w 0x18d2332c7230af1 0x148c0694dd39bb2 0x3744155838b1ad2 0xfac2058d8901da) (w 0xa3c1348dcf1b5e 0x2f343f9428f8f1e 0x2682291c33b0686 0x361a4d0c81f175a)) (q (w 0x14925d6c4bf0976 0x1d2a6c3c56b0afa 0x1d6a6e7c0b7017a 0x36ec1bb4ddd816e) (w 0x102c18f84bb097e 0x26426efc77f07d6 0x12ac6c94de381a2 0x102c3d580bd0ed2))))) (q (q (q (q (w 0x37966ef828f07d6 0x1d926f3c5910cc5 0x36b43b3486390c6 0x341a6d6c2290f32) (w 0x36b44c78d87053a 0x379422e824f017a 0xc74147861d1bbe 0x11763c883eb0816)) (q (w 0x2264212859118e1 0xc7c0698a230696 0x12ec2fc82690972 0x2eb65d683eb0816) (w 0x31c63b281490e79 0x161442c88710c89 0x1dc442e85a3114e 0x236432b4dad85ee))) (q (q (w 0x2f46d686291b82 0x17e41f5889913ae 0x36bc147845d175a 0x229c410428f8972) (w 0x18a43b28dc108bb 0x2eb62fc89d705ee 0x1e1a147c28f0f21 0x75a6d6c28f08f2)) (q (w 0x288a6d7c235047e 0x2f6c3c786571a7e 0x36b425f8a311b76 0x195e25c828f08d2) (w 0x288e3bc8dcb0ed5 0x1c4a32bc6570f0d 0x132e22984cb17b6 0x132c6b38dbb0e15)))) (q (q (q (w 0x1e02265c3eb1af6 0x1a8c0b8471382a6 0x1e046b9877e9a7f 0x36f43d24d678c3a) (w 0x1e526d6c7930ed2 0x1e026e5c7670426 0x21846d64dbd9b7a 0x1daa6d6c4e10ed2)) (q (w 0x35da6efc159029a 0x1384229870d0812 0x1c3614784830cae 0x35de3d984691b25) (w 0xd0c22e80bb0f5d 0x13fc1e68d7706ce 0x11a425c870d0f66 0xa3c32b8d891a86))) (q (q (w 0x1c345d6878e8177 0x1d9432b84b90176 0x37242ea40bb817a 0xa3c38684ca88bb) (w 0x2f405d865709c2 0xa3e2838bd28177 0x1d3205dc0bb0f21 0xe7418944cb98a2)) (q (w 0x195e2fc82f1048e 0x1372147c6ad051d 0x1c364eb8919078a 0x206a5d6c85d1989) (w 0x9645414cc58b0a 0x16943ce81d7133e 0x21745858bff0b22 0x17e44118cc50f36))))))) (q (q (q (q (q (q (w 0xae605d82b89507 0x213a6a1c8c310b9 0xcf4054484f8442 0x35de15c87868153) (w 0x36a26c9c0ed1a05 0x19c46c98dd5067a 0xbc1148097017e 0x37261538cc09b27)) (q (w 0x2ec26580bb1b65 0x1efc10987748997 0x36a446c861917aa 0xd0c19e83450ce2) (w 0x108407683eb0676 0x8a41f58dad1b96 0x2f405f80ab0176 0x1752109cd770996))) (q (q (w 0x236462e8cbd0c22 0x108419e8da90816 0x84c1278d7b0ce2 0x2fc05580bb07d6) (w 0x288c6ef8dbc8427 0x8a405e82130efa 0x102a109c4cb1aee 0x12ac54146199b52)) (q (w 0x1e863c987a10ece 0x1da41a18bcd0ee9 0x229a511c33b029a 0x142c41085430332) (w 0x2a0e2fa84ab0ac2 0x17d45ff8ab717c5 0x187425583430f5e 0x2f419d87b30ed2)))) (q (q (q (w 0x12ac0fa881a979b 0x96c5d98774997b 0x148c65e800d0686 0x306c5d680fb00d2) (w 0x8a43d08a23179a 0x148e05e8d930186 0x15942ce823f0b7d 0x49c14d8bfe8f43)) (q (w 0x2292511c8a703ae 0x2eb60c986bf05a2 0x7e44538b211445 0x2a0c3c48dc9175a) (w 0xd0c255824f0f16 0x1ab433b833b0f1e 0x2ac01780bf0cda 0x218c1148d930efa))) (q (q (w 0x35dc1f584210a46 0x2f405d82130ffe 0x2f43b284cb0572 0x159439840bb8f22) (w 0x64a109cbb30bce 0x31e438082b98402 0x148e4df86f08997 0x9d432582dd08b9)) (q (w 0x27840e2445d84e6 0x8140c94731837a 0x64c35a8a8a93c3 0xc9c008836a9447) (w 0x2a2e1938cc89507 0xebc29882051445 0x8a416b865519da 0x1ffc1f58421005e))))) (q (q (q (q (w 0x2d433d4bad8176 0x3343a64bcd814a 0x1094013836a997b 0x8242cc4cc9868a) (w 0x183c2388da49aef 0x1bf46144d9387d6 0x57c2b281c29853 0x6745ea87891492)) (q (w 0xdbc19d80450f16 0x340c1c284251322 0x13141f58cc901a6 0x1fb2069c0ed0176) (w 0x34c3bf435b86b6 0x34e1f5840b1b12 0x292605e886301f5 0x13fa664c1e504cd))) (q (q (w 0x34c3be4d0387b2 0x22e43c040d38452 0x36b650683069b4b 0x1d926dec40901a5) (w 0xadc15588631b4a 0x361a6e5c0bb1116 0x36406e800d02ea 0x1145d5836c9bab)) (q (w 0x2f45248c5d1b82 0x218c6eb8dd50156 0x36f46e5878f017a 0x131426084b907d6) (w 0x1e1c069831d0176 0x364a069c0bb0982 0x29261928c5d04a6 0x1df46c480d30efd)))) (q (q (q (w 0x19c46d440d38452 0x317620580ab017e 0xcaa069c0d31b65 0xcae588856b0afa) (w 0x364e3ba814b11c5 0x350462e84711491 0x29261f58cbb0c1e 0x175437e8cb71981)) (q (w 0x192c16d86b71796 0x9cc35686b50402 0x107c1a1845d04ea 0x1176263824f07d6) (w 0x19ec5458a6b06ed 0x11742128a83019e 0x34c1f58d7b0452 0x117605d84c7098a))) (q (q (w 0x365464782dd0b31 0x195235ac72d1ac2 0x351a37ec8a513c2 0x20435d808903ba) (w 0x17c37e82dd05b6 0x1ad41c2838f06de 0x1a7433f86ad028a 0x19c4334866d0d06)) (q (w 0x93c11480bf1b76 0x29241a18cbb175a 0x35ec45880a90176 0x34c3ff80cf07d6) (w 0x2a2c33d8c288103 0x204044c327064a 0x93c05d8cbb0686 0x33c45883eb1af6)))))) (q (q (q (q (q (w 0x28c2040c0d30ffe 0x32ec04080a99b76 0x34c62880bb07d6 0x131c545408188ba) (w 0x35ec20580bb098a 0x34c1f580810156 0x5146cc88b0828b 0x35ec12780810816)) (q (w 0x20606980bb07d6 0x1e3205dc1531171 0x32c33b40d38102 0x8a666681c4828b) (w 0x24321c2c5671179 0x13043ff438f82e6 0x159e2d0853e88bb 0xdaa33fc49906fd))) (q (q (w 0x50447c4683808a 0x1bf61f285028d6b 0xd9a47cc5a70b85 0x15ac28f490d870e) (w 0x162c0eb49e18afa 0x2a0e2248b949493 0x9b25d6c4b90ff5 0x17b4605426d88f2)) (q (w 0x302e26082809797 0x194252dca5b0815 0x5445a74c29840a 0x3ae0758bb4969f) (w 0x14625dac4b91325 0x8a2628c5d504c6 0x96440683c11b5e 0x84e0ce8bb30426)))) (q (q (q (w 0x36b2114c4c71569 0xcec2104ab585b2 0x31762c885409767 0x206265bc5a906a9) (w 0x19c43874cc185ae 0x351e2ec85208e1f 0x33c26b0c32517b9 0xa429b4cf185a2)) (q (w 0xd0c4734d9986d6 0x120c238869091cf 0x276e14e89da9b5b 0x281613a82011409) (w 0x36ce2e283d91999 0x1d326ddc0cd1981 0xaac6b04dbd9506 0x15b62b686069ac3))) (q (q (w 0x11240ac86830205 0x52c15d831a9b83 0x36f66de87869b97 0x37563ef89490eb5) (w 0x238263bc34b18ed 0xcec62e4de5831e 0x37a633b8d3c98bb 0x19146f5c58503ad)) (q (w 0x36461688d909bdb 0x37be58885df13c1 0x18f46f78173193d 0xa740954c9f8afa) (w 0x37ce119884c9be3 0x30fa6fac60d1069 0x1cce58887330c3e 0x37de3d58a830ea1))))) (q (q (q (q (w 0x2ab655b88a71559 0x2dc6308cc11bed 0x3fc224878698c3 0x30c3a680bd10c6) (w 0x2dc2608c611bef 0x2c343f04c6181a6 0x37dc3ff4df98f5e 0x318663080b701a6)) (q (w 0x34c1c288e70f15 0x183452d4c6198c2 0x296e192850718a2 0x229c3204c5187d6) (w 0x2f2c63087909bef 0x2d6c3b94bcb81a6 0xd0c4514b5b8f7a 0x37ee2f6879098c3))) (q (q (w 0x31443c4456d8ada 0xe143c588e70ada 0x314654187868adb 0x15b605b856d1b79) (w 0x3702405c1651015 0xd0c5f983250186 0x1d3c3cc894915fe 0x2fce629842095ff)) (q (w 0xc6c18a820f1099 0x239c5f98afe98a7 0x2bfe2b683eb0686 0x307a5f9c5ef0f15) (w 0x175c2f78775058a 0x25843f04dbd9336 0x1d726dec0bd1b7a 0xdba6decdbd12c2)))) (q (q (q (w 0x2242054dc187a2 0xfac65c80899462 0x2f6c05584c1049e 0x36f426087ff01a2) (w 0x1d723ffc78115fe 0x2bfe2f986070ac6 0x2bfc67e895b0eb5 0x2bfe3a787510be6)) (q (w 0x181c45e85f30f5d 0x32e42b187ae9973 0x36f42b18d929b7b 0x15b457f80bd1972) (w 0xf544cc4cb98ffe 0x158c2b487e89333 0x36f64738cb89b27 0x1eac67e897b1291))) (q (q (w 0x15a43ef49498f26 0x17cc3cc860719fa 0x32e46de8949161a 0x25263ff856d15fe) (w 0x181c47385630f7d 0x1e9458685f30f76 0x1ffe3ff89490ea6 0x239e28381670a2d)) (q (w 0x220a4a4c95b0fdd 0x118c59745b98b72 0x20cc5fd8821096a 0xbb458f44b58c3a) (w 0x33f44a44aff8586 0x181c3d185630fea 0x20cc2dc84b49293 0x100c57f899b0c0e)))))))) (q (q (q (q (q (q (q (w 0x1d346fd856d1292 0xf144eb44b58ffe 0x1e022b6c61d0cbe 0x30c5b144b5896a) (w 0x12d605b84b48b73 0x69e13d8673034d 0x2472231c46306fd 0x16945854673819a)) (q (w 0x181a3ffc8a7058e 0x2fca303c4b50a92 0x252630384b50a9a 0x152420183b70fd1) (w 0x1e6a2f7c5ef0bb2 0x112a4cdc549076e 0x182c27084170806 0xedc05e8b5a8897))) (q (q (w 0x17bc2aa899b0896 0x176425a85490806 0x3752225c9490c0e 0x100c4a4844b076e) (w 0x181c2ec84b50a92 0x2c605887748897 0x2ffa225c0b70895 0xe8423144b5942a)) (q (w 0xcdc161839a8bdf 0x147428f802111d2 0x181e285857d0abe 0x34a474c44b0f19) (w 0x34421140d38896 0x2ffc50c85be8897 0xcda4a4cb130b3a 0x187c557499b8736)))) (q (q (q (w 0x1f7a50ac98f0b7e 0x26a2557c7990ab2 0x15643be4b2f8b42 0x3dc1094b5b8f12) (w 0x1fba07bc19d038a 0x16ac5fe4b6398ea 0x2fee2d5853e97e7 0x181e59386070f35)) (q (w 0x15f40ba899b0a39 0x100c4e2850b13c2 0xef41f3499b8a92 0x16fc0ac8155072a) (w 0x15f4420831b0b8e 0x266c3ae87e9048e 0x15742ab86070a92 0x2df41aa499b8806))) (q (q (w 0x32cc2be83b90eb6 0x26a42d085c50b7e 0xaf416188f7048e 0x266c3c5841716fb) (w 0x100c2ae85570c0e 0x34e47480d30a92 0x263c23485df1159 0x202303c57d1082)) (q (w 0x34c47488ad8aa2 0xb0c1768bf281a7 0x61c33948e99352 0xd601a806c8ce7) (w 0x16fa036cdf3062d 0x2dc069499b965e 0x2ace5598a7481a7 0x7bc0f4839b1429))))) (q (q (q (q (w 0x142c28f8ce10a3a 0x154c3de87bf0afa 0x7a62a481ab0ab2 0x2f0a069c0d30f01) (w 0xe6e6d782950526 0x2fea3d0c5850f41 0x28562fa81d711ee 0x75c47b85ad0a7d)) (q (w 0x175c30f862106fe 0x2cbe24f86408b5b 0x188429d85a103ad 0x37b229dc5850bbe) (w 0x19042ef86211522 0x16140f585be97e7 0x2ff62fe8c9a97f7 0x1e42473c54f11cd))) (q (q (w 0x153c51e4c7590be 0x326e16b8cd4947b 0x1982659c7510eba 0x2c2c42e85a308c6) (w 0x20cc32085850b06 0x2c2a231c5f90c3a 0x7bc28f4cb98b62 0x175c2ec898f19c2)) (q (w 0x256c6dec5690afa 0x187c24f86429bab 0x37ce0be8c5c9bdb 0x1fd265cc5851971) (w 0x20ca6fdc7ef19fa 0x1dca6fec9b91972 0x11a43ff8dff98ae 0x18746fe8cb90c7a)))) (q (q (q (w 0x158c2a480bd1bf6 0x1fec3c54cb99372 0x32e4260856307d6 0x21b446c4cb99372) (w 0x31526fec53b10db 0x1dec2ef861f10b2 0x1e246fe88330c7e 0x20826fec0bd07d6)) (q (w 0x156c46c8dfb08d2 0x37f46fdc78907d6 0x1e242ad8d489bfb 0x158c6fd4d49853a) (w 0x23626fdcd491bfa 0x146a6fec64508d2 0x380619281670ab6 0xfac70085731bf9))) (q (q (w 0xe945ed80889bfb 0x14ec320849f06fe 0x1304127844b0a4e 0x2d2c3b9885907d6) (w 0x226069845d019e 0x18fc6f685df18a9 0x216444b87e90112 0x2d2c6fe87ad0ee6)) (q (w 0x364a044c0d31bf6 0x2246fe897b112e 0x2266a48dfb01a6 0x222225cb1b0b7d) (w 0x37e43ae40899972 0x2dc4dc856314b6 0x1e2413483eb0ab6 0x21b630e886c88bb)))))) (q (q (q (q (q (w 0x307c42c8c271591 0x1dec22484ab029a 0x32ca52dc7630fce 0x11a462b48bd917a) (w 0x112430285d70c82 0x2f44368a5b117a 0x1e1c1f580d3016e 0x11a42558dfe8c0b)) (q (w 0x16dc4318502917b 0x32cc22488bd0c8a 0x296c3c386050ac6 0x2f405b845d10da) (w 0x1c6222ec3eb01a6 0xc9422e8605853a 0x2263c480890ab6 0x16941bf83bb0b79))) (q (q (w 0xafc259849f137a 0x15f43da8769114e 0x1df46ea808888bb 0x157c59840898f1a) (w 0x22f62d58b0a90db 0x29224dec6771bc1 0x12cc31e4a498c42 0x202c1334a5b8b12)) (q (w 0x12e02580f49637 0x1912598c8810205 0x292645386411492 0x99a4bcc5ab12f1) (w 0x119408a4b4b82c2 0x307e02781b688cb 0x1fa030c0610019 0x10ec49f407f803e)))) (q (q (q (w 0x20ee08b883a927f 0x2a422a7c54f1155 0x78451048ab8bfa 0x2a462a98cd69443) (w 0x33f262ac5f9198d 0x17ec5674c578ab6 0x14ee2b1853a959f 0x31921dbc569076d)) (q (w 0xc2654c658316 0x84e2b282128997 0x2ab22d6c5df0b59 0x176c2074aad8aca) (w 0x257e4af84a30886 0xeda634c54d18d1 0x1f7a1dbc95b0bb2 0x15245e54cb39146))) (q (q (w 0x18846f54c7598ea 0x229c65cc6410c8a 0x2f2e2a68bca998f 0x335e2eb85e30505) (w 0x2f5410983c11a65 0x4e45834213993a 0x17b4388889899fb 0x333a699c4b90e23)) (q (w 0x19407e4d49842a 0x37ae05e87749b27 0x31d60448c7501a5 0x2f2e0698bcb0111) (w 0xd0c5e583b71965 0xe143c583eb0806 0x36245418c750112 0x2c43ae40898112))))) (q (q (q (q (w 0x226044878c8163 0xe160448b5b0101 0x228c6768df30ca9 0x2ecc5e343b78982) (w 0xb5c1db4bb38972 0x17642f3827c9797 0x21b40f78ce084fb 0x15245938c758a16)) (q (w 0xfac1c286070afa 0xe1604480810a92 0x1e865ff87a110b9 0x23066d788c11429) (w 0x18742ce8bb31325 0x2042a483eb0f22 0xd742054a158112 0xcec55b8be308d2))) (q (q (w 0x2ffc4c984b90842 0x28542ec85df0f22 0x2241c2808107d6 0xa0c1678654942b) (w 0x150c2a085e70b22 0x228c211833b0186 0x20255bc4c10bfa 0x27140404bb38aae)) (q (w 0x1fa2670c0891967 0x363c2114ded8aa2 0x2f2e2608bcb1146 0x21b466781bb1375) (w 0x15245e549bb8afa 0x2ac05f80b70f0e 0x34c50a808107d6 0x12ac5e04a158112)))) (q (q (q (w 0x129c19b4bcb8afa 0x5d450a8bcb0e66 0x100c285886d0a3a 0x34c17e80810a92) (w 0x33842be83850112 0x1ed43fe80a8942b 0x102c23488230fea 0x2a650a8ce107d6)) (q (w 0x99c05580bf1379 0x1ed41278d7b15ce 0x11723fec3eb0fea 0x208c419829d107a) (w 0x14740af85d90ffa 0x2f4054831d1b0e 0xe1417e80810a92 0x34c50a8ce10afa))) (q (q (w 0x341c4f040a98112 0x20cc3ff876488bb 0x33842be80bd0f22 0x1ff405487868ffb) (w 0x88446d85c68153 0x36c421148db861a 0x341e1f584c11146 0x1e1a294c5290841)) (q (w 0x325a6c3c2691a0e 0x22cc32a852b040a 0x341c44a802f05ae 0x2041f584c11146) (w 0x22406983850356 0x62c4de8dda8a57 0xb5c459824f1af6 0x361c29587e10f56))))))) (q (q (q (q (q (q (w 0x6ac1f580ab017e 0x2854670850f070a 0x1dd2054c0d30152 0x2a02295c7f50ffe) (w 0xa7422e837f0bb2 0x20cc1278497094e 0x15f43fa87af1046 0xe1404087fd0aa2)) (q (w 0x2240548a1519c2 0x306c06c8a6488bb 0x5346f78c9f0656 0x15446f5875d0956) (w 0x93c6bd8dda8ffb 0x15443d74a6585ae 0xa743fe8a651837 0x117405580b70c0e))) (q (q (w 0x2042a480d307d6 0x143c1c281ab0112 0x2260548a1519c2 0x1d6a054c5571bd9) (w 0x177c32040d38aae 0x72c14f8a08870b 0x21745fd846288bb 0x108a231cbff0b3a)) (q (w 0xa40ca46078196 0x15f463a8840832b 0x12c45ac47fd8abe 0xc5c11b884c942b) (w 0x21360448782846f 0xd8c5a083f11145 0xc5a532c055079e 0x2fee1628cc70472)))) (q (q (q (w 0xa0a64fc29f151d 0x2af46624ce1849a 0x2ffc4c9885d0972 0x7c40bd4d878c3a) (w 0x75a0f8c1bf184a 0x14ec3204c25841e 0x6742fe8c188a77 0x1dc445d877a9833)) (q (w 0x244a45dc4690962 0xb3c2c88541101a 0x2adc2e588030c9e 0x1db2489c5fd0982) (w 0x2f8a55bc4a30956 0xacc35f4db18bbe 0x2f2c3994deb8546 0x6742b289128e67))) (q (q (w 0x151c2f38bc29797 0x200c19d8591059e 0x17f42118427105e 0x37be1f98c969bdb) (w 0x37ba6f9cdf3105d 0x2f845de842305ba 0x23a425a4def819a 0x130440183b6896b)) (q (w 0x23a60188426876f 0x22ca6fcc0d104ea 0x37da582ccc1160a 0x331c3b44df78962) (w 0x30d26fdc19d0332 0x14fc2cf837f1b5e 0x175c2ef86210c3e 0x16846d94dfd8aca))))) (q (q (q (q (w 0x2ab46d781d70382 0x1d9415f877f0bfa 0xa740f9826702be 0x37ec6fe86410c7a) (w 0x128c05784170aca 0x1e344e28516857f 0x37ec6fe863d0ae6 0x2bc15f85d104c6)) (q (w 0xdfa15fc50f0946 0xcbc2a1853f0782 0x188430f841311ee 0x158428585d70bc2) (w 0x128c399878891ef 0x337215fc787057e 0x177c2f1860d1556 0x6e2399c60d14f2))) (q (q (w 0x59c44d8a79845a 0x2d6c3c487810e7a 0x128c5a787fd0efa 0x2bc25c87650f1a) (w 0x2ab6197837e9557 0x68454781451bd9 0x1745278cc70372 0x1e243bf878102ce)) (q (w 0x28c059877d16b6 0x331a0a2c4a30ffa 0x5143c64db38342 0x1e1c0578aab0eca) (w 0x5160448783057e 0x7c215fc19d1225 0x331c6fd857d046a 0x15943b484b11782)))) (q (q (q (w 0x5140578565057e 0x15f438b8772857f 0x205c2ae831d0ae6 0x1dac45d844f082a) (w 0x138432384170ece 0x2aae09f83089177 0x1904167829d0f02 0x13046d987331862)) (q (w 0x15f438b87ac9783 0x205c2ae831d0ae6 0x2f043c9844f082a 0x138420b88bb0962) (w 0x51405782bf0f1a 0x148a0a2c0890f06 0xafe1b7836d0642 0x20bc4e083af14f5))) (q (q (w 0x13407a4523884e 0x21a416c88ec9177 0xf3c5a083f1191e 0x35d44c448ed8982) (w 0x29ee0a98c529383 0x1da43d58da70962 0x19046fd8dfc9783 0x1da43d58da70962)) (q (w 0xafa4e0c2fd1382 0x13142638d751756 0x19b46c642bf8972 0xafc29180cb1757) (w 0x59c46b81b903f6 0x1ff42ae877300ba 0x2243b38771156e 0x1c4c68142bf8a4e)))))) (q (q (q (q (q (w 0x1ccc42884b9089e 0x30e43208ac90bc2 0xafc16284b11b66 0xbf405180b3082e) (w 0x2f0405781451382 0xafe0a282fd015e 0x19042f0844f10a1 0x13843b282c50962)) (q (w 0x5140578417057e 0x8da15fc0890f06 0x4ac0fa880512c6 0x54c22741f5858a) (w 0x1784209885103ea 0xb142588a150c82 0xafc3d887cd0eee 0x5140578089082e))) (q (q (w 0x7d6079836e828b 0xdaa11bc6df0659 0x32c02542bf8706 0x1ec606588ba8097) (w 0x20bc21182091005 0x36cc39945238a46 0x1e02399c4b10c82 0x22ee0a280cd1982)) (q (w 0x2706209831d06d1 0xf344e08c630ed9 0x12e43c38ab709fe 0x3d44688427025a) (w 0x35ec014803107d2 0x22420b81ab192e 0xb7412780cd04ea 0x5845f749c19996)))) (q (q (q (w 0x99c3b38ac982ce 0x1d9e127829d058a 0x2ef46f7803111a1 0x29ea5e0c4c1019a) (w 0x226c5e04a7b858a 0x4b46ba824b01ea 0xb6c3b383150626 0x270466582cf05ba)) (q (w 0x2bc0a280cd0a4e 0x51645d80a30166 0x3345de88e91bdd 0x226e68481b88ecf) (w 0x13c20a2c9610289 0x28c2608d2511da 0x156c6b548bb8166 0x14ec50a48e982ce))) (q (q (w 0x2a3a29dc4b1058a 0x23b6186830905a6 0x37da564c24f1591 0x18742588cc5117a) (w 0x42e085837e917b 0x1d925e0c7ff10b1 0x2bc0a28791117a 0xb3c665877e97df)) (q (w 0x5145f7879117fe 0x1aea0a2c0890f06 0x108a5f7c26702c2 0x314e2628c3187e2) (w 0x2c1635d86af1609 0x13141f88db70a45 0x27dc0d6819298c7 0x3041548d5904ce))))) (q (q (q (q (w 0x19a433686850d5a 0x6b645982d7049e 0x342633486850181 0x3566684801504cd) (w 0x33926b5c1450e99 0x27ac50f4ce587e6 0x99a50fcc9309e2 0xfcc2114d8d8ba6)) (q (w 0x228a6d3cd091b6a 0x200c32a817d18ba 0x36de16b84c1111e 0x22926f7c11b1a25) (w 0x287a6fdc2dd02fe 0x148c06886711bde 0x29c05c824f0982 0x260e4c184209bdf))) (q (q (w 0x19526fec01f1025 0x27ea4c1c8031306 0x204458b49fb81a2 0x11142518503184e) (w 0xc3414e8bf29bff 0x37fc09680f70442 0x38062fe84a30aca 0xc32701c2a910c5)) (q (w 0x4b43be8e031112 0x105c7008dff02ae 0xe6c07b48899ad6 0x15940ce8dff17e6) (w 0x181207bc5fd0946 0x7a45878b81063a 0x3dc3fe87950f7a 0x238a07bc4450946)))) (q (q (q (w 0x222407b81e982b2 0x2c1a07bcd6b082e 0x20ac3b287910552 0x53409680f70efe) (w 0x3de3c68d6b1bfe 0x15cc0b389551a25 0xe6e588863d0fbe 0x2272302c9d10e31)) (q (w 0xc846318cbb13ce 0x1c642e98253002e 0x1ff62ae81671a26 0x1b72415c94f0e31) (w 0x540d646dd92c6 0x19da0d6c24f04ce 0x1e1a444c0a70172 0x111c4bb40f781ee))) (q (q (w 0x213407bcd6b01ee 0x22264448dea929f 0x265455b8c2706fd 0x344a4aac29d0552) (w 0x2bc3b24995849e 0x2ade3a68b3913a3 0x2082587c24f189d 0x28641894bf38936)) (q (w 0x3ac19c4a199066 0x99c0af841113c2 0x176c14e824f04d2 0x2864187839d0bb2) (w 0x3ae56c82471b7e 0x263c208cc470f11 0x301c4ba49e1853a 0x1e244c789a90b4a)))))))))) (q (q (q (q (q (w 0x335416789e11a26 0x3ac3be8553030e 0x1e2c127861d082e 0x2fca075c781156e) (w 0x1dfc2fc870d073a 0x191c270841705ce 0x18ec5d284dc873b 0x30f231dc6630936)) (q (w 0x3ac1ce49e182ce 0x12d43c040eb8f02 0x157c63a439d81d6 0x17a413d4ba58afa) (w 0x173c2104bf38bb6 0x5f44ba878a980f 0x2a456f8021037a 0x206c25c88230826))) (q (q (w 0x16942ed86630c76 0x26a42708417163e 0x3e415e883f05da 0x20fe55b82c31b7e) (w 0x20fe41f82471431 0xf9c58fc1550631 0x208c2b885c51726 0xbb453a85a50c76)) (q (w 0x105c16182bd1352 0x1cf231dcad909c2 0x12e42768c6387aa 0x92c2da8c870cc6) (w 0x11a42c282ed1432 0x2ce431d88211066 0x13b625a883f156e 0x1434164829518d5)))) (q (q (q (w 0x126c1fc8823198a 0x7440e982fa8b6b 0x1df447387888c77 0x170c41fc5730f16) (w 0x15bc14982f9041e 0x21142f689370ad2 0x1df250cc44712ee 0x15bc55bc78b19aa)) (q (w 0x1ebc47387929673 0x15cc2b78b3912f6 0x328c1dd8a191066 0x1c34167837f0b46) (w 0x24dc4bb88451022 0x17b42708417088e 0x2b7c20948e795b2 0x17ac14a825f0012))) (q (q (w 0xdfc24d83f91036 0x18744b08b370a1a 0x1c3240dcad90bda 0x2f8a2dacbff0b6a) (w 0x1ffc65f85b513ea 0x2b6427084171036 0x17aa2dac61d0bda 0x331428682c9052a)) (q (w 0x1c3424d83f91046 0x1c4214ac61d17fe 0x16d4320849b09ba 0x2b6430e84e1082e) (w 0x16140f585c289bb 0x1dfc2b18b388b6b 0xb3c17c820f0b8a 0xa4c2da82c90ffe))))) (q (q (q (q (w 0x328c1dd85ed0ada 0x1da2107c4dd0b46 0xa5217cc7a50552 0x126c2d286411bee) (w 0xa5630e870d1232 0x1d322b1c3bb0b69 0x241a386c765015e 0x2cec31f471183a2)) (q (w 0x1df44ca87889037 0x175c40d829d0efe 0xb3c55b877e9037 0x182c42289771036) (w 0x18246de84470c12 0x14ec41f8b589037 0x1e2a29dc70d0962 0x375429d483f92c2))) (q (q (w 0x12c45ae453b9036 0x1fbc610875a920f 0x111c5ca49378f5a 0xcac30f8aac93eb) (w 0x27843f0432b9622 0x1f8e3f187990fbe 0xe6a4f0c1591bfd 0x1c5a1cdc6050bc2)) (q (w 0x15cc2098717863a 0x19043228a198bc2 0xe6e1cd829d156f 0x17842e88bf90c79) (w 0x59c25186051a26 0x2d1450c86408c0b 0x18162518605053a 0x1df43c687890ab2)))) (q (q (q (w 0xf161e285c29433 0xf642e185a71351 0x23e259cc2bd14ea 0x23e615e89a914ea) (w 0x17e458585631131 0x13444c945638b46 0x2fe64d48cb89677 0xe3c6d78b9f03ad)) (q (w 0x15ac2be85df0c42 0x15940cc8540973f 0x97c1aa85eb0c02 0x145400480070a0a) (w 0x15cc209831d0672 0xdec30f83f90c7a 0x170a12fc1d50946 0x97c1bf858307be))) (q (q (w 0x16c40f8425f848e 0x7c6251861f0c7a 0x270219ccc690eb9 0x28c05782db15d6) (w 0x5bc0b683391996 0x160c5a2829d04ce 0x168410b81f106fe 0x105c127825f0b22)) (q (w 0x2fe40fc89e1048e 0x5be13486470946 0x1e22097c12f16ed 0xd4398416f82de) (w 0x258c0cb885b01d2 0xd60e8824702b6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(12,544758906216522944908151144581),(17,7231862353554427674757),(26,626465669851831500882864054424),(30,126457663250575),(37,391835709717291015),(41,15089819488502061203481),(48,689131017068421252),(54,76472675527316921807872160),(63,108313439338637),(64,66527433515093),(68,16979255381),(84,126459139006569),(88,1035913686403563605),(93,123708011634845),(105,1026904286045216792),(106,212944427136656475319624056836),(107,3173083187703512612868),(117,5172640916112258941139915700363328),(123,9372085527158064939095),(133,75566055071188231870718099),(143,51131653275677),(151,15944596504593),(162,1139537709519003673),(177,3837377666631099293704),(180,486445941138989061),(183,2821381865609671347815671569191020518506684471),(202,10847144912193109417993),(209,74357498236005667501957255),(211,609136019684333936175377432744),(214,2576118584821616920300391067959302),(231,220455974060076),(244,1139534413736370329),(250,468418346275315737),(257,30239925592079),(259,563000536124137532),(263,631425893781072486487640776791),(265,1040457422366761129),(276,4686035992509705363511),(283,14315123807345938309124),(288,563003285842878496),(290,7674624745369370738828),(310,4686035998007800537143),(316,104465886920854),(318,124807321936022),(320,69827377741886),(325,1148557009711014109),(327,970576426671532297112518983686),(330,631425893670441573737523839166),(336,68726725025851),(343,563000535318634528),(348,10847144917140509089798),(349,106115557081245),(351,468418896635412488),(369,1432213955031851062),(371,106115690905654),(372,4648863265240792809516),(374,140200686117036),(380,864791194482745398),(405,9335083946572275892393),(424,8191327264457945718919),(429,8412435941728367149110),(443,224306412503116),(450,139103456428220),(455,9335097462319832473769),(461,626465367841827554666956455977),(462,631425892563587338583973486656),(472,38387453479846891496267846),(474,106115624304809),(475,70126220505421030774784055),(482,1062972121566273712),(496,123709689569425),(506,14351972260597132320786),(520,125351238230057),(532,14966907031),(534,999917878962077846),(537,3285287),(540,16711868629),(549,71939646349011352927617092),(556,29017651143494064922656795),(557,14757823148216879308818),(558,30225543832835180099420166),(561,1148557008771539127),(562,122608030015634),(563,9408852908469007302810),(569,57177356419077),(573,436900846606229533),(578,57177826205701),(583,468418346409451527),(602,140204712976577),(613,10847144930335655264275),(614,4649007398023202455628),(622,631425893781072494184423497815),(630,5172640921552462022933478434938967),(644,213861857525859),(657,4685932413567103057924),(660,4095650118955552137298),(661,76473044444180145037426716),(662,4095641109555126394930),(669,1139547609218162856),(672,1071984270166769830),(674,495452590638030889),(679,56631627382825),(689,1148557007093473463),(691,9076843046387410395302),(694,1148557009710866622),(715,106115154288793),(726,76473819401112418329657513),(730,1139541561568633005),(732,1121520015226642455),(759,130307094978766),(770,9335065928318159986729),(771,423386199231766535),(772,136905708183705),(780,14610384303066133938244),(781,14905536733288342437946),(787,9076816018191502762162),(789,37782953708079925550268453),(797,139650796011693),(811,1148557006153900201),(817,140203706269886),(818,1837528578062385196),(820,213856219611140),(821,391858252256043033),(822,216055242866692),(823,129757876101316),(824,218254266122244),(825,463918594066292761),(826,213858904293420),(827,222652312633348),(828,10883822211064196644870),(829,224851335888900),(830,486445941139406933),(831,1013431426019328157),(833,75323526398020),(835,3252501),(836,3318037),(837,3350805),(838,3172948079714691497988),(839,468422194566078471),(840,3320765255823988736044),(841,15089679859869974413318),(842,3219739),(848,3318049),(850,3219749),(851,3252517),(853,3350821),(855,3252519),(856,139104798736604),(858,53332488495121),(859,216057927548972),(860,213861052039244),(861,217707194990636),(862,216060075294796),(863,222105241501740),(864,224854020571180),(865,2361444477154332344336),(868,3285297),(870,3350833),(871,224853550481412),(872,37479061866046405634015260),(873,3187007),(878,1040437629076996246),(880,3252549),(881,3318085),(884,3318087),(886,191870819483724),(887,222657145061452),(888,217709342736460),(889,14647120165776485146642),(890,8191327264454791602311),(891,218259904036963),(892,4058752127206894788649),(893,3318097),(894,1013430876934242449),(895,222108194734179),(896,47832917008403),(898,3219805),(899,1144037465621504206),(900,3318109),(902,1278104),(903,192965498683396),(904,105565935550637),(905,123705863938112),(906,69218973125751846554542140),(907,887268507200036905),(908,468429891147628585),(909,140202833862860),(916,138548934615101),(919,8560329705973257527462),(921,5132021622404259157441428310442071),(922,1071984270032773325),(923,1148518522240204950),(947,314467601055266492132563820548),(971,9371909852130196578344),(976,1148557008704037033),(984,47830903496711),(1009,74961887345324786843484256),(1021,56631157776466),(1022,2576165631984604240189916340101144),(1023,1148557005885464733),(1024,68725181653069),(1025,69825297276990),(1026,108313439240333),(1027,9408812373322977894598),(1028,56631157776406),(1029,38385534842797548581830662),(1030,1071984270166614182),(1031,140203706269907),(1032,139102919524565),(1033,8117549265122436989068),(1034,51682885394454),(1035,1139540462862532821),(1036,4161200150),(1037,9335174014715190116505),(1038,9408852906269715611798),(1039,495453140528439366),(1040,140204712886460),(1041,140204712960220),(1042,8117324066447155822632),(1043,192970331111500),(1044,106113677860960),(1045,66498890031568349148184617),(1046,468429892288667684),(1047,572017632124526614),(1048,123709823836373),(1049,140204713017532),(1050,572024229194113079),(1051,2875675),(1052,106113677860892),(1053,88521223381056),(1054,4026982436),(1055,2039910),(1056,139103590645948),(1057,16711950551),(1058,16711876791),(1059,1148522370866495638),(1060,572008835561603134),(1061,35737349390365),(1062,16980279383),(1063,105015239254048),(1064,1139529467276443805),(1065,121510330744989),(1066,105015844151461),(1067,139102986543292),(1068,139101979771037),(1069,855784546259771542),(1070,140200551833772),(1071,17114800360),(1072,725165861937872960),(1073,88520954478620),(1074,391858252256043027),(1075,8302007697010741919880),(1076,69825498669118),(1077,1139534415481462938),(1078,129757876101284),(1079,1107986124788383795),(1080,1139532215585702045),(1081,17114800344),(1082,1144019321397624999),(1083,981903480318476494),(1084,572008835561537558),(1085,118207768879236),(1086,972883632921452680),(1087,84122774044758),(1088,100615582834820),(1089,1139516820409262233),(1090,68727664812061),(1091,1031443076219551877),(1092,33538191892486),(1093,69827377725500),(1094,571992890495336480),(1095,571992890495352870),(1096,4649079455616703496238),(1097,4095636601008770613294),(1098,572008834085085206),(1099,38387195238940657437827113),(1100,1148557009711120606),(1101,3837215527698396610568),(1102,3320765255821304053764),(1103,468429889805295654),(1104,2535558722512147150374194114510852),(1105,572010484829143110),(1106,4161200166),(1107,139100905914525),(1108,139103053660317),(1109,1044962122311065775),(1110,66527366406229),(1111,100617327853740),(1112,51682885673030),(1113,69823350890534),(1114,9335160511064878760114),(1115,139104127500494),(1116,106115154313373),(1117,314468205628856769386429751304),(1118,9408979015305484755101),(1119,1026926273861558336),(1120,5172603778516096750461322916217001),(1121,130857454665901),(1122,9408974512256620175567),(1123,122609909424262),(1124,71939646538214769784389806),(1125,140204578291884),(1126,68723839205408),(1127,463922444504588313),(1128,4685909891719534927897),(1129,1071984268556165296),(1130,83015275585544),(1131,55528088977416),(1132,55531511914578),(1133,71335183083413068291997728),(1134,69827377856604),(1135,572025878663045185),(1136,2140029502323630850052),(1137,139101174423712),(1138,468429892288561160),(1139,631425893781072486485224857687),(1140,88859811332359533019332614),(1141,201764276387884),(1142,14905541204448148529184),(1143,1026920776303419446),(1144,563017029805252677),(1145,2109620692289712716710386317246500),(1146,468400752277372953),(1147,626473528497010444408725012649),(1148,9335115465172194959549),(1149,9224480046622017282195),(1150,4058752127206357917734),(1151,554002134774620228),(1152,468412848717242393),(1153,68725651431484),(1154,563000536661000252),(1155,1139548158973976733),(1156,1139538264443338916),(1157,71333560125763489279221905),(1158,490949539155984452),(1159,69825297104947),(1160,436895898602676292),(1161,70126220757660545743331415),(1162,122602056810528),(1163,247715573369208839),(1164,1148557009711120574),(1165,38387896237737305700835372),(1166,3691298838),(1167,117112149426308),(1168,391851654179504150),(1169,8560320698775009263749),(1170,22542136057878),(1171,62870636653085369849487502),(1172,68725651243059),(1173,1031445275444158597),(1174,55528088977433),(1175,8523260544995784310824),(1176,4575283472122610548780),(1177,7674552683927042113669),(1178,87971198992407),(1179,628942455443990660116910973015),(1180,83016819294246),(1181,864760955631550519),(1182,4095636594410358423596),(1183,999917329071923353),(1184,1135012671898615963),(1185,292766963879641105),(1186,864776898751234109),(1187,67626274054214),(1188,1148557008771539137),(1189,1013431975908450337),(1190,140202699579488),(1191,1144053409075953751),(1192,118761685950660),(1193,292766964349378585),(1194,626465669999509023613478510653),(1195,130857454641328),(1196,4058752127208035762198),(1197,16712122597),(1198,1040432131183132807),(1199,139104932864213),(1200,2040039),(1201,106115691372716),(1202,74357239914028594649227462),(1203,869299193365397661),(1204,9076811514592278274246),(1205,972895730301067411),(1206,9408965501208202059959),(1207,1013416030843027613),(1208,1107994922022486151),(1209,38387490413869084560539692),(1210,468430992404308006),(1211,16711999704),(1212,9408884439714383716527),(1213,1121524412534521910),(1214,1013431976446255264),(1215,1013428677844263072),(1216,8302021240249377882269),(1217,609136323133165828765366542398),(1218,391858251249369095),(1219,468430991934283783),(1220,1139516820879122592),(1221,1148524020133937318),(1222,9076811516241478590614),(1223,139105000005820),(1224,56630687973398),(1225,140204511650014),(1226,55529364185129),(1227,1040457422433992870),(1228,468427692124217361),(1229,76473265998790206305050800),(1230,495453140528324646),(1231,495453140528439334),(1232,906210194384796718875747663942),(1233,56631627538470),(1234,1148553160883183793),(1235,139103322169557),(1236,139101174472878),(1237,138551150108828),(1238,1148553160883159219),(1239,9076870068535266418886),(1240,9113664467040757555333),(1241,69827377872958),(1242,1148553159809417388),(1243,1130533264211607716),(1244,16712007863),(1245,1148557008704413865),(1246,2398351474449486757892),(1247,1787976885586771972),(1249,1144039658134380649),(1250,15301812329),(1251,1026920778719633462),(1252,1013431976714764495),(1253,1148541614803321039),(1254,1139540462392541341),(1255,1148524019664150688),(1256,1277977),(1257,4612172464368527310884),(1258,31131979875570177766735876),(1259,1148557009710989502),(1260,1787959290313760772),(1261,869291495843684413),(1262,563007134804615245),(1263,4685972947612547407904),(1264,1139534415078629529),(1265,77077211823232327721869353),(1266,34088551653395),(1267,3837314625581896466439),(1268,53332421550148),(1269,572010485097168925),(1270,572010485097603104),(1271,1148557008100319422),(1272,45633893752854),(1273,3837386691973973729321),(1274,136903493230745),(1275,69822679752751),(1276,468429892288643080),(1277,391843407506776071),(1278,106113677893648),(1279,14646962519995230396420),(1280,175375997321260),(1281,4648867771589467684908),(1282,311980235037594166445973274646),(1283,68725651243067),(1284,30225359324858747822686214),(1285,9408965508355497582782),(1286,69827176046639),(1287,69825296998447),(1288,91883048187080092137390096),(1289,139104060145790),(1290,1139540462392582301),(1291,3542180230654153293840),(1292,9335169519364047806632),(1293,279253416017141785),(1294,4575283472122610548785),(1295,14610393316863263375389),(1296,4575283464424686755886),(1297,33551454981403058733637638),(1298,3837386676580274069545),(1299,222852783928976735628062687248),(1300,30239858483222),(1301,247725470584791078),(1302,68725651152941),(1303,68725651284027),(1304,1837521980522930254),(1305,2662705),(1306,4612172464368527114300),(1307,468430992672219143),(1308,468430992873758767),(1309,9408974506756511072358),(1310,486445391383175204),(1311,468430992672809039),(1312,121332028120386471392262094857),(1313,105007051849766),(1314,1148545463832150192),(1315,486445941273698372),(1316,1139536614571491485),(1317,787368252881775604444546121774),(1318,29319771904421380357472300),(1319,69825297129531),(1320,3837377684776531107872),(1321,140203236507838),(1322,468430992873545735),(1323,120960709206212),(1324,14610114074992051601452),(1325,1139548160047816861),(1326,468418346409599001),(1327,572024229395554336),(1328,74357461157846294518423702),(1329,572025876515348512),(1330,314466089897991988142162518025),(1331,468427692124086289),(1332,247720521641435143),(1333,468425493705179204),(1334,1148555359436914878),(1335,752158315597078536),(1336,53332622827552),(1337,66498963705999737037619333),(1338,12953534641),(1339,105559626096665),(1340,3837215523849770246152),(1341,1139534415548391581),(1342,69826370846779),(1343,139103053717532),(1344,1148557009711014095),(1345,136904298537113),(1346,9076653868811559428119),(1347,4021840617514677665836),(1348,4021840617514677665853),(1349,3320796782121629925382),(1350,32946549363266367393218604),(1351,1819489987478298665),(1352,4464575966839121977352),(1353,869298094457880751),(1354,9408947493957323702462),(1355,9076798001594171441302),(1356,3173159765939943784452),(1357,314465183056012789434441646124),(1358,9335115471767049961629),(1359,19647184611749197334495236),(1360,1148553159809441964),(1361,74357719596934553157623974),(1362,468430992873914404),(1363,3837386668332527419400),(1364,116004651442244),(1365,436884902144081945),(1366,1031444175731146949),(1367,8412724196295184293984),(1368,1026939476592181380),(1369,1139536612759666865),(1370,572024227247915055),(1371,76472675617387809205952553),(1372,139104999669933),(1373,108308875231240),(1374,121502545199136),(1375,1824027674583752780),(1376,1783495277937418316),(1377,70126220825214540153864254),(1378,34088820334630),(1379,53332018831392),(1380,215419098289389616188862119940),(1381,563003286043754525),(1382,9076798001593969074199),(1383,70126220933327874010955926),(1384,9297978721614351212598),(1385,106115489857681),(1386,69827377872990),(1387,8117490733720645378193),(1388,140204712829133),(1389,468427692862636064),(1390,563007134804754509),(1391,130307430326404),(1392,468430992874135631),(1393,109406776229896),(1394,3837386691975785865248),(1395,463906499438460975),(1396,463901001544548359),(1397,2089231806845254059076751080964100),(1398,468430992672694351),(1399,1765480330611507246),(1400,1148538315999994054),(1401,42374132388109497791028127430919815206),(1402,68727664902209),(1403,131407076188294),(1404,123709890928846),(1405,119859250946199),(1406,16711868569),(1407,1148557009710751933),(1408,4021840609816753848364),(1409,53332622385169),(1410,2576118585728311276004165170855976),(1411,571992890830938144),(1412,104465885880343),(1413,1148557009173799084),(1414,136904298651801),(1415,56628540153878),(1416,139105000005852),(1417,140203236270257),(1418,609136020865042665328319053961),(1419,123709689569486),(1420,140204444491929),(1421,314454906005850847282353815558),(1422,74357129233564152391721113),(1423,869299193499558033),(1424,139102986404013),(1425,126458804101254),(1426,609136020532996765652402487430),(1427,126455112474729),(1428,118757994471559),(1429,55312193634059060834254911),(1430,55313042283380487756718167),(1431,1139548159376588957),(1432,7969817686545534091396),(1433,56631157776469),(1434,9076770979996407218326),(1435,17114800357),(1436,9335115474518043795645),(1437,1148555359436939483),(1438,4575283472122610548773),(1439,1842020078028251140),(1440,28413077566733106960080900),(1441,468429893161099300),(1443,9224480049372071608498),(1444,8302034753247350628505),(1445,32988704645161),(1446,1013430876733325465),(1447,1013431976714281105),(1448,123709689569484),(1449,1148548761964372158),(1450,140202833731774),(1451,8523368657784919343254),(1452,1139540462862344349),(1453,125355600846953),(1454,1139548159443738781),(1455,9335178530960543547549),(1456,9076770979996205965462),(1457,9371972902526926135401),(1458,118761551708365),(1459,9408879927867479834831),(1460,67076786634807),(1461,1013428677710028996),(1462,136905708314840),(1463,9076798002144061571207),(1464,136904768684247),(1465,70126147164364328817426564),(1466,1013430876934611104),(1467,17593863946257),(1468,4686035998007800373303),(1469,69218973125751843936763954),(1470,5132024103725463192213233569923096),(1471,1139528917520195737),(1472,1139534415078588569),(1473,1130525566757953671),(1474,8302034753247350726816),(1475,1062977069368484009),(1476,9408852908468806017232),(1477,120960776315027),(1478,8302007728900203028615),(1479,972865490711134217),(1480,571992890830938160),(1481,140201759989950),(1482,16711876777),(1483,571992890495352854),(1484,9076798003793396162695),(1485,7563957791726800871560),(1486,1062977070777794597),(1487,1139548709803647145),(1488,1117020816129425449),(1489,609136020754362200886062203014),(1490,1139537714687221928),(1491,9076798003793396162710),(1492,125907236135081),(1493,2109623154869799301617614323761156),(1494,122602459422802),(1495,1148524020133838998),(1496,1148557009039925461),(1497,66527232188501),(1498,140204511649887),(1499,1121523864859762841),(1500,8781713156154913759408),(1501,68723839320096),(1502,423386197419933718),(1503,255035295166724126634533765124),(1504,1148557006959206557),(1505,1040435979809603750),(1506,47834460635158),(1507,9408911461862038323398),(1508,71939646596776409689276550),(1509,8523220013702877814871),(1510,224855832338438),(1511,38386715538020300621275180),(1512,1121531562716569813),(1513,727940178971584252433408524294),(1514,1040457421293019305),(1515,79171347292193),(1516,83569393803297),(1517,27448221702),(1518,563003285440069692),(1519,423386197889835030),(1520,423386197889835033),(1521,1139548159443722414),(1522,309521885564076002679063724038),(1523,69827377766429),(1524,68727664771117),(1525,8302034750497363517593),(1526,140204511649982),(1527,14610091554244800135209),(1528,68725651161133),(1529,116011228913830),(1530,121504558719036),(1531,122601385639958),(1532,139102986444974),(1533,9335043399330678702237),(1534,8781695141205171814550),(1535,140204712976574),(1536,490949539357368390),(1537,27204004159657838140555282),(1538,125358017388679),(1539,54432134520902),(1540,140200484135007),(1541,572025878663061566),(1542,9261373532570748764310),(1543,631423777755100336306609701014),(1544,1013416031782568089),(1545,572025879535558743),(1546,9076798001593970114583),(1547,71939646596776409890603142),(1548,70126220951341721758015622),(1549,1035927977974374454),(1550,7121298999746992775313),(1551,468400752277372935),(1553,138003474981060),(1554,105015844151468),(1555,1013430876934627488),(1556,572024227046481959),(1557,105181121517887267174752284),(1558,4685909891720273322016),(1559,114905475432480),(1560,51683154124822),(1561,116561924366501),(1562,1139538264174731440),(1563,1013431976445812881),(1564,139101979811997),(1565,544992186538844167),(1566,544994935452770340),(1567,15101280465),(1568,544992186539212841),(1569,9334597492382987075625),(1570,3837386693622234423334),(1571,56631627276329),(1572,1783494729120989230),(1573,1639370194458026028),(1574,3837386660635610390535),(1575,463901001544704022),(1576,136900540309600),(1577,69825095983126),(1578,9408965508355497320620),(1579,56631627522089),(1580,139103053717710),(1581,121510263562405),(1582,1044962118283944007),(1583,56630687506451),(1584,572013784035156050),(1585,9664471121),(1586,468430989786751023),(1587,495453140528414807),(1588,60480052568151),(1589,9408979012556504359090),(1590,139103322218702),(1591,1148541614467260561),(1592,88520953921552),(1593,10846928735012546469897),(1595,31133160660864922755940356),(1596,47832447107091),(1597,563017029335531597),(1598,423386197419933721),(1599,1013427027099984008),(1600,68725986533393),(1601,139644487065687),(1602,139652338819167),(1603,85771571437601),(1604,9408852905719624155286),(1605,1013431975707672733),(1606,53332421533776),(1607,69826371084375),(1608,38386900045993434027507756),(1609,53332622811168),(1610,76473044561290229835415580),(1611,30829305680793252013326340),(1612,468430992672366599),(1613,572013781887410217),(1614,1071983720276615337),(1615,1819489987679625257),(1616,17531416839961858464342022),(1618,563003286044024861),(1619,463926292795285545),(1620,4058752127205888016406),(1621,999917878961954963),(1622,139104060407987),(1623,14228357145),(1624,8302025743298779947161),(1625,125352446451797),(1626,29017651170518961356374044),(1627,9408915964910768808070),(1629,69824827506767),(1630,83568722632727),(1631,105565801275548),(1632,69823350890518),(1633,1783478785128718412),(1634,140204712886445),(1635,139102986289309),(1636,59927410655277),(1637,47832917008409),(1638,117661570228361),(1639,140203236565158),(1640,468429889805295624),(1641,9076766458802244731033),(1642,56629010030633),(1643,1130507972356915350),(1644,1819522973028433964),(1645,1148555359906750654),(1646,4827785482278566801817606686490711),(1647,3210048751038498021398),(1648,9076653868810755031091),(1649,549493036447842323),(1650,51682885427219),(1651,121502545084448),(1652,110016861721360227189096492),(1653,8302034749398522790045),(1654,572008833883758630),(1655,391851654649405465),(1656,27203708975713965157310508),(1657,468429893160902701),(1658,224854490456110),(1659,572013783833829438),(1660,3800258986957171122180),(1661,436884902143983641),(1662,4685909879624235933725),(1663,68726725238869),(1664,468400752277356569),(1665,1013431976714690720),(1666,126457663250599),(1667,572010484829167670),(1668,3099179118368118587396),(1669,69827377856572),(1670,495453140528382039),(1671,572010485164728400),(1672,56631157776435),(1673,55529364144169),(1674,105009199374361),(1675,31131979925114721940111385),(1676,3320765255821773815812),(1677,8389091364),(1678,572024229798355023),(1679,122408203811973330150506500),(1680,69825901322327),(1681,4464575992130506661895),(1682,468427692728123400),(1683,69826370871355),(1684,468418346275381273),(1685,143617668984422448746939432964),(1686,38387933077173461364097068),(1687,68726725271643),(1688,8389492795),(1689,9408979025201425121375),(1690,563003284097843225),(1691,468429891953074246),(1692,391843405828792327),(1693,30829748429675369062522886),(1694,1819524072808636460),(1695,14315123785353289572356),(1696,563017029469773901),(1697,9408911461860494532791),(1698,1139540463197888669),(1699,1112516666678870180),(1700,1148544913941979311),(1701,292756517915172881),(1702,554003234286264358),(1703,15052980065543490486348),(1704,14647106637931078631428),(1705,2398355985748178837541),(1706,468430992672546863),(1707,218258762514438),(1708,25389656046391433957097478),(1709,15089828495700107870212),(1710,123616465476733266517180420),(1711,441403896880578610),(1712,563005485268770881),(1713,572025878461669447),(1714,572025877991931983),(1715,1148557008099082294),(1716,68725584339004),(1717,139103724306519),(1718,1013431426824650909),(1719,123709890871453),(1720,563003834994483255),(1721,1148555358832697527),(1722,106113677393948),(1723,1648378493358686271),(1724,4501469469831491633191),(1725,47834259185671),(1726,436884900734509078),(1727,15053115173532311601228),(1728,9408870893176205656088),(1729,869283249036984348),(1730,83020040822866),(1731,9408979015303470784544),(1732,1245269),(1733,1148524020133937302),(1734,5570527268),(1735,2619680866042317520900),(1736,1819489987813892140),(1737,7969714099905612619909),(1738,15053115172981817532478),(1739,4021858607171692167176),(1740,3837386691973973835783),(1741,140203236565190),(1742,69827377356839),(1743,237713202851774116047855476780),(1744,3763586205431351590988),(1745,69825297096763),(1746,100616052645952),(1747,232759024621524324023441342468),(1748,1783494178157273166),(1749,105563317510208),(1750,37782363340203724858834988),(1751,12483698857),(1752,1139535515060002990),(1753,9335092953769517047965),(1754,243207575561093124),(1755,574473998380409084107232305202),(1756,3837283092687923503141),(1757,572004985794387993),(1759,1148557006153785504),(1760,468427692728418312),(1761,100065759371318),(1762,309512818435961461019788066862),(1763,140202632208556),(1764,55529699688493),(1765,869291496783978649),(1766,727940178971584252433408524311),(1767,10470228053),(1768,68726725247041),(1769,68725651243044),(1771,125350500278354),(1772,8254881828),(1773,247607655189311301312015646726),(1774,125354526933077),(1775,1013398437112578076),(1776,222105711386670),(1777,463918595878346759),(1778,255033179546521786635035754500),(1779,140202632265839),(1780,38385793133245025526792196),(1782,69822218338743175975985174),(1783,314467601313565962753964056605),(1784,990879889488969789),(1785,574473998380395573308752715798),(1786,1130473331767124023),(1787,1139548158973821085),(1788,423386197420032007),(1789,69822679736361),(1790,66498963746517840032841861),(1791,1139534415078359193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2504911,get4 s2504911 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2504911 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fe401a816f0efd 0x3a620b89e10946 0x111440888b7102d 0x5be3a6815b8946) (w 0x75c2d28d150cc5 0xfe42688467052e 0xb243ff877e83e3 0x20841fc8467052e)) (q (w 0x2b641bf84a3198a 0x1abc39341f98f22 0xd646028412842f 0x198c5f182190796) (w 0x168c26b85db0bea 0xde4251861d1502 0x97e20b879107b2 0x256219ccb9f0655))) (q (q (w 0xfe45a6437b9812 0x56461345b18946 0x203c5a645eb888a 0x135c22284f9077a) (w 0x1cc61f8889c8c03 0x227616280af0ef5 0x1b405781530ef5 0xfa45fb89d680db)) (q (w 0x332c16784130bb6 0xb3c6f348b7819a 0x27060668cef12b2 0x182a540c4471089) (w 0x18143be4b45888e 0x2c442eb8bd0969b 0x109a5cfc4a30ad2 0x33cc4984bf78972)))) (q (q (q (w 0x153c6898c3d0642 0x3016283855702ce 0x27060668bf71381 0x1afa5fbc1871889) (w 0x13b40754c2185b6 0xbf43018799188b 0x31143f04c75896a 0x328e25a82fd0c06)) (q (w 0x1fec1028a3f1891 0x5c3388c691346 0xa7468985d30132 0x153c28b85731066) (w 0x191c28381671a46 0x26462287de8133 0xbf43018c751946 0x1e04622c4b5164e))) (q (q (w 0x2c9c04c877c9893 0x1dd204cc7890a4e 0xa7415486410962 0x190263ac79d1a26) (w 0x344c14e82a914fe 0x93c3c4861d0efa 0xdfc2b188329947 0x31ac28b83f90ae6)) (q (w 0x1ebc0b3824d0ba2 0x1434593879d18ea 0xbe2126cad90c3a 0x19042c284b11616) (w 0x143630e829d1066 0x5c54789e70ced 0x1c642e9825104a6 0x158e2ac81671a26))))) (q (q (q (q (w 0xb3c28683070efa 0x31141268bff0b3a 0x93662480991946 0x361c45e81390ee5) (w 0x9343ef87e90f5a 0x26662480991946 0x20243fd826f1005 0x1e8c3cb824d92ea)) (q (w 0x152c5fb8799082e 0x28542b981688a1b 0x1e446f787651a12 0x3b43be85590f02) (w 0x33946fc878b1ad6 0x93c0448417190a 0x5a44a787e082d3 0x55447141698a1a))) (q (q (w 0xfc42c98c04917b 0x2c2e3fd8c690ba6 0x32143be87910c52 0x318c2784bf7882e) (w 0x1dfc47188bd025a 0x105c642878b1ad6 0x30125fbcbf70f02 0xca426283770d9e)) (q (w 0x31046918b0b0716 0x253c1d287e10fc6 0x2abc1cd8c590fce 0x18a40b48bf70f32) (w 0x5a63c480990c06 0xaa43bd84b1156d 0x1e8c5b18d13053a 0x81449e46cf849e)))) (q (q (q (w 0x200c32a88a3075e 0x130416b88b3149e 0x93c2868dc90d9e 0x1b3e6e48ca08a1b) (w 0x165452a87e38ba6 0x268c63488090ff6 0x212a52aca4f0a96 0x2ade09c82a90ac6)) (q (w 0x1e442608b0b14a9 0x1ccc3b24a558c52 0x3b43fe829d0efe 0x2adc260878b1ad6) (w 0x143452a87910efa 0xc1a286c1690132 0x31a4154864d0ac6 0x12c43f087711616))) (q (q (w 0x2abc1cd87e7129e 0x264314850d0f32 0x13ca04cc78902d2 0xc2a0b4c3d108fe) (w 0x4e43b2439b8446 0x143602d8a7888ff 0x18f22b1c12d11c5 0xc7445b47339846)) (q (w 0x22de2838ae48ffb 0xc3451082631879 0xe6e16c839a9443 0x1e04276c60309d9) (w 0x2e9453cc0eb14ab 0x20ce3c8857d1066 0x27ec67282db1635 0x321c2784aaf849e)))))) (q (q (q (q (q (w 0x285447c83cd07ba 0x25d45428808956f 0x2abc55b87a50f7e 0x32b42098ba5155a) (w 0x187c2f085d70afa 0x194c1678841053a 0x20cc2608b110c1a 0x23e647c8c58950b)) (q (w 0x193c2c88ab30b85 0x15f447c898f0c1a 0x11a427583cd0f02 0x157441984c1150a) (w 0x335a419c0990efa 0xb3c3c980c302fa 0x194c41a880912ea 0x105c41287970f3a))) (q (q (w 0x3632412cb270c1a 0x32144ba87fb035e 0x105c3fa834306d6 0xf3411085c2906b) (w 0x1cf247cc4f1061a 0x8ec39e4a8587ba 0x16d42e182c91492 0x164447c8141150a)) (q (w 0x209441a84c10c9e 0x104c18e8aad164e 0xbf42878629174a 0x18342f0857d1046) (w 0xa74588861f0c42 0x30bc2e1423b9082 0xdfc2d187908593 0x13cc11083cd0b86)))) (q (q (q (w 0x29fc09c829d061a 0x11a4256849b0afa 0x16d62be8a130476 0x16d4260847f09dd) (w 0x20cc11d84b108d2 0x342204cc7870132 0x61c654423b99ca 0x1bb637684908b6b)) (q (w 0x37e2412cce51ab5 0x339433d8825102a 0x20ce61684f0904b 0x89c18648358982) (w 0x35dc32742ad855a 0x284e2e5880311f3 0x109a524c6ef0e56 0x1fec1a185cf1b9a))) (q (q (w 0x12ec23784ee94ff 0x2abe2708098950b 0x173c1f8889118cd 0x2ade4ba87fb0316) (w 0x1fd4075c4ed01d5 0x16845fc4b0b85fa 0x91c2b28b1b8b8a 0xf3c2348ab71616)) (q (w 0x13c42778c93079a 0x13b43a44ab7955e 0x3fc684806b026e 0x93c133801501f6) (w 0xc6c14e80ed0112 0x3445578247025a 0xc641678bdf0186 0x91c6728ab7025a))))) (q (q (q (q (w 0x11a458d4137955e 0x13b627884ef079a 0x13b455bc12d0631 0x1e2c2b283b7059e) (w 0x2abc1238137049a 0x3ae17e80ea826f 0x36fc3c8424d8f22 0xf441bb4b0b825a)) (q (w 0x9342b284ec9637 0x93655782471616 0x2c2e3bf8bcb0f15 0x6ac50f86af14fe) (w 0x1da445e873a96c7 0x91c44183d516c6 0x546c7473b89e2 0x21e41338421012e))) (q (q (w 0xa74167890f1006 0x1cec096831b0632 0x91c09b80ed049a 0x26243bf4137955e) (w 0x20941bb424d825a 0x11bc27883cf1926 0x3562237c0b909de 0x187439dc641053a)) (q (w 0x93c6fc846f0f22 0x11a467280ed0112 0x12c439d482589de 0x18743c081390eca) (w 0x209467280ed0112 0x1e441278df9026e 0x1bb430a893a8e77 0x2c12412c0890c52)))) (q (q (q (w 0xb5c1538655040a 0x6b652781ad1166 0x288a49dc3f11491 0x34410287fb1976) (w 0x225467686551006 0x2abc0d5878105ae 0x19e239dc73b026e 0x29fc404802d07e6)) (q (w 0x1efc33cc9750ff6 0x6ac3e287a50f42 0x1cec09b80ed155e 0x1ab43828c2a8f43) (w 0x1c163fd8a7f07e2 0x1e443bf85f90529 0xaa418482cf1007 0x1eba44ac4e1082e))) (q (q (w 0xc241678bff0a56 0x1e4430e8641053a 0x22431488950e0a 0x1cec09b8aaf0356) (w 0x13bc23484f10f42 0xbdc2588cc68a57 0xbde3bf88030eca 0x14ac09c88038f22)) (q (w 0x1cec09b84e1082e 0x347437841378f42 0x29fc2e583f10d5e 0x19e4585452b8ff6) (w 0x3b455781ab026e 0x220408041378e76 0xef4673832a8cf3 0x91c5c385bf079a))))))) (q (q (q (q (q (q (w 0x3542195c57d0ad6 0x2944448473b819e 0x268c63485070316 0x1e2430e89930f16) (w 0x130425c8417190a 0x1e8609b84bb097e 0x268c35e820515dd 0x26260b4889598d2)) (q (w 0x263c234829d11b5 0x236e2be861d1046 0x15ac1958781190a 0x1e8409b8aaf082e) (w 0xd9c009832c8657 0xb4435b47a186da 0x12e44c98a789447 0x359c6424a498c3a))) (q (q (w 0x29fe09b84b9082e 0x1e2440189890f15 0x18744c984e1082e 0x12ec25f84c10972) (w 0xcac53f82fd026e 0x200e09b8417190a 0x330a4c4c56b11b5 0x359a53fc7a10dc2)) (q (w 0x4dc25c8aaf1312 0x4dc64188030656 0xd0c69b88948657 0x200e30e89930f16) (w 0x1e224c4cdbf0f01 0x12fc26084b91006 0x4dc19584e70976 0x4e46fb87749007)))) (q (q (q (w 0xfcc4324aef8f7e 0x1d94258882290cb 0x4b455789890272 0x19b2195c8030656) (w 0x4c02f868110ca 0xd0c4c3836706da 0x17e2ef85468027 0x4de09b832b1905)) (q (w 0xe72195c2a90611 0x28c33d439d94aa 0x261c47046818166 0x29c16a82d103b6) (w 0x2bc18482670eba 0x4e442580b90552 0x4dc3a64803849e 0x108c1f88c2a90cb))) (q (q (w 0x35e24c4c4f109de 0x186c2cd89590832 0x1c0c4c484bf0976 0x19b433486770e4a) (w 0xb541688d39192e 0x3d413a80b30146 0x18a443280cd1996 0x191c55781ab0112)) (q (w 0xe746b58803049e 0x4dc1ce8bd9026e 0x284c10b8192873b 0x1e4441783af0a62) (w 0xc42118aaf0356 0x2ef410080cd084e 0x2194066839d17c2 0x14ca0c9c39d1906))))) (q (q (q (q (w 0x29e210bc5cf0832 0x1e421cec1371ad6 0x64c55781ab0a56 0x14aa1cec39d1926) (w 0x3ac3df452b9926 0x216c53288d48c37 0x2abc3df8bf905de 0x13c464981930f5e)) (q (w 0x1fd443284ef08d2 0xe7409b8d6b0c36 0xe760c9877e85df 0xa7455582cf0529) (w 0xbf427084171042 0x1c1214ac5f910ca 0xa541ce461b815e 0xa5617784ef08d2))) (q (q (w 0x2abc0d581930c35 0x22443284ef09e2 0x299445d461b8c52 0xa543fa8c9309e2) (w 0x35ac43282ef0c36 0x29246424137826e 0xbda14ac137082e 0x64c2708417015e)) (q (w 0xa5417e81370982 0x4dc20b8c8510ca 0x4fc2b18780826f 0x4de1ce8865026e) (w 0x12d407541938aa2 0x3214276878a81d7 0x4dc2a48417048e 0x3ae0c980eb155e)))) (q (q (q (w 0x26ec14ac5570f79 0x2092177c137155e 0x324c277883308de 0x1e9417787c50982) (w 0x3ae0c980eb0f7e 0x236c177c54b0f11 0xbde07581370a92 0xc2c1108c2f0b89)) (q (w 0x2ffc4c982cf0972 0x4dc2a4878b0b3a 0x14721cec61d01d6 0xe721cbc3970726) (w 0x36dc3c842f785ee 0x271c09b8549049e 0x3ac17b81370152 0x13c41b08848873b))) (q (q (w 0x1ebc3fa84c105ae 0x12c447b8b5e88df 0x99c14e82a90ef6 0x142c1c7824f1b6e) (w 0x12d655781370a92 0x324c1b0893b0841 0x1ed4260883509e2 0x11bc436815f096a)) (q (w 0x3ac09b839d0afa 0x15b2075c19305ee 0x64c3c542f78bb2 0xd864e281368327) (w 0xe761238b7d0635 0xa7408d8b5f0ed5 0xe742d6824f04ce 0xe3c28e815f065e)))))) (q (q (q (q (q (w 0x143c2be850b10da 0x4b42a4841706c2 0x64c557813701d6 0xe3c12687a4871f) (w 0x512126c0eb155e 0x5160c9824d01da 0x13046fc8ce50359 0x12c412788230fea)) (q (w 0x2abc0d580890eea 0x4fc05481390aa2 0x306c0a2813701d6 0x57c25a40eb826e) (w 0xd844dd857d10da 0x3ac0a2877f155e 0x4de2a887be81d7 0x1fd20a2c3f906fd))) (q (q (w 0x15443ae41ad8aa2 0x64c1098360849b 0x3ae0758aaf082e 0x27843ca86050f79) (w 0x1d3c302875a8327 0x27843c041938326 0x180c50c809886c3 0xd0c16b8cee8133)) (q (w 0xe763028788871f 0x2ab4209446f8efa 0xc7448044b59672 0x158e1a1890089db) (w 0x205a2b6c0eb0f0d 0x11140c985ad8afa 0x12d230dc4a301da 0x210458885e10c3e)))) (q (q (q (w 0x64c3a984b58afa 0x128c25a41938946 0x17455d8412896b 0x26458885e10686) (w 0x128c30d81930efa 0x13b20c9cb270ada 0x12d404c44ed8686 0x2662b681930f7e)) (q (w 0x2e020c9c6050e85 0x8b418684b5853a 0x55c096877d0326 0x128c22285ad1bfe) (w 0x2c9c237856c8327 0x104c276878a88df 0x2c442f0877d0e9a 0x15b4251819308de))) (q (q (w 0x1b9204cc099164e 0xd843a64193967e 0x1ff452343618ada 0x11be2518bb10ae6) (w 0xb3c237889d00d9 0x1dfa036c4a31996 0x1b603687910cae 0x13fc39e812f1ae9)) (q (w 0xf6410f83c70106 0x2fe4074817d0b4e 0x3346658275059e 0x128c0758603049e) (w 0xd43bf4083848e 0x128c076841717f2 0x27043d640358106 0x1b43f783430cae))))) (q (q (q (q (w 0x2641b080a9006a 0x202201ac7810ada 0x19b2036cc690c9a 0x6442ea86ad04a6) (w 0x2642041cd550c96 0x1cec57440e993e2 0xb446c886bb0cee 0xb5c12f815a825f)) (q (w 0x56c25a830882b7 0x15b401a8dff025a 0x5be12f816e82b7 0x1b20adc15b0e99) (w 0x1dfc3c489a31612 0x30fc27c406d859e 0x128c4088cf70972 0x5bc3a6806d088a))) (q (q (w 0x1b3a036c15b0ada 0x207c327834b0b9a 0x56e16c82d3133e 0x109c2108c3b0fc5) (w 0x2cc041421f8a62 0x267c40f82170696 0x2382041c5070c9a 0x16546e48c3b018e)) (q (w 0x1954527890f10f2 0xcae098832a842f 0x2baa10bc0b3042d 0x93c6e48c5f0166) (w 0x3554168806d006a 0x7e21b0c0350a0e 0xd840fc43c784be 0xd42b682fd04be)))) (q (q (q (w 0x7e4665806c83f3 0xd42b682fd078e 0xdfc0f883c683f3 0x1fbc56c8821198a) (w 0x128c17e825f03f2 0x7c601a806d0ada 0x20541f98dc91bd1 0xe2c51041f98846)) (q (w 0x5b40778519187a 0x19dc2ea8d3d1bc2 0xd2c0fc80c7083a 0x56c324821f0a6e) (w 0xb641698507071e 0x20e1c780830166 0x56e3b28b4f0e79 0x28e414f826511e5))) (q (q (w 0x7e6283830b0612 0x13140fc813b02b5 0x128c10b84b9098e 0x6ac31480830656) (w 0x1b401a856d03e2 0xd617787890132 0x1b6065834b084d 0x20e25183391621)) (q (w 0x128c30085b106fd 0x319a0adcbb10b12 0x20c2b641f18b92 0x109a01ac0350132) (w 0x33467789590c9a 0x266128845c8107 0x2e420fcc0350f15 0x10c1aa42178442)))))))) (q (q (q (q (q (q (q (w 0xc1a10fc53d0a7e 0x191c0b7425f85b2 0x3ac4a7856d01da 0x34220b7c1f91ad6) (w 0x56c07b42ef812e 0x5bc0fc80eb1ad6 0x206c3ca40eb8ada 0x1fc207bc0eb0f3e)) (q (w 0x56e3f5879f194e 0x5be3df8ca70f79 0x2d140fcc0eb0f19 0x56e075815a8657) (w 0x329c3ef88970fdd 0x3dc29d816e8673 0x1f7a07bc32b0ae2 0x1e920b7c7e1194e))) (q (q (w 0x3dc22388450a76 0x1e6207bc32b0ae2 0x239c0b7434b91ce 0xbf419585710696) (w 0xb5c67b434b81ee 0x1e743cb87a306c3 0x103a1c7c4170f32 0x93c63a85e10c72)) (q (w 0x32fc57784ee878f 0x18f431f84690962 0x13041e38df505fa 0x5bc19c87e90fea) (w 0xcac2b88447071e 0x28720b7c34b01ee 0x31841d2830d07e2 0x1da41bf83398272)))) (q (q (q (w 0x1ccc25884ad05f2 0x28f418e83210ae6 0x59c47387b50a9e 0x25ec3d587af0f26) (w 0x2114408862902de 0xbf41958571088e 0x14ec3c040f781ee 0x34cc277416f83f2)) (q (w 0x2f641be882108d2 0x2b6417e84dd041e 0x1e64339875885f3 0x56c17c832b8fc2) (w 0x233a0adc16f01ee 0x105c3ce874f0f2e 0x61c4d1893685f3 0x36ec3ae434b84d2))) (q (q (w 0xcac17c834b0fea 0x56e07b816f02b6 0x226417cc4691229 0x83c5ec85a31042) (w 0xbf40fc85ed09ba 0x83e3c380f702de 0x1e8c2a6813f0a55 0x1e743cd874f0f2e)) (q (w 0xaa419c432b882e 0x126c256874b06fe 0xc7419087330962 0x59c51e85190ae6) (w 0x18a43ad87630a0e 0x1cc445143398aaa 0x13c41e783d10f22 0x2cc051813f0686))))) (q (q (q (q (w 0x105c64289a30312 0x23a219cc3390f12 0x148c06586770d66 0x130402e80a30166) (w 0xce43f487f50eba 0x5bc10787870656 0x2d3207bc15b01ee 0xe720adc79b0a9a)) (q (w 0x56e07b815b0aaa 0x1fa43ce855b1699 0x7e207bc0f702b6 0x258407b415b92be) (w 0xb6c32940f783f2 0x232429e416f8c2e 0x177c31186251156 0xbc42ce8b1319b6))) (q (q (w 0x83e682827883f3 0x14ca195c4790c69 0x10dc21543398aa6 0xffc58a434b87ee) (w 0xe762cf89ae871f 0x34aa1e3c7290f01 0x11d4684441d82fe 0x117633886f11b52)) (q (w 0x11be57683a9180d 0x27fa256c14109e1 0x93c05180b3083a 0xa5c0908110896b) (w 0x153452344dd813a 0x1f5c3ea84ed864a 0x25dc58885b716e2 0x187c24b863d0ae6)))) (q (q (q (w 0x2dc440887c68a33 0x125c31e85190b6e 0x2c1ab45198c3e 0xa5c26e8111085a) (w 0x33043bf452b8c82 0x14cc45f83668a67 0x153648e89c68a77 0x5f42a6853b0f21)) (q (w 0x19142db85b3182e 0x1374070833b070a 0x2e9c2158b6f0186 0x21ac29585fb1326) (w 0x5345a483cd07fa 0xdf427c84fd1622 0x2243c284970c3e 0x153605b87568a77))) (q (q (w 0x13f443581210c81 0x1532090c4970c3e 0x13f40ae81210112 0x125c27c83e50a76) (w 0x10ac19d83668adb 0x155c192852b0bf6 0x1d5c3ad83fd10d6 0x22427c83cd06fa)) (q (w 0x15b40a9861f1622 0x15c629d849709fa 0x191417585bb0625 0x27426e80e70222) (w 0x14ac2fd8ba716de 0x187c1be83fd10d6 0x125c27e815309f2 0x1642ab89f885d7)))))) (q (q (q (q (q (w 0x15c417587410faa 0x187c58883e50ada 0x22424b84f9079a 0xbac0ae453b8a76) (w 0x125c27c84fd07ca 0x14643ec41218242 0x22424b84f90242 0x16dc30541218a76)) (q (w 0x1902175c7d90c7a 0x14ac2fd8ba709ba 0x4840a682eb10d6 0x187c1be80890a76) (w 0x48624b84f909fa 0x48609088110f05 0xbae07a8acd06d9 0x352a26ec0eb0f05))) (q (q (w 0x4ec39e4519826a 0x14ee02182828a57 0x187c08882970c81 0x258c53081d6852f) (w 0x15c61618b208adb 0x27c21a83570ada 0xa5c005809d021e 0x125c1be8153013b)) (q (w 0x133c1fe85ff10d6 0x17fc1be809c813f 0x133c24b886b07fa 0x16144b18316813b) (w 0xb146a2810d14ea 0x27604f886b013a 0x35ca04fc08909b9 0x2bc3ab410f89a2)))) (q (q (q (w 0x56404e82978ede 0x1e344af8782813b 0x27404f809d0112 0x187c24b8b5d11c6) (w 0x56e0ad8782813b 0x178c1878ab912c5 0xa5a187c27f04f2 0x1e0c2518a7b134e)) (q (w 0x134c681415b82b6 0x235c0fd81b8862f 0x1e122b6c16700ba 0xc945234589934e) (w 0x16c61e085c28b5b 0x56c2d9c0890f09 0x16ee421878c8b6f 0x12ac0adcdcf02b5))) (q (q (w 0x181642c837e8c03 0xb140a9809d062e 0x7a42db860102b6 0x56e2fb8898813b) (w 0x10fc0ac897f18d9 0x309c58b8cb083d3 0x5640f484fd099e 0xf7c65841e9887e)) (q (w 0x4862678120862f 0x2f1a073c00701cd 0x198a2dbc5a9069e 0x1082300cd9b118e) (w 0x3d230dcad518ba 0x28bc35d46398022 0x13544eb463d855e 0x740e046418bee))))) (q (q (q (q (w 0x333a0e0c1750a42 0x2d2a324cd9b0086 0x8ec6d34657856a 0x1ace23683768477) (w 0x3d4014802b0a6d 0x28a418546cf9876 0x95401488e08e07 0x9cc13b863901ea)) (q (w 0x1e9a31cc9e50e06 0x1ee2381c7a90112 0x96453a47058102 0x1cce0a989668e63) (w 0x1d3e04480eb0f91 0x1fea3c9c2ab04cd 0x15f44364795947e 0x1e6621f85008f2f))) (q (q (w 0x1e6e1f884530841 0x32d23cec38914d5 0x209c264479f871a 0x1f8e26a815a8fb3) (w 0x1fa620a84690c6d 0x38449f8b230861 0x10c621d83f70bfe 0x1fa618e85130fd1)) (q (w 0x1fae576833f06cd 0x3523f8c61d131d 0x1ff612780ab017e 0x355a401c3ad0d21) (w 0xd1c29c48178156 0xd5c21a418f831e 0x20961dc83569037 0x29f23ccc4d50f31)))) (q (q (q (w 0x129420a482785b6 0x20d626a898c9067 0x210e267849509f9 0x181a424c4a51061) (w 0x122c33b83f1098a 0x2cc05b80af0146 0x11a4494448b8e12 0x29405a86768c0f)) (q (w 0xfc469784208e13 0x20ce222883290b7 0x2f1a432c4cf16dd 0x177c31186251182) (w 0x21e64c9859d0aca 0x32212c5cb0849 0x10bc5b780db110e 0x221e2f285d90876))) (q (q (w 0x344a336c0a30cd9 0x5044a1489d9252 0x230623c87f89177 0x13ca463c82d0815) (w 0xe72464c3d108fa 0x15a45e848cf869e 0x23a6010841491cf 0x2a9a479c5f312b5)) (q (w 0xb407a48f780ba 0x1741754901809a 0x17ec1a78964921f 0x24a62508b74922b) (w 0x25fc494884306fd 0x79c0f0830c926f 0x245e02689169277 0x1cba4a1c2cf1031))))))) (q (q (q (q (q (q (w 0x353c277472f8a16 0x256e152841c929f 0x34024b2c24f0f25 0x250409549678aba) (w 0x28141394125824a 0x6bc49c80fc9283 0xe0c1964939808a 0x25ee2678ba692ef)) (q (w 0x2c1a24ec49d081d 0x7448f49898562 0x20cc5948105081e 0x13ca48fc14d094a) (w 0x2daa400c4791002 0x874043498d865e 0xbee14982fa843b 0x2b4a4cfc21b03ad))) (q (q (w 0x2dd41bf414f829e 0x322c33f84fc935f 0x17140f9899e8cff 0x24a4cfc2930b8e) (w 0x2e4c28049bb82aa 0x1cc639883129383 0x27860a589cf1b95 0x8e611c89a91565)) (q (w 0x19ba467c5fb119d 0x2e641ab49a98afe 0xf2410e49f195e2 0x1540268670843b) (w 0xfdc21d842a80ab 0x27e62ff8b1c8793 0x27fe6cd864906a9 0xef41dc880f100d)))) (q (q (q (w 0x281651b8ae8900f 0x307247fc8ff0ca5 0x136c0ad4a198496 0xc7c4884a1d8b46) (w 0x233e2af88ce9223 0xd9a47cc8f90ca5 0x130c1e7864f075e 0x288609f830c875f)) (q (w 0xd9c1b7802b0699 0x130c1e784ea9453 0x29262fb8aa0948f 0x2c1a52ac35316ad) (w 0x38c13f4a61827e 0x24a532c5ff04b6 0x10ba0aac1550496 0x12841bf4a6b8bf6))) (q (q (w 0x78e0f1851a94f3 0xc2a53dc4b91709 0x18e45308a7d83ba 0x2dda31cc13f05ae) (w 0x2b0450f4aa7827a 0x204e0048812943f 0x19845f1821b1131 0xa6c612421b8c3a)) (q (w 0x28e436788e0955f 0xe7c19b4a398a0e 0x2cc336439f803e 0x19743128dae8cdb) (w 0xe9c2374ab38b8a 0xa4c0f58c2488df 0x1504214828283d7 0x17f42b2819d101a))))) (q (q (q (q (w 0x368c10488ea8853 0x1314647828111f2 0x173c6e648eb8c1e 0x123255cc4270842) (w 0x189a1b9c49306e6 0x15741b544018802 0xd4c0d1448d80ba 0xff445a41a38bfa)) (q (w 0x189e072895c8927 0x312a1e3c3c704cd 0x2ab428e48b58e46 0xecc229889292bb) (w 0xc1c329865103fe 0x222c3078af5071a 0x2152449c2ab0ca7 0x7f4546485584b2))) (q (q (w 0x28bc18683090c6e 0xa449042af855e 0x316c3cb40298056 0x35ea490c57d0cde) (w 0x3bc1844a8d8ba6 0x20d62fb88349577 0x13bc278846d1499 0xae413a4a4d9926)) (q (w 0xc8c48642b984e6 0x1afc3ce867711ba 0x35c2191c59512e6 0xc8c20d82550a5a) (w 0xa0438080e9098a 0xc8a074c9870686 0x193467287fb07e2 0xd0c4c380e905b6)))) (q (q (q (w 0x15e4194836681d3 0x3002191c6ef0756 0x106e3ce88dd070e 0xc8c1d5848f0ce1) (w 0x10841f883f30d22 0x32443918ad5084e 0xc8e35f86c10d76 0xa04247c20915a9)) (q (w 0xd629380348a5b 0x43a3ccc1590f31 0x157c1ce410f8c46 0xff61fe8864873b) (w 0x219a403c4db100d 0x155c4724865888a 0x7e62fc81f890cf 0x267a2b1c5550ac5))) (q (q (w 0x155447b48e583d6 0x231e19288c691ef 0x1b3a300c6490c01 0x152c51c46cf8a96) (w 0x2341088086921b 0x15443f9408d8126 0x374c2b98b9c8423 0xaac18e84091ba2)) (q (w 0x4964028124933f 0xb3c0618ce10ba9 0xfac30789b3178a 0x28e6044878e900b) (w 0x183c4028d411b41 0xfac21084c7191e 0x2cea210c0890f1e 0x154c3c548058c46)))))) (q (q (q (q (q (w 0x1866338861895a7 0x14fa294c52915a9 0x17d42ef88cb041a 0x201461f88c2841b) (w 0x71a574c5490b3a 0x171c1ef8337003a 0x8fc2c08ba902e6 0x15245748b270152)) (q (w 0x10a43008b5a95d3 0x15443c544298b3a 0x105c6e3885d0852 0x10a6201808115d2) (w 0x2712300c8ad0f15 0x105c26b860113fe 0x352446546018102 0x21e44c9866316b6))) (q (q (w 0xf641e548798b3a 0x15fc0dd8b72915b 0x373a0ddc5bd0b8a 0x13d427b84990206) (w 0x6ec1ef837f08ce 0xa6c32e85d9115a 0xdc01f80430076 0x6a40eb88cb000e)) (q (w 0x198c4078403042a 0x22424c83c68077 0x1e4c3a94043849e 0x4ac081c14d0ec2) (w 0xa6c1658111016e 0x57c127804308ce 0x1f4311865d1a8e 0xf7c1f2837f066e)))) (q (q (q (w 0x2a42a4808907b2 0x203c21488791836 0x2ba4300866305da 0x1c00584030102) (w 0x6a602184668223 0x12dc05b81030245 0x1d92081c24f0806 0x11340a68123817a)) (q (w 0xdfc08189cb09fe 0x1f4290815f0352 0x92455785d9066e 0x171455988e50afe) (w 0x105c00381110b7a 0x2c9c2a486030112 0x10a443c8c1b0152 0x180433182ed101e))) (q (q (w 0x1e201808115d2 0x171410c82490109 0x42a042c3d90796 0x5d400681230086) (w 0x306c0548b2702be 0x48a081c08106fe 0x70455784670932 0x17640818521066e)) (q (w 0x2141bf86230cba 0xec00383590e6a 0x105c331880f05da 0x21e40548b270a92) (w 0x10a42018ae90c02 0x15443ba40078102 0x204042c0bd0077 0x14841cf81288207))))) (q (q (q (q (w 0xa6c24c84670bca 0x2a42a481030526 0x180443c85a306fe 0x2ba400385a503ae) (w 0x4a2085c0810806 0x40c0218b4f00fa 0xa4c085815f02ea 0x2a459382ed0536)) (q (w 0x16940eb84291836 0x21e400385a306fe 0x2042018ae90c02 0x1f608681028087) (w 0x1f423384990109 0x168c1bf85a503ae 0x26d42ed8879000e 0x18042018ae90086))) (q (q (w 0x53408140078102 0x180c27f84f9089a 0x21e400383df082e 0x2042018ae90c02) (w 0x10c25480848087 0x2ba43008879000e 0x1752003c0810806 0x2f6c1bb40439b42)) (q (w 0x186c6a08d65098a 0x1734040854907d6 0x1f60cf80251472 0x40e20b82130f69) (w 0x17f419d85910841 0x143c2938bd5193a 0x186c26286ee8217 0x35042ea86ff1976)))) (q (q (q (w 0x42c3d9810d8c1e 0xfac044810300fa 0x143c29380810a92 0xfac086407d833e) (w 0x28e429380810a92 0x1f4127819f0a1e 0x1f60038791000e 0x1df4081c55d0101)) (q (w 0x35fc47c407d80fa 0x1f44e2410b8e5a 0x2fa42bc407d8102 0x2f6c22e872311ba) (w 0x43630780bf0156 0x152420b8c190efd 0x32cc285807d0102 0x35ec040855d0efa))) (q (q (w 0x2f34085411187d6 0x35041f58d650a4e 0x1862085c1110c1e 0xcf41ae80b5014a) (w 0x1e8c60c87b50cd6 0xfac20b855d0216 0x1f400380810a92 0x1f60888cb30a16)) (q (w 0x432003c0070f21 0x35041f58d650a1e 0x32cc088807d0c1e 0x1e2c044878f000e) (w 0x20f2003c0810aa2 0x1f615a8d0b03ca 0x29630884530c69 0x17fc00580e31035))))))))) (q (q (q (q (q (q (q (q (w 0x1edc00387b8816b 0x28ac0d9410b8f82 0xa241438272821b 0x17dc26a8b6e8223) (w 0x22407587ca833f 0xf6c26984fa8353 0x70626989c88377 0x222a109c3ad1ac5)) (q (w 0x46e08d8219823a 0xa261d583a915a9 0xd63b680350ef1 0x82610082090a71) (w 0xb2e1b6897706d5 0x334219bc4691be1 0x14c441743598ab6 0x4be573812e86bb))) (q (q (w 0x20f2014c0270051 0x2cac67b43ab9112 0x20721d6c3430982 0xf1e21f80db07fe) (w 0x18e406480b31379 0xb5c4f2888d13ee 0x285a1e5c13f14c2 0x14b21edc4710906)) (q (w 0xafc1b643e58982 0x1c9439386bd00aa 0x27741b742bf8b36 0xcc420a44218642) (w 0x10a636088b48663 0x1c8c1bb857919fd 0x1bbc39588f8889b 0x11c62ae8a5c88cf)))) (q (q (q (w 0x7e2122c0770489 0x1cd41bf44998abe 0x257227ac59d100a 0xe7c0fb44fb8b1a) (w 0x16f623783768a43 0x3162157c2af09e5 0x14e2300c21b143a 0xc2c29cc1fb03fe)) (q (w 0xe1c31846198412 0x14da30dc47d09d6 0xfa42e78275159a 0xb5433a46398ba6) (w 0x1cd62bf85c08dff 0xf2300c5f70c01 0x5fc086403d8786 0x1e8e26b897c821b))) (q (q (w 0x2d223e0c4d71a05 0x207624a881b89a2 0x23c2417cc23120d 0x3ac3c748798712) (w 0x22b66928a1e9113 0x210a45ac61511f1 0xb6c1484843886e 0x27ea12ac61704aa)) (q (w 0x276449248f1951a 0x17409988ad015a 0x1c0416a8a58815b 0x1aa435386890182) (w 0x8ea344c01502e2 0x354c41e423b9bf2 0x128625083308d53 0x103a06fc0df14a9))))) (q (q (q (q (w 0x344c5804145828a 0x188c1bf48ad8cae 0x1e14044876c92ef 0x202c07881b492fb) (w 0x2c3c16d80c50192 0x2f3a064c187114a 0x183c03e82810c36 0x62c632820a9393)) (q (w 0x62e16e82030b2a 0x13f2101c2a5140d 0x1052105c153094a 0x1056234862f0e2e) (w 0x379202fc05f0ccd 0x93c40c82750402 0x1c5e1298ce28ccf 0x69a4eec4d51b8d))) (q (q (w 0xe842c741a78e62 0x163e15b8d0a8743 0x1cc63a580bd0ea9 0x24f23aac0070f05) (w 0x10dc49b49f78426 0x2b7c00f8a72926f 0x20bc310861f0afa 0x20be36a82de803f)) (q (w 0x281e14089db1115 0x287e23c84810ed9 0x1f5a426c84d0f09 0x3ac3c241a98352) (w 0x29563a787d29457 0x3462417c6b7105d 0x37844764a598166 0x10041bf48ed8736)))) (q (q (q (w 0x188c27d837e8803 0x25bc3b444fb9196 0x59c20a89d292df 0x29762218844882b) (w 0x2272539c0b70f6d 0x1d4a546c82b08d2 0x177c66d4a7394e6 0x2dc3c14aaf8b3a)) (q (w 0x235c4808baa9567 0x28c059805d0ab6 0xcf419148d782ce 0x23b219ec91b0647) (w 0xd3c2a04acd8dde 0xcac3c145418b3e 0x364c0304adf8556 0x12ec618406181fa))) (q (q (w 0xdfc429833095d3 0x3441a284268663 0x214e26580c0868b 0x22cc576c02d0ff9) (w 0x9c2577c2d71982 0x2bb6127827315da 0x22cc061817d159d 0x16a45a94acf9982)) (q (w 0x22407b878295e3 0x2c1e15586a8960b 0x19fe3b58ddf0cfd 0x99c4adc2b512b5) (w 0x156c23c88c69613 0xfe424e4b0b82ce 0x127616b8b0687f3 0x114e27884530dd9)))))) (q (q (q (q (q (w 0x1ee23ecc3b30fb1 0xdda58ac7b70112 0x9742004b1d87a6 0x93c58482748803) (w 0x5fc25a86ba9613 0x12d612780cd04ea 0x18ca11bc6b9046d 0x12d2590c2b51992)) (q (w 0x262225ac24f0cae 0x12da10cc2b10432 0xde427c8501029a 0x12945c5437986fa) (w 0x1bfe16886fe896f 0x39a4b4c5f112d1 0x2ab420640e78012 0x28242ba86f0881b))) (q (q (w 0x29c05c89850ce2 0x18d431b85cb0c22 0x184612782b717e2 0x184431a83a7128d) (w 0x10ec07f4947856e 0x22c01c88249313 0x22e01e8077124e 0x106c1958a8911b9)) (q (w 0x130c25e860f08f2 0xf3c2718466924f 0x2a265cd837e88cf 0x27c2591c4bf14e1) (w 0x13ba4f8c37d09b2 0x174c5904b2788da 0x128622284a09657 0x20a59cc0810f05)))) (q (q (q (w 0x3762041c3430aa2 0x24ec1868af503b6 0x201c3cc4b3b854e 0x1f344b087ca9697) (w 0x2d3621f89f08f9b 0x183c32887d90501 0xa24109836c8fb3 0x202e16d880a96a7)) (q (w 0x270626b82f11381 0x18425abc95706fd 0x251c27546118902 0x18462408611097e) (w 0x1f363e680890fad 0x103621b83f70819 0x2a5a48fc445123d 0x37cc21349478bee))) (q (q (w 0xadc6e94a97977a 0x2d7e5e789b296b7 0x17dc31184d90cb9 0x19c464986f096c7) (w 0x1e025b5c0b301de 0x1e3c3c3877f013a 0x231a04ec2d905ba 0x5846cb4b718ab6)) (q (w 0x1e641ca8b4896e7 0xa9c69d479989aa 0x15e204cc0991bb6 0x18d457a8b49871a) (w 0x297c3484b758556 0x2df637f8d3e96ef 0x2e0605f8aed107a 0x7ae48c81eb0b7d))))) (q (q (q (q (w 0x2466155899f17b9 0x346c69881671691 0xed40d3499f8396 0x2b62ae80ac834f) (w 0xed63b482b70f65 0x1d9a29dc0410a75 0x33463e88d106ba 0x2a521aec0b30982)) (q (w 0x217432f45d98bb2 0x234602586808ecf 0x12b2015c02b0cf5 0x298c5bb44ad87aa) (w 0xc3423e846d03c2 0x222c57a813f156a 0x21a20f0c60f0556 0x2a1c33a8abf091e))) (q (q (w 0x15e4523871d0e42 0x15a407b448f8c5e 0xa1c0f3848e81ef 0xcac23c88dd0c36) (w 0x13d2247c60f0502 0x76c41e44f58abe 0x2a561d4844c8c5f 0x2bb24fcc43f13f1)) (q (w 0xff41ab4b49816e 0xff62f8843d12d2 0x10f618f83d106cd 0x33624b4ca7d0611) (w 0xdbc1f780110cee 0x2a1c18f83d118f6 0x249c46e834703ce 0x12f426184790656)))) (q (q (q (w 0x35321f7c60f0aa2 0xff253eca0d03f6 0x26ca1fec96106fa 0x38c21a4b778b2a) (w 0x2062071c5ff07fe 0x2e025c2c8a5005a 0x2e06155824f17e2 0x37440b886ab0cc9)) (q (w 0xcac2e58dd31222 0x199605f82ab0a1e 0x1994355c5cd17e1 0x78a332c2ab0656) (w 0x17241d741e383ce 0x17242338a2883cf 0x1af42d685150dce 0x1c7a233c4771262))) (q (q (w 0x14541a0857b102e 0xebc1e785c906ce 0x24c2233c47708ce 0x14561f684051206) (w 0x18ac2ea84571261 0x99413185150816 0x157460f41e583ca 0x129e253885688af)) (q (w 0x13763c285b309b9 0x28605082bd0225 0x2bc14b80eb0eed 0x54c20783f712be) (w 0x44e25185eb184e 0x28ac08984430f19 0x1d5a089c113086e 0x257c3af80eb1062))))))) (q (q (q (q (q (q (w 0x44e25185eb0226 0x44c14bc1e91099 0x20fc3c642bd8e9a 0x2dc08987828a2b) (w 0x257c4264113857a 0x1cc215ec5bb0f1a 0x373a2bdcc39195e 0xdfc24b861f16ba)) (q (w 0xa5c2bd87830226 0xa5e494837e8227 0xaf408980eb0b11 0x1e342218b948227) (w 0xb5451142bd909a 0x25c15c88190d5a 0x2642001c24f0006 0x4be097826f07e6))) (q (q (w 0x4d63638135045d 0x1e1458284dd0579 0xb7461488a4857b 0x9b61368a38892f) (w 0x1376059867711d9 0x1bc450b86e10f41 0x164c26383b08af7 0xeec1e243b18512)) (q (w 0x16262048a2e878b 0xdbc1b380110055 0x16b616b88928057 0x16ce16e807d1841) (w 0x1f722ddcad10f4d 0x150a2f5c7d10112 0x1ea2363c53f196e 0x1d7e3d587a7000e)))) (q (q (q (w 0x2a323bbc43f0cfd 0x378c37b48578ab6 0x35a4378851108ba 0x2da441e8af51116) (w 0xfac155860f1a82 0x8a611480ab017e 0x1df24afcc4d09b9 0x91c3be41c7838e)) (q (w 0x288e1af81b4848f 0x1eb2515c87b01f5 0x2b463ef87ef04da 0x1fde3fb81ad0101) (w 0x1df2031c0630ef9 0x2cdc6eb456f8ade 0x1df2582c47907d6 0x1e1a5aec24f189e))) (q (q (w 0x2a0c3be4b199632 0x2c165828b189507 0x2f43b285970efd 0x2c1413687909633) (w 0x2da66288b059632 0x2d72582cb050f0d 0x2da44b0878b0b72 0xc5a2dccb051632)) (q (w 0x25fc18bc37f0952 0x315c3f0877507fa 0x1df44b080bd1b06 0x16e43c28441172a) (w 0x11042f88b6d0f12 0x1df21fec5b90f0a 0x2db41fe87891616 0x1e142f88441172a))))) (q (q (q (q (w 0x2bf43c243fd8b72 0x3da1fec3fd1472 0x2d1457e878513ea 0x3de1fe87830f1e) (w 0x2ac21fec3fd0f05 0x176c223814b1362 0xff45a285690c12 0x1e244ca877e8883)) (q (w 0x111c5ca877d108a 0x12a61fe8b450ad2 0xadc1da8ca70ee5 0x1df43c285690952) (w 0x2e542208439168a 0x111c07b8629108a 0x18da07bc83f07fa 0x170a1fec2b70902))) (q (q (w 0x70c3be44418b02 0x27fc58988d28387 0x12a62af8d9b0b3a 0x136c2db85df1325) (w 0x1016202862a8b73 0x14fc19d817d19bd 0x255a2f8c0cd0a7a 0x1b02304c65f109e)) (q (w 0xc2418682d3044e 0x7da1cdc39b19ea 0x10fc5a541f78486 0x197e1d9893c8c6f) (w 0x2e14177c01505dd 0x3222427c819108b 0x2f643c348d3901e 0x1e1a4d8c0e1127b)))) (q (q (q (w 0x269c3c149f597ae 0x1ea40758702960b 0x111440d863a8e07 0x17b45e84495892a) (w 0x29459345ed8ad2 0x104e62c84129037 0x364428d82650611 0x2b1c56d86ef1262)) (q (w 0x93c6e4832513d2 0x1f360d487cc8a37 0x27c201aca390069 0x19401149318bee) (w 0x19621f87988047 0x2d22b6c55b0ad9 0x17dc5a640b587fe 0x1d9e2fc876687ff))) (q (q (w 0x29f233ec5570cf9 0x17d4363479983fe 0x260048dfc8d8f 0xf6a2a5c54b1341) (w 0x183c55a43db88f2 0x1860a480609343 0x2b221a4c3490761 0x154407443b182ca)) (q (w 0x10862ab842081d3 0x1b3a3fec0b70ff9 0xdd447546cf8a0e 0x105620a8a8c91d7) (w 0x1df211ec23d0ef9 0x8cc3be423f847e 0x15ae2b5877c8467 0x1df22b0c5610ef9)))))) (q (q (q (q (q (w 0x9243be45658aca 0x8d611a877c8493 0x1df2035c06b0ef9 0x19c3be406980d2) (w 0x65e0cb877c80cf 0x1df20ccc1990ef9 0x5cc3be419d833a 0x5d60ba877c82e7)) (q (w 0x1df20cdc19b0ef9 0x6f43be41bf837e 0x7160e2877c837b 0x5e20d2c1ab0349) (w 0x6ac03741798356 0x1c60d5807080df 0x6ae15a8b731a15 0x150a3bec2470389))) (q (q (w 0xbc40d34543833a 0x17e44d6827a834f 0x27c612389e0935b 0xb3253ec3d506d9) (w 0x2afc47c4ab58526 0x2c2e10a81a49593 0x11e4463826517b9 0x17f42a14b19864a)) (q (w 0x346c01688a08a87 0x59c496856d06b2 0x267c31e402d80ba 0x28c33b8671151e) (w 0x234402580b30e46 0xea405282ae8097 0x183431a40a589e6 0xea605284ee855f)))) (q (q (q (w 0x152c1f88d5d0e59 0x152e62f8343112a 0xc41a180b3192d 0x2286532800c8c7b) (w 0x1a4450401b8036 0x2d162ff8cd29143 0x15925a5c9e71755 0x177c29e8547034a)) (q (w 0x2cba0d2c9930b3a 0x207a29ec61f058a 0x3dc3df4b2f8b26 0x31025a6c9610eba) (w 0x8d40eb4b5d880e 0xcdc38c4b69847e 0x156c0b3832516e2 0x156e23c8dd0866f))) (q (q (w 0x14924c5c19d1315 0x242197c57f065e 0x2472019c0930066 0x173c066866b0a5e) (w 0x15fe0348c7e8127 0x1f325b6c0d901fd 0x1f3620b8d6b01d6 0x9fc16785e71305)) (q (w 0x6746f680c304f2 0x18c00649838bfa 0x540b84b319662 0x1a9435b8d1b16e3) (w 0x2e1e03481008d4b 0x2e2e0cd80e504f1 0xfdc59a8b61041d 0xbc418c420f8bfe))))) (q (q (q (q (w 0x15641558a8c9727 0x83e070820e972b 0x16442e88a431415 0x1be60c386f913e6) (w 0x2eba305c56f0c15 0x2cd20cdc0dd0336 0x5d449149f3964a 0x2542491c5610a16)) (q (w 0x1c1c2074a43866a 0xd4462c86b08e0f 0x137a1a8c3f716de 0x15f411c8351078a) (w 0xf1612489f486a3 0x2d140e2825916d1 0x1ac61df8d0489bf 0x22824f9c3f713e5))) (q (q (w 0x21540e249f5833a 0x75a42ac27904fe 0x217412c8279032e 0x8a451c47378e6e) (w 0x61c32b8bbe8453 0x285a592ca39049e 0x15940e24b358706 0x156444f4b99833a)) (q (w 0x2e7612d8d8a9737 0x2e725d2c6e10659 0x9ac0974b9d81b2 0x9ae4658c54825f) (w 0x89c5478d911589 0x6742b0872e958b 0x215642a81c28e5f 0x2dda42fc56f10bd)))) (q (q (q (w 0x317c02a4b7785b2 0x2b546aa8802974f 0x141c4b98651103e 0x5b428b48038c1e) (w 0x130403645178aee 0x207e2a887e080db 0x220a1dcc3b90b61 0x11c36145b1848e)) (q (w 0x29c20e889f036a 0x43415982a30756 0x93c05c899502ce 0xace2fb8afe8547) (w 0x17dc26c849f0435 0x25ce05e87b69107 0x208c454876b0936 0x2ea63f882b3143a))) (q (q (w 0x2ea41bf8ad912e5 0x287441188a90ed6 0x19124b9c7f10566 0x2d8c1bf858303d6) (w 0x28742fb859d0aca 0x2a943f58b3c9753 0x1daa3f5c50709da 0x1edc5e08aa5817a)) (q (w 0xa746894b3d95b2 0x2a9425988591752 0x1edc59e87a5049e 0x2e2a259cad90f7a) (w 0x7bc0bd485985e2 0x7be5b1837e82f7 0x201e2d188070b89 0x26b62d281971359)))))))) (q (q (q (q (q (q (q (w 0xb0e161863b0625 0x15f44cd89211081 0x25ac3588caa8c77 0x1a407c88a1001a) (w 0x2f43bd40f980c6 0x20b462146b1858a 0x157c31d482d82ce 0x12c400f42398472)) (q (w 0x1dec48382c5142a 0x6642b3401f815e 0x61c47e45678aca 0x242461a8c328c77) (w 0xa642ef8b690a3a 0x15ac2be88411622 0x8d4282844a8533 0x8d62b285a10ace))) (q (q (w 0x5e2225c1130f6d 0x272c58b40218042 0x5e621f83ff1712 0x15ac2c0823f0b8d) (w 0xde2450cdc70a0b 0x67c5d1437987b2 0x83247ec5f709aa 0x8362ce8a451186)) (q (w 0x16340bb8333136d 0x198c1e088fc82ef 0x13541fb84370696 0x16360ac831a8667) (w 0xdfa461c1531915 0x198231bc63707fe 0x17dc26a8b5512ee 0x25ae0578774920f)))) (q (q (q (w 0x168c2e284411741 0x30c469444187b2 0x18ec13b833b0b22 0x234e26a818713c6) (w 0xb3424a87a306fd 0x163460889290526 0x91c222815913c2 0x24a440e837e8527)) (q (w 0x2d4224ac44502b2 0x15941238a4512ae 0x322240ec59d100a 0x17d40d28547007e) (w 0x264c2ef859d101e 0x161c2e1403f89aa 0xfc1a7837f07be 0x39429d8c88807f))) (q (q (w 0x171c5d08177001a 0x17842f189dd0b0e 0x17e426a896d016a 0xbc45aa837f07be) (w 0x15fc59840e5821e 0x43e222815916da 0x5de05d80af0ef1 0x1fec1f880b31681)) (q (w 0x1145378bc2834b 0x88453a8c7f04b2 0xc5a29dc1590632 0xc5e0ac897f1302) (w 0x43c0df88751821 0x17e62b282470b1a 0x203e0b9858110d9 0x162c43ac1730a3d))))) (q (q (q (q (w 0x18c034800c8b17 0x1f5212dc25b00c7 0x20423c8d610cca 0x1c1638287b692db) (w 0x1ea63d380810f51 0x25de05584090055 0x2e024c0c2cf1691 0x10aa4cdcd6108f2)) (q (w 0x198c2f08b8315ee 0x1faa50ac5f70cc2 0x208c3d688ef13d2 0x18a43d787691152) (w 0x12e455e8cac94df 0x18fa423c9ef108e 0x211c1678309053a 0x187407087370b0a))) (q (q (w 0x18fc5638a6e8c7f 0x2b940f2463f943a 0x141c27683251686 0x2b1c3ff87f10faa) (w 0x18fc38187d712fa 0x1eb20f2c0bd0102 0x16ec3d986651ac2 0xaac23c83a889db)) (q (w 0x7960f283a98f1e 0x11fc5e088711989 0x28743bf80e10e6e 0x1a9c38f463f8f0a) (w 0x2f74625866582e2 0x358423c80bf1ba6 0x7643c782ab0ab6 0x1e3a38fc0e10e6e)))) (q (q (q (w 0x18fc276871f12da 0x22820f2c08103ca 0x11ec27984b9079a 0x1fc423487ff0076) (w 0x13b660d80a91046 0x13b438fc9190421 0x18fa276c0a90a92 0x2a4276871f0112)) (q (w 0x275a0f2c1e50a92 0x20425684b91302 0x1ac0a48a8889db 0x1dcc3a188830492) (w 0x18fe50e86290a36 0x18fa423c56b11b5 0x17dc05e884709da 0x13b428d87d489db))) (q (q (w 0xea442386290102 0x229c23f44ed83ca 0x15f43f881eb0b4a 0x2a220f5c5f70ad6) (w 0x1d1402288830492 0x13a43f5836f0eea 0x2874314812d08ee 0x28143c5463f864a)) (q (w 0x2ac2888d910cee 0x18fc33e88c71692 0xc9405f8dc913d2 0x93c09c81410f12) (w 0x1e140f5c08103d6 0x13b60f284ed0102 0x794076899b0f1d 0xdfa276c4ed0102)))))) (q (q (q (q (q (w 0x127c48482cf05ee 0xec0af8aed14b6 0x18742a480bd107a 0x1fc414e88230112) (w 0x2a438f80ed0152 0x7960f284ed0a92 0x28745378bc10ec9 0x2874498837f0702)) (q (w 0x377217bc0810f0a 0x7ac31488470a36 0x114405e82f70a9a 0x7ae0f280810c06) (w 0x7ac0f2893d0751 0x11ec25c89b483d7 0xe5401d850511ca 0x1fc450e837f14b6))) (q (q (w 0x2a42a4861d1046 0x1f5a17bc9310bee 0x84451c82f70aa2 0x7ac05485491232) (w 0x79630181e508a2 0x47a0f5c4551abd 0x7ac34886ed05a2 0x1a4217bc24f1b92)) (q (w 0xb445be8a4d15c2 0x2eec59d88c91036 0x541278ae70556 0x1e0a1d4c55112ca) (w 0x22dc35241e583ca 0x7f411786c50d7a 0x34d44668b3b1036 0x1e02228c13f0556)))) (q (q (q (w 0x347c33341e583ca 0xc241688d9116fa 0x11564b282ab1676 0xb820f2c1e50f0d) (w 0x54439e42e19402 0x86e145821a82a3 0x7942fb84d50f1e 0xa2e0f280070f0a)) (q (w 0x28742c28c6d0c89 0x75c14d886a88f7 0x129c23d85a506fe 0xa6e32087e3143a) (w 0xffc0bc83791ad9 0x1e3a1ffc4d5087e 0x370a23dc29d0536 0x18a40f2876907fe))) (q (q (w 0xd5a1ffc28b017a 0x2fac1bc85e912e2 0x2dd224fc43f13f2 0x127c6c444ed8cca) (w 0x79426a828b0c52 0x260450a449f8bee 0x144626a8007087e 0x4b46458981120d)) (q (w 0x14443ae874b08aa 0x127c1ff80b70156 0x79426a8007017e 0x1e12145c28b017a) (w 0xa2c3c243ff800e 0x7963c181e5000e 0x86e2fb84d50435 0x48a0f2c1e50f01))))) (q (q (q (q (w 0x7960f2824713c2 0xa2e3c789730f11 0xbc40d389ad0575 0x362222ac7510e96) (w 0x5dc3d941e583ca 0xa6e159829a82ef 0x10aa159c5911415 0x7943c1442b8bc2)) (q (w 0x13642c28dc683cb 0x2874454837f0c8a 0x31b224fcbc10ffe 0x13b468d4511943a) (w 0x7f405982e90c26 0x4fc59d8a210612 0x2043c244ed8556 0x2cec2728bf08a37))) (q (q (w 0x16162ba8dd08a9b 0x93c344854d0475 0x2a122a6c965002a 0x8cc39945a58272) (w 0x21520a9c1530632 0x68c0ce80e113ea 0x208a18cc5610a16 0x24643c3463f9242)) (q (w 0x79431f85650f1e 0x6744068b448c8b 0x255c1e286088ccb 0x187450e8b6306fe) (w 0x15942ce85f50f1e 0x16ec48243c583ca 0x16ee31487ab11de 0x155c51a84051209)))) (q (q (q (w 0x25944cd87df064a 0x1d32202c2ab049e 0xaac20285bb0cca 0x15942ce8645078a) (w 0xf1605b841703ca 0x1f0c50e84b303dd 0xf143c041ef8b3a 0x17bc6d8821e878b)) (q (w 0x9242e285bf07ba 0x155c11a84ad0e82 0x18fc25c87d5064a 0x1e3c3e98bff1132) (w 0x15942ce85f51472 0x159448c424983ca 0x18c5b48b988967 0x2ff45e180d905ea))) (q (q (w 0x16742b2819d101a 0x1d5c5d98ddc8bdf 0x2dc25985bb0bde 0x16ee12482ab03ca) (w 0x155c6ed8bf116f9 0x2fc04083eb130a 0x101412789650156 0x2dc23c84b30b76)) (q (w 0x79412482ab0f0e 0x19ec2264249878a 0xc9c18f80cf17e2 0x93c6bd840b178a) (w 0x27fc19d892f074a 0x155c3de8d9b199e 0x1f0c23c87b907d6 0x9243dd8705162a))))))) (q (q (q (q (q (q (w 0x2c5a124c1e5078a 0x264c2ef820d0b6e 0xffc193c80509aa 0x9260f285650492) (w 0xf164c585e70a85 0x9e41e280410d8d 0x262c2f3819d05e2 0x2d8c2dc837e8083)) (q (w 0x18345da43c58b3a 0x1e3c23c863109d6 0x16fc4a483cd0ae6 0x16742b28787148a) (w 0x207412481e5048e 0x1e3a124c1e50492 0x271c3d44405909a 0x15944ab83c4889b))) (q (q (w 0x1a121e2c2470b3a 0x54060884f0dfe 0x5b4001c0030967 0x132c33845438a9a) (w 0x24d448e44cb8d5e 0x9243c145b782fa 0x18442a189648493 0xc2c64f83088a87)) (q (w 0x16ee0c484568b73 0x30c19d8c0d0cc1 0x335458789e3059e 0xcec37c46098bee) (w 0x17dc217842d0bc2 0x18c651b80d6885b 0x2c3c216c0c30859 0x19160a48ad68c7f)))) (q (q (q (w 0x199613384091b71 0xcae15286130655 0x2ac33882030d75 0x16d416782b28c27) (w 0x232159c18704ee 0x24541bf407180e2 0x6d2046c5e10c46 0x10b415945b5809e)) (q (w 0xcec21542b38aa6 0x154c2fb89e30566 0x10ae53487088567 0x2b1421583031435) (w 0x10ae2a9818711ea 0xeae127810d0755 0x172c1f9861b18ed 0x2ba42118427001e))) (q (q (w 0x3422007c0c31102 0x2c7a1f9c24f13f6 0x1574124442385e2 0x1dfc24f8764885b) (w 0x19f63c2878f0aa7 0x154e3c780bd0aa5 0x1a2651c86858f0a 0x1c7410084570cd1)) (q (w 0x156c0b08c4b05d2 0x102c6e98d610b12 0x11e405f80ab1206 0x1a2412486470556) (w 0x2b4c12446c78f0e 0x5846aa82e08ddb 0x1be631a8dd30b92 0xad44ea82650365))))) (q (q (q (q (w 0x2ac05f832b0df2 0x165c3ba46f988f2 0x1e222cbc7bf0eba 0x12663bf87810932) (w 0x227c0dc82010329 0x12642cb419582ce 0x1be40ca80b70efe 0x1b1c17186d90866)) (q (w 0x1a2412480bd0c8e 0x1e120cac2490aba 0x6543c341038206 0x6cc0b08bbe832b) (w 0x2a445878187004e 0x1e3a219c24f017e 0x10cc3c5849997fe 0x10ce0ca82cf0492))) (q (q (w 0x10ca344c0ab0839 0x195c2144433885a 0x93c6b0855b17ba 0x33a45ee44298556) (w 0x2a54279455b88f2 0x10ca363c80109de 0x65416882d50852 0xa2c3c244338492)) (q (w 0xa1c344428b9472 0x10b41458995113e 0x9240ca80bf0866 0x19dc36d82e48db3) (w 0x5840d980ab030a 0x2fc36c81cb0392 0x10b432381950492 0x17434644338866)))) (q (q (q (w 0x1a3605580bf004e 0x2474346855d036d 0xcac0558657083a 0x9d2346c0bf049e) (w 0x13ca12bc257012e 0x1b661b2805b0286 0x65412484170d19 0x40e12481030866)) (q (w 0x18d431984831601 0x40e0818786832b 0x10ce16786410f1d 0x40c00387850206) (w 0xc344a586348907 0x1834241868d8556 0x1984311837f07be 0xb3c5aa84d50bee))) (q (q (w 0xffc08144838206 0x90c07244838906 0x92430187b30f86 0x1d4c461874a81cb) (w 0x1c7436982e28db7 0xb8e1c086330af2 0x1e944db839f03ed 0x1cc20fbc5870f5a)) (q (w 0x17437cc7531186 0x6dc0af81f713f2 0xa1c17082010366 0x178432382e3053a) (w 0x1984311837f0c1a 0x198c2ce80e516aa 0x19042fb84d5136a 0x120c0038785059e)))))) (q (q (w 0x29ca0fbc2490206 0x10fc5d085c70486 0x161c1ef846909f2 0xb841008b9a85c7) (w 0x143c1718635050e 0x924323860303ee 0x1984311837f0c1a 0x198c2ce80e516aa)) (w 0x19042fb84d5136a 0x120c0038785059e 0xe58206 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2069013773146144235895011143811096),(2,220453289377796),(3,123703179010133),(4,8117549285463603519621),(7,453132301362529157024077037655),(9,257522661221307960915172458512),(12,544758906216522944908151144581),(13,7932924201697455186054),(15,9372085517261118357529),(16,108313439412265),(17,7231862353554964619397),(20,47832446869511),(21,1842029427568443410),(22,309516445619082013302814031876),(25,7674638256168252833927),(26,5755942663878540451868),(29,1035913684323213340),(30,15436669071),(31,42373970151126170817317549511334543533),(32,77077581330131985739735080),(33,302088200883787143912926838834),(37,309511306356219118164832944153),(41,15089819488502061203481),(42,218254735982601),(47,631423777755140872551546732710),(48,7969700589106730516625),(49,84122438541352),(50,9408852905719288570009),(51,79723788017704),(52,84121834528808),(53,84122371432488),(54,4685936918815997894663),(55,648593671881523241),(56,4219251277218374272736782174945321),(62,69827377422381),(63,108313439338637),(64,66527433515093),(65,4686017986907825692697),(66,1035913684323213397),(68,16979255381),(69,69520577224711166858862737),(70,77078282306412835560415436),(73,463925193283657753),(76,16949685348168987848750992179461242886),(78,572025328839942191),(79,16979533911),(80,5131989435056727867317190730629267),(82,37782510959200007860224032),(84,126459139006569),(86,38387859321709717184815129),(88,1035913686403563605),(90,8486502191234995904659),(93,123708011634845),(100,4685941425712012795929),(105,1026904286045216792),(106,212944427136656475319624056836),(107,3173083187703512612868),(111,8523368657784918974599),(113,999917328065290387),(114,5172539372081676308293576995242028),(115,100065759912069),(116,314474553374961569013124489260),(117,139102516093015),(123,16711688345),(124,69521167552040125416415272),(129,77077286096607278927437872),(133,9150598488138068787264),(134,3837170492802037260324),(135,8301994206005082398760),(136,33539064520726),(137,16980385985),(141,69827377242141),(143,51131653275677),(144,1139534415481471191),(145,1278037),(146,623988277988792413892524613776),(151,255041944627725441412058374148),(154,980468157966578024442530897949),(155,1035933475532513344),(162,990910679573184716),(167,106115489833105),(168,123705863938064),(169,1013416031782412328),(170,7674714813513627435144),(173,1148557009174118615),(177,3837377666631099293704),(180,53331481591837),(183,69825297080375),(185,125905692565544),(186,125905155432488),(187,9298172429176966397977),(188,9408875429215990374553),(189,125357010493572),(197,4685941425712012869679),(199,495453140528062471),(201,1463717709329129476),(202,309521885748574968614087933996),(203,100617059360808),(204,127005338427432),(205,9408708772935536533544),(206,127005875298344),(207,9408852906269715611783),(209,8560329705974398378119),(210,3800452665383131381785),(211,9408947489556995211447),(212,1139537163924217958),(213,4686036001853272301576),(214,1144040757646008425),(221,68010194893611054184792209),(222,792724804889280552),(223,1044931881714614312),(224,1013430876934693071),(225,1044926384022028328),(226,1044931881714384936),(227,1044931881580167208),(231,220455974060076),(240,572025878662881305),(241,468429891147636781),(242,1148544363044741160),(243,4685941423515808424004),(244,1139534415212847257),(245,53882311630898),(247,77077544423133589126742080),(248,554003234286264407),(250,468418346275315737),(252,1148545463832027319),(257,8389361723),(259,563000536124137532),(260,468430990793498671),(261,8302034751048126046365),(262,1148555909259911376),(263,69521204589672050697101465),(264,1135033558257049705),(265,69827377619015),(267,797206957395509303),(268,572025876515315741),(269,140204712927447),(270,16040190086),(271,74357719601440902302318798),(276,4685864854623414050840),(281,106114751782952),(282,74357461090248864230309928),(283,30226466282644251840389124),(284,1139537714687410369),(285,232759024621528839717965201412),(286,106114751766568),(287,11879686184),(288,563003285842878496),(290,7674624745370176069774),(291,12953460776),(292,140201960611880),(294,1035911485299957784),(298,571990141984759834),(299,3691298835),(301,824257148368265256),(303,571992890830880815),(309,9408911456361258533036),(310,572010484829167671),(316,104465886920854),(318,124807321936022),(320,69827377741886),(324,69827377635407),(325,1148486081411981376),(327,970576426671532297112518983686),(329,631425590664173867841575133224),(330,1026926276277772352),(331,8302016736649616670880),(332,9335083949321524772904),(333,1148557008301646017),(336,68726725025851),(337,3837377666082014568477),(342,292758717542432797),(343,137997098647612),(345,631416523388494332407526645801),(348,88859811125191751070040070),(349,106115557081245),(350,139103523578070),(351,2555858464184223903071264458350610),(353,9372085506265264292013),(356,8781713125361339580448),(357,97926828761958441661038596),(371,106115690905654),(372,4648863265240792809516),(373,4990022472863264538348699038982152),(374,140200686117036),(375,3099219652964190969862),(379,20605082700700523173366729055209447470),(380,122610378350624),(381,1144019321397625006),(391,76473634758004904937398422),(395,8302007728899263537305),(396,74357461333504272507281448),(401,21104030004188359786763105756271460396),(403,1148545463832289495),(405,68725986992187),(407,1044961021927202980),(408,8043753310768690602117),(409,77078097834468498770403518),(411,5903665245701146320937),(412,4464607518428148318249),(414,11602063208964857975671800951727438177526618636332),(418,51682885427207),(420,572025879065714767),(421,9076811516241478590662),(424,345768926272266639111528692324196594950279),(428,55528558764040),(429,8412435941728367149110),(430,4685909891718528172057),(432,4685936917166730780727),(441,12839492374438441811996),(443,224306412503116),(444,76170628670472686065541273),(445,631406847849362325410199158806),(450,139103456428220),(455,609136020865042665324292497545),(459,1044961022799651021),(461,1842042070945308704),(462,1108012517295775942),(463,14228693133),(464,1135037413527888044),(468,309521583627854575343157706784),(469,3837170487853496639494),(470,6752080345311889596503),(471,4686022491057880162372),(472,26296276646654005882429458),(474,1135007172124975158),(475,70126220505421030774784055),(476,129756265242800),(482,1148544913002471464),(483,1148541614467260563),(484,9076798001594171441305),(485,572010483352526873),(493,4612104899927413997584),(496,123709689569425),(498,572025878663061551),(503,2576175541247390011945037823909934),(505,215426956307194586132662861828),(506,14351972260597132320786),(508,120411020501149),(510,68726725287965),(511,123709420413013),(512,9076816011044274528403),(514,14363033724),(518,69219305198682468769243342),(520,125351238230057),(521,1139527817807642820),(522,65289853135174709732483113),(525,572025879132741702),(526,17531453724441157293981700),(528,563016480653418504),(529,9408708772937080184977),(530,67625804152854),(532,309514329408709981878199107625),(533,36573806455463422848213017),(534,140201960611945),(536,8486470664936548933766),(537,1148541614467022911),(540,16711868629),(542,468427693265363014),(544,631424381922875744841203294249),(549,1139534415010627648),(550,8412679184492260171830),(552,2535558723118049027826894822907920),(553,2515258979331053215718157349814300),(554,5172623584950860120832261738430488),(555,544961945942671367),(556,29017651143494064922656795),(557,14757823148216879308818),(558,309513120224685471118810726404),(561,1148557008771539127),(562,122608030015634),(563,172884047539392097623016305914534984974380),(567,468430991934496847),(568,544979540074897433),(569,57177356419077),(573,1148541614467022909),(575,85768417058849),(578,57177826205701),(581,122408425141372623522463769),(582,544974042382540825),(583,4686035999657739141205),(585,9335160511064878801074),(586,9408852904619844051097),(587,69827176095791),(588,140203236245628),(590,572025876515315753),(591,1148557007630295197),(592,1013427027905290373),(595,139103322087612),(596,1148544913942167745),(598,53332622712849),(601,207993573673852650741641183250),(602,4612077863484497666073),(603,1013428677709635731),(613,119989651124386389173518340),(614,4649007398023202455628),(622,38385793034159237124734982),(623,70125630461850188782829608),(630,311998672521564486079806242841),(634,1148544913942257870),(637,631425288691045456954275774638),(642,125908041441320),(644,213861857525859),(646,468410098126192657),(648,1148557008301695191),(650,983142),(651,563007134804754477),(652,35736879603729),(653,117655865196629),(656,71334445664062866655125668),(657,4685932413567103057924),(660,38388006931717495716503634),(661,79169199546393),(662,69827377741871),(665,100064081485846),(668,468430990793383983),(669,4685793755843635482531519875842089),(670,139102919336093),(672,1044962121573064870),(673,2535553769544134258031175299039256),(674,495452590638030889),(677,2555883222683184024679523463405572),(678,20771215915286340538450540155227045912),(679,56631627382825),(681,1148536110801657910),(685,110016861721362977041907756),(688,128108608659496),(689,463918594938707993),(690,15638257704),(691,1108012517094187048),(693,15638241320),(694,55528491655193),(695,16712015912),(696,139102986444973),(701,2109618215805171263175116624281616),(703,8301994206003068969000),(706,563005484933161025),(708,562996687296536635),(709,9335097462319832473640),(710,1013416031648350361),(711,69827377856541),(715,8486326488717590757400),(722,436899197473005597),(726,572025878998425655),(728,1139516819134160936),(729,1819524076835168311),(730,468396903785332743),(731,752189108969865271),(732,1819489987746668576),(733,544992182982221831),(734,123314270987379752888311884),(748,1148548762098712766),(757,1144053407936053374),(758,1148554809546907861),(759,1148544910854660136),(760,609138438975003871652071530521),(764,628943363725050130487401717800),(768,1148557008100319445),(770,1139530566318129309),(771,121504423968819),(772,77077212323132438330400809),(773,16711876648),(776,4612122915423689965597),(777,37782326446697984313835524),(780,3837386676580475330592),(781,563017030140936269),(787,1040449723704950919),(789,37782953708079925550268453),(791,32989040222253),(792,257522661627163351583650103300),(795,77077507516134643631399065),(796,609133602643964089856338354214),(797,4058752127206357917737),(798,26296756221464227015237650),(799,631416523388494323061677809705),(800,1148557008301646014),(802,8117490733720444018833),(804,140203236565127),(809,4686036000755103023164),(811,68722832547881),(815,4095636603756207259692),(817,140203706269886),(818,257519638832971950796847783975),(819,31131979925111421794402308),(820,213856219611140),(821,391858252256043033),(822,26373988358),(823,129757876101316),(824,218254266122244),(825,463918594066292761),(826,213858904293420),(827,222652312633348),(828,972878135094739076),(829,224851335888900),(830,1148486080472203292),(831,557140121031331022552951160860),(832,27447730182),(833,75323526398020),(834,1148486080472457270),(835,3252501),(836,25691813736845591783464964),(837,3350805),(838,68010268644509068275753008),(839,468422194566078471),(840,3320765255823988736044),(841,15089679859869974413318),(842,3219739),(848,3318049),(850,14499703846867797639208),(851,3252517),(852,292768064666525737),(853,68727731879981),(855,3252519),(856,9372085506265733644373),(857,15053106167432971141196),(858,53332488495121),(859,216057927548972),(860,213861052039244),(861,217707194990636),(862,216060075294796),(863,222105241501740),(864,224854020571180),(865,2361444477154332344336),(867,1010196854678518975968399687712),(868,3285297),(870,3350833),(871,4464575992126815543303),(872,37479061866046405634015260),(873,3187007),(876,5841574154027142235941699756163081),(877,68010268631013108907999256),(878,1040437629076996246),(880,3252549),(881,3318085),(884,3318087),(886,1148544363044741225),(887,222657145061452),(888,217709342736460),(889,14647120165776485146642),(890,8191327264454791602311),(891,218259904036963),(892,68010268662567449263603736),(893,3318097),(894,1013430876934242449),(896,47832917008403),(897,1139528365683712054),(898,7896161332229927927872),(899,76775054691295452928295118),(902,1278104),(903,192965498683396),(904,105565935550637),(905,123705863938112),(906,69218973125751846554542140),(907,67076786675731),(908,468429891147628585),(909,140202833862860),(916,138548934615101),(919,1040457421293019176),(922,8781695140107338227888),(923,1148518521837371432),(925,1787976884513071108),(935,1139533859148005463),(938,123709286195287),(943,7896161326732369723446),(947,1148555359906357420),(955,557140120994437534405532057628),(958,1044941227563221032),(969,68723839221796),(970,3837386691975114801231),(971,139103724937380),(972,572014334193311791),(973,51133398310982),(974,57180846399558),(975,32946770778245046251143196),(976,97926828761958442332684358),(977,1148541614534811808),(984,47830903496711),(992,1148541614803247264),(998,1139494276729454679),(1004,38388006891177951707627582),(1012,65289853135170859092639781),(1019,9372063008604333727829),(1021,56631157776466),(1022,387356301359243270),(1023,1148557005885464733),(1025,2576175536109455283082613892792364),(1026,140203236532443),(1027,9408884431467107180720),(1028,56631157776406),(1029,38385719310238285677346822),(1031,127008962355240),(1032,139102919524565),(1033,8117549265122436939909),(1034,51682885394454),(1035,26642915334),(1036,4161200150),(1037,563003285842657312),(1038,1148544913673560104),(1039,1035951067718557792),(1040,140204712886460),(1041,140204712960220),(1042,126457864577158),(1043,69826370822199),(1044,106113677860960),(1045,66498890031568349148184617),(1046,9334597494033328283689),(1047,2361467000100808409132),(1048,123709823836373),(1049,1013427027301343385),(1050,1148541614467752086),(1051,2875675),(1052,106113677860892),(1053,88521223381056),(1054,4026982436),(1055,2039910),(1056,139103590645948),(1057,1013430327111753888),(1058,25389729855890675002966039),(1060,123709488275613),(1061,35737349390365),(1062,16980295892),(1063,3099332257799154663448),(1064,1139529467276443805),(1065,48854727042712331440346837525450653700),(1066,74357498019799896817729576),(1067,7969952775289411436585),(1068,9408807857626910089256),(1069,563009333156831302),(1070,140200551833772),(1071,17114800168),(1072,725165861937872960),(1073,88520954478620),(1074,8301994186211859808392),(1075,544991085953859592),(1076,69825498669118),(1078,129757876101284),(1079,1107986124788383795),(1081,17114800344),(1082,8707908163813707718696),(1083,981903480318476494),(1084,68727664648261),(1085,118207768879236),(1086,972883632921452680),(1087,84122774044758),(1088,100615582834820),(1090,68727664812061),(1091,8449631224934608576665),(1092,117106310848599),(1093,69827377725500),(1094,571992890495336480),(1095,571992890495352870),(1096,4649079455616703496238),(1097,572025878998425662),(1098,38084963802053049397657676),(1099,38387195238940657437827113),(1100,1148557009711120606),(1101,3837215527698396610568),(1102,563005484933021737),(1105,572010484829143110),(1106,4161200166),(1107,139100905914525),(1108,139103053660317),(1109,1044962122311065775),(1110,309517955854104914440478900265),(1111,100617327853740),(1112,51682885673030),(1113,69823350890534),(1114,13503588675189469831246),(1116,106115154313373),(1117,436884902009708561),(1118,1139516820878991505),(1119,1026926273861558336),(1120,9372080965826292457557),(1121,1013431975707943069),(1122,9408974512256620175567),(1123,468429892758446116),(1124,68725986926624),(1125,140204578291884),(1126,68723839205408),(1127,127008962699471),(1128,1842020079102066713),(1129,631417430045465645774994333737),(1130,83015275585544),(1131,3763590684288678625305),(1132,55531511914578),(1134,69827377856604),(1135,572025878663045185),(1136,2140029502323630850052),(1137,139101174423712),(1139,1121531562515243221),(1140,990910679572848773),(1141,38388006918200099294650412),(1142,1819524072808456224),(1144,47832447131655),(1145,16711983287),(1147,463901000940683289),(1148,13503588686185123004494),(1149,9224480046622017282195),(1150,77077507516135194125549774),(1151,38387379737914290452594750),(1152,21442624430087),(1153,68725651431484),(1155,1148541614467678398),(1156,1139538264443338916),(1157,71333560125763489279221905),(1158,20106662774517447867734071207283277828),(1159,4990022472863264538348699643019289),(1160,53332018872397),(1161,70126220757660545743331415),(1162,8523409190731657134287),(1163,30238717452295),(1164,8560320643241886785601),(1165,38387896237737305700835372),(1166,3691298838),(1167,123709353599129),(1168,1139537714687484116),(1169,1040457422299242536),(1170,22542136057878),(1171,314474552747722727613100892230),(1172,1013428677710028960),(1173,1031445275444158597),(1174,55528088977433),(1177,7674552683927042113669),(1179,123709488275616),(1180,534838459649020275948580544521),(1181,59927746158624),(1182,123155503390753),(1183,999917329071923353),(1184,38083524775852071021019158),(1185,12818243606),(1186,864776898751234109),(1187,9408839394920943370390),(1190,140202699579488),(1191,123314012683421475182051360),(1192,118761685950660),(1193,292766964349378585),(1194,626465669999509023613478510653),(1196,4058752127208035762198),(1197,37781182613454676386004996),(1198,71335183677961896652873934),(1199,2576123542324171619412141500735506),(1200,2040039),(1201,106115691372716),(1202,68723839262756),(1203,544961945942655001),(1204,35738289020960),(1205,126454307012633),(1207,68009198616287243846205468),(1210,468430992404308006),(1211,1842029428440997968),(1212,9408884439714383716527),(1213,9076811514592278274198),(1215,1013428677844263072),(1216,105009132511287),(1217,8523219990610918957096),(1219,468430991934283783),(1220,968391028611686550),(1222,1031448024223228109),(1223,139105000005820),(1224,56630687973398),(1225,140204511650014),(1226,55529364185129),(1227,1040457422433992870),(1228,468427692124217361),(1229,309514329445693545866456268824),(1230,495453140528324646),(1231,1639378990081204265),(1232,572025876515356719),(1233,56631627538470),(1234,1148553160883183793),(1235,139103322169557),(1236,127008962617540),(1237,138551150108828),(1238,1148522370866470952),(1239,8302025744948584366240),(1240,8265109719557211693089),(1241,69827377872958),(1242,1148553159809417388),(1244,16712007863),(1245,62871263855890825760309384),(1246,2398351474449486757892),(1247,1787976885586771972),(1248,77077323008157111104757920),(1249,1144039658134380649),(1250,15301812329),(1251,1026920778719633462),(1252,38388006895683750626705463),(1253,1148541614803321039),(1254,1139540462392541341),(1255,1148524019664150688),(1256,1277977),(1257,4612172464368527310884),(1258,31131979875570177766735876),(1260,1787959290313760772),(1261,869291495843684413),(1262,1148541614467506348),(1263,4685972947612547407904),(1264,1148524019664003225),(1265,77077211823232327721869353),(1266,34088551653395),(1267,3837314625581896466439),(1268,53332421550148),(1269,572010485097168925),(1270,572010485097603104),(1271,1148557008100319422),(1272,1148524018388901928),(1273,74357424381469331945603206),(1274,69823399006939383589814312),(1275,314474553005986137548154847276),(1277,391843407506776071),(1278,106113677893648),(1279,1148544913942167758),(1281,4648867771589467684908),(1282,3837386691972967055367),(1283,58337164770965571198763100),(1284,30225359324858747822686214),(1286,69827176046639),(1287,69825296998447),(1288,91883048187080092137390096),(1289,13503588675189469765710),(1290,9408875427566454497470),(1291,3542180230654153293840),(1292,869299194304897169),(1294,140204712845519),(1295,954848891298914397),(1296,436884902009765913),(1297,3837242560841032974372),(1298,3837386676580274069545),(1299,222852783928976735628062687248),(1300,98531291680774055686422596),(1301,968361891083649156),(1302,68725651152941),(1303,68725651284027),(1304,1837521980522930254),(1305,2662705),(1307,468430992672219143),(1308,8322211925),(1309,9408974506756511072358),(1310,486445391383175204),(1311,468430992672809039),(1312,121332028120386471392262094857),(1313,1031443076353794181),(1315,69825498677327),(1316,1148539965200146604),(1317,787368252881775604444546121774),(1318,37782510954677715259981856),(1319,69825297129531),(1320,3837377684776531107872),(1321,140203236507838),(1322,1139533865389334624),(1323,120960709206212),(1324,405366852517306374),(1326,136904298897591),(1327,572024229395554336),(1328,4685909879624235933721),(1329,572025876515348512),(1330,118209782268051),(1331,468427692124086289),(1332,247720521641435143),(1333,8523395679932775022742),(1334,1148555359436914878),(1336,53332622827552),(1337,116561118691392),(1338,12953534641),(1339,105559626096665),(1340,1013431426824708302),(1341,8302025743848334164063),(1342,468427692258238472),(1343,2109618216107587199033608698953798),(1344,136903493345433),(1345,136904298405928),(1347,4021840617514677665836),(1349,3320796782121629925382),(1350,65289853135172510507565097),(1351,1819489987478298665),(1353,869298094457880751),(1355,70126220505419381507285014),(1356,3173159765939943784452),(1357,314465183056012789434441646124),(1358,9335115471767049961629),(1359,19647184611749197334495236),(1360,1148553159809441964),(1361,74357719596934553157623974),(1362,105563585945664),(1363,53327991848977),(1364,116004651442244),(1365,436884902144081945),(1366,1031444175731146949),(1367,140203236548798),(1368,1026939476592181380),(1369,1736729),(1370,1135012122142802076),(1371,106115624206369),(1372,727940178971566247381821734952),(1373,292768064666279959),(1375,1824027674583752780),(1376,1783495277937418316),(1377,70126220825214540153864254),(1379,53332018831392),(1380,1002842053219675251196144762956),(1381,563003286043754525),(1382,38386715538020300755378208),(1383,574474001885821943895133003831),(1384,76775202269732942950096981),(1386,69827377872990),(1388,140204712829133),(1389,468427692862636064),(1390,563007134804754509),(1391,954831848667357249),(1393,109406776229896),(1394,3837386691975785865248),(1395,463906499438460975),(1396,53332421566486),(1397,2089231806845254059076751080964100),(1398,387356301359243288),(1399,4685860351023786680344),(1400,1148544913673674942),(1401,42374132388109497791028127430919815206),(1402,68727664902209),(1404,123709890928846),(1405,119859250946199),(1406,16711868569),(1407,1148557009710751933),(1408,4021840609816753848364),(1409,53332622385169),(1410,139103322169428),(1411,562985691710414889),(1412,37780961189472647168278532),(1413,860287595594170409),(1414,136904298651801),(1415,56628540153878),(1416,139105000005852),(1417,140203236270257),(1418,1139528367697559616),(1420,563007134804746325),(1421,1837521980321570894),(1422,1837518131426869265),(1423,869299193499558033),(1424,68727664427053),(1425,53332153065504),(1426,255041945365604211559493582852),(1427,563003286044237856),(1428,118757994471559),(1429,68727664697389),(1430,55313042283380487756718167),(1431,4685941425715100115014),(1433,56631157776469),(1434,3542180230654153236496),(1435,17114800357),(1436,116556353568855),(1437,68723839180832),(1439,1842020078028251140),(1440,28413077566733106960080900),(1441,468429893161099300),(1443,9224480049372071608498),(1444,47284704755767),(1445,17282032966409830625524029471575834628),(1446,136896043286552),(1447,1013431976714281105),(1449,572025879132758024),(1450,140202833731774),(1451,1071984269294420144),(1452,1139540462862344349),(1453,68725651046429),(1454,4464575992130372788265),(1455,314474552969038610054706028588),(1456,9076770979996205965462),(1457,140203706245335),(1458,118761551708365),(1459,9408879927867479834831),(1460,12483698728),(1461,240188780698889944900128882694),(1463,9076798002144061571207),(1464,1315106069726691365),(1465,490949537008263176),(1467,572025879065534511),(1468,4686035998007800373303),(1469,69218973125751843936763954),(1470,247607655226182268162763169796),(1471,1139528917520195737),(1474,4161200135),(1475,972861642218971176),(1478,8302007728900203028615),(1479,972865490711134217),(1480,571992890830938160),(1481,1148524020133920928),(1482,65289853135181856356442153),(1483,571992890495352854),(1484,1040432131048800296),(1486,1148524020133732499),(1487,1139547610292166869),(1488,1117020816129425449),(1490,14647165200672710238212),(1491,1787985682753593353),(1494,122602459422802),(1495,1148524020133838998),(1499,1121523864859762841),(1500,8781713156154913759408),(1501,68723839320096),(1503,255035295166724126634533765124),(1508,71939646596776409689276550),(1511,38386715538020300621275180),(1512,1121531562716569813),(1513,727940178971584252433408524294),(1515,79171347292193),(1517,27448221702),(1522,309521885564076002679063724038),(1523,69827377766429),(1524,68727664771117),(1526,140204511649982),(1527,14610091554244800135209),(1528,68725651161133),(1529,116011228913830),(1530,121504558719036),(1532,139102986444974),(1533,9335043399330678702237),(1535,140204712976574),(1537,27204004159657838140555282),(1540,140200484135007),(1541,572025878663061566),(1543,631423777755100336306609701014),(1544,1013416031782568089),(1545,572025879535558743),(1546,9076798001593970114583),(1549,1035927977974374454),(1550,7121298999746992775313),(1561,116561924366501),(1562,1139538264174731440),(1563,1013431976445812881),(1564,139101979811997),(1566,544994935452770340),(1571,56631627276329),(1574,3837386660635610390535),(1575,463901001544704022),(1577,69825095983126),(1580,139103053717710),(1583,56630687506451),(1588,60480052568151),(1591,1148541614467260561),(1592,88520953921552),(1593,10846928735012546469897),(1596,47832447107091),(1599,1013427027099984008),(1600,68725986533393),(1602,139652338819167),(1603,85771571437601),(1605,1013431975707672733),(1606,53332421533776),(1608,38386900045993434027507756),(1610,76473044561290229835415580),(1611,30829305680793252013326340),(1612,468430992672366599),(1613,572013781887410217),(1616,17531416839961858464342022),(1618,563003286044024861),(1619,463926292795285545),(1623,14228357145),(1626,29017651170518961356374044),(1629,69824827506767),(1630,83568722632727),(1632,69823350890518),(1633,1783478785128718412),(1635,139102986289309),(1637,47832917008409),(1638,117661570228361),(1639,140203236565158),(1642,56629010030633),(1643,1130507972356915350),(1646,4827785482278566801817606686490711),(1650,51682885427219),(1653,8302034749398522790045),(1656,27203708975713965157310508),(1657,468429893160902701),(1658,224854490456110),(1660,3800258986957171122180),(1661,436884902143983641),(1662,4685909879624235933725),(1664,468400752277356569),(1667,572010484829167670),(1668,3099179118368118587396),(1669,69827377856572),(1670,495453140528382039),(1671,572010485164728400),(1672,56631157776435),(1673,55529364144169),(1675,31131979925114721940111385),(1677,8389091364),(1678,572024229798355023),(1680,69825901322327),(1682,468427692728123400),(1683,69826370871355),(1684,468418346275381273),(1686,38387933077173461364097068),(1688,8389492795),(1690,563003284097843225),(1693,30829748429675369062522886),(1694,1819524072808636460),(1697,9408911461860494532791),(1702,554003234286264358),(1708,25389656046391433957097478),(1710,123616465476733266517180420),(1712,563005485268770881),(1714,572025877991931983),(1716,68725584339004),(1719,123709890871453),(1721,1148555358832697527),(1722,106113677393948),(1725,47834259185671),(1726,436884900734509078),(1728,9408870893176205656088),(1729,869283249036984348),(1730,83020040822866),(1732,1245269),(1736,1819489987813892140),(1738,15053115172981817532478),(1740,3837386691973973835783),(1741,140203236565190),(1742,69827377356839),(1743,237713202851774116047855476780),(1745,69825297096763),(1746,100616052645952),(1749,105563317510208),(1750,37782363340203724858834988),(1753,9335092953769517047965),(1754,243207575561093124),(1760,468427692728418312),(1762,309512818435961461019788066862),(1764,55529699688493),(1768,68726725247041),(1769,68725651243044),(1776,222105711386670),(1788,423386197420032007),(1789,69822679736361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2504911 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfc3c783df0d19 0x1354330860d0c46 0x1e145aa85f70c82 0x14c36d41f7859e) (w 0x13fc391843f025a 0x11a4243857909f2 0xf7c1c086350c66 0xa1e30487be80a7)) (q (w 0xa7414382430625 0x1674306824900a6 0x1984311837f0cc6 0x13542fb89b516aa) (w 0x2c2029c0070f0a 0x15143df80651186 0x198c2ce85910492 0x17dc330862306fe))) (q (q (w 0x2d54003878509aa 0x19043c780b180a6 0x1c07281f70f0a 0x26d2072c2cf0206) (w 0x1e140fbc5f709aa 0x1c21680e503b2 0x19f2072c2cf0206 0xaac3c3830b0272)) (q (w 0x40e04080e5060e 0x1dfc3c08aff034d 0x69e2fb878f17fe 0x27540d9826515e5) (w 0x11e405580bf0656 0xa1e08187808367 0x294c12481b30f15 0x40c0d385f70f0e)))) (q (q (q (w 0xb8645c87648367 0x13bc09680bd0efe 0xa1c3c384b908f2 0x40e08181a70366) (w 0x2ffc0d3ccd50f15 0x30c60741b38f1e 0x289413b85910676 0x9de2fb81870c76)) (q (w 0x28ea143c2ab060d 0x92213bc9ef04ee 0xcac34441b38366 0x1e1c24282e3914a) (w 0x39408181b30492 0x2fc17187868207 0x1dfc24f847e885b 0x39418587870f1e))) (q (q (w 0x1ecc17887c28907 0x191c1738780893f 0x120e081848309ff 0x13fa2a2c04f1515) (w 0x40c0728483050e 0x164431d878a8907 0x1874124815b1326 0x1364302847e8bc3)) (q (w 0x2c2a2f0ca1d0bc2 0x1e3a302cccf0c92 0xa742f0863b8556 0x120c072830b060e) (w 0x69c12445e18f0e 0x167444c878e834f 0x1fb20d3c5f7034e 0x321c2b8812d066e))))) (q (q (q (q (w 0xf8c1cc839509e2 0x26942c385c3079a 0x1e2c30281ef05da 0x92413485f719aa) (w 0x136c26c865b06fe 0x10b40d3c1a70972 0x120c124810301ca 0x2043c287870bc2)) (q (w 0x39415383068207 0x20434241ef8206 0x11e415a8dd2866f 0x1e1c1248161066e) (w 0xbb43c043958206 0x1e140d381b28733 0x93c32b41a78102 0xe645f6878a8367))) (q (q (w 0x17343068271030e 0x3940d3847917d2 0x9240f7810303b2 0xc1a081c787072a) (w 0x1e1408180e508f6 0x7be07282870102 0x14444c9817914e5 0x5e626a861d0536)) (q (w 0x19626a80650eed 0x2f403280b70df1 0x9c626a890716aa 0x40c04081ef0f0a) (w 0x19431b867e850f 0xa6e26a843f06f2 0xbb4179824312dd 0x5e414d8dab05e2)))) (q (q (q (w 0xde4032808c8537 0x19626a8993087e 0xbc458982f312dd 0x2f414d806514e6) (w 0x7bc3c0408d82f2 0xa1c32382e70537 0x9dc0ec80b0850f 0x2043c284d503ee)) (q (w 0x19453941f78492 0xfa032c179017a 0xa6c1768b1305e6 0x7dc3c5859d100a) (w 0x1e14143826911a6 0x924040810303de 0x396124855d01ca 0x208a081c1f90f01))) (q (q (w 0xdaa0bcc9ef05f2 0xe3454381b1067e 0xa8451785891a36 0x6c61558d69044e) (w 0x65440b85c91931 0x89c11181b10d76 0xc1436341b18556 0x19d4360871d0ab6)) (q (w 0x6d20f7c479145e 0x205c2cb89d5008e 0x156c05b80bf04ca 0x1aec33a86c30e3a) (w 0x39451680ab017a 0x11e23c82490406 0x2dc31a8d4d0b2d 0x99451141f788f2)))))) (q (q (q (q (q (w 0x14d429c85cf0816 0x7e60ff81fb08f2 0x1d143ba8c1d0f7d 0x8940fb829d03f2) (w 0x1dfc02381fb03fe 0x92405e80e50442 0x35840f7404789fe 0x1e1c0f7c2270446)) (q (w 0x7de0728249066e 0x7e62838b5d0ba9 0x7e42cb41ff8f5e 0x2dc316826103fe) (w 0x11c0b389d31ba6 0x1e1c23c8249017a 0x2043c281f70aa6 0x1e3a023c2490aba))) (q (q (w 0x3354167830302f2 0x5e63c5824901ca 0x5e412484110f15 0x5e602387870a36) (w 0x11c1458c470f15 0x280a0bcc1790492 0xcac17181fd0852 0x7de23c8a2d017e)) (q (w 0x1e1c12480e50c8e 0x11e376804702f2 0x1aa42c183050591 0x2d8c16784b906fe) (w 0x88450e8bff02b6 0x11c072878f0b3a 0x2043c28249066e 0x69c167849882b7)))) (q (q (q (w 0x1e1c19b804702b6 0x188c4d4837e82b7 0xdfc1e6873482f3 0x69e25c84d909d6) (w 0x5e41bf85811771 0x25e453686231196 0x157c46781a70efe 0x884023859d08f2)) (q (w 0x40c302417981ca 0x56c0f7878502f2 0x157c040824901ca 0x2c643c44047808e) (w 0x191c0fb804702b6 0x11e0ad80e50492 0xaac44e84090e31 0x157402387868207))) (q (q (w 0x1e3c10d80478492 0x56e02380070f0a 0x7442ce8805007d 0x3940d887ae807f) (w 0x2d3a0bcc24902b6 0x6c43a287751ade 0x8b411086030882 0x92402384d501ca)) (q (w 0x5e44ee815b017a 0x40c0ad4179808e 0x1e220bcc1790492 0x157c124815b0206) (w 0x15740bc8047064e 0xacc3a241798492 0x13541248c6f087e 0xcfc6d68af2834f))))) (q (q (q (q (w 0x278c16782d105fe 0x88c3ae818711a6 0x6c626a85f7044e 0x56c0d8842b0f15) (w 0x9241168179034e 0x2bd20d3c04701ca 0xdfc1ef85c30ae6 0x232c10a8547069e)) (q (w 0xfc33185df0c1a 0x69c2ce88051326 0x17dc072815b0442 0x5e4134804709aa) (w 0x11c1ff82490aba 0x1e14046827082f3 0x2360238179000e 0x135412482b30f15))) (q (q (w 0x69e02380070f0a 0x322c46982cf120d 0x23426a87130f16 0x1c0bc87850492) (w 0x236402941b1808e 0x18e424381d9059e 0x1d2c524818711a6 0x17dc0ad87530eba)) (q (w 0x2340d3843f09aa 0x1c0bc87850492 0x2c2029c1b1008e 0x234c47b82cf03b6) (w 0x5e43c2815b01ca 0x1e2c1248047000e 0x2922029c08d00a6 0x167433182f1007e)))) (q (q (q (w 0x394110806509aa 0x11c00381790f0a 0xfc2ae8052807f 0x12a01fc7830492) (w 0x30c4a140478446 0xfdc2fb8a15085e 0x213c4b2404b807e 0xd8c46a894680a7)) (q (w 0x16452040658676 0x2c637187a0811b 0x1dfa072c43b041d 0x7f4464869105a2) (w 0x233459d83091036 0x24cc5eb415b8556 0xe943c7815b08fe 0x209406d8357001a))) (q (q (w 0xf242178b6f007a 0xfc1fb85f70876 0x1d8449e83a882f3 0x18040bc87510eba) (w 0x120405241a7807e 0x1e1a052c2b1194a 0x2320d3c781034e 0x6c61e782eb0146)) (q (w 0xc3441e81db1b21 0x28c33b8de11556 0x245c12780b315ce 0x7be09f87f30f66) (w 0x34c42898a6708a1 0xba427688c91a36 0x7f459d87af1836 0x7de09f88cd1a6a))))))) (q (q (q (q (q (q (w 0x364405189170ced 0x34d459d81f70166 0x1e1c323813f03de 0x69e0d3803f0c02) (w 0x7be3c78601007d 0x1d320fbc05914f9 0x71a0fcc03f127e 0x4e4052417582ea)) (q (w 0x147c0f681be814b 0x2d1c12e81d702e6 0xd4c2d58659001a 0x30c0be84350a7e) (w 0xfdc2fb8819114a 0xb3c285803f1246 0xb3c0be805e838f 0x10d40618819123a))) (q (q (w 0xfdc2fb85a9069e 0x32d46e2405f807e 0x7fe02a836a83db 0x1e02107c45309e5) (w 0x27f404541a7834e 0x27843a681f70e7a 0x4a2045c33b048e 0x2bec03dc4af00f6)) (q (w 0x198c31185a306fe 0x30c40c82cf0cc2 0xb043bf808b086a 0x2a840e9803f07ee) (w 0x10ec386408b8bee 0xfc045877f0096 0x2f22025c1a70f0e 0x2474167817d0bb2)))) (q (q (q (w 0x37c21780c304e6 0xfc1fb85f70876 0x6c2045c05f049e 0xc340ad8b3b05aa) (w 0x1e0409f82ab1a6a 0x1e3c3bf808b0e9a 0x167430083f70bee 0x1e1c01f83c50aca)) (q (w 0x294001404b8096 0x2472001c75312ca 0xaec485408b93b2 0xf9c12680af0076) (w 0x147c19785a3110e 0x16040b985050b7e 0x91c01f85490152 0xee2fb8aa103a2))) (q (q (w 0x2712094c04b034e 0x10bc06d800d1246 0xfdc2fb843b01be 0x76c00141a7807e) (w 0xe3a88965119a 0x12c323855709d9 0x2cc2ab8b7c83a3 0x259446681db1a6a)) (q (w 0x69c49e800303a2 0xfc1e285270806 0x69e025812903de 0x71c0cc84fb14d9) (w 0x1ef4667850b119e 0x15240d387a50aae 0xfc09483c50096 0x12b4228404b8f0e))))) (q (q (q (q (w 0x105c0d8878b099a 0xfc1fb85f70c8e 0x2cec186830903fa 0x1d3446482ab1036) (w 0x24fc49e803f127e 0x4a602581ef007e 0x35cc15b8481055d 0x666134875308aa)) (q (w 0x69e0e58a871a61 0x2a8417882c10625 0x2bc3c08765048e 0x17dc0f781290332) (w 0x1e1c01f804b127e 0x6662c088748253 0x1d343c38d350f01 0x14fc2ec82cf0f1e))) (q (q (w 0x16742b283c5033a 0x24fc30085f70252 0x4da094c04b007e 0x155c01d824d09da) (w 0x18043238211103e 0x12c134803f127e 0x34d43c3403b8252 0xa5406985d9059e)) (q (w 0x674667853f0f1e 0x152401d859d078a 0x24fc30085f70252 0x2ac201dc03f0096) (w 0x7cc388858d01ce 0x201c1dc856b0742 0x272c32e862516d2 0xfdc47e83330b46)))) (q (q (q (w 0xd2c21b88350c02 0x1594193404b8bee 0x1d4033808e81cf 0x2da4282815d1562) (w 0xbd442e82f1127e 0xf419989370096 0x17dc1a5819f104a 0x39c47e89cb094a)) (q (w 0xfc01d843707ee 0xf602e889a8077 0x31433b8d910b71 0xf44928a69044e) (w 0xf6059855d027e 0x21da025c1790f7d 0x12c02f8a6d0c46 0x1dfc31f8819059e))) (q (q (w 0x30c01d855d0c02 0x10ec1fb85f7085e 0x2e84403404b807e 0x2d8c43b406786ae) (w 0x90c033859d16ce 0x34521804b1542 0xf242178b6f01b6 0xfdc2fb86030876)) (q (w 0x3602025c03b007e 0x1d6c12b817d030e 0x259405289950966 0x6cc01f84030556) (w 0x12bc1c98a5680cf 0x22142c3874b0b86 0x17c5b1860d06fe 0x90c3ae859d1326)))))) (q (q (q (q (q (w 0x19c3a98aa10c12 0xfc2ae804b0ea2 0x12e0f7803b0bee 0x1234378802d1749) (w 0x232440d80a3079e 0x2494059890f00ca 0x100c2fb82ab027e 0xec2ae803f07ee)) (q (w 0x18243c5405f8f02 0xec2ae803b0efe 0x2794059802c80cb 0x15743bf87891032) (w 0x19452982cf0c0a 0x12e0f7804b0076 0x24fc0f7805f0e99 0x1ea02fc03f0096))) (q (q (w 0x74c3b281150582 0x2d401f874d015e 0x198c31185a306fe 0x2a841788d7314a6) (w 0xfc49f85f700be 0x1b92025c7870096 0x18043d9405f8d16 0x194219881880cb)) (q (w 0xfc02588350186 0xaac10587a480cb 0x290c3d68857076a 0x67c3a883c7001a) (w 0x19e314843707ee 0xf1c00684a1120d 0x12c21b83f7033e 0x19c0254075807e)))) (q (q (q (w 0x19601d8065007e 0x103a033c2cf00e9 0x19c3ae891515f2 0xfc025843707ee) (w 0x10dc032863f1032 0xfc02588350186 0x1402032c03b0aba 0x3d4238812d079a)) (q (w 0xec032806780ba 0xcec41a80c3086e 0xfc2fb804b0696 0x10dc01d806703f2) (w 0xd2c19d88350186 0xee025803f0bee 0xdfc3c78ad9007d 0x12e01d84db09b2))) (q (q (w 0x384072819d04f1 0x19e5568a5680cb 0x1d9407f833110f5 0x12e405284ad18e2) (w 0x10ec01d84d909b6 0xec26a8787007e 0xa03ac04b0f02 0x1d4c3ac893d0752)) (q (w 0x12c3bf840300ea 0xe01f803b09aa 0x24f43c38a7102b5 0x12e4001878101da) (w 0xe025803b09aa 0x321c03ac06b0209 0x21a03dc43b025a 0x21e0198091139e))))) (q (q (q (q (w 0x23e12389e10e99 0x1d94240807b09dd 0x12e401f808f0e9a 0x23e001804b0076) (w 0x21a048c94d0075 0xf8c12389fd00f2 0x2bc58187650e7a 0x12e40018091011e)) (q (w 0xec26d84d906fe 0x1d3421d840e8007 0x13641bf84af07ee 0x21e01f803b09b6) (w 0xc22047c5ef0861 0x194167808708fe 0xfc3c0874d0556 0x289a032c0030096))) (q (q (w 0x13c459381fd079e 0x24f4555830d1676 0xe0426a87810556 0x12c26d84d906fe) (w 0xec25c8b0301da 0xec26a878700ca 0x2744565845480cb 0x2444d6812d0576)) (q (w 0xf140478b930626 0x19442c82f1048e 0x17dc01f800304d2 0xe025803b0972) (w 0xfc1fb843b16c9 0xec26d84d906fe 0xb43c440658e9a 0x28c23480670096)))) (q (q (q (w 0xfc49280b309de 0xec26c84db0972 0x12e001855d00ca 0x12bc019881300e1) (w 0x1d941f1824b00f2 0x4b40998a770e7a 0x2c0c02580ed06fe 0x136c25c803f00ca)) (q (w 0xce001803b09b2 0xaa43f28b7f0ee1 0xcc3c3404b8556 0x2512019c03b09aa) (w 0x2fa4543403b8556 0xcec071406591ba 0x1c6022806306da 0x67426f8a6500c5))) (q (q (w 0xcc3c840798aca 0x27b44bb8376810f 0x1e3a047c4f3158e 0x23a048c7810b62) (w 0x38407d408f8986 0x316638877f016b 0x314072c06b0e79 0xf5408b841715de)) (q (w 0x1cc0aa40c5811e 0x31c407d873d10f6 0x3143c080e5022e 0x1d3404783d5079a) (w 0x283c185408f810e 0x3163778a9b1a7a 0x174447c83471b31 0x10240ed82670b9a)))))))) (q (q (q (q (q (q (q (w 0x314153830d17b6 0x1bbc395837709de 0x2b1c4f684f1079e 0x5540398a2a818b) (w 0x52c2d8874700d6 0x13c41e6878100e7 0xb3c19288fe81cb 0x210450c85730eb6)) (q (w 0x1ce43b082c516b2 0xf6c06280e50ea6 0x13bc1ea83cf08d2 0x1e0c043808f09e2) (w 0xb1450c408f9566 0x183c58c806481cb 0x48a032c4bd0986 0x2d2047c783011e))) (q (q (w 0xb5c5a440e780d6 0x1cf4073877e822b 0x504096841715de 0x23c04384e1127a) (w 0x39c23c809081cf 0x1dfc03880b48253 0x1c609684b909ce 0x1e041238a0700e5)) (q (w 0x1c427583cd07aa 0x10a038c087025a 0x63c18f8325080e 0x2d61278bdb0056) (w 0xfbc18f86e91451 0x291c0328b190b66 0x139c576809105ba 0x16cc0394137882e)))) (q (q (q (w 0x2bb40a187810d42 0x4dc27583cd07aa 0x1c40438117082e 0x1d34073808f0252) (w 0x1e0c0918783016e 0x1e2c2fd831880e3 0x1ce2a8877f138a 0x2a72047c74d00e2)) (q (w 0x24842be858b0ace 0x4a62c58a9c81cf 0x2dc04741378afa 0x142c07387f8811f) (w 0x6b44e1899b0bf6 0x1c42a48033082e 0x23c20b8115011e 0x260418840e7816e))) (q (q (w 0x91c28585670576 0x1d8c4e185fb0296 0xcc20b81ad0f8a 0x4de45481368283) (w 0x2d220aac0e70f01 0x84423c888b13b6 0x91c126814b0b62 0x34c11c876082b7)) (q (w 0x52c18840918122 0xa74167874d01a7 0x24423c888b1692 0x5040aa824702b6) (w 0x39c0478071082e 0x2fe45524091816e 0x142c2b3878f1242 0x39e5778085138a))))) (q (q (q (q (w 0xa7416782470621 0x1d2c3b581419072 0x287c5f3888b1692 0x105c0438aef01ce) (w 0x23c04880850bf6 0x1e0c0488caf00e2 0x22ec132850c80e3 0x13941cd8a30810b)) (q (w 0x25dc518408f8986 0x3532073c5930123 0x193c18085cd0cca 0x31427480e70caa) (w 0xd1c54540e7811e 0x3ec022836f06da 0x139c56640fb8156 0xdb20aac4bd07a2))) (q (q (w 0x2aa20adc3670a8a 0x55407d415d9516 0x205a07dca47097a 0x1bc454781798b76) (w 0x205c34b41878dde 0x118418181070b76 0x61c1f6861510d2 0x31452784eb07a2)) (q (w 0x39c0558a4701f6 0x4aa073c08518e2 0x19bc455839f114e 0x3ee2c1850b0abe) (w 0x59c19281e71685 0x63e0b388c6830f 0x21603880850e79 0x15f407d8c330cdd)))) (q (q (q (w 0x61c3c440fb8f2e 0x61e23480fb0122 0x23c06284e90121 0xc0440b8bee8123) (w 0x36541a085cd05b2 0x10244bb8367075e 0x31452784e90122 0x8a047c477011e)) (q (w 0xc400681b502be 0xc74545835f004a 0x10d407183e90816 0x12f40aa815b0676) (w 0x8e07085ff0972 0x2a6a012c92101f5 0x13c0c081b902c2 0x1bc4547881708ae))) (q (q (w 0x6e2048ca4f0dde 0x246c181836502c2 0x24430a886913d2 0x8c06284eb07a2) (w 0x21404780ab148e 0x21c08b807101ce 0x1d1a011c77f01c2 0xce2042c73f11c6)) (q (w 0x34742c9833f0b92 0x1cfc0a58084811f 0x13c0c481b48123 0x38e1ea8976818b) (w 0x72c0e6823102f1 0x1e3c45e878081cf 0x11e451880e30122 0x21c04780230efe)))))) (q (q (q (q (q (w 0x57421a40e380e2 0x8c207dc33b068e 0x16ec06281db0f32 0x2b041ea86cb102e) (w 0x3ec21e815b157e 0x2ac04784b9097a 0xd1c10482de818b 0x1b2440b886901ce)) (q (w 0x1a7c34e86bd0da6 0xf440a1869b0d32 0x31427584ef07aa 0x45c038808f01c6) (w 0x38407685ff010e 0x1e3a062c0230efe 0x138c41d878b030e 0x58450840e388f2))) (q (q (w 0xc44cc81b5036e 0x10245ed804f06d6 0x38e51886cd01c6 0x9601288bd0f7d) (w 0x1b7416080770255 0x38401287c30fe6 0x119c0f1871880ef 0x39e2358479064a)) (q (w 0x1dc04284091331 0x13c409680e706b6 0x11e407184c3079e 0x21c20b807108d2) (w 0x1de06280230efe 0x98c1128d2d0085 0x50c0da81b702c2 0x2a2c1af86990062)))) (q (q (q (w 0xfa4488840b0d72 0x13cc0ad833b086a 0x12f425c818f148e 0x244012878e8087) (w 0xf541e8806506b6 0x21c08b883b0086 0x1dfc07080ed0bfe 0x63c05580c50046)) (q (w 0x1702021c07100ee 0x68c2c08245043a 0x92c285855f0dba 0xd6c01287c30fe6) (w 0xf341ea812d0122 0x10c24784eb09de 0x8c0628077031e 0x1dfc043807101c2))) (q (q (w 0x21a011c1231b12 0x9620b80b715de 0x21043f740438046 0x1fe43e2882d0d62) (w 0x1e04072873c80cb 0x19ec0c285b480ef 0x11ac5e78a3102c2 0x205c34e408588ee)) (q (w 0x2b6c1b78143009e 0x10244cc8085079e 0x2fc05b80ab1692 0x11a423c804300ca) (w 0x8c0388033082e 0x2d41bb4043822e 0x13ac25e864d0c96 0xbc48e404f948e))))) (q (q (q (q (w 0x123c493861312b6 0x13a032c88b00fa 0x13e4cc83d5063e 0xb3c02780770f1d) (w 0x21c05584171692 0x63c05580bf00ca 0x10c01280871bf6 0x8e091802300e2)) (q (w 0xcb41d740258f06 0x1c840b28a870dc6 0xa944cf8d1b1a26 0x183c0e582511a62) (w 0x4a2021c46d08fa 0x13e2b2857d0a16 0x177c2d3839706fd 0x1b9a032c5c70b7e))) (q (q (w 0x14da03bc34d0cda 0x148429240859202 0x24611f858102e6 0x177c48480210a39) (w 0x862b4857d1622 0x2ae3c18a810efd 0x19205ac0b70f91 0x1f42032cb110afa)) (q (w 0xd1c52c40c59182 0x8cc54940e3867e 0x19630f806481cb 0x1032073c0b30659) (w 0x21ea07dc4cf09a6 0x4a608280ff00d2 0x1aea0aac43f062d 0x6da0adc2a5056a)))) (q (q (q (w 0x2e406a415d8d86 0x2e3206ac24f014e 0x80c5014179887e 0x60c3cc81b6830f) (w 0x134c53c80fa831f 0xaa467e40fb927e 0x6c621c878c833f 0x6c60d88ab30e99)) (q (w 0x1e020dcc0b70fa1 0x12743f941c781ee 0x1e3457e81b0839b 0x6742b0853e8363) (w 0x39466341d18a16 0x2962072c2c50962 0x1ec42788d2107a2 0x78e09f8b230982))) (q (q (w 0x18ca0f3c7ff1041 0x7be307888b0f3e 0x108a0f9c2d3153d 0x15544ba41f78496) (w 0x9fc12d885483f3 0x82e2fe8565033a 0x18a0f3c4b103cd 0x13441f040d981b2)) (q (w 0x30da10ac4fd0a06 0x55c22289290e36 0x220425b80608437 0x11140a6837d0012) (w 0x55c03a40099066 0x9044688b1a80c3 0x6c43c2407589e2 0x313c0e38cbc82af))))))) (q (q (q (q (q (q (w 0x3dc3a641c7849e 0x2c343bf40f78f02 0x217c3c8421d8e9a 0x55c1ae8786844b) (w 0x1e342b789b90efe 0x896112878c8467 0x892121c8c906ed 0x110c3c142258466)) (q (w 0x2dc112878d0c16 0x1960328b10844b 0x55c3c586730efd 0x8ce112878d12c2) (w 0xc3a124c0a312bd 0x30c3c489a302fa 0x23cc471812d01ea 0x89402e82330be6))) (q (q (w 0x82125c78d02ae 0x1e3425889cd058e 0x92c3c040218afa 0x347403a424b8a2a) (w 0x1d6260878f0c1e 0x1d4096813305c1 0x1e040ab82250466 0x1e1a03ac5150496)) (q (w 0x1e3403a823314ba 0x2cc0f9830880eb 0x1dc2099c2a912a6 0x8942b4802117a2) (w 0x1e243c682330be6 0x249406380cb0266 0x89428a807503c6 0x59c124413382ae)))) (q (q (q (w 0x145411285550266 0x1bf4295413380ea 0x4b43c384430946 0x1d40f1878d0266) (w 0x1372099c1570a2a 0x31e49280c70196 0x7ce26284c703dd 0x4c40f980ef084d)) (q (w 0x4cc3c782ab018e 0x1d40f183430806 0x2acc0ab82250a2a 0x31e479878880eb) (w 0x96407a8a75156d 0xb9c13c827b0186 0x5f43c085f304d2 0x17403a80c71346))) (q (q (w 0x89428a878d0466 0x2cfc12140c782ae 0x9040598d7d0263 0x2bc3bd80210ff2) (w 0x4fc03a87ef1646 0x4ce0ab8225018e 0x8943b280210f1d 0x1fb40f387728043)) (q (w 0x4c2010c2330042 0x9046be80b31646 0x4cc3e84131827e 0x2bc010413380ea) (w 0x55c11280c70262 0x344a010c7830266 0x19dc6f0816319f2 0x28c0c181890166))))) (q (q (q (q (w 0x31c02e80211346 0x55c28a82250aaa 0x1fbc47387e68043 0x17b43c441338fa2) (w 0x17cc03a81330f0e 0x4ce3c680210466 0x1e0a0abc2050a6d 0x54410a41338266)) (q (w 0x12941ac822d0e7a 0x31c3c387650886 0x1e443c6822500ba 0x1d409980af0f06) (w 0x168c6a140218042 0x2dc010407596aa 0x31e1278d588043 0x6c43c284c106c1))) (q (q (w 0x1e3401080f68267 0x2edc099877e81ef 0x1e342b780210e9a 0x3dc3c6883f0f22) (w 0x843a641338f06 0x544055878c82a3 0x3dc0998515112e 0x29fa099c1b10f0a)) (q (w 0x4cc3c8416389c6 0x1e340e38b4c8267 0x62601081b10f0a 0x71e1398ae919e1) (w 0x1e346538b370eb5 0x78e0d880210f0a 0x1e340a8844710e5 0x12fc44a41338266)))) (q (q (q (w 0x4cc3c141e78976 0x25840e687f48267 0x2a0c3a641cd8f1a 0x1e3401081f38f0e) (w 0x2ae0558150842b 0x1e343c78b9f0579 0x1e420a8c1b10f0e 0x18a40c481cd1936)) (q (w 0x8543c681510156 0x1e1c22188730266 0x2ae3c1878d0266 0x1e1428a8c851665) (w 0x1e32099c0ab0362 0x23643c48133166e 0x2ac1f58a3908f2 0x7cc099c1b10f0a))) (q (q (w 0x1d8a0a8c0210f1a 0x25843ae81e30452 0x6c401087850f1a 0x1e3443981cc8313) (w 0x35ec59280f6839b 0x2ac0a883eb017e 0x2240e681b10f0a 0x3dc0c484490f0a)) (q (w 0x1e1c3c680ab02a2 0x1e1c10e81b10266 0x86010878d0266 0x22a055c0310595) (w 0x22e48b86bb1a76 0x1a5a05fcb851a75 0x12f440c810913b2 0x185c0b782db0522)))))) (q (q (q (q (q (w 0x28c057883d002a 0x106c55f40f7849e 0x175464683f48267 0x5460b886a30a12) (w 0xdb20b8c5fd03a1 0x22d20c4c347009a 0x13bc2788491079e 0x2764385872d1582)) (q (w 0x245c69280b70d02 0x2b402e855d124a 0x1da056c0210166 0x123469483a7005e) (w 0x1dc42588a57063a 0x3d405b80af0f92 0x29543a7805d0aba 0x2ac0da40778042))) (q (q (w 0x1afc13286e30cee 0x842ae82030c6a 0x28a401586ea8157 0x4fc59081868057) (w 0xd14480842509ca 0x28c1008c970c7a 0x33466582750166 0x6a43f94187849e)) (q (w 0xd0c1bd88088353 0x73608987b88363 0x9cc58481851015 0x2cc05180ef123a) (w 0x112c3e741e3849e 0x7360e687da83e7 0x7360e689a703e5 0x8dc37889bf06d5)))) (q (q (q (w 0x3c40c982ca842b 0xa0432f89b281e3 0xf4c1b44193905e 0x267a0a3c879028e) (w 0x12d434082030e46 0x6045f2421d91e2 0x259c0db826504c6 0x15742968a0d098e)) (q (w 0x183c051805d0042 0xe3424587208303 0x2ac0c98d31133e 0x28c059821d00ba) (w 0x148a055c1810c1e 0xb42108d1b1922 0x6040d580ab02ce 0x2cc02e80210aba))) (q (q (w 0x2fc4401402d8146 0x32d410a85d30406 0x2cc0578ba71aba 0x348420d86f106ee) (w 0x317c1a185510692 0xe142b340ab8042 0x17ec25882c5198e 0x1e3c0c0c7850eca)) (q (w 0x1e1a112c78b015e 0x89611287810796 0x843e480710f8d 0x894119c0b70453) (w 0x44c3c742258efe 0x90e4d3878e8227 0x2acc11282498f0a 0x1fd400187d6844b))))) (q (q (q (q (w 0x93604380208497 0x8c3ee42578f0a 0x8401f87d10fce 0x96e043878484b3) (w 0x189a112c22504ad 0x6fc00d81a30bce 0x6742b282470efa 0xdaa0d1c7810037)) (q (w 0x22d20dfc0f51532 0x15439386f11582 0x2b6c01583d1037e 0x2cc0518413063a) (w 0x68c3c38269027e 0x15940ce854107ee 0xae112878f0f16 0x8401580710f0d))) (q (q (w 0x90c559402b8f0a 0x1f72015c7850056 0x159412687db08c6 0x1f5a125c0210496) (w 0x6e212ec7f50066 0xac12541b9934e 0x7ec04c402b844a 0x22cc44689e5170a)) (q (w 0x2b8a04cc24f05ae 0x12e456084350712 0x2c0c27980c313b2 0x16409e83d5154e) (w 0x1e2c057818080b3 0x1dac2b381368303 0xa5405788cf0a16 0x17ec2a480210302)))) (q (q (q (w 0x3bc04c41378f16 0x159c02740999982 0x271c3b4850b0962 0x155c09b80af0132) (w 0xac3c585fb0042 0x22bc249404f8f1e 0x142c40780671156 0x27140ce85410bf6)) (q (w 0x6743c7854118b2 0x1e2c0108549009e 0x13e11987850056 0x1e24033c9210531) (w 0x9243c780210aae 0x13e015878b009e 0x264c4ff83bf1b35 0x1e44019861d0faa))) (q (q (w 0x1fe400187da8133 0xe01085570132 0x2663fc80330fb5 0x13c010800304b9) (w 0x67448940038056 0x13e3e6878e8057 0x6fa001c0210006 0x4de37180a3065a)) (q (w 0x60601080230f95 0x12340be833b132d 0x19bc0af831d036a 0x1742ae857d0f2e) (w 0x1d94162814e83f7 0x444368414f8e7a 0x1ef44ca835901de 0x2b401e8059029e))))))))) (q (q (q (q (q (q (q (q (w 0x37ec1fb80af00ba 0x2acc3bf80210166 0x4440ee88e080b3 0x61405180b301de) (w 0x24b42b6899506b2 0x16403b87df0f56 0x2a8a02cc00300ba 0xe146d9837f0b42)) (q (w 0x14f461c82c517f2 0x17ec3b987bd0962 0x2fec2b88962815b 0x1e043b284b10223) (w 0x7ec05688d7025a 0x2b605782690042 0x2cc69288d7026d 0x100c056813f11da))) (q (q (w 0x9a4010855d00ba 0x4de010855d004a 0xc144d8886f1a25 0x1dc425881110f76) (w 0x24b41ac817d015e 0x1dc05a87df025a 0x17ec0fd8059026e 0x1e2c010800300ba)) (q (w 0x269c55940598f0a 0x1663c780590f0a 0x8401e801f0f89 0x235c09f80ac803f) (w 0x1f9c3f7801f0f6a 0x26412e803303f6 0xc2ae805904b2 0x6e2001c7850042)))) (q (q (q (w 0xc3c280210066 0xe01080590132 0xa00fc0b30a45 0x2d2a001c021009e) (w 0x5f466e403d8ba6 0x12e42ef85e3125a 0x166425e8b5e809f 0x183c4648a5f11f2)) (q (w 0x28c274815080b3 0x183c41e888b0166 0x284a03bc07d049e 0x2b6379845b06ea) (w 0x73c37b85d50146 0x16403b82a502b6 0x1f412786a50e4a 0x1c9203bc60f092e))) (q (q (w 0x1f402c89170cda 0x23e205ac60f092e 0x106c1b68abf0512 0x1de20180768223) (w 0x134018872d0221 0xb6c2d98d3b0d82 0x2d40778819123a 0x125c03e80770aae)) (q (w 0xc6119860f0042 0x1e1a03bc0b30115 0x18aa018c0030062 0x15dc685408b9806) (w 0xc43bf4111856a 0x1e2c0d187848063 0xc018878703c2 0x2d60f180b48063))))) (q (q (q (q (w 0x59c2b68d1b0325 0x842ae805d0356 0xc05a877e826f 0x6da05ac7870062) (w 0x53e3078a0d1b3a 0x64c101832b0085 0x1740a781ab03c2 0x21b20a8c0210aba)) (q (w 0x346c698815f0ae6 0x6ac09b81930fbe 0x842ae805d029e 0x1e1a09bc1510fc2) (w 0x2d4001826902a2 0x35d449b40318062 0x2acc2708781016b 0xc42d68151815e))) (q (q (w 0x64e3bf87850006 0x1e0405d801b12d5 0x6e0c980310f0a 0xaac44584691061) (w 0x6c3c280b70f06 0x1e1200dc0310006 0x235a018c03102a2 0xb4c58083590606)) (q (w 0x2bd4449888b071a 0x64c13480310556 0x157402e81ab029e 0x84001860f0036) (w 0x1a8402681468037 0x240431e84c71b3e 0x247400f85b30cee 0x125c05980a318a6)))) (q (q (q (w 0x2bc03e80cd1996 0xc3bf860f06ba 0x13044c1401f8036 0x7c00d87870f16) (w 0x1e0405d89d08063 0x4da00fc01f0062 0x2040164031843a 0xc427080210aba)) (q (w 0x7e00d8003003e 0x7ba016c1e10f0d 0x3bc2e98c531976 0x122c69e8b3b1642) (w 0x222c1c68893015e 0x13843078af50556 0x6c00f80b7005a 0x7e12b801b8006))) (q (q (w 0x34d416882d500ed 0xaac4b28a2103b6 0xcc3f3402d827e 0x61c3c340318fa6) (w 0x1594020881d0efe 0xc3c587810f22 0x10600f84170036 0x2d04046841906d5)) (q (w 0x2cc05187e90c56 0x94468d8d310406 0x13b40fe855705d2 0x9045918b3b1192) (w 0x4fc0168d351442 0xfc3c380210556 0x84301844f0f22 0x7c20b801b0006)))))) (q (q (q (q (q (w 0x6c3c8402d8082 0x17c41678aae8083 0x1de2ce85f51996 0x177c5ab823f0ecd) (w 0x6740e8853f118a 0x167440280770efe 0x1e2c2b280410bea 0xc00f8629005a)) (q (w 0x1e240278bec805b 0x1e0425482e714a6 0x1e2c3c8859d0efe 0x105c00d8003043a) (w 0x226a020c01f005a 0xf46894047808e 0x1f044ff403d82ce 0xfc3b28789094a))) (q (q (w 0x11c01e812d0f22 0x28c3c581310f0e 0xaac10e80af0166 0xb42ae805d0082) (w 0xc00d801f082e 0x1942d740038042 0x16fc2e383bd18b2 0x13ba00dc56b0afa)) (q (w 0x19c41bb8ac103d6 0x2b9452880a30d02 0x93c2838a050166 0x20f200fc0210aa2) (w 0xb6c575816d19e6 0x2cc05180ef1032 0x15440c58507003e 0x6c3c48021049e)))) (q (q (q (w 0x1e143c3824700e2 0x149c010878f0f02 0x1e1200dc6470006 0x3943bf401f80e2) (w 0x844e8801f0f1e 0x44c3c3801b0f02 0x3da00dc2570f02 0x93c68b401f854a)) (q (w 0x93c2a8818b005b 0x7e010801f00fa 0x9541c6859308b1 0xa946988203104e) (w 0x2bc00f80b7005a 0x1544127818b00fa 0xd1c099401f8042 0x1afc41786770502))) (q (q (w 0x21e40fa402d8aa2 0x38a01ec3d11192 0x26cc56a8209097a 0x1544307803d0b2a) (w 0x22c0d340418042 0x346c698820308da 0x8dc0ff404784a2 0x2fa423680e30de2)) (q (w 0x2cc05b8d1d0222 0x1544307803d0146 0x104023802d0042 0x28c05980b71a3a) (w 0x842a8860f007a 0xc00d801f005b 0x117c3ec401f8f0e 0xb6c12a816f071a))))) (q (q (q (q (w 0x2bac1528d310406 0x62c03e80b30146 0x13840108551049e 0x1e9c05d876c807b) (w 0xf405b80af016a 0xc00f84e10f0a 0x6e12b87810036 0x7e3cc82d919f5)) (q (w 0x2cc53089171379 0x154400f813f0146 0x1b8c196403d8042 0x34f469281bf121a) (w 0x2884555808d05a6 0x4fc05180b3016e 0x8401e8551003e 0xd1c36782ca8083))) (q (q (w 0x1aec371867700aa 0x10414f8de1008f 0x4fc05180b3016e 0x1060108551003e) (w 0x2f4c29a836313bd 0x13433686ad0322 0x3d2026c0210aa2 0x99c2e8804d0c62)) (q (w 0xa9c4b48a2103b6 0x28c059803d0082 0x842a8801f027e 0x2e144de8aba803f) (w 0x93c0c582d7172e 0xb2a01ec0a30166 0x1b8c33b8041868e 0x34f4046890d009b)))) (q (q (q (w 0xc24186809d05a6 0x117c084404f8aa2 0x94452786170522 0x8bc36286950d6e) (w 0x2cbc1eb4055860e 0x6241b582cb0642 0x1b8c37d8677068e 0xc1c3cc805480cb)) (q (w 0x4ec07980651a7a 0x2dc0108551009e 0x1de05180af0166 0x11e2a880470d7d) (w 0x11c3cc809d0615 0x1322045c0210aa2 0x353451f818d0e1e 0x195432885c90c2a))) (q (q (w 0xc040328de10b2a 0xa7c045813b01e6 0x2dc010855100ee 0x1de00f80a30166) (w 0x38a045c29f0115 0xd8c326839108c2 0x2f4c083853506be 0x1a5c07a837318e6)) (q (w 0x19c406b870b0d5a 0x842a886810cda 0x28c05780b3016e 0x2341a38084811b) (w 0x99c2e685d10ba6 0xc3449d81db03be 0x72c2a8803d12d2 0xf601082a70392))))))) (q (q (q (q (q (q (w 0x1e143c78b051279 0x7c05b8077007a 0x11a00fc0030036 0x34f201ecb7714c6) (w 0x4ec079805500ca 0x2dc5bb8551007a 0x28c05780b30556 0x1e0a01ec02103c2)) (q (w 0x2cec3c2893d1062 0x222c23480b7007a 0xc00d801f0556 0x1d3c3f2401b84ae) (w 0x3ac0bb87c2803f 0x2daa01ec01f03e6 0x1b468688090b26 0x348462f85510982))) (q (q (w 0xf401040478042 0x154404080470156 0x1eca01ec0210106 0x22c02740558e06) (w 0x3c44c8404f8042 0x76c1338c3d0ba6 0x13c153893b061a 0x11c05580b318be)) (q (w 0x841a185510102 0xdb42638b34809f 0x3bc079880906d6 0xf4023804f0276) (w 0x841a185511a42 0xfc451f82be807b 0x19ac40489590412 0x15440668ccb0126)))) (q (q (q (w 0x11e0108c5f0686 0xfc41d98157057d 0x20244c889590b9e 0x8462f83430aa2) (w 0x3c4336828e809f 0x2cc023804f0196 0x15440408343007a 0x6e001801b0042)) (q (w 0x1b3c0738a330461 0x35c0df83d50b76 0x63c4928d25041e 0x23c2a880c900ba) (w 0x27540ae403d8042 0x193c22d85d4808f 0x8c40db85310a5e 0xd1c33680050d8a))) (q (q (w 0x11c30b8251016e 0x17405980a3031e 0x16ea002c0210aa2 0x1b9433486cd0462) (w 0x368c68982cb0dbe 0x944002847109ce 0xb401e813d008e 0x28c05780b3016e)) (q (w 0x1544064805d031e 0x24b402640058042 0x842a889d50d7e 0x28c05980b700ba) (w 0x1e3c0e68786805b 0x102002c005016e 0x1c7439086690dc6 0xa941018d13133e))))) (q (q (q (q (w 0x2dc0168251000a 0x1740c780a30166 0x292a002c0210aa2 0x1b542e682cb0a62) (w 0x1a0433682670dca 0x31340da8a3d03ba 0x72c0b08b731a02 0x32405980b7000a)) (q (w 0x842a8805d031e 0x132441b8108800b 0x2aac148859308be 0x293c16986171a4e) (w 0x340201ec29f04a2 0xf40168161044e 0x842a8818f000a 0x96c05180af00ba))) (q (q (w 0x1600d80030042 0x4ec0f98ceb0069 0x234400f80af025a 0x13041bb80ab142e) (w 0x12e41e680811a42 0x11bc2b18383034a 0x841a1855108e2 0x2cc2a580f0803f)) (q (w 0x11bc1c1801f009e 0xd0c2b1808108e2 0xc2a8801b000a 0x29c437740038042) (w 0x160b489eb157e 0x2b22001c0030e99 0x29f41b782130642 0x2fe200dc3d50c1e)))) (q (q (q (w 0x15f42b3895d0936 0x17ec2b288cf0a16 0x24741dd8c14803f 0x167c1a7817d0b8a) (w 0x8e2016c5fb0a82 0x26c056401f803e 0x1aec0e786f70baa 0x100c40781d7050a)) (q (w 0xa9c3178b90806b 0x5c0088368807b 0x1aec39d82130512 0x125c0b78a9711f2) (w 0x155c19e40118c1e 0x1063078b011922 0xb6c68d884504e5 0x4541774047849e))) (q (q (w 0x330410c883d170a 0x298a026c2ab05ae 0x11b454d869109ca 0x145a027c60f1a3a) (w 0x3a45af405d8a0e 0x34841a1841b0692 0x1172032c0210aa2 0x1e742e485cb0f2a)) (q (w 0x33c5f88b2102d6 0xd0c1278987107a 0x1b615a80210aa2 0xc1c06386710269) (w 0x2efc09787011776 0x261c5738965002a 0x842a88081049e 0x47c0f740778556)))))) (q (q (q (q (q (w 0x2ddc377804f1a7a 0xd2420d8d211116 0x842a880810686 0x1e740b1404f8556) (w 0xd0c40489911206 0x20e01085510102 0x374c042c1631a21 0x2041a182ef1412)) (q (w 0x20c04b80210aa2 0x11f410383668117 0x2cac451408d87a2 0x46c0f740938c1e) (w 0x154404083491a42 0x2c8204dc2ab0042 0xd0c127806d084a 0x50c02d801a80db))) (q (q (w 0x1afc34d872500b2 0x346c5f38dfb0d6e 0x6e010855d02ce 0x842ae80430405) (w 0x84c14483668087 0x11d43378a87063a 0x163c4458573071a 0xe340204059856e)) (q (w 0x342c44589a105a6 0x1d430240418ca6 0x27fc2af83d915e2 0xf9402186be80eb) (w 0x276010855d0102 0x69c02d818f0d21 0x842ae841b0af6 0x59c68d88028147)))) (q (q (q (w 0x106c377809d0146 0x15740408d210692 0x16f204ec3430042 0x20458087a110b6) (w 0x1b0437283430042 0xdb415b86d88147 0xf4423e808d06ce 0x157435f86a10146)) (q (w 0x7e2055c3430042 0x2c2056c99d1812 0x267c543872108de 0x80c698879d0f36) (w 0xd0c010855d0102 0x173c5d68662815f 0xd0c4ce85370b22 0x24c02d857a8163))) (q (q (w 0x106c04e805d0356 0x15740408d210692 0xc1a02ec3430042 0x7c2049c2230412) (w 0x1e7439686350b36 0x2bc05186c106e2 0x1741a180210aba 0x344c1948cf8813b)) (q (w 0x27604e854f1346 0x1f22051cb711079 0x2fc45940af83e6 0x2fc45240b385ae) (w 0x5f425c8ac2816b 0x2de16b88b3159e 0x2ee3bd80330edd 0x1aca05fc03f0fa1))))) (q (q (q (q (w 0x3264a780c788fa 0x1e42065c6ab17d1 0x1d5401040cd807e 0x704253837e819f) (w 0x35e09084ab114e 0x204071c3eb0a51 0x842ac810281cb 0x1e42ab87d481cf)) (q (w 0x8405480030042 0x82c06e835481df 0x5c439783190782 0x1e2c06ec0030bfa) (w 0x271401040ef81de 0x304455a858c81e3 0x3ce0018247123e 0x100207ac20d1325))) (q (q (w 0x75c06f800d131a 0x10fc491880f07ee 0x17ec2858567119e 0x84039800281ef) (w 0x304417d858c80e7 0x16b43c04103848e 0xcc2fd85670206 0x1e44083c0030042)) (q (w 0x84019850b00e6 0x142c2b3803480e7 0x1a94392824f0bf6 0x1f4287860f092e) (w 0x2d201ac0210062 0xc440eb82cf050a 0x1dc46c182bb0122 0x91c01a8229017a)))) (q (q (q (w 0x159c2d684970f76 0xc43d5860f00fa 0x142c2a4800300e6 0x843c285fb01e2) (w 0x29ec32a403581de 0x5346b7859106fe 0x30c3bc853f12f6 0x22cc66080bd02fa)) (q (w 0x2643d987cf05ae 0x3dc08180670f86 0xcc28588cf0ace 0xc21f85fb0042) (w 0x12c490864280cf 0x57c310883d053a 0x162c3cb81d70f76 0x1f942b3857d003e))) (q (q (w 0x17ec01a80670f56 0x1524001850b0f0a 0x24da00fc0f101de 0x7c3c5403582b2) (w 0x36c031887c803f 0x5ec2fc407381fe 0x246123857f0b1a 0xc03c85ad0efd)) (q (w 0x8d406b8768816b 0x1ecc3d38325017a 0x1e42fd843f0f5a 0x3b406a40ef8006) (w 0x35616b8b850006 0x129c61a829d042d 0x219c0a68b8e81ef 0x3dc3f687cf0ef2)))))))) (q (q (q (q (q (w 0xd3c4bd837f01aa 0x330405b80c30676 0x10fc05a824301de 0x8400185650bf6) (w 0x163205bc01f049a 0x55412381031356 0xc03c80210066 0x3be314878100f3)) (q (w 0x2a9207bc0790f85 0x1ef445f823501ae 0x90c0f980f703d2 0x3bc00185fb087e) (w 0x1e2c3c2801f016e 0x1a4082401f8f0e 0x2de00180ff1102 0x35e1ec84d701e9))) (q (q (w 0x1e428581070f49 0x3740338629016a 0x1e443c2801f0ac2 0x843c280330f16) (w 0x19e0398002803f 0x82a00fc01f0f0d 0x103a039c0031102 0x10203cc19d17e6)) (q (w 0x1e43d680418222 0x224c44582cf08d2 0xc3c384450556 0x3ac3c78021003e) (w 0x1c3c18021003e 0x1e6010801f0f0e 0x2184474803b17e9 0x1f0c03481050386)))) (q (q (q (w 0x674105810f1102 0x1e1c222802101d6 0x1e9205ac5650006 0x191c3c380b50122) (w 0x3643be40b58006 0x3762b2819d0416 0x1e405a875f0216 0xc3c384170c06)) (q (w 0x1e3a03cc021003e 0x8407580b58b5a 0x107c15c40ef803e 0x3244210841b0052) (w 0x1adc35687250022 0x1f43078497049e 0x46410140118042 0x441528255008e))) (q (q (w 0x1e1c00380ed0f7a 0x8403c801f0006 0xa604880028023 0xa43e180f10021) (w 0x191c3c3856501de 0x8400f80eb00f2 0x7c3c380070f06 0x43c3c040118042)) (q (w 0x1e63bf80298006 0x24600185ef0f21 0x231410f85e510ed 0x1e4440285f50b3a) (w 0x3ac22284170aca 0x1e1c0038011017e 0x46010801f0006 0x1dfa039c92300e5))))) (q (q (q (q (w 0x7c0758073016a 0x1e02039c0210022 0x84075880f01e6 0x1cc00f87870022) (w 0x1e4406b84f480e7 0x1cc3c380110ac2 0x1ce07f80028023 0x7c3c38011019d)) (q (w 0x27d408040118f16 0xfdc06f877f01c2 0xc3c2801f8876 0x232c1fd88fa816b) (w 0x159c407800d03ae 0x2443da85f50c92 0x1dfa05fc50b1246 0x442b080bf0056))) (q (q (w 0x1dfa015c0b50a4e 0xaac02040918122 0x13044c187ad00aa 0x4420b802b0122) (w 0xae01080b50a4e 0x4400180ed0a85 0x149c075878f0083 0x96c01580210806)) (q (w 0xbbc13340b58042 0x29aa05fc00301da 0x3214067c43b07ee 0x2cc10286550972) (w 0x223c5c280bf053e 0x2064061819f007a 0x100c29380110006 0xac16b8647049e)))) (w 0x222412b402b816a 0x1abc42940b38042 0x34405f40b58d0e 0xd1849e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,152),(2,1824027674583236637),(3,123703179010133),(4,557139516457745249448200708241),(7,453132301362529157024077037655),(8,6845890600),(9,257522661221307960915172458512),(12,544758906216522944908151144581),(13,21104029986856292911270386869771509784),(15,8523364153081953959976),(16,120),(17,7933054781343543337045),(18,968390476238225505),(20,1013427026428166184),(21,127007887728680),(22,70126220901799928444354615),(24,1008875593884500054),(25,17114521721),(26,1013428127954116761),(29,105563586273341),(30,69823350890541),(31,17114497145),(32,37782695390607549890224168),(33,4686035998007598997545),(35,38388006837117711668183064),(37,67707778957721768603164733),(38,4686035991959009943576),(39,4686036001306335256620),(41,37782031208729609244999704),(42,963870384137904182),(44,571997513839054626380610633757),(46,572025879065714729),(47,2662677),(48,1013428673683005480),(49,84122438541352),(50,4686036001306335174700),(51,7969961819876021739560),(52,84121834528808),(53,84122371432488),(54,4612149937021454229528),(55,648593671881523241),(56,968390476238168104),(57,14496825494),(58,9408879935014976536617),(59,309516142871226378466793685016),(60,1013427018442129448),(61,64987621819907379428655137),(62,69827377422381),(63,108313439338637),(64,66527433515093),(65,37782732342649640767160342),(66,17282053281010410209491125149985456179),(67,14429438073),(68,16979255381),(69,1393936787860652929460470565743810627135275014),(70,4612154446120116338748),(71,4686017986908496977961),(72,127002049167400),(73,31435871654547254780747817),(76,1134976383652405334),(77,38388006922706447701123105),(78,37782732284082501894635561),(79,16979533911),(80,5131989435056727867317190730629267),(81,10773348931998155374632),(82,68725986828317),(84,126459139006569),(85,170158299299396109552837367493530254385176),(86,77076031231611611451301926),(87,954831297166606400),(88,9408695218702589288486),(89,14295220348),(90,8052369178714963253225677553598468),(91,118759538032680),(93,702630819223224348),(95,3099323247850516832262),(98,9372081013107238641757),(99,1837537373954220110),(100,123315045723607601053794336),(101,8389361709),(102,14228111481),(103,8523395679382884524182),(104,3210111804183201153047),(105,7121298999746992775321),(106,572004436038574109),(108,824242854582886440),(110,1040437629076840488),(111,8523368657784918974599),(113,38388006931717495716503637),(114,38388007003775089754431573),(115,563005484463300649),(116,314474553374961569013124489260),(117,139102516093015),(124,69521167552040125416415272),(125,69219305189673620112597145),(134,3837170492802037260324),(135,8301994206005082398760),(144,1139534415481471191),(145,1278037),(146,623988277988792413892524613776),(148,972895727750684712),(160,7121132297833584853020),(162,990910679573184716),(169,1013416031782412328),(170,1013428126611644569),(173,217711691407406),(177,2109618216107587226056855999053894),(180,53331481591837),(183,69825297080375),(184,1071983720276615208),(185,125905692565544),(186,8560320671282050932776),(188,1013428127551135879),(192,8486470664381491101793),(202,309521885748574968614087933996),(203,100617059360808),(204,1044961022799355944),(205,9408708772935536533544),(206,127005875298344),(211,4612136427873383317563),(212,1035945570361876582),(213,4686036001853272301576),(214,1144040757646008425),(216,9408695218702589288470),(217,68723168092201),(221,68010194893611054184792209),(222,792724804889280552),(226,1044931881714384936),(227,1967609156697905367639404285624342),(242,1148544363044741160),(243,38084963802056898225299532),(244,1139534415212847257),(246,20771134768315858466097421907078266908),(251,1148524020133732497),(257,8389361723),(261,1040432129505411112),(264,1135033558257049705),(265,69827377619015),(266,17281992409019775822141281111954751492),(268,572025876515315741),(269,1148541614333042833),(276,1008922870535585832),(285,232759024621528839717965201412),(286,106114751766568),(290,7674624745370176069774),(291,12953460776),(294,1761406),(299,1032278),(301,8456708182),(303,571992890830880815),(309,9408911456361258533036),(310,572010484829167671),(316,104465886920854),(318,124807321936022),(320,69827377741886),(329,631425590664173867841575133224),(331,8302016736649616670880),(337,3837377666082014568477),(342,292758717542432797),(349,106115557081245),(353,9372085506265264292013),(357,97926828761958441661038596),(372,4648863265240792809516),(375,3099219652964190969862),(379,20605082700700523173366729055209447470),(401,21104030004188359786763105756271460396),(407,1044961021927202980),(420,572025879065714767),(424,345768926272266639111528692324196594950279),(428,55528558764040),(443,224306412503116),(455,609136020865042665324292497545),(462,1108012517295775942),(469,3837170487853496639494),(470,6752080345311889596503),(472,26296276646654005882429458),(475,70126220505421030774784055),(498,572025878663061551),(505,215426956307194586132662861828),(508,120411020501149),(510,68726725287965),(514,14363033724),(520,125351238230057),(522,65289853135174709732483113),(525,572025879132741702),(526,17531453724441157293981700),(550,8412679184492260171830),(562,122608030015634),(567,468430991934496847),(569,57177356419077),(578,57177826205701),(583,4686035999657739141205),(586,9408852904619844051097),(587,69827176095791),(591,9408974489709651165238),(592,1013427027905290373),(598,53332622712849),(603,1013428677709635731),(613,119989651124386389173518340),(642,125908041441320),(651,563007134804754477),(652,35736879603729),(660,38388006931717495716503634),(665,100064081485846),(669,4685793755843635482531519875842089),(678,20771215915286340538450540155227045912),(690,15638257704),(706,563005484933161025),(711,69827377856541),(722,436899197473005597),(731,752189108969865271),(757,1144053407936053374),(771,121504423968819),(776,4612122915423689965597),(780,3837386676580475330592),(781,563017030140936269),(797,16911966269),(802,8117490733720444018833),(819,31131979925111421794402308),(820,213856219611140),(824,218254266122244),(828,972878135094739076),(829,224851335888900),(833,75323526398020),(839,468422194566078471),(840,3320765255823988736044),(841,15089679859869974413318),(848,3318049),(851,3252517),(852,292768064666525737),(858,53332488495121),(861,217707194990636),(862,216060075294796),(863,222105241501740),(864,224854020571180),(865,2361444477154332344336),(880,3252549),(887,222657145061452),(888,217709342736460),(890,8191327264454791602311),(891,218259904036963),(894,1013430876934242449),(898,7896161332229927927872),(899,76775054691295452928295118),(906,69218973125751846554542140),(907,67076786675731),(908,468429891147628585),(916,138548934615101),(919,1040457421293019176),(923,1148518521837371432),(925,1787976884513071108),(938,123709286195287),(943,7896161326732369723446),(958,1044941227563221032),(969,68723839221796),(977,1148541614534811808),(1004,38388006891177951707627582),(1012,65289853135170859092639781),(1019,9372063008604333727829),(1021,56631157776466),(1022,387356301359243270),(1028,56631157776406),(1032,139102919524565),(1034,51682885394454),(1035,26642915334),(1036,4161200150),(1044,106113677860960),(1045,66498890031568349148184617),(1049,1013427027301343385),(1052,106113677860892),(1053,88521223381056),(1054,4026982436),(1057,1013430327111753888),(1060,123709488275613),(1061,35737349390365),(1062,16980295892),(1064,1139529467276443805),(1070,140200551833772),(1073,88520954478620),(1074,8301994186211859808392),(1078,129757876101284),(1083,981903480318476494),(1085,118207768879236),(1087,84122774044758),(1088,100615582834820),(1090,68727664812061),(1092,117106310848599),(1093,69827377725500),(1096,4649079455616703496238),(1102,563005484933021737),(1105,572010484829143110),(1106,4161200166),(1110,309517955854104914440478900265),(1112,51682885673030),(1113,69823350890534),(1117,436884902009708561),(1124,68725986926624),(1126,68723839205408),(1132,55531511914578),(1134,69827377856604),(1135,572025878663045185),(1141,38388006918200099294650412),(1142,1819524072808456224),(1162,8523409190731657134287),(1164,8560320643241886785601),(1166,3691298838),(1173,1031445275444158597),(1180,534838459649020275948580544521),(1181,59927746158624),(1183,999917329071923353),(1184,38083524775852071021019158),(1192,118761685950660),(1194,626465669999509023613478510653),(1201,106115691372716),(1213,9076811514592278274198),(1215,1013428677844263072),(1217,8523219990610918957096),(1220,968391028611686550),(1223,139105000005820),(1226,55529364185129),(1232,572025876515356719),(1233,56631627538470),(1235,139103322169557),(1239,8302025744948584366240),(1245,62871263855890825760309384),(1248,77077323008157111104757920),(1249,1144039658134380649),(1252,38388006895683750626705463),(1267,3837314625581896466439),(1272,1148524018388901928),(1273,74357424381469331945603206),(1275,314474553005986137548154847276),(1277,391843407506776071),(1279,1148544913942167758),(1281,4648867771589467684908),(1284,30225359324858747822686214),(1307,468430992672219143),(1308,8322211925),(1313,1031443076353794181),(1318,37782510954677715259981856),(1319,69825297129531),(1329,572025876515348512),(1350,65289853135172510507565097),(1358,9335115471767049961629),(1366,1031444175731146949),(1372,727940178971566247381821734952),(1384,76775202269732942950096981),(1386,69827377872990),(1390,563007134804754509),(1391,954831848667357249),(1395,463906499438460975),(1396,53332421566486),(1402,68727664902209),(1404,123709890928846),(1408,4021840609816753848364),(1411,562985691710414889),(1415,56628540153878),(1416,139105000005852),(1418,1139528367697559616),(1422,1837518131426869265),(1423,869299193499558033),(1425,53332153065504),(1428,118757994471559),(1430,55313042283380487756718167),(1436,116556353568855),(1437,68723839180832),(1444,47284704755767),(1449,572025879132758024),(1450,140202833731774),(1453,68725651046429),(1456,9076770979996205965462),(1468,4686035998007800373303),(1469,69218973125751843936763954),(1471,1139528917520195737),(1474,4161200135),(1475,972861642218971176),(1482,65289853135181856356442153),(1484,1040432131048800296),(1486,1148524020133732499),(1495,1148524020133838998),(1523,69827377766429),(1541,572025878663061566),(1544,1013416031782568089),(1545,572025879535558743),(1549,1035927977974374454),(1571,56631627276329),(1588,60480052568151),(1592,88520953921552),(1596,47832447107091),(1599,1013427027099984008),(1600,68725986533393),(1610,76473044561290229835415580),(1613,572013781887410217),(1616,17531416839961858464342022),(1632,69823350890518),(1633,1783478785128718412),(1638,117661570228361),(1639,140203236565158),(1643,1130507972356915350),(1650,51682885427219),(1658,224854490456110),(1667,572010484829167670),(1668,3099179118368118587396),(1669,69827377856572),(1670,495453140528382039),(1671,572010485164728400),(1673,55529364144169),(1677,8389091364),(1680,69825901322327),(1714,572025877991931983),(1716,68725584339004),(1730,83020040822866),(1736,1819489987813892140),(1741,140203236565190),(1746,100616052645952),(1754,243207575561093124),(1760,468427692728418312),(1764,55529699688493),(1768,68726725247041),(1788,423386197420032007),(1789,69822679736361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2504911 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5400180ed0475 0x80a06bc24f04ce 0x35c66182e508fa 0x34440c891d0402) (w 0x99c00a80b50dae 0x1844127800301da 0xac3c040b58022 0xf54028836e81df)) (q (w 0x20e4123831a81e3 0x2d414e80110c22 0x149c201802b04ae 0x24400180ef0166) (w 0xda410980c68123 0x50c1ea80511a1e 0x1b0400180ed149a 0x1f41f286bf0d42))) (q (q (w 0x132c00b84c102de 0x18441f280d702b6 0x37e407584030f86 0x8400884c1049e) (w 0xa040a080d680a3 0x2ce00184c10c22 0xac20180510f1e 0x3ac29380110122)) (q (w 0x260c3d240518042 0x149c00880910982 0x1dfa015c02b00a2 0x3645cc405180a2) (w 0xc12380510416 0x26243c2402b8056 0xc015806910fe 0x1442db81c480a3)))) (q (q (q (w 0x3bc12385650006 0x14600180ef1072 0x142033c14b00cd 0x183c2938011110a) (w 0xb443b40518122 0xfdc12385651022 0x3bc01587850876 0xb6028878f0006)) (q (w 0xb400f802b0f09 0x9b43db401f8006 0x2364568402b96f2 0x3143e283eb1232) (w 0xfc270802b0fa2 0x1e14314802104d2 0xae00f85270022 0xedc5c287fd0451))) (q (q (w 0x1e3c58a85eb05ae 0x138401f85650056 0x8400f85270022 0x149c008801f00e2) (w 0x334010402b8042 0x27dc458402d803e 0x130460980b302de 0x183c24b807d0022)) (q (w 0x149c015878500a3 0x1c400f8405005a 0x8400f85270022 0x1a646f87a68057) (w 0x7c01589830f4a 0x1e3c29380110982 0x7c4268785005a 0x1df42cf8ccc805b))))) (q (q (q (q (w 0x6744e1872f02e2 0x1f743da80810a92 0x8400f803f0fa2 0x123a01fc02d0056) (w 0x260c3d3844d0a1e 0xfc26080210056 0x7c3c785270022 0x7c06e87a6807f)) (q (w 0xae001802d0056 0x1e140158089007d 0x149c008801f00e2 0x1043df401f8042) (w 0x31c2c2402b803e 0x12fc25d86c10dde 0x14c06b82d11b22 0x2b9c2a68dc90556))) (q (q (w 0x1844127800301da 0xae201802b0f02 0x20f418681db0145 0x330c1bb86a719ea) (w 0x2b9c27383d103ce 0xb625d84bf049e 0xe240b1850705ed 0xb400983670d6a)) (q (w 0x2b9c00180ed097e 0x2242016c343049e 0xfc4009846f07a2 0xb43fd8d0d095a) (w 0x8440d487c315ce 0x7c00180ed0056 0x84075824f0806 0x3b403680768027)))) (q (q (q (w 0x1e3c00887810006 0x4e009802101d6 0x184400189f10ec9 0x84075878f0f22) (w 0x1b4333402b8026 0x20f41428095002a 0x8f414e82cd00c6 0x54c608831518fe)) (q (w 0x3ac0768819059e 0x111403980c30042 0x6b200ac00302b2 0x7c00180210526) (w 0x206416781b0805b 0x30c01680150ff2 0x1e1c0ac844500e6 0x3ac009802b0022))) (q (q (w 0x1e1401082690006 0x1fa434181bc8027 0xdaa00ac26702be 0x29c18e8a090092) (w 0x7c3c5402b96f6 0xfe0f38808805b 0x28dc05f82511941 0x268c56e8205007e)) (q (w 0x100c283851718d2 0x30201fc0a50556 0x401382cb00be 0x2140654001812e) (w 0x234000808b017e 0xc07683430106 0xaac201803f004f 0xb40108551014a)))))) (q (q (q (q (q (w 0x361201fc0130f02 0xb3c00a82790ba6 0x4b446683090442 0x268c0be877f016e) (w 0xd0c00184450556 0xba4146802a802b 0x18643c487650e7a 0x4b40a68b3b0612)) (q (w 0x543bf8061016e 0xc22282ab0686 0x1cdc13e8198802b 0x2d5457c892b1102) (w 0xf640a2402b888a 0x5cc282832f09ee 0x6b405b802b10ba 0x542a480a91836))) (q (q (w 0xb401f8787088a 0x8400f80030f02 0x84075878f0026 0xae009877e802b) (w 0xfe3ba8c810e89 0xbc45d7817d0161 0x10406181b08083 0x27c458f803f0083)) (q (w 0x91c001801f05e2 0xac08787870f22 0x3201fc003002a 0x66c5ce806302ea) (w 0x152405481ad048e 0x7c010802b007e 0x102015c003002a 0x6a402a87f9093e)))) (q (q (q (w 0x4c00f802b0422 0x5417e802101d6 0x1f407440138f0a 0x8460987bf0f4a) (w 0x15dc6908690802b 0x293c60d80270692 0x2de4155802d15ea 0x22141f2861b002a)) (q (w 0x84201801f0982 0x192013c0130c1e 0x3b43d2802b80da 0x26c49d403f8006) (w 0xfc1558d0b009e 0x1e3c00980270022 0x1af2013c02101d6 0x106c55c86ad1a42))) (q (q (w 0x306c56a83430b26 0x8426080b30f5e 0x3b40154041803e 0x1e1c03c802b8006) (w 0x4c20180410022 0x3ac3c7802705fa 0x2cb401040278042 0x1cf4115804e8093)) (q (w 0x4b40308029061a 0x111405b814d0076 0xb402487870006 0xaea014c0270026) (w 0x1260698279032e 0x1e1c0108b2d0059 0x9c0098029021e 0x84075878f0006))))) (q (q (q (q (w 0x1fdc3e840138f0a 0x545bc8068804f 0x86415580d0802b 0x1d7c01f80071982) (w 0x9c00a80110f0e 0x7c009860303ca 0x27c3c740078042 0x14a402840158042)) (q (w 0x1041f580811836 0xa600f80210982 0xa4008802b0ebd 0x180c0138015000e) (w 0x8400f801303ca 0x563aa8786800f 0x4c0f28603004d 0x1f2a013c021003e))) (q (q (w 0x38c38240299a0e 0x2b7c26080210f6e 0x9a4009801f0052 0x54013860f000e) (w 0xeb2015c0130042 0xac202402d8aa2 0xa4008402b8026 0x1c1348013003e)) (q (w 0x1243b64011804e 0x302c1678be7001e 0x1c26082470026 0xac00880270006) (w 0x9c01084c101ca 0x4c01080150022 0x28e401680ae801f 0xac17e800f0352)))) (q (q (q (w 0x7c0098007004e 0x21c003c7850042 0x1343bf400f8042 0x4e00180ed0023) (w 0x1c20b800f0f02 0xc5bf8764802b 0x3c3c080d50f1e 0x1dfc00a8007082e)) (q (w 0x1c20b8012801f 0x8403880068027 0x4844aa4015801e 0x1f2421f814d017e) (w 0x9e12780030eda 0x1c20b8b490f9d 0xa45a480268053 0xb5c06a8cc1170a))) (q (q (w 0x1c20b8015001e 0x25fc4d740278efe 0x9e01387808053 0x12ac0a681210051) (w 0xc405e843f0176 0xc01387d10132 0x5400780210066 0x1e02007c007082e)) (q (w 0x105c12d800f0026 0x26ea007c021000e 0xf5403f873d00d6 0x91c27982c3079a) (w 0x103c4a8807b08d2 0x10ec1fb878f16fe 0x3c003803300e2 0xa009c0210006))))))) (q (q (q (q (q (q (w 0x10ec3b2800700ce 0x1c0108be700e2 0x21c00780130006 0x1e1a009c021000e) (w 0x4a40034015887e 0xc00a80031052 0x3e0078013000e 0x1cc5c380f90cf1)) (q (w 0x8400f80710876 0x1c001800f01c2 0x7c1c780628027 0xc00780e10bfe) (w 0x384080401f800e 0x3e0038003001e 0x3a013c0130f0d 0x4c00a8027003e))) (q (q (w 0x1eda003c0070006 0x60401187a71936 0x1fca007c021000e 0x326c02680d5192a) (w 0x105c003800301da 0x3e3c0800f0efe 0x23b4256800518e1 0x33c07f84b9025a)) (q (w 0x14ca002c0070006 0x3c3c080050186 0x105c12d8021004a 0x205c3e440058042) (w 0x1aa414f804b0d76 0x22cc6fd82d7030a 0x1eac01887bb007a 0x8400384170006)))) (q (q (q (w 0x4e21d8024801f 0x84001800f000a 0x840198706800b 0x3841fb8b6107ee) (w 0x3e001893f0bfe 0x1200ac8bb0e79 0x1e1c0108025001e 0x1c111825e800b)) (q (w 0xc0098004801f 0xb4c0ca40058042 0x342c445838d0fb2 0x1c30780e71ad2) (w 0x143c3400f801e 0x30c299825a800b 0x10fc010841701fe 0x4e0018005029a))) (q (q (w 0x10fc0dd864506fd 0x2a7200fc003029a 0xdfc0e981d50746 0x2c0bc86f508ca) (w 0x4ac093801f00de 0xa7431d84ab0032 0x3f42ff897b000e 0xc0a6843f01c2)) (q (w 0x1e3c0d5800e8017 0x11420b84e10f06 0x3f442480070016 0xc0a6843f01c2) (w 0x2c42007c0050026 0xb3c3c4817d19ae 0x8b41838359036e 0x1bf439e4019800e))))) (q (q (q (q (w 0x2c00784ab0032 0x4c07080fd008a 0xc002814d087e 0x443c7400b849a) (w 0x3ea007c00301da 0x20ac3c480e112f6 0x2f4445878308d2 0x3c2ff87650f1e)) (q (w 0xc002843f0e52 0x3e20b80070016 0x1e0a008c519000d 0x3c3b289a7017a) (w 0x105c12d800b000a 0x1c2ae87810042 0x104400340058042 0x1774050898e8017))) (q (q (w 0x290c4f9800d0bae 0x2c3c00580c306a2 0x7a40108033000e 0x204400183f710a2) (w 0x82005c78b000a 0x10ec005400f804a 0x1e3c0f48787001e 0x2c02005c0050006)) (q (w 0x2374022831d1b82 0x30c06380fd12a2 0x10c5878c470d82 0x2f9c41c878b011e) (w 0x37ec0d980050006 0x4e2018021000e 0xc00980350f0d 0x1e0a005c00b000a)))) (q (q (q (w 0x1e1c009c1550246 0x660028003001e 0xc00c843b0015 0x1dfc010841704b6) (w 0x2d8438380ce8017 0x10ec1fb85fb0033 0x2dfc1518764803f 0x34521878f0f12)) (q (w 0x1c00282fd01b6 0x62011c0030876 0xfdc2fd80210066 0x8c001843b0016) (w 0x10ec00583f701be 0x1e2200cc4e10006 0x7c43d8a430036 0x84019800701da))) (q (q (w 0x10ec293800505fa 0x105c12d84e10006 0x1c00c81b30016 0x25ec14b40198042) (w 0x145b088290f0e 0xc21d800b0bf6 0xdfa00dc01907ee 0x56448a84a11086)) (q (w 0x6c06d8787001a 0x2c1fb80df000a 0x2e00c80030876 0x4c002400f801e) (w 0xc005800f0f0e 0x2d84383400b8efe 0x17fc21d83f7127e 0xc270802501c2)))))) (q (q (q (q (q (w 0x1e1c00580210066 0x56421f80fe801f 0x2c0708005001e 0x84003855d0006) (w 0x844448784800b 0x2de43c0400b800a 0x1343dc400f8f0a 0x4e002800301da)) (q (w 0x3e0058005001d 0x37441c3838b06dd 0x247406381c7035e 0x35c17786c1097e) (w 0x1e4c05282d505a2 0xc0768b070556 0x1c12789fb0366 0x2c00782570f02))) (q (q (w 0x1a4c063400f8806 0x20544518d65005e 0xb4c45685d304a6 0x13044458d0b0c36) (w 0x3b41f2860f1816 0x6615580070006 0x94c19489e71a11 0x59c68987190ba6)) (q (w 0x6e003800301da 0x96a007c00f0efd 0x1dca009c0210026 0x3400e88330e2a) (w 0x29c4318b29020a 0x20f40af83b1012a 0xaac5ca82d505a2 0x11140108007160e)))) (q (q (q (w 0x4c3c080030f0e 0x3e3bf800f0016 0x4e00180ed008d 0x93c40c8b85017d) (w 0x7e0028784803b 0x2ba421382131391 0x1aec338847304de 0x302c260801319ca)) (q (w 0x27ec0d98dfb17ce 0x1b0a011c007049e 0x1cec00b848501e2 0x93c152815b1282) (w 0x69a012c0070366 0x280c25f820308fa 0x34400e80d715d2 0x8c00381b3004a))) (q (q (w 0x232459180c8803b 0x1a640db805b0286 0x59433d866903fa 0x5fc0868c79114a) (w 0x27ec00180ed003a 0x9200ec007049e 0x1c0b38995021a 0x107c2754025849e)) (q (w 0x24742bc8387011a 0x80c33d841d0e46 0xadc1fe80a70172 0x6cc012801d0902) (w 0x8c003824f13f6 0x7620182fd003e 0x2d4c1b78b1d0d85 0xfc400b8057090a))))) (q (q (q (q (w 0x1bdc38b85d507e6 0x93c00986bb0d82 0x6cc032860f1bf6 0x4e00180ed000e) (w 0x11d42448b530429 0x29c05c888b1272 0xc00982b70756 0x4e003824f13f6)) (q (w 0x23ac2ba832303d9 0x265415184151a36 0x100c032801302ce 0x5640d9824f05fa) (w 0xc00e8787088a 0x4e00f80071bf6 0x5643c887a30929 0x743c38003088a))) (q (q (w 0x1dfc005800f0026 0x3c59c801e801f 0x1294004400f8042 0x2c15580148013) (w 0x36d2009c0070f0e 0x27411384850002 0x9a41a180830126 0x3b41558081001e)) (q (w 0x84003801f0006 0xf0c122826a8003 0x366c1ee81a1077e 0x1e2c2ce89ff199e) (w 0xc0a480050f22 0x2c00c850f0002 0x7c00782690f0e 0x6c3c440018026)))) (q (q (q (w 0x2c15580810002 0x63b28021003e 0x88c04e839d0e89 0xa0c1678307045a) (w 0x49401c803703b2 0x242ed85e910ca 0x2ab42078881001a 0x129425b83f9066a)) (q (w 0xbf4007814d1066 0x8400f80eb000e 0x4222800b0556 0x2e543c487650006) (w 0x1c0108003088a 0x3692000c0010016 0x400780031076 0x264e084948003))) (q (q (w 0x1a3a000c0010ec9 0x94433d8d13065a 0x1a4437080b9014e 0x2c8c11183770de2) (w 0x4e44258169055a 0x1c04085a50552 0x8400f87870002 0x2ac0c18536801b)) (q (w 0x21b43df80138686 0x15cc10180cb01da 0x57c44285c907fa 0x120444e87bd16b6) (w 0x45c01d80030f0e 0x3ac3e180070002 0x560068021003e 0x1d1405681830155)))))))) (q (q (q (q (w 0x1d0c3a4886d05e2 0x54006800f01da 0xadc44e8c8117ce 0xff42b982030196) (w 0x1e1c2408b5b02be 0x4003800b0006 0x3b40094017803e 0x4e003801f0006)) (q (w 0x7dc3f7886d0fe9 0x2f9c00a800f002e 0x2d6c0af83fd0ae6 0x80c44285c90026) (w 0xadc240889d0196 0x3400580070002 0x2c02006c0030f0e 0x122408e82ad14c6))) (q (q (w 0x1c2c7888b1342 0x11145468791056e 0x1c15b8003001a 0x1cf2009c0010016) (w 0x4c10d80010022 0x258a008c003001a 0x1e2c29d805903b2 0x1114546800f0f02)) (q (w 0x415b8003001a 0x1c005805d000e 0x2dea009c011003e 0x1fec1b585d3063a) (w 0xc00684450686 0x5600082b7003e 0x2a343c480130f21 0xadc001800d088a)))) (q (q (w 0x4e00380010016 0x12e45bd860709f1 0xdb400a831d079a 0x1cfc1a1805b06d6) (w 0x3422280070f7e 0x415b801f0006 0x11140ac8008802b 0x1d400a40098006)) (q (w 0x4c10d80090f7a 0x2a3400780050022 0xadc001800d088a 0x1e0c00380010016) (w 0x6010801f0102 0x4003855d0041 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h26 h28 h36 h44 h58 h59 h64 h79 h92 h120 h122 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2504911 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1140 21),(R u121 Z2109 121),Z3050⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1392 u92 92),Z2345,Z3352⟩,⟨(R (R Z615 u74 74) u92 92),Z1609,(R Z2486 u128 128),Z3703⟩,⟨Z942,Z1905,(R u120 Z2792 120),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R Z455 u74 74),Z1504,Z2366,Z3473⟩,⟨Z700,(R u36 Z1724 36),(R Z2591 u122 122),Z3816⟩,⟨Z980,(R u101 Z1939 101),(R u120 Z2839 120),Z4032⟩⟩,⟨⟨(R u65 Z129 65),Z1222,Z2259,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u10 Z481 10),Z1540,Z2388,Z3525⟩,⟨Z797,(R u36 Z1772 36),Z2643,Z3908⟩,⟨Z1038,(R u101 Z1996 101),(R u120 Z2908 120),Z4076⟩⟩,⟨⟨Z172,(R u26 (R u10 Z1294 10) 26),(R Z2299 u173 173),(R Z3260 u128 128)⟩,⟨Z548,Z1575,Z2435,Z3635⟩,⟨(R u26 Z894 26),(R u36 Z1824 36),Z2677,Z3938⟩,⟨(R u21 Z1080 21),Z2052,(R u121 Z2940 121),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),(R u10 Z2135 10),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨(R Z377 u136 136),(R u21 Z1452 21),Z2349,Z3418⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3747⟩,⟨Z946,(R u37 Z1910 37),Z2796,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z91 1),Z1194,Z2214,Z3158⟩,⟨(R u10 Z466 10),(R u26 Z1512 26),Z2370,Z3495⟩,⟨(R Z722 u74 74),(R u36 Z1728 36),Z2600,Z3823⟩,⟨(R Z988 u81 81),(R u37 Z1960 37),Z2849,Z4055⟩⟩,⟨⟨(R u36 Z148 36),(R u120 Z1227 120),Z2268,Z3226⟩,⟨Z520,(R Z1547 u90 90),(R Z2404 u15 15),Z3548⟩,⟨Z814,Z1782,Z2647,Z3917⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),(R u57 Z2923 57),Z4115⟩⟩,⟨⟨Z181,Z1341,Z2329,Z3317⟩,⟨(R Z560 u79 79),(R Z1579 u15 15),Z2450,Z3649⟩,⟨Z899,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2684 120),Z3945⟩,⟨(R u85 Z1103 85),Z2064,(R u121 Z2944 121),Z4141⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u85 Z1158 85),(R (R Z2167 u74 74) u122 122),(R u57 Z3111 57)⟩,⟨Z403,(R Z1470 u157 157),Z2354,Z3428⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1653 u92 92),Z2548,Z3756⟩,⟨(R Z957 u17 17),(R Z1931 u166 166),Z2806,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1206 u56 56),Z2220,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z472 10),Z1516,Z2374,Z3503⟩,⟨Z789,Z1756,Z2613,Z3866⟩,⟨Z1001,(R u37 Z1971 37),(R u120 Z2886 120),Z4062⟩⟩,⟨⟨(R u36 Z154 36),(R u57 (R u26 Z1242 26) 57),(R Z2275 u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z532,Z1554,Z2411,Z3602⟩,⟨Z818,Z1809,(R u36 Z2655 36),Z3924⟩,⟨(R u85 Z1060 85),(R u36 Z2022 36),(R u57 Z2927 57),Z4123⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2335,Z3321⟩,⟨(R u10 Z567 10),Z1586,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩,⟨(R Z906 u17 17),(R u37 Z1873 37),(R Z2697 u100 100),Z3952⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),(R u121 Z3028 121),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1169 85),Z2181,(R u57 Z3124 57)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u85 Z1482 85),Z2359,Z3469⟩,⟨(R u10 Z678 10),(R (R Z1657 u92 92) u128 128),(R (R Z2565 u58 58) u178 178),Z3773⟩,⟨Z969,(R u101 Z1935 101),(R (R Z2829 u53 53) u56 56),Z4025⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1217 120),Z2252,Z3192⟩,⟨(R u26 (R u10 Z476 10) 26),Z1524,Z2382,Z3519⟩,⟨Z793,(R (R Z1761 u97 97) u100 100),(R (R Z2619 u59 59) u179 179),Z3895⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1985 101),(R u120 Z2898 120),Z4069⟩⟩,⟨⟨(R u36 Z159 36),(R u121 Z1274 121),(R u37 Z2285 37),Z3252⟩,⟨Z541,Z1562,Z2420,Z3610⟩,⟨Z822,(R (R Z1815 u97 97) u100 100),Z2662,Z3931⟩,⟨Z1076,(R u120 Z2045 120),(R u121 Z2936 121),Z4130⟩⟩,⟨⟨Z288,(R Z1388 u92 92),Z2341,Z3326⟩,⟨Z609,(R Z1600 u79 79),(R Z2482 u128 128),Z3690⟩,⟨(R (R Z930 u81 81) u90 90),(R u101 Z1889 101),(R (R Z2776 u53 53) u56 56),Z3959⟩,⟨Z1129,(R u121 Z2096 121),(R u121 Z3038 121),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1141 21),Z2117,Z3052⟩,⟨Z336,Z1393,Z2346,Z3385⟩,⟨(R Z616 u92 92),Z1614,(R Z2487 u128 128),Z3742⟩,⟨Z943,(R u37 Z1906 37),(R u120 Z2793 120),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R Z87 u74 74),Z1187,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨(R u26 (R u10 Z462 10) 26),(R u26 Z1506 26),Z2367,Z3488⟩,⟨(R Z718 u74 74),(R u36 Z1725 36),(R Z2592 u122 122),Z3817⟩,⟨Z982,(R u101 Z1941 101),(R u120 Z2840 120),Z4033⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1223 120),Z2261,(R Z3209 u122 122)⟩,⟨Z512,Z1541,Z2390,Z3545⟩,⟨(R Z798 u15 15),(R u36 Z1773 36),Z2644,Z3910⟩,⟨(R Z1039 u92 92),(R u101 Z1997 101),(R (R u120 Z2909 120) u128 128),Z4077⟩⟩,⟨⟨Z175,(R u26 (R u10 Z1296 10) 26),(R u101 Z2304 101),(R Z3261 u128 128)⟩,⟨Z554,(R Z1576 u15 15),Z2437,Z3639⟩,⟨Z896,(R u36 Z1825 36),(R u120 Z2678 120),Z3939⟩,⟨(R u21 Z1081 21),(R u120 Z2053 120),(R u121 Z2941 121),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨Z400,(R u21 Z1456 21),Z2351,Z3420⟩,⟨Z651,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3749⟩,⟨Z954,(R u37 Z1911 37),Z2797,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z92 1),Z1196,Z2217,Z3166⟩,⟨(R u26 (R u10 Z469 10) 26),(R u26 Z1513 26),Z2371,Z3496⟩,⟨(R Z723 u74 74),Z1729,Z2604,Z3824⟩,⟨Z989,(R u37 Z1961 37),Z2850,Z4056⟩⟩,⟨⟨Z149,(R u120 Z1228 120),(R Z2271 u100 100),Z3227⟩,⟨Z521,(R Z1548 u90 90),(R Z2406 u15 15),Z3550⟩,⟨Z815,Z1785,Z2649,Z3918⟩,⟨(R u21 Z1046 21),Z2009,(R u57 Z2924 57),Z4117⟩⟩,⟨⟨Z184,Z1352,Z2330,Z3318⟩,⟨(R Z564 u79 79),Z1580,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u26 Z900 26),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2686 120),Z3946⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),(R (R u121 Z2945 121) u122 122),Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1159 85),(R (R Z2168 u74 74) u122 122),(R u57 Z3112 57)⟩,⟨Z405,(R u85 Z1475 85),Z2355,Z3430⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1654 u92 92) u128 128),Z2560,Z3757⟩,⟨(R Z959 u17 17),(R u101 Z1932 101),Z2823,Z4018⟩⟩,⟨⟨(R u65 Z115 65),Z1213,Z2221,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u26 (R u10 Z473 10) 26),(R u26 Z1517 26),Z2375,Z3505⟩,⟨Z790,Z1757,(R (R Z2615 u59 59) u179 179),Z3868⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1972 37),(R u120 Z2888 120),Z4063⟩⟩,⟨⟨Z155,(R u57 (R u26 Z1245 26) 57),(R u37 Z2278 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z533 u15 15),Z1557,Z2413,Z3606⟩,⟨Z819,Z1811,Z2656,Z3925⟩,⟨(R u85 Z1062 85),(R u36 Z2024 36),(R u57 Z2928 57),Z4124⟩⟩,⟨⟨Z284,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2336,Z3322⟩,⟨(R u10 Z576 10),Z1588,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666⟩,⟨Z922,(R u37 Z1875 37),Z2753,Z3953⟩,⟨(R u85 Z1111 85),(R u57 Z2080 57),(R u121 Z3029 121),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1170 85),Z2183,(R Z3129 u53 53)⟩,⟨(R u10 (R u1 Z415 1) 10),(R u85 Z1487 85),Z2361,Z3470⟩,⟨(R u10 Z683 10),(R (R Z1658 u92 92) u128 128),(R (R Z2567 u58 58) u178 178),Z3774⟩,⟨Z970,(R u101 Z1936 101),(R (R Z2830 u53 53) u56 56),Z4026⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1218 120),Z2253,Z3204⟩,⟨(R u10 Z477 10),Z1529,Z2383,Z3521⟩,⟨Z794,Z1765,Z2630,Z3896⟩,⟨Z1016,(R u101 Z1986 101),(R u120 Z2901 120),Z4070⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1277 121),(R u37 Z2287 37),Z3257⟩,⟨Z542,Z1566,Z2425,Z3611⟩,⟨Z823,(R u36 Z1819 36),(R u36 Z2663 36),Z3932⟩,⟨(R u21 Z1077 21),Z2046,(R u121 Z2937 121),Z4131⟩⟩,⟨⟨Z293,(R Z1389 u92 92),Z2342,Z3327⟩,⟨(R (R Z612 u74 74) u92 92),(R Z1605 u79 79),Z2483,Z3694⟩,⟨(R (R Z934 u81 81) u90 90),(R u101 Z1891 101),(R (R Z2777 u53 53) u56 56),Z3960⟩,⟨(R u21 Z1130 21),(R u121 Z2100 121),(R u121 Z3039 121),(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1142 21),(R u10 Z2124 10),(R (R Z3099 u122 122) u128 128)⟩,⟨(R (R Z347 u69 69) u79 79),Z1447,Z2347,Z3412⟩,⟨(R (R Z617 u74 74) u92 92),Z1620,Z2488,Z3743⟩,⟨Z944,(R u37 Z1907 37),(R u120 Z2794 120),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z88,Z1188,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R u10 Z463 10),(R u26 Z1507 26),Z2368,Z3489⟩,⟨(R Z719 u74 74),(R u36 Z1726 36),(R Z2593 u122 122),Z3820⟩,⟨(R Z983 u81 81),Z1958,(R u120 Z2841 120),Z4050⟩⟩,⟨⟨Z141,(R u120 Z1224 120),Z2262,(R (R Z3210 u122 122) u128 128)⟩,⟨Z515,Z1542,Z2394,Z3546⟩,⟨(R Z800 u15 15),(R u36 Z1774 36),Z2645,Z3911⟩,⟨(R Z1040 u92 92),(R u101 Z1998 101),(R (R u120 Z2910 120) u128 128),Z4078⟩⟩,⟨⟨Z178,(R u26 (R u10 Z1305 10) 26),(R u101 Z2317 101),(R Z3262 u128 128)⟩,⟨Z558,(R Z1577 u15 15),Z2439,Z3641⟩,⟨(R u26 Z897 26),(R u36 Z1831 36),(R u120 Z2680 120),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u21 Z1083 21),(R u120 Z2057 120),(R u121 Z2942 121),Z4139⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1156 85),(R Z2164 u122 122),Z3105⟩,⟨Z401,(R u21 Z1458 21),Z2352,Z3424⟩,⟨Z654,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3752⟩,⟨Z955,(R u37 Z1913 37),Z2798,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z102 1),Z1199,Z2218,Z3167⟩,⟨(R u10 Z470 10),Z1514,Z2372,Z3500⟩,⟨Z777,(R Z1737 u33 33),Z2607,Z3825⟩,⟨Z990,(R u37 Z1969 37),Z2851,Z4057⟩⟩,⟨⟨(R u36 Z150 36),Z1235,(R Z2273 u100 100),Z3231⟩,⟨Z522,(R Z1551 u90 90),(R Z2408 u15 15),Z3551⟩,⟨Z816,(R Z1791 u33 33),(R u36 Z2650 36),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u21 Z1050 21),Z2011,(R u57 Z2925 57),Z4121⟩⟩,⟨⟨(R Z189 u100 100),Z1353,Z2332,Z3319⟩,⟨Z565,Z1583,(R (R Z2457 u44 44) u176 176),Z3661⟩,⟨(R u26 Z901 26),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2688,Z3950⟩,⟨(R u85 Z1106 85),(R u57 Z2070 57),(R u121 Z3026 121),Z4146⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u85 Z1166 85),(R (R Z2169 u74 74) u122 122),(R u57 Z3117 57)⟩,⟨Z406,(R u85 Z1478 85),Z2356,Z3443⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1655 u92 92) u128 128),(R (R Z2562 u58 58) u178 178),Z3765⟩,⟨(R Z962 u17 17),(R u101 Z1933 101),Z2824,Z4019⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1215 120),Z2222,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z474 10),(R u26 Z1518 26),Z2377,Z3506⟩,⟨Z791,Z1758,(R (R Z2616 u59 59) u179 179),Z3871⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1974 37),(R u120 Z2889 120),Z4064⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1248 57),(R u37 Z2281 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z534 u15 15),Z1558,Z2414,Z3608⟩,⟨Z820,(R (R Z1813 u97 97) u100 100),(R u36 Z2657 36),Z3929⟩,⟨(R u85 Z1066 85),(R u36 Z2029 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4125⟩⟩,⟨⟨Z285,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2339,Z3323⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1592,Z2472,Z3668⟩,⟨Z925,(R u37 Z1879 37),Z2770,Z3954⟩,⟨(R u85 Z1112 85),(R Z2086 u33 33),(R u121 Z3036 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1171 85),Z2185,(R u121 Z3132 121)⟩,⟨(R u65 Z443 65),Z1500,Z2362,Z3471⟩,⟨(R u10 Z684 10),Z1712,(R Z2588 u122 122),Z3810⟩,⟨Z971,(R u101 Z1937 101),(R u120 Z2837 120),Z4027⟩⟩,⟨⟨(R u65 Z127 65),Z1219,Z2255,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u26 (R u10 Z478 10) 26),Z1530,Z2385,Z3522⟩,⟨Z795,(R u36 Z1770 36),Z2641,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z1036 u92 92),(R u101 Z1987 101),(R (R u120 Z2906 120) u128 128),Z4071⟩⟩,⟨⟨(R u36 Z161 36),(R u121 Z1280 121),(R u37 Z2290 37),(R Z3258 u128 128)⟩,⟨Z546,Z1571,(R Z2430 u79 79),Z3613⟩,⟨(R Z824 u79 79),(R u36 Z1821 36),(R u36 Z2667 36),Z3933⟩,⟨(R u21 Z1078 21),(R u120 Z2047 120),(R u121 Z2938 121),Z4132⟩⟩,⟨⟨(R Z296 u69 69),(R Z1390 u92 92),Z2343,Z3328⟩,⟨(R Z613 u74 74),Z1606,(R Z2484 u128 128),Z3697⟩,⟨Z936,(R u101 Z1895 101),(R u120 Z2790 120),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u21 Z1131 21),(R u121 Z2102 121),(R u121 Z3040 121),(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1143 21),(R u10 Z2126 10),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1449 21),Z2348,Z3415⟩,⟨(R (R Z639 u5 5) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3746⟩,⟨Z945,(R u37 Z1908 37),(R u120 Z2795 120),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z90 1),Z1193,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R u26 (R u10 Z465 10) 26),(R u26 Z1511 26),Z2369,Z3491⟩,⟨(R Z720 u74 74),(R u36 Z1727 36),Z2594,Z3821⟩,⟨(R Z985 u81 81),(R u37 Z1959 37),(R u120 Z2842 120),Z4054⟩⟩,⟨⟨Z147,(R u120 Z1226 120),Z2265,Z3211⟩,⟨Z516,Z1546,Z2399,Z3547⟩,⟨(R Z801 u15 15),(R u36 Z1775 36),Z2646,Z3916⟩,⟨(R Z1041 u92 92),(R u101 Z1999 101),(R (R u120 Z2911 120) u128 128),Z4114⟩⟩,⟨⟨Z179,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2325,Z3263⟩,⟨(R Z559 u79 79),(R Z1578 u15 15),Z2444,Z3644⟩,⟨(R u26 Z898 26),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2682,Z3943⟩,⟨(R u21 Z1085 21),(R Z2059 u100 100),(R u121 Z2943 121),Z4140⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1157 85),(R (R Z2166 u74 74) u122 122),(R u57 Z3106 57)⟩,⟨Z402,(R u21 Z1462 21),Z2353,Z3427⟩,⟨Z663,Z1635,Z2541,Z3753⟩,⟨Z956,(R u37 Z1914 37),(R Z2804 u117 117),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1205 u56 56),Z2219,Z3178⟩,⟨(R u26 (R u10 Z471 10) 26),Z1515,Z2373,Z3501⟩,⟨Z788,Z1755,Z2610,Z3854⟩,⟨Z992,(R u37 Z1970 37),(R Z2858 u117 117),Z4058⟩⟩,⟨⟨(R u36 Z151 36),(R u57 (R u26 Z1239 26) 57),(R Z2274 u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z528,Z1553,Z2409,Z3601⟩,⟨Z817,Z1808,Z2651,Z3922⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2016 36),(R u57 Z2926 57),Z4122⟩⟩,⟨⟨(R Z190 u100 100),Z1358,Z2333,Z3320⟩,⟨(R u10 Z566 10),Z1584,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u26 Z903 26),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2691 120),Z3951⟩,⟨(R u85 Z1107 85),(R u57 Z2074 57),(R u121 Z3027 121),Z4147⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u85 Z1168 85),Z2170,(R u57 Z3118 57)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u85 Z1481 85),Z2358,Z3445⟩,⟨Z671,(R Z1656 u128 128),(R (R Z2563 u58 58) u178 178),Z3769⟩,⟨Z967,(R u101 Z1934 101),(R (R Z2827 u53 53) u56 56),Z4024⟩⟩,⟨⟨(R u65 Z117 65),Z1216,Z2250,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u26 (R u10 Z475 10) 26),(R u26 Z1519 26),Z2380,Z3517⟩,⟨Z792,(R (R Z1760 u97 97) u100 100),(R (R Z2618 u59 59) u179 179),Z3872⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1983 u167 167),(R u120 Z2897 120),Z4068⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1251 57),(R u37 Z2284 37),(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z538 u15 15),Z1560,Z2416,Z3609⟩,⟨Z821,(R (R Z1814 u97 97) u100 100),(R u36 Z2661 36),Z3930⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2035 u56 56),(R u121 Z2935 121),Z4126⟩⟩,⟨⟨Z287,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2340,Z3325⟩,⟨Z596,Z1597,Z2476,Z3670⟩,⟨Z928,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2771,Z3958⟩,⟨Z1128,(R u121 Z2093 121),(R u121 Z3037 121),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1180,Z2188,(R u121 Z3137 121)⟩,⟨(R u65 Z449 65),(R u26 Z1501 26),Z2365,Z3472⟩,⟨(R u10 Z690 10),(R u36 Z1723 36),(R Z2589 u122 122),Z3813⟩,⟨Z972,(R u101 Z1938 101),(R u120 Z2838 120),Z4031⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1221 120),Z2256,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u26 (R u10 Z479 10) 26),Z1536,Z2387,Z3524⟩,⟨Z796,(R u36 Z1771 36),Z2642,Z3903⟩,⟨(R Z1037 u92 92),(R u101 Z1995 101),(R (R u120 Z2907 120) u128 128),Z4072⟩⟩,⟨⟨Z162,(R (R Z1282 u81 81) u90 90),(R u37 Z2291 37),(R Z3259 u128 128)⟩,⟨Z547,(R Z1574 u15 15),(R Z2432 u79 79),Z3632⟩,⟨Z883,(R u36 Z1822 36),(R u120 Z2674 120),Z3937⟩,⟨(R u21 Z1079 21),(R u120 Z2051 120),(R u121 Z2939 121),Z4133⟩⟩,⟨⟨(R Z298 u69 69),(R Z1391 u92 92),Z2344,Z3351⟩,⟨(R (R Z614 u74 74) u92 92),Z1608,(R Z2485 u128 128),Z3701⟩,⟨Z941,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2791 120),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u21 Z1133 21),(R u121 Z2106 121),(R u121 Z3041 121),(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
