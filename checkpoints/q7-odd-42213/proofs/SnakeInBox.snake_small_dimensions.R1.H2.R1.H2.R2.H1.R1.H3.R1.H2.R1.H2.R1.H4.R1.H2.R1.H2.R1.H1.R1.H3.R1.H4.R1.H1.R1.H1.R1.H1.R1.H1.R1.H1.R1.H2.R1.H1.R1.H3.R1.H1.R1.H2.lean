import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2713900 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913317990) (lf 57349) (lf 57349)) (lf 10920688686960707141640) (lf 1695939) (lf 8255135803)) (node (lf 92918464454789) (lf 11879686313) (lf 990910679573217476) (lf 3211559)) (node (lf 30238247673875) (lf 9150449853405433495704) (lf 8634112179769926238370) (lf 3424597)) (node (lf 10805813393) (lf 55531042086981) (lf 1639370194860736556) (lf 15301640227))) (node (node (lf 1409359877) (lf 1433773) (lf 14832738501) (lf 2072769)) (node (lf 112711552966797) (lf 33538661720085) (lf 136903762043093) (lf 3178801)) (node (lf 118209782145171) (lf 35738221977645) (lf 13208364209916567371846) (lf 3539297)) (node (lf 29140078370853) (lf 8412670172895966150788) (lf 16040911055) (lf 16644489270))) (node (node (lf 4764917767) (lf 11611185293) (lf 53331750412361) (lf 3482023)) (node (lf 6493974569610265067656) (lf 34638307581975) (lf 14832853147) (lf 3277117)) (node (lf 7969822190145161576584) (lf 35738356244535) (lf 57731273269289) (lf 3211631)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 1007715) (lf 2031683))) (node (node (lf 40134925950983) (lf 12819226791) (lf 6107586579) (lf 3326231)) (node (lf 29138736029715) (lf 101717107974313) (lf 139103053717709) (lf 3375433)) (node (lf 10478164998020038606868) (lf 175926223028272) (lf 136904835899593) (lf 16644177936)) (node (lf 100616656707719) (lf 119310502125765) (lf 1728691) (lf 123159664394326)))) (node (node (node (node (lf 1106053) (lf 2064491) (lf 1106053) (lf 1106053)) (lf 10920940892388331913224) (lf 1679437) (lf 9372081034554964132026)) (node (lf 110512261111941) (lf 3691421747) (lf 120960776315076) (lf 3408169)) (node (lf 10256777044238889312262) (lf 4228341787) (lf 13134550210374361710628) (lf 3359063)) (node (lf 106113677893785) (lf 117111747322053) (lf 16980484301) (lf 2031779))) (node (node (lf 4630683653) (lf 1053944579064430754) (lf 1695823) (lf 3162371)) (node (lf 9731956871) (lf 1387137825643986964) (lf 119311441666201) (lf 3424565)) (node (lf 1253401) (lf 11658617006051033448476) (lf 128108608413863) (lf 3506533)) (node (lf 55528894341157) (lf 56629748359175) (lf 9372022478413690945710) (lf 116561118134336))) (node (node (lf 13355786375) (lf 15906218125) (lf 12396576851988690042896) (lf 3178765)) (node (lf 7674638256168252850312) (lf 1396149973036613654) (lf 53332555817045) (lf 3408193)) (node (lf 10537361555) (lf 69823350956079) (lf 15638257893) (lf 3539315)) (node (lf 56628003282983) (lf 1646665) (lf 811059) (lf 117661166649416))) (node (node (lf 40133852209157) (lf 16040583343) (lf 14698602707) (lf 3473689)) (node (lf 46732801122323) (lf 136901614297257) (lf 8265136760400524181660) (lf 3490121)) (node (lf 990895282853224602) (lf 680003) (lf 16712016041) (lf 117657945423896)) (node (lf 127005875364007) (lf 8560262142083443769540) (lf 16712130775) (lf 125359358771296)))) (node (node (node (node (lf 1204359) (lf 17047683198) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 5436448781) (lf 2089087)) (node (lf 110512261243017) (lf 3691405331) (lf 119311441649815) (lf 3522857)) (node (lf 118207768879251) (lf 16845889723) (lf 130307497435301) (lf 3277149)) (node (lf 319523) (lf 117111478853765) (lf 139104127590573) (lf 105564391079976))) (node (node (lf 11074117765) (lf 7315267629) (lf 7449731143) (lf 3252619)) (node (lf 13892706439) (lf 103915996995749) (lf 136903762026697) (lf 3359031)) (node (lf 153933305790472) (lf 139100906021021) (lf 9076870068535266394278) (lf 3424615)) (node (lf 88255274414894044026257412) (lf 127007486189767) (lf 1958097) (lf 15772155968))) (node (node (lf 13355901063) (lf 4228259887) (lf 114912724066449) (lf 3522833)) (node (lf 1812127763) (lf 105015642841255) (lf 53332555702301) (lf 3547567)) (node (lf 120407060603027) (lf 12819325111) (lf 15638257865) (lf 3219847)) (node (lf 30239724199943) (lf 57729796874309) (lf 2023651) (lf 16913072200))) (node (node (lf 40134926082057) (lf 35737416622097) (lf 1744981) (lf 3326235)) (node (lf 29138736029701) (lf 136901614280873) (lf 8523620431) (lf 3244363)) (node (lf 10805797007) (lf 1728707) (lf 909419) (lf 16644276252)) (node (lf 8486322024707295297670) (lf 8560262142083443753096) (lf 16577781975) (lf 16913268832)))) (node (node (node (lf 1597587) (lf 483373) (lf 7315628109) (lf 2089213)) (node (lf 86321394720901) (lf 12550856883) (lf 9076770979996205891734) (lf 3260715)) (node (lf 118207768879239) (lf 1548349) (lf 1062975421309026468) (lf 3440993)) (node (lf 1368227) (lf 125907840311429) (lf 69826438291535) (lf 16644374568))) (node (node (lf 1543577607) (lf 7315365933) (lf 16040714439) (lf 3326211)) (node (lf 44533509398537) (lf 101167217918116) (lf 8265118743802991411352) (lf 3506487)) (node (lf 828750302635278472) (lf 139100905906333) (lf 9076870067985174806694) (lf 3178861)) (node (lf 125906229469349) (lf 127007083520135) (lf 1941681) (lf 14362894422))) (node (node (lf 13745036271623) (lf 7449600047) (lf 14027399313) (lf 3211543)) (node (lf 14161207443) (lf 9076626847213796245654) (lf 121510733455517) (lf 3211591)) (node (lf 981886983818403986) (lf 1581121) (lf 128108608430249) (lf 3441023)) (node (lf 88859811120685952352403462) (lf 12101532526851584983048) (lf 2056403) (lf 126458065109076))) (node (node (lf 92919001325703) (lf 11215841098488869093392) (lf 1531274456545771540) (lf 3178789)) (node (lf 46732801187861) (lf 136902151184537) (lf 1013430876934635680) (lf 3391821)) (node (lf 104464343318678) (lf 55530505183301) (lf 1958123) (lf 12886237248)) (node (lf 26940786663433) (lf 1695949) (lf 16711884985) (lf 16644866148))))) (node (node (node (node (node (lf 155653) (lf 139653412798566) (lf 155653) (lf 155653)) (lf 10920940892388331929636) (lf 1794255) (lf 16980599003)) (node (lf 110510650499205) (lf 11879686289) (lf 120960776315090) (lf 3227943)) (node (lf 30238247673863) (lf 4228358203) (lf 1876069) (lf 3473749)) (node (lf 10805780625) (lf 55531042021381) (lf 16980484325) (lf 15302156388))) (node (node (lf 2483101701) (lf 1433763) (lf 15906480325) (lf 2040033)) (node (lf 918828892453707908) (lf 11363464594523139899412) (lf 119311441764505) (lf 3211569)) (node (lf 14429642887) (lf 35738221977629) (lf 13208364209916567371814) (lf 3375461)) (node (lf 55528357437477) (lf 1630279) (lf 16040911023) (lf 16912924726))) (node (node (lf 4765048839) (lf 15906218149) (lf 53331750395977) (lf 3514795)) (node (lf 7674566190327676371080) (lf 1396149973036711974) (lf 14698569883) (lf 3309885)) (node (lf 972878685320454280) (lf 69823350956091) (lf 57731139051561) (lf 3285391)) (node (lf 8412490009117514285188) (lf 7896134315035445444742) (lf 1007699) (lf 2031811))) (node (node (lf 13745036271621) (lf 11745419407) (lf 14430150867) (lf 3375385)) (node (lf 46730922074131) (lf 101717107974297) (lf 121510330736797) (lf 3408201)) (node (lf 10478164998020038557708) (lf 175926223011888) (lf 136904835899561) (lf 16912613392)) (node (lf 127005875314855) (lf 119310502125705) (lf 1126035161941164210) (lf 15772336214)))) (node (node (node (node (lf 1204357) (lf 2064619) (lf 1204357) (lf 1204357)) (lf 101716168335525) (lf 5436448837) (lf 16980598973)) (node (lf 92919001391241) (lf 3959857203) (lf 1761367) (lf 3424553)) (node (lf 10256777044238822162438) (lf 12819341499) (lf 13134568226422339960868) (lf 3473751)) (node (lf 123705863938201) (lf 125907840344261) (lf 16980484269) (lf 2064419))) (node (node (lf 4630814725) (lf 1417261) (lf 5436465223) (lf 3187075)) (node (lf 113809185431687) (lf 1387141674136010772) (lf 136903762043033) (lf 3473717)) (node (lf 13745439023113) (lf 106115557187765) (lf 127008828350631) (lf 3539301)) (node (lf 55528894275589) (lf 98530627489893313900199942) (lf 1958125) (lf 117660629778496))) (node (node (lf 11208351879) (lf 8707709976289488437388) (lf 14027448521) (lf 3211535)) (node (lf 7674638256168252833928) (lf 101717107957927) (lf 53332555816989) (lf 3440961)) (node (lf 12550643867) (lf 69823216705591) (lf 136904835916005) (lf 3252619)) (node (lf 30239321546759) (lf 44535120453701) (lf 679987) (lf 123158724870216))) (node (node (lf 22541666230281) (lf 8781505959783715618958) (lf 14430134419) (lf 3490073)) (node (lf 15944596496389) (lf 136901614297241) (lf 9298167940976811278492) (lf 3539273)) (node (lf 8117414157133615939724) (lf 811075) (lf 15638012073) (lf 16644243480)) (node (lf 127005875298439) (lf 8560226109437932765320) (lf 16712130743) (lf 126458870415456)))) (node (node (node (node (lf 1335431) (lf 17047715966) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 6241755205) (lf 8523735103)) (node (lf 6198790635083801870468) (lf 12282405043) (lf 1108004270019068102) (lf 3162411)) (node (lf 10268893319) (lf 12550824091) (lf 1062977070778040516) (lf 3318163)) (node (lf 417827) (lf 125907571875973) (lf 130307497500845) (lf 13087604776))) (node (node (lf 13221601413) (lf 4094009381) (lf 909391) (lf 3260675)) (node (lf 13892968591) (lf 103916265447589) (lf 119311307448473) (lf 3408183)) (node (lf 153933305774088) (lf 103915996946589) (lf 8781695141208057757862) (lf 3457383)) (node (lf 99517413531813) (lf 113812943986823) (lf 1958065) (lf 16644571200))) (node (node (lf 13356032135) (lf 7449485359) (lf 15101206733) (lf 3358995)) (node (lf 5570224147) (lf 7010591510958326464662) (lf 12839352759550854397980) (lf 3178821)) (node (lf 12550627475) (lf 12819292335) (lf 15638257833) (lf 3416479)) (node (lf 56628540203047) (lf 57729796874249) (lf 2023635) (lf 139651399532616))) (node (node (lf 84122371432583) (lf 35737416605737) (lf 51132995625029) (lf 3440925)) (node (lf 46730922074117) (lf 136901614280857) (lf 1843297) (lf 3260747)) (node (lf 10805764239) (lf 1859779) (lf 876643) (lf 16912711708)) (node (lf 1384489) (lf 647245) (lf 16577781943) (lf 139653010145376)))) (node (node (node (lf 873787397950718084) (lf 483375) (lf 100344827939109294114897932) (lf 2089209)) (node (lf 95118293082253) (lf 12282388627) (lf 1108004270018969750) (lf 3309867)) (node (lf 118209782161559) (lf 35738222026805) (lf 1062977070777794724) (lf 3473761)) (node (lf 1466531) (lf 125908377182341) (lf 69826438291503) (lf 16912810024))) (node (node (lf 4764803079) (lf 11879686309) (lf 13893165199) (lf 3350935)) (node (lf 10035244958226898321416) (lf 103366241173668) (lf 9150593986187708924056) (lf 3522871)) (node (lf 972865490711134344) (lf 7084401006900703232156) (lf 1908841) (lf 3244397)) (node (lf 125905424130181) (lf 127008023109831) (lf 1908945) (lf 15033983072))) (node (node (lf 22541129293831) (lf 91277957943850287122137102) (lf 1728595) (lf 3227927)) (node (lf 14161240211) (lf 9076653869361651826838) (lf 139103053766813) (lf 3227975)) (node (lf 1286173) (lf 1441187619047702576) (lf 16712016101) (lf 3506559)) (node (lf 100617059377319) (lf 12101532530700077023240) (lf 2056371) (lf 16644735060))) (node (node (lf 110511187370119) (lf 11215908654132681342992) (lf 1531270608053633044) (lf 3227941)) (node (lf 46732801122309) (lf 136901614182553) (lf 1859683) (lf 3178833)) (node (lf 104464343285902) (lf 55531042054213) (lf 1925347) (lf 1597603)) (node (lf 57727649128487) (lf 1679555) (lf 1121531562716496056) (lf 16913301604))))) (node (node (node (node (node (lf 548869) (lf 2031723) (lf 548869) (lf 548869)) (lf 10920940888539839889416) (lf 1925327) (lf 16980598971)) (node (lf 92919001325701) (lf 11879653521) (lf 118761551708356) (lf 3309863)) (node (lf 47832447000599) (lf 4094124083) (lf 13134568226422340206660) (lf 3490133)) (node (lf 15100813465) (lf 97926090784102505085681668) (lf 15906676941) (lf 1925283))) (node (node (lf 4630585349) (lf 1532079) (lf 13758931085) (lf 2040001)) (node (lf 1216014781417381894) (lf 1387141674136125476) (lf 123709622509721) (lf 3375413)) (node (lf 14429905047) (lf 35738221912093) (lf 13208337187768711561254) (lf 3391845)) (node (lf 55528894308389) (lf 56630151028807) (lf 16040714415) (lf 13087801408))) (node (node (lf 10134560903) (lf 12684992653) (lf 53331750395921) (lf 3547567)) (node (lf 7674638247921714299016) (lf 1396149973036711958) (lf 1126020867820241050) (lf 3350935)) (node (lf 1270064576834273307) (lf 35738356211759) (lf 1621353597059760168) (lf 3309935)) (node (lf 1368103) (lf 8486430125394151096454) (lf 1007667) (lf 2064451))) (node (node (lf 22541129293829) (lf 16040452263) (lf 14698586323) (lf 3408153)) (node (lf 29139004465171) (lf 136901614297269) (lf 139103053717661) (lf 3424585)) (node (lf 846764701413228684) (lf 565315) (lf 128108474212521) (lf 92369177608216)) (node (lf 127004935774343) (lf 128107668906181) (lf 17114800375) (lf 16644751446)))) (node (node (node (node (lf 1335429) (lf 17046683755) (lf 1335429) (lf 1335429)) (lf 101716168335497) (lf 6241787981) (lf 16980353213)) (node (lf 110511187435657) (lf 3557187603) (lf 1540278906820018198) (lf 3457321)) (node (lf 10268893331) (lf 16845873339) (lf 125909316706469) (lf 3490135)) (node (lf 8265006124671490523280) (lf 112713432342661) (lf 15906480301) (lf 2064547))) (node (node (lf 11074084997) (lf 3288703013) (lf 663631) (lf 3195139)) (node (lf 11745239183) (lf 103916265447603) (lf 123709622493385) (lf 3506485)) (node (lf 153933305790484) (lf 103916399665309) (lf 131407143297191) (lf 3359079)) (node (lf 88253503491431971867082756) (lf 98531217821735768159698950) (lf 16040960177) (lf 123158187999296))) (node (node (lf 13355835527) (lf 1433647) (lf 14027448465) (lf 3326223)) (node (lf 1204243) (lf 105015777091751) (lf 53332555767885) (lf 3506497)) (node (lf 14698127515) (lf 69823216672815) (lf 128108608659625) (lf 3449251)) (node (lf 56628540153895) (lf 40136939708425) (lf 1666398938913718322) (lf 125357748158536))) (node (node (lf 40133852274697) (lf 1450033) (lf 14698569875) (lf 3522841)) (node (lf 29139004497941) (lf 136902151184565) (lf 8523620443) (lf 3162443)) (node (lf 990895282651873420) (lf 1614019) (lf 136904835670185) (lf 16912678936)) (node (lf 6715398561535624495238) (lf 8560262138234951729288) (lf 17114783959) (lf 15772418144)))) (node (node (node (lf 1597575) (lf 8560118009301034123400) (lf 7315497029) (lf 1720444884832075838)) (node (lf 7379454317793297612932) (lf 12550840499) (lf 972895731106496662) (lf 3195179)) (node (lf 14429659287) (lf 16845856923) (lf 1062977070778040484) (lf 3375457)) (node (lf 811043) (lf 125908377247941) (lf 9298226494919463764140) (lf 117659019165736))) (node (node (lf 13221798021) (lf 7315234853) (lf 14027448519) (lf 3293443)) (node (lf 927837190414786694) (lf 846777897163571364) (lf 136903762026649) (lf 3424567)) (node (lf 88520954929289) (lf 139100905971885) (lf 9076843046387410583718) (lf 3539303)) (node (lf 125905692598437) (lf 127008023060679) (lf 16040730801) (lf 16913006656))) (node (node (lf 7305658333200028598407) (lf 4228243495) (lf 14027432081) (lf 3277077)) (node (lf 82814444134824463330082835) (lf 9076653869361651925158) (lf 123709890977949) (lf 3227973)) (node (lf 14698111123) (lf 17114325175) (lf 136904835915977) (lf 3359103)) (node (lf 56628540137479) (lf 12101532530700077023300) (lf 2023603) (lf 117661971955796))) (node (node (lf 92918464454791) (lf 35737416605713) (lf 51132995510293) (lf 3490077)) (node (lf 46732801155093) (lf 106115288604825) (lf 6510321745) (lf 3293515)) (node (lf 855771900466610318) (lf 1613893) (lf 1007723) (lf 11275624488)) (node (lf 26940786663461) (lf 876623) (lf 16577650871) (lf 15301697636)))) (node (node (node (lf 1089541) (lf 876591) (lf 14027432133) (lf 2072825)) (node (lf 112710479126669) (lf 12550824083) (lf 1108003719927611542) (lf 3326251)) (node (lf 12282159251) (lf 35738222026781) (lf 1892455) (lf 3490145)) (node (lf 1859747) (lf 7822338331541218279556) (lf 13503516619794991923246) (lf 16644472884))) (node (node (lf 1543626759) (lf 12685025453) (lf 1071971074416623758) (lf 3416479)) (node (lf 10035389090457605750792) (lf 103366442524836) (lf 14832853203) (lf 3178813)) (node (lf 972878685320454294) (lf 9298023808194401632412) (lf 57731273498697) (lf 3309933)) (node (lf 125906229502117) (lf 118211393151111) (lf 1908913) (lf 15301640259))) (node (node (lf 22541666164743) (lf 11879702695) (lf 6107603027) (lf 3277079)) (node (lf 945853788618670227) (lf 9076653868811560468630) (lf 139103322218709) (lf 3293511)) (node (lf 33537050976269) (lf 1441187619047702576) (lf 15638241481) (lf 3539327)) (node (lf 96218610196615) (lf 12101532530700077006856) (lf 1859795) (lf 16913170516))) (node (node (lf 110512261111943) (lf 11879702697) (lf 12544200348022960848916) (lf 3309861)) (node (lf 83418980840616371454885892) (lf 7084382990303170461848) (lf 6913040483) (lf 3375445)) (node (lf 104463940632718) (lf 46734143692805) (lf 2056427) (lf 14362632278)) (node (lf 26940786647049) (lf 1794253) (lf 2056315) (lf 139653278580836))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2031851) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929608) (lf 1053962173398220994) (lf 16846119099)) (node (lf 110511187370117) (lf 1466419) (lf 120960574963908) (lf 3375401)) (node (lf 10256777027746147745798) (lf 4094124059) (lf 13134568226422340206628) (lf 3539285)) (node (lf 88521223381137) (lf 97926681079912863791333380) (lf 15906676909) (lf 2031651))) (node (node (lf 2483200005) (lf 1925295) (lf 8707854109071898083468) (lf 1144052860462039232)) (node (lf 1216014783430647814) (lf 1387141674136125460) (lf 136903762043081) (lf 3391797)) (node (lf 118209782145159) (lf 33538661785629) (lf 13208364209916567142438) (lf 3457381)) (node (lf 55528088969221) (lf 56630687899719) (lf 131407143362735) (lf 109964048269376))) (node (node (lf 11208302727) (lf 15906349229) (lf 53331750363153) (lf 3383707)) (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 1810525) (lf 3375425)) (node (lf 1270064576834265106) (lf 69823350956087) (lf 1621353597059530792) (lf 3482023)) (node (lf 30239724216359) (lf 8486466157489704943750) (lf 811091) (lf 2064579))) (node (node (lf 22541666164741) (lf 12819226767) (lf 14295916691) (lf 3424537)) (node (lf 46731190509587) (lf 101717107875993) (lf 139103053652125) (lf 3457353)) (node (lf 990879889489084556) (lf 581699) (lf 16712016073) (lf 105563317338136)) (node (lf 100617059360903) (lf 119310502109321) (lf 16712130791) (lf 16913186902)))) (node (node (node (node (lf 1597573) (lf 2064632) (lf 1597573) (lf 1597573)) (lf 8560118009301034123428) (lf 7315529805) (lf 1139548160517701820)) (node (lf 110512261177481) (lf 3959873587) (lf 119311441748167) (lf 3506473)) (node (lf 100615582834835) (lf 12819325083) (lf 128108474179749) (lf 3178845)) (node (lf 303139) (lf 125908377215173) (lf 139104127590605) (lf 98967321215016))) (node (node (lf 13221568645) (lf 4094042157) (lf 647239) (lf 3227907)) (node (lf 13892722831) (lf 101716973740197) (lf 123709622493337) (lf 3522869)) (node (lf 1261021641035644936) (lf 139100906021045) (lf 9076870068535266394310) (lf 3408231)) (node (lf 88255274378863047984037892) (lf 118211393167559) (lf 1958121) (lf 125357211287616))) (node (node (lf 11208417415) (lf 3288719399) (lf 14027432137) (lf 3440913)) (node (lf 1543675923) (lf 101717107859607) (lf 53332555767837) (lf 3522881)) (node (lf 102814874558611) (lf 12953575607) (lf 16712016103) (lf 3187075)) (node (lf 56627600613383) (lf 44535120453641) (lf 2056439) (lf 16644636744))) (node (node (lf 40134926016521) (lf 35737416622121) (lf 8043744303020015894674) (lf 3244315)) (node (lf 46731190542357) (lf 101716973658265) (lf 8523620439) (lf 3195211)) (node (lf 990895282853224588) (lf 1630403) (lf 893035) (lf 105563585773596)) (node (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 17114783927) (lf 16644833376)))) (node (node (node (lf 1335443) (lf 8560118009301034107016) (lf 5167947789) (lf 1148555360443678910)) (node (lf 9887797121271134789636) (lf 12148170899) (lf 1108004270019068054) (lf 3244331)) (node (lf 100615582834823) (lf 9224227824150620029082) (lf 1044961022799544484) (lf 3408225)) (node (lf 1351843) (lf 117111747289221) (lf 1957999) (lf 123156577386536))) (node (node (lf 1105927) (lf 4094009357) (lf 14027448463) (lf 3318163)) (node (lf 1187857) (lf 103366442524850) (lf 136903761928345) (lf 3473719)) (node (lf 119309428007049) (lf 139100905971869) (lf 9076870068535266164902) (lf 3309929)) (node (lf 99517145063557) (lf 118210990497927) (lf 1941713) (lf 139650862661696))) (node (node (lf 1122313) (lf 7449468967) (lf 15101206729) (lf 3162391)) (node (lf 12013723795) (lf 9076653869361651925142) (lf 139103053766869) (lf 3293509)) (node (lf 14698373275) (lf 9371810785588751548590) (lf 136904835915945) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 12101424440460528091144) (lf 2056419) (lf 125358553464916))) (node (node (lf 110510650499207) (lf 35737416572945) (lf 1531274456545771588) (lf 3522845)) (node (lf 29139004465157) (lf 136902151184553) (lf 193520556802128) (lf 3342667)) (node (lf 87971266216078) (lf 46734412161093) (lf 1941739) (lf 12215148598)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 16712016057) (lf 15772450916)))) (node (node (node (lf 872488965) (lf 10994736881380318609442) (lf 14832771277) (lf 2072801)) (node (lf 112710479093893) (lf 1482805) (lf 119311441764553) (lf 3359023)) (node (lf 14429642899) (lf 33539064504349) (lf 57731273252903) (lf 3514795)) (node (lf 1351717) (lf 8412634141899923931268) (lf 17114718439) (lf 16912908340))) (node (node (lf 2617434119) (lf 12684992677) (lf 1712209) (lf 3449251)) (node (lf 10035389090457605734408) (lf 1499191) (lf 16846135515) (lf 3244349)) (node (lf 972878684850667656) (lf 1564735) (lf 57731273498665) (lf 3342701)) (node (lf 125906229436549) (lf 127007486173319) (lf 1071986469257216176) (lf 15302418532))) (node (node (lf 40133852209159) (lf 12819243183) (lf 5704933395) (lf 3293463)) (node (lf 15944596496403) (lf 106115288719541) (lf 123709890863261) (lf 3342663)) (node (lf 10478164980977407000588) (lf 175926223028284) (lf 15638241449) (lf 123154966773776)) (node (lf 127005338443943) (lf 114912455614661) (lf 1859763) (lf 139652204838996))) (node (node (lf 84122371432581) (lf 11879702673) (lf 1531274456545656852) (lf 3326245)) (node (lf 1237015) (lf 9150449853405433594024) (lf 15504023779) (lf 3391829)) (node (lf 10805813401) (lf 55530236715013) (lf 1639370194860933164) (lf 15033720928)) (node (lf 57727649128457) (lf 1925325) (lf 8523833403) (lf 16644882534))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc8c30784e50ee1 0x1fc00d48158632 0x175416d481780e6 0x1d3438c42d385a6) (w 0xb5a40cc66705b7 0x6dc15e481b8526 0x207e3a98724903b 0xa24410c0f5054d)) (q (w 0x1b843ab87089047 0x20963ab86b08e13 0x4b416288278cc6 0x20ae07a88298512) (w 0x20b6212842102d9 0x20be02e8067000d 0x101c05180ab0189 0x20c62ec84828157))) (q (q (w 0x454419c5ed092d 0x125c2f883c4906b 0x1d5c3aa4837892a 0x12542e9849a9073) (w 0x174e1c88484892b 0x20ee14d829902b1 0x1e463d982fb0f21 0x20f6354874d0ce5)) (q (w 0x1b22151c2a302c6 0xbe43c8483f8ea6 0x192c3a886ee85f3 0x1400080a707ee) (w 0xbe417a8798800b 0xbcc3cc40a78f22 0x1d3435442ef85de 0x1561db805485eb)))) (q (q (q (w 0xbe639987470e15 0x1bfa325c5c70a11 0x1c2e38b86a98ea6 0x1b3438ec71f0e39) (w 0x20fe41f86a68f23 0x1daa420c3b50931 0x29c3b2876705ee 0x1d963a68700814f)) (q (w 0x11f60b1847d0ce6 0x1e723b3c3890901 0xbbe177878f05f6 0x126e2f683b70935) (w 0x1b1a3c7c3b70929 0x6cc1144843904a 0x196632c8106908b 0x5da423c3890911))) (q (q (w 0x1ac4161484982fe 0x213614482a89097 0x197a427c61d0f69 0x210c1b046378c6e) (w 0x19d632186748cbf 0xfdc34d87130de9 0xa5c15b4851843e 0x21561db801a90a7)) (q (w 0x19cc31f870108fd 0x1a72380c4cf02be 0x120a34ec21f0c76 0x1724284485788c6) (w 0x196e3a5865a90b3 0x101a42dc4e50905 0xfba42ec4d909c6 0x198242fc3ed083a))))) (q (q (q (q (w 0x1d4c35346618c76 0x1e243e1801a90c3 0x218e38f86ac8f87 0x219623d82a90e0a) (w 0x219e25484b70fc9 0x219c3e784ab0f91 0x1c9c3a3870290cf 0x13da434c50908f6)) (q (w 0xedc24c470b8e16 0x1c2e385847e90d7 0x2152382c71f0e09 0x1d5c396485586de) (w 0x21be2e5847a90db 0x16a234dc69b043d 0x17d416c48718872 0x6640cd877710e7))) (q (q (w 0x21d6421835e8eef 0x21de32386b1058d 0x1f4242ec85d0905 0xb415d48798c3a) (w 0x138420f833d07e2 0x101c00d83890912 0x21ee2f0846508ce 0x101c14b84bf0bc5)) (q (w 0x120c1c883890036 0x211a1c4c87b090a 0x1194203884789c6 0x16542df487b90ba) (w 0x21fe046813a90fb 0x21f240bc149102d 0x6c242839b072e 0x2206231836f023e)))) (q (q (q (w 0xb0a441c463092d 0x21d41614885868e 0x1d343654875868e 0xe3c28b48878d16) (w 0x222e30385e29113 0xe22446c44f07e1 0x7b4110822510f6 0x223e19188748713)) (q (w 0xe22448c61d0ed9 0x66417682f105ca 0xa9a1c4c4b10bf6 0x12fc24148938b96) (w 0x118c42e489588c6 0x225e029836f0786 0x1b9244cc62505f9 0x226e38c86e58e9a))) (q (q (w 0x1d3435a489d87b6 0x1d2c31746b58eb2 0x22860038697113f 0x1a2a451c3350451) (w 0xcbc45148a58e9a 0x1c44f86f0865f 0xc44304489f87ee 0x228e14d85e305ae)) (q (w 0x178c06e83150c11 0x211415c48a7852e 0x22a614482a4908b 0xae2455c74b0de1) (w 0x1d4c37148ad8526 0x136c26248af8dfe 0xa5411448b1829a 0x22d61a383609167)))))) (q (q (q (q (q (w 0x8a245bc2890585 0x1422198c3310672 0xc3c1ab48b9834a 0x18e245dc17b02ee) (w 0xa5c06e46398c76 0x14542dc82168c77 0x141245ec2f10372 0x1bfc39284770b8e)) (q (w 0x8fc11447258c7a 0x206c15c82b706a2 0xa642f148bf8526 0x1ae438f870c9183) (w 0x2074429801a8e1b 0x230e0d28202903b 0x22da462c2990451 0x180c2f148c7868e))) (q (q (w 0x133c07c84789193 0x6942a185089197 0x233e2e58476919b 0xd7a468c5850a25) (w 0x234e153883f907e 0x1ba2386c70d058d 0x191433648d58e3e 0x235e1bd84768cdb)) (q (w 0x2366318862f000d 0x11e2425c6471095 0xd3c16b48db8b96 0x22be45783d8869f) (w 0x5e246ec54307b1 0x10741ce48df8296 0x238628a85bf006a 0x101c471c4691115)))) (q (q (q (w 0x15dc2c385850452 0x2386470851291cb 0x18b246ec07111b9 0x167400387410ea2) (w 0x64c08184f10ae2 0x1d0616182c90c2a 0x6640f488c505ad 0x231416888e4918b)) (q (w 0x15dc2c3819903d2 0xff41ff88a285a3 0x145401a801b073a 0xad2168c2d10a26) (w 0xb6c34543ff8526 0x1a2e322869085b7 0x8a2348c6450d75 0x3d442646bb83be))) (q (q (w 0x228e0a58228909b 0x87a322c6450d5d 0x108c1ce46af9142 0x22f428a8517005e) (w 0xb9445648a18372 0x231644d84f6917b 0xb0a34bc697043d 0x1bc41fb48e78b92)) (q (w 0xccc196822891d3 0x23b6178881d11d7 0x15f42ed830d1089 0x13dc44d83d4908b) (w 0x23c630e881291df 0xbc43cd48f38c36 0x4c407a80710f3e 0xbc440e48f5825a))))) (q (q (q (q (w 0x23e62c1851491ef 0x23ee35387530cc9 0x1a9c37f886f0551 0x23fe40f868891fb) (w 0xada480c75311f9 0x3d41544903847e 0xd1c32f8884920b 0x241e3a386e68cbf)) (q (w 0x26c12549098cd2 0x243604c816e9217 0x243e31e86ff08fd 0x13da488c6cb06c1) (w 0x206a489c1331032 0x209c099491585ca 0x4c248bc0f5116e 0x5544534919904e))) (q (q (w 0x5f400e801b08d6 0x93413182610e82 0xa442e286110332 0x71416480ff110a) (w 0x1aa43324155868e 0x1a4099847b114f 0x133423b491b81e6 0x1bc431e83f70dfe)) (q (w 0x18bc1b086310d92 0x246c3a0800704a6 0x7b445087fb06f6 0x1e7c081861502aa) (w 0x13c42e285cb0522 0x221445b82c909da 0x179c28e86b10eaa 0x1f4423881c50332)))) (q (q (q (w 0x1f143c5880b1012 0x1a0aac7a3068e 0x40c314c62b0c52 0xadc19488f50d7a) (w 0xc643e2878b01de 0x1e7c148828f050e 0x22843fd462b8512 0x11ec038837b0f36)) (q (w 0xa243cf862b0266 0x18ae3e884710b96 0x4cc1e8847509ed 0x22843cd8071040a) (w 0x145c0cf89050f3e 0x11c41ba837b0ff6 0x5340be46bd8fa2 0x98c130813101fe))) (q (q (w 0x1e6c0f6840700e2 0x66447088a10b0a 0x1bc640587d108e2 0x237437fc8f70f35) (w 0x3bc3b986f10ff6 0x14c0cc83a306de 0x1c437f46f18fa2 0x6641b786f10266)) (q (w 0x20da378c7d100a6 0x116c3cd82170bf2 0x15c03880ff033e 0x245c415890508f6) (w 0x1af4378879f01ea 0x1f4402981c506de 0x246a35ec7a3068e 0x1af42e5862b06fa))))))) (q (q (q (q (q (q (w 0xd7c136822f0632 0x1b8437e871506c2 0x198c34386a50d8e 0x14c1b781550c8e) (w 0xeec295852d0a52 0x1e8c1a383b50fa2 0x239428a415591e6 0x237447e87fb033e)) (q (w 0x18ae07a83a306de 0xdec3fd88e50a25 0x1904373862b06ea 0x4cc33286690c7a) (w 0xb94165879f01ea 0x18ae038819906de 0xb460cc85e705a1 0x3d40cf88bd0f3d))) (q (q (w 0x19a43478133040a 0x1b9c37486410c86 0x1fec1bd854311ba 0x17ec248848f05a2) (w 0x7a43cd80710c56 0xe8c1b7815503c6 0x14a402981c50bce 0x18441dd84710a56)) (q (w 0x5561da87d111e6 0x554168c6250f69 0x23ca0aac8910c3a 0x23ac15b462b868e) (w 0x191e27788f28c87 0x5560aa86bd8fce 0x19a4373c7470d19 0x1bc609982010dd3)))) (q (q (q (w 0x67c0d285170ff5 0x1c36386848c8dff 0x4b23a0c6451209 0x7b23aac479114e) (w 0x4c241bc19911da 0x20bc00388a18206 0x199a317c6310c5e 0x20be36586318e9a)) (q (w 0x67c10048e1825a 0x55630e815491cb 0xe22476c0690265 0x14c2f3836f0762) (w 0x17ea1c4c52b0a52 0xbc00d48f58962 0x85c2f08297090e 0x20740d9823d0572))) (q (q (w 0x6dc233801a91ef 0x23dc45982b90bc6 0x100c202883709d6 0x128425883c307f2) (w 0xbc440e85fb108a 0x14a42f381e303be 0xdbc0cc80530a56 0x13cc30e879b103b)) (q (w 0x211630d8608906f 0xdbc1e184030c3a 0xe6c28b48b380a6 0x23f600d887d11ef) (w 0xacc45985e308ce 0x14b429485e7055a 0x88430e81990a56 0x10d41fc825d044a))))) (q (q (q (q (w 0x89c1c4836f0786 0xa5c47e42ad80a6 0x10d41fc82b91167 0x21f247ec36f0786) (w 0x245e00d887d837e 0x10d41fc85e308ce 0x23f4158836f0786 0x89c12e8389055a)) (q (w 0x14b4295861d0442 0x179c0cc80530a52 0x100c112861d108a 0x89c1c4836f0786) (w 0xbb419e42ad80a6 0x1284231885d0bf6 0x179c1b782ad0776 0x894110861d0a52))) (q (q (w 0x10fc44042ad844e 0x199c31f871909ee 0x1c426380ff0262 0x118c43c8483092e) (w 0x14b429485e70942 0x664029861d1122 0xe2412e8221106e 0xa5c48b42ed844e)) (q (w 0x22ca19ec2b7057a 0x14442df463f855e 0x6c0e18467090a 0x17e431f82bb10fa) (w 0x14ac2968529067a 0x13cc30e881d0332 0xfe4156825d0442 0xdbc17683c3086a)))) (q (q (q (w 0x89e02982270712 0x1c41b1882f0261 0x802156c7c90f56 0x1f4c1b18071110e) (w 0x1c409842ed8f6e 0xab427782ec867b 0x6fc2ca85bf04da 0x245423380ff0036)) (q (w 0xc3418586170bc6 0x101421a82290656 0x12c418c83c307f2 0xadc0cf823f0942) (w 0xb9414988bd0bf6 0x207441b822703da 0x66427985e706de 0x14b42948053038a))) (q (q (w 0x1f7430e88910a56 0x1f72113c61d02aa 0x4ca0aac61d02aa 0x150c10242ad81e2) (w 0x21743b942ed834a 0xa2443a880b0646 0x7141b782d10f46 0x18741dd84630942)) (q (w 0x13bc3f3432b82aa 0xf0c258887a8713 0xe22202c05306de 0xd7a195c61d0656) (w 0x128444b45f98d92 0xa9a202c405076a 0x23ca31fc66b10c6 0x2424098432b8656)))))) (q (q (q (q (q (w 0x1ede14180c68ccf 0x12223e4c61d05a1 0x187435e481d8736 0x1bfc1ca87fa906f) (w 0x1a9c34682ab05da 0x19a4203863d0c82 0x178c09988950cca 0x1dcc165832301da)) (q (w 0x1f4420285fb00e2 0xed41dd84a108c6 0xdbc405879b106e 0x14ac29481c50bce) (w 0xcac0f181550c3a 0xbb20aac8910f92 0x52406e42cb80e2 0x89c0aa879e8657))) (q (q (w 0x1e4427b41558c3a 0x101630e879e844f 0x18f60aa852b85e6 0x18f42fd84ab106d) (w 0x18f60aa85290bce 0x17ea320c4cf0ee5 0xbac29485e70956 0x1a3630e86bd02aa)) (q (w 0x1a1a353c61d0fb9 0x205c09d46bd8eae 0x9dc3b1811502ea 0xd1c1b7819906c2) (w 0x1d5c36384ef0fce 0x5d60e288c70d62 0x1d8a37fc289111d 0x5d40c3836104ee)))) (q (q (q (w 0x98c13086ff0ee6 0x1b1c17d81ed0f36 0x1ac425587570bf6 0x13bc1a388c70fce) (w 0x6640e286250f6a 0x179c47987a300a6 0x187431e81550a52 0x20fc15241558d1a)) (q (w 0xc5418985e282eb 0xc5613b83628627 0xb22294c2f30bf5 0x145231ec3611086) (w 0x1bfe28b868d8846 0x1fca3c8c43509f1 0x12123f9c1550c46 0x1d5c391481788c6))) (q (q (w 0x186c3f946b18d62 0x20de25085fa8fe7 0x17ea374c6e90265 0x2b4064483f8ace) (w 0x21763a68758908b 0x179c2a584ff0a69 0x484235849890c7 0x4843e1487b8bea)) (q (w 0x14402982d890fb 0x223e120816e9103 0x16662cc859b10a1 0x14c2384c70907b1) (w 0x1c7c394489589fe 0x217642e8730912f 0x1cb2399c7470e65 0x1d1c39346bd8d7a))))) (q (q (q (q (w 0x179c2a585fa8e4f 0x9ae056826a8e5b 0xae23a3c14b062d 0x18e400348b38bbe) (w 0x15242f885348c73 0x1bc1ee48fd89fe 0x245e056817a9213 0xae248dc0a90191)) (q (w 0x98416c491d837e 0x148a48fc2931036 0x17cc40d492189fa 0x240e48182b89037) (w 0x1b3a491c30d0bc5 0xc40b746cf8da2 0x22fe48f88be924b 0xae4242838f0385))) (q (q (w 0x225e44b866a924f 0x120a398c74d0e61 0xe2c289474d89ba 0x13fc29749298b0a) (w 0xfdc45586d49257 0x175c28c46d5870e 0xc412081c29157 0x15f43044241832e)) (q (w 0x16a62bc85a88afb 0xf121e3c36f078d 0xdcc28043c586de 0xf0e1b783c28a03) (w 0xe82237c37108dd 0xdb41ce43a186da 0xe7e1b6839e873b 0x7c20f6c19903d9)))) (q (q (q (w 0x6640f741f18332 0x15de2bb859483df 0x7020e1c1970385 0x15e443841c1832e) (w 0x16562f589148af3 0x205a304c5e9106d 0x15bc2c048378946 0x15fe2b7857e8b03)) (q (w 0x75a0ecc19103b1 0xd941c341d78322 0xeae1b383aa870f 0x6b21d6c3670759) (w 0xd941c241ad831e 0x16762b8859c870b 0x6c20d7c18f035d 0x48c24d41b1831e))) (q (q (w 0x16662b885988937 0x1a055c0150155 0x18b400346358c6a 0x1e31980068c5b) (w 0x87a06ac65301a9 0x1a5410f46338d26 0x87e34c821e8ca7 0xfda12dc69f04b5)) (q (w 0x1bbc1fb46938dda 0x1a6637983f68d2b 0xfda34fc6f507ed 0x1be420d43f78dee) (w 0x17363a485cc8837 0x96a06ac75701a9 0x1d4c20d425b8eae 0x19ae38f866a8837)))))))) (q (q (q (q (q (q (q (w 0x194233bc6d10ced 0x1d3c32b46518da2 0x18ce3a786328caf 0x18b2349c74f0d25) (w 0x1d44329462d8ea2 0x1a563a886948ca7 0x1a0a33dc74b0cf5 0x1d2c36d46838e96)) (q (w 0x1e3a180068da3 0x1a6210fc743043d 0x1c4c36b46998e86 0x1b6e38986dc8daf) (w 0x1a7a31ac7130c69 0x1b14326469f8e26 0x19fe362867e8c9b 0x6a338c6c50ce1))) (q (q (w 0xdc400d44018802 0xdb61b6801a86e3 0x6a1b7c36f0035 0xfec00d437386e6) (w 0x1b163c9801a87f7 0x6a36ec7bf0035 0x1f1c00d46ed8f4a 0x1bce3dc801a8ddf)) (q (w 0x101a00dc7bb0035 0x1dec20340198032 0x3e00784068deb 0x1bd200ac015080d) (w 0x67428044078f0a 0xdce0ce83728a03 0x1b72362c7750d89 0x1de437646dd8f06)))) (q (q (q (w 0x1bbe3c686ee8ddb 0x6a379c77d0de5 0x24055401b8efe 0x142e0d2850a8157) (w 0x1bd60d288590549 0x1aba37bc3230ee5 0xfc237cc28d0516 0x115c389c55d071e)) (q (w 0x240c01681c28e3f 0x207c37a47438572 0x643e146f590c2 0x1d26403800f002a) (w 0x78c3a5c5f30a69 0x8c420a88508e9f 0x1d4628385090ade 0x1224241846706d9))) (q (q (w 0x1d5e18c83628ea7 0x5ba1c2c6d30709 0x117444f42418482 0x229c23f46d388be) (w 0x3bc3bdc1330eeb 0x23141ee4783899e 0x95418188508f0b 0xd8c1b0845d0346)) (q (w 0x1b2c23c8209040e 0x19a431886a90dce 0x14223c9c1330cca 0x11dc2e382bd033e) (w 0xa9a3d2c6a9103e 0x1ee643086a910de 0x1eee0e481cf0d5d 0x24823dfc10111b1))))) (q (q (q (q (w 0x63c10147c7839a 0x11a445848598322 0x47c06e486f8c06 0x52414b887188d6) (w 0x42c003865c913f 0x18e2458c03f114f 0x3cc07188c58206 0x4b248ac1330262)) (q (w 0x18e2496c10101c6 0x2454497c06700ba 0x404162492d925a 0x71c34e8639051e) (w 0x81c0d381a30396 0xa4416249318412 0x24bc49849338202 0x4941a7492f9266))) (q (q (w 0x1e842fa829305be 0xd3e264847685bf 0x1b02498c19f0575 0x82210fc329043e) (w 0x1952360c8a51262 0x10940514655800e 0x37c07588b09263 0x19b40998131040e)) (q (w 0x37c09648b18d16 0x73429249358202 0x1a44345892e926f 0x1d9e27087669273) (w 0x127c2fa8125092d 0x37c31a493b88c6 0x5400c86ec927b 0x171416146ed801e)))) (q (q (q (w 0x1c41bd83dc927f 0x26404180ca9283 0x246e03b891a9287 0x1e3a3dfc1030f7d) (w 0x251e3e189458246 0x118c4a4c49f0905 0x4c407588c49297 0xe7a462c133126a)) (q (w 0x5bc24384250066 0x21ae091886a926b 0x246e4a1891b0f85 0x253608f81230f85) (w 0x185243ec12710f9 0x11da4a7c25104a6 0xc024a8c36906ca 0x254e15e82bb0526))) (q (q (w 0x15bc34987390b01 0x93c49f894e92ab 0x18cc350495784a2 0x1a4c37d427b84f6) (w 0xed424944498892 0x16024acc5f10df7 0x127c24b495b8462 0xd4c135495d88c6)) (q (w 0xd9c1b288dc84d7 0x257e33083f686cf 0x2586128824f0591 0x6460c8818f0409) (w 0x254a07ec65501f9 0x1042924655833e 0x94c127892092c7 0x19c079813292cb)))))) (q (q (q (q (q (w 0x11fc1c086d292cf 0x14824a8c95108f2 0x18e2217c42f0866 0x69c0998131019e) (w 0xfc4b141fd83fa 0x1486207895a8867 0x134a4b1c4fd0a09 0x236438880e301be)) (q (w 0xb724b4c8e90d32 0x1cfa4b5c5f5024a 0x1cfe2b7895b0d3a 0x14ba4b6c4190a09) (w 0x118c243496f876a 0x3f606780fc92e3 0x4ca4b9c03506d9 0x111c1ee497580e2))) (q (q (w 0x60424f893492ef 0x25e6231833710b6 0x812450c05d1141 0x13944bc497b804e) (w 0x38c069847892fb 0x25fe1ba897081a7 0x26060d380670411 0x4c4099803f01f9)) (q (w 0xe8242cc859040e 0x8224c1c3eb084a 0x9044a946558caa 0x254e0cb89728483) (w 0x7cc094868b0ca9 0x1bb63d886ec8cab 0x103e205840f0e49 0x15ce2b785730a09)))) (q (q (q (w 0x13aa3d8c5ff0c29 0x10f24b9c4850842 0x2bc22685a10776 0x261e00c836e930b) (w 0x262604d858b0495 0x1d1a36ec00f0db9 0x13b41fb498b8c0a 0x1a6a4c6c0cf0c72)) (q (w 0x14c24c7c26f04e6 0x1bca4c8c5a303d2 0x1f8c00c800f002a 0x264e0c0891a8fc7) (w 0x9b422c8995913e 0x228a4cbc2770ec2 0x60448d81790506 0x81a451c8070f12))) (q (q (w 0x21624ccc361110e 0xdec336868b1162 0x13dc3c2872106fe 0xd144cc485980e2) (w 0x184431348b1838e 0x17d443e84969337 0xa5c4818926933b 0x267418089470ba6)) (q (w 0x249e23185d30f12 0x17d41db81270931 0xc74367835e928f 0xf6c42886eb0686) (w 0x12743b883a309a2 0x20143c3846312f2 0x9024bcc4c70f82 0x9063b883370302))))) (q (q (q (q (w 0x1d844bc87db099e 0x4a413b826f04e6 0x1fe42a187b303e6 0x25e626387cf00e2) (w 0x195636787570ca9 0xe8c3ed84630939 0x195437583db1282 0x1fe42a184f512f2)) (q (w 0x13c43d987cf00e2 0x227427b475789da 0x13f40e78524913b 0xeec3ff80eb0c72) (w 0x25c427084d70e92 0x4cc1ec80cf06ea 0x21b431886e50262 0xc741af86c70d96))) (q (q (w 0x21441a1897d0ee2 0xe8c44e844307ee 0x20143c38463093a 0x1c43fc85430f82) (w 0x9dc3b0827304de 0xe8c4578476839f 0xdec24b849508b6 0x22be3e787db0976)) (q (w 0xd0c1a483250d35 0x26324bcc36106c6 0x4c40998207007e 0x25e43658631114a) (w 0xf644be837f0ee2 0x110c37587610d3e 0x216432a83a3088e 0x22bc23181cf093a)))) (q (q (q (w 0x13c427681250eae 0x13cc09486191022 0x1f044028787053e 0x1fe42a1880f0f66) (w 0x1e842fa87cf00e2 0x186440741cf8fca 0x81c01f89688eaf 0x229409881331302)) (q (w 0x134c4bc86cb0c62 0x150c349869f0e1e 0x117423b470f80e2 0x18c4365835e90b3) (w 0x2316462831d115f 0x13444c0c3f710a2 0x9bc13987610482 0x1e1c0f9812904ee))) (q (q (w 0x1c43d987c1100a 0x104c3874241898e 0x1954375894107ba 0x20143c384f50482) (w 0x1fe42a1880f0f82 0x13c43d9834700e2 0x24cc317424189da 0xde4348866d11d2)) (q (w 0x13dc3c2872106fe 0x24b21bfc0710a86 0x1f6c1bd87a50cca 0x23143b8833712fa) (w 0x9bc139876110a2 0x1fe42a1878704ee 0x1f0440283f700e2 0x2094452892e8c5f))))))) (q (q (q (q (q (q (w 0x18bc1b086c70d96 0x9041bf844307ee 0x20143c384f109da 0x1fe42a1880f0f82) (w 0x4a40f982bf0602 0x1d5c40887b3068e 0x73e3f287cf039e 0x9fc45183510451)) (q (w 0x11640c0891b0506 0x25a120c8070f12 0x2f41a48237000a 0x193c1b08363017e) (w 0xfc47240058d96 0x4cc4b389690576 0x1431888a50262 0x9043b0806b04ee))) (q (q (w 0x1dc43248337113e 0x13d426684cf0d26 0xa4c3e088050f0e 0x1f6c09284ed09e2) (w 0x902002c80f1276 0x57a04bc125113e 0x229c22480d10822 0x19dc38b812d09ee)) (q (w 0x254438386a90cda 0x1d8404b877101de 0x1e1c033805d00d6 0xf243f287c1100a) (w 0x9dc05e40bf8f42 0x1dc401e80970ec2 0x259c06980ef114e 0x194435481310266)))) (q (q (q (w 0x13dc39087170cda 0x1e843f287c10f0e 0xe043c18770817b 0x20143b08449012e) (w 0x4c204bc3c90f82 0x1a3c05d866b007a 0x67c10f8209046e 0xaec46c83430692)) (q (w 0x38c079836106c6 0x1b043c986cb0c9e 0x109a01ec277053e 0x16241c6809f09ce) (w 0x16840f587490f86 0x12742ee852f0a6a 0x14ec29f87ff076a 0xcdc44f886f007a))) (q (q (w 0x1f0440287870ee2 0x1f6c09282930bea 0x4ca01ec80f1276 0x3bc4bc80bb905e) (w 0x1114474869f007a 0x2f421f809704ee 0x24ec3ed8005017e 0x20143c384f109da)) (q (w 0x163d087e50f82 0xf627384db0e91 0x1fe204bc6050c1d 0x1ecc3ab8811000a) (w 0x127c4934005839e 0x1b2c4cb8360817b 0xfdc3b8892d0c62 0x20143c384cd099e))))) (q (q (q (q (w 0x18d44c740bf8f82 0x1a441af8933063a 0x1744a887070d9e 0x26020afc0ef00ce) (w 0x1dc40af87830702 0x9cc3b08459132a 0x1e1c136827704de 0x57e05f87c1100a)) (q (w 0x1ffc43789850e91 0x3bc3b0853f0ee2 0x25442048445081e 0x24b44b384f707ee) (w 0x1aa4318871d1142 0xd8436486cb0d9a 0x2f43ed80bf02be 0x7cc09484f109da))) (q (q (w 0xd1c3e088050f0e 0x1fe40e780050f66 0x1f943ab8811101e 0x2f64a68494800b) (w 0xf7205fc6bd040d 0x8120afc669120e 0x13f40e6850911fe 0x1b4445083ac839f)) (q (w 0x23a4336886d0f8e 0xde439087150c26 0x22743c284f706fe 0x13b427880710a86) (w 0x9060e68204846f 0x141bfc621101d 0x181648c82c8800b 0x14fc3e384310a49)))) (q (q (q (w 0x2562218c1cd09fa 0x312309c49f08c6 0xfba0b9c0cb02e6 0x1d22317c551076a) (w 0x1eca324c44b089e 0x10841cf464f86fe 0x2c328c483090a 0x19de41389328cab)) (q (w 0x23a41fb88d9125a 0x1c443c80048d1f 0x1b062d185368d27 0x22fa05dc0bb06c1) (w 0x494172861d1016 0xb9409287770bd2 0x12141ba83d88e1f 0xe8c0988669120e))) (q (q (w 0x128424b849301fe 0x1e8a3bbc5e908c6 0x1438787938c3a 0x228e007839e8e1f) (w 0x231624184850842 0x1f4c472c5430eed 0x14241b287509233 0x71c0fd81f509e2)) (q (w 0xd840c985c9051e 0xd1c16282c909da 0x2094332881f1232 0x4c431886cb0cc6) (w 0x17a4250849701fe 0x7ec1b0419388c6 0x1ff43bb83470592 0x198c41281930f9a)))))) (q (q (q (q (q (w 0x3fc09886310d96 0x118c2f484a1092e 0x1a4439a41938c36 0x13c4276869e8ea3) (w 0x22840fe82048eef 0x7f6336868b1272 0x23a23e6c26f1161 0x1852458c4f109da)) (q (w 0x1d140fe859d0eba 0x13b4278877707ee 0x236433b813083fb 0x1ec44c746778f7e) (w 0x1bac37089391072 0x1b442ce83ad11ba 0x1ddc45883f70e8a 0x13b427883470a86))) (q (q (w 0x140c986a68da3 0x1e9c47287a88327 0x1a4c00281930f5e 0x87c43a41938e1e) (w 0x102434747a78bfe 0xd3e22e834e8f5f 0x23761a3861b1019 0x241c28285211281)) (q (w 0xb0c35986b7103e 0x19dc39d8697051e 0x150c27e81cf034e 0x1486302810306f6) (w 0xa3c425c84b0d0d 0x68c2908697040e 0x150c0e781a70cee 0x1486302810306f6)))) (q (q (q (w 0xca4103888706b5 0x1afc290821b04de 0x73c0d381a30cee 0x1814081837b0a86) (w 0x1334221823686b7 0x1e9a0fec54303fa 0xd6c13981fd0b8a 0xa7c47987cd1332)) (q (w 0x18ac1bd87830a86 0x8de30e87c483fb 0xf6436f89210759 0x19b443688d5122a) (w 0x15cc39587230e52 0x150c0fe83f50ae2 0x18ac302810306f6 0x23fc28441fd846e))) (q (q (w 0x63e0c781950322 0x194c4c781a30411 0x11041d686d90db6 0x1b9c483894107b2) (w 0xd0416081310cd2 0x7342a1837b031e 0x1b420c8c1cb038e 0x3cc3474195899a)) (q (w 0x1e143bd84410886 0xdec0c7819509da 0x71c0e688f30a86 0x63c0fe81910396) (w 0x14220cac54306f6 0x1b3c40f836103ea 0xdac1b386eb0dc6 0x63c0fe8191032a))))) (q (q (q (q (w 0x20320c7c54306f6 0x1c8c30d88390c2a 0x15d42b8857311ba 0x21e42a1837b031e) (w 0x64630e87fa831f 0x6563fb80150db9 0x213c002818f0321 0x1c3c34980050326)) (q (w 0x64e2508484831f 0x128424141f588c6 0x2fc29241fd88c6 0x2fe29f84fd039a) (w 0xb06266844509ed 0xd6e0cd81970569 0x63e0028625031d 0xd9e24e85dd0a69))) (q (q (w 0xdae1d783b7130d 0xfd636388250589 0xfc2290c4630ba5 0x17162288575871a) (w 0x257233bc3af0925 0xe841f6468f823e 0xb943c943ed90be 0x118c2494693800a)) (q (w 0x47c30e86ee8d7f 0x1bba368c5e90932 0x118c43585210d1e 0x101a36dc5e9094e) (w 0xdcc1b7819b1192 0x1b4436d87670d1e 0x118c290867710d6 0xfba290c4a70bd2)))) (q (q (q (w 0x7b2347c4590106 0x1b6e29a852f04ca 0x1a3e377868f0ec5 0x53413f88eb02c9) (w 0x24420b2c1811286 0x5943b946dd8c62 0xe34006880b001e 0x116404183f10066)) (q (w 0x202c00741658ec6 0xebc0b286ee8e1f 0x227c3b941658d1e 0x20c2e2416582ca) (w 0x129c30e81648b8b 0x11641f741658bee 0xedc30e876300ee 0x11ac36847a7894e))) (q (q (w 0x1e9c253868f0016 0x47c24b468f8c3a 0x11a438746d188d6 0x4b407f84970e1f) (w 0xdd423f87070cda 0x116404185c507e2 0x3bc36886ef0ec6 0x1a3c1d787dd099e)) (q (w 0x1e9c25385e90c3a 0x63c29087a702ca 0x1402041c0050bee 0x24c1f641658af6) (w 0xfbc01783e88127 0x73429f899887db 0x14063ef87d9068e 0x124a2bdc70f0925))))))))) (q (q (q (q (q (q (q (q (w 0x113c2bd468f88d2 0x4a404983ed0896 0x1f5a049c0b703e6 0x48c24a40b78a02) (w 0x2fc40140938126 0x2fc40045018ffa 0x1ef43d78194817f 0x11a405f87f50f02)) (q (w 0x259c07f849708d6 0x1b2c31881311142 0xd1c27884ed06c2 0x1ac13b80b70a02) (w 0xe8c1da83af0f6a 0x17a430e861b0126 0xb6c1034093894e 0x14840498692816f))) (q (q (w 0x140c785f70106 0x24e0e689988107 0x129c2f48083107d 0x15f2041c005031e) (w 0x11ac1b840bf897e 0x143128082831f 0x65604e816e8107 0x31e13f80ad018d)) (q (w 0x1416dc61d0fcd 0x2a406040058106 0x140603689768107 0x124a290c96506c1) (w 0x10b427b457b8746 0xd140e982c28afb 0x1efc0ea82c68bef 0x1a4e34d86970c6a)))) (q (q (q (w 0x11fa387c27506c5 0x14c23c0c38301e6 0x1794308852f0fe6 0x5dc13380b48bcb) (w 0xed443d47a782f2 0x1ef626e84888f5f 0x146a3e6c11b0279 0x46c24b47d78b0a)) (q (w 0x1fd62a785fa8fe7 0x125a3fbc07b06e1 0x183a401c5e908d6 0x6f428a480d8b22) (w 0x554298483f8b0e 0x13fc28a485f8a5e 0x237603f813890f7 0x23962a584ff0a25))) (q (q (w 0x217a47fc4630931 0x24462f3854b09fe 0x17ea17cc2f90a49 0x24662b08915894e) (w 0x23fa42ec85d0c29 0xdec23f48ff824e 0x1236082848c9237 0x4b2493c4ff0bc5)) (q (w 0x3bc26787758eea 0xadc14b8952925b 0x24e6243892f857a 0x250607784cf08fd) (w 0x14ba4a1c3910911 0x128c41a43b18762 0x17c44b7495988c6 0x25a607c82a692bb))))) (q (q (q (q (w 0x7024b7c5f10931 0x17c442049778486 0x25e61c784849083 0x1caa4bec4e50c1d) (w 0x128424b49818c8a 0x60c43f49878bd2 0xa9c41e816090ff 0x1b243548940931b)) (q (w 0x120c2108484932b 0x25ce4b98482932f 0xd821fac3f506bd 0x241c1ec499d84ee) (w 0x48c1de8494933f 0x13c25384949343 0x2696091849c9347 0x7024d3c39d0a2d))) (q (q (w 0x167c2f245938b26 0x179603681308b3f 0x1d9a350c6a104f1 0x12723b3c463093e) (w 0x128c42d43bd877a 0x112c1f8485b88c6 0xf040f288fc9353 0x26ae1c7848891fb)) (q (w 0x25e24d6c4670905 0xd1c16249af88ce 0x26ce2ab85fa9363 0x21024dac6e50d95) (w 0x268c29a49b788d6 0x15541da85e90db6 0x1d0a4dcc4ff1347 0x27406547438122)))) (q (q (q (w 0x8dc3e049bb88aa 0x26ae25989aa846f 0x125a42bc4a310ad 0xbac2fd49bd88d2) (w 0x27062ee8512937f 0x177428b89770a25 0x270e03d814092ef 0x144a4e2c5f505b9)) (q (w 0x78c16c49c78b56 0x272e017813e9393 0xa9a4e6c5f51105 0x14524e7c2d7050e) (w 0x1d0c09f49d18b56 0x274e2c385148e87 0x125424b83c1031d 0x12ac4df418f8be2))) (q (q (w 0x8524eac5f50ab6 0x23024ebc1df04fa 0xcc404b48c18be6 0x3ec31c49d98452) (w 0xc3c0ac49db81d2 0xc3e185822882b3 0x5da37cc6f9054d 0xeec24e415982b2)) (q (w 0x4b205ac0b513bb 0x9dc05d48af915e 0x12d424240bb80d6 0x27861bd850893bf) (w 0x4ca44ac1e91129 0x178415c49e380d6 0x118c24f897893cb 0x1e1e30e878693cf)))))) (q (q (q (q (q (w 0x127235ac6b50c29 0x1e1c3c549e98746 0x1e2e22384f68f0f 0x1272360c1df0d81) (w 0x10e41e149eb81fe 0x17ea4f7c53113db 0x26fa4f8c5eb05d2 0x24409d49bf8bd6)) (q (w 0x27d620684d293e7 0x167a44ac5f31129 0x4444db459f8a9e 0x27de02b8204936f) (w 0x261a4fcc0350739 0x12cc4d7498788c6 0x26de25489b6935f 0x217a38fc4ad0e3d))) (q (q (w 0x179c493485f8bce 0x23fe2fa88fe93f7 0x1b024ebc55313ad 0x17c405a46c18aa6) (w 0x73e29f81ce816b 0x14ce29985d10a6d 0x195229bc53f0f8d 0x1034207465588ce)) (q (w 0x1e640478760881f 0x132426683f6811f 0x22e627e88b88f8f 0x24f63c380eb1279) (w 0xc0c06784330d5d 0x80c15482a504a2 0x1a2c32288b7058e 0x1e1c0e682890d22)))) (q (q (q (w 0x80c11782a48d5f 0xa2434586450d5e 0x212c10146af839a 0x73429f896504b2) (w 0x33c31a484b8a6e 0x142416380290866 0x218440f88250552 0x8dc14486890d0e)) (q (w 0x73429f81a509fa 0x8415440cf8f0e 0x8dc14486450d5e 0x141c20a895a8867) (w 0x80c219872b0a12 0x18cc39c80cf040a 0x13f40e6853f0d36 0x15c40d282891096))) (q (q (w 0x1732067c7870a6e 0x2552230c60108c2 0x11741c246af882a 0x180423085cd0c52) (w 0x105411880cf0d5e 0x1cac2848507079a 0x15c421882370866 0x81401d82030a6e)) (q (w 0x13f40e6853f0a4a 0x6ac15443858f0e 0xf3621089f88357 0x105615489810a11) (w 0x10c618183050585 0xe7a219c8e70a45 0x6c2230c0350a1e 0x44409e41b1845a))))) (q (q (q (q (w 0x141411a85808a1f 0xc3a282c5c70a12 0x59c0b48267048a 0x41a0bcc1791092) (w 0x91616282c3007e 0x11602280490929 0x1662133c28b1041 0x1e1c3dd430f8f0e)) (q (w 0x16663c386288ae3 0x18b2003c787000d 0x1e1c36945cd8f0e 0x18a63c386388c03) (w 0x18d2316c78711b1 0x1e1c34d46358f0e 0x1a6e3c3869c8c73 0x18ca34bc7870d2d))) (q (q (w 0x1e1c32946338f0e 0x1a763c389508ca7 0x2142357c787114d 0x1e1c4c746d38f0e) (w 0x9ee3c3827a8f77 0x3f210fc787043d 0x1e1c39f40fd8f0e 0x1efe3c387be8e7f)) (q (w 0x1be2349c7870d25 0x1e1c4ed46f98f0e 0x20862b189f08f0f 0x212e3b584a30fc9) (w 0x212c25084b50ed1 0x18d434281d68ed3 0x1a6634c87108d0b 0x1574444471193ea)))) (q (q (q (w 0x112413a86d29097 0x214607a88d284eb 0x229e3e884470ec5 0x16fa46cc5a90b7d) (w 0x6a11dc2430476 0x1fb400c800f002a 0x239e31483f68fdb 0xd7c1b183410f75)) (q (w 0xd3435a88b692a3 0x125a35ac1d30b36 0x259623585f50242 0x83a4c7c1a50551) (w 0x5ba4edc215005a 0x1aea124c249048e 0x247a35dc5330332 0x46c4e6491f85c6))) (q (q (w 0x27c617083fe939b 0x17c40f283c10a69 0x27f6129859c93eb 0x25a248ec2e31239) (w 0xddc47349698646 0x27262f989c891cf 0x23324ffc54f10bd 0x1241e14a018b92)) (q (w 0x28160d282089407 0x281e29880530a5d 0xb624d2c3c11349 0x73445b4a098236) (w 0x24662f489189417 0xa941a58239019d 0x209443082891416 0x207c283868710da))))))) (q (q (q (q (q (q (w 0x14fc27e81a50d12 0x183a11cc203019f 0x61c09d44e989d2 0x9e01381ac8d0f) (w 0x6b618d83210d35 0x14fc0e681a50471 0xa2c14685708473 0x283e0388998941b)) (q (w 0x1962508c37b1171 0xa841b146598b9a 0x230c35e89209427 0x202e30e880a8d7b) (w 0xa9250ac8a10c69 0xd1c0494a17834a 0x149e3a885268127 0x11ea026c04d0789))) (q (q (w 0x286e07a8a1986f6 0xb0a50ec1010259 0xdec3dc428f851e 0x15c42924a1f81ea) (w 0x288e31a87ba9443 0x47614d811d0655 0xe0c284432b88ce 0x104c27b41a7834e)) (q (w 0x13da512c44307ba 0xde6221837912da 0x1a402f85cd0d45 0x34c357427984f2) (w 0x289e03883dc8d47 0x72e34b81cb0c59 0x1a02514c4cd09ed 0x18e2329c1d70ca6)))) (q (q (q (w 0xb22515c3490686 0x13b44aa42c9838a 0x28be2e08522945b 0x96612a82590a45) (w 0x1e12280070cb9 0x192a291c02f0739 0x12a44f9464b86f6 0x27ce07d862c8cbb)) (q (w 0x11da403c80b100d 0x1852405c38112da 0x6c4103496d868e 0x9541ae41b1840a) (w 0x69419182aa86bb 0xc840d482aa9463 0x28d60f585349467 0xaaa4bdc02112f5))) (q (q (w 0xb7251bc1a10642 0x157428d45ef8bde 0xc9c1554a398b06 0x152428941a18342) (w 0x28ee2c881c0864f 0x8a2193c4ff064d 0x201c0554229900e 0x22fe40388be8157)) (q (w 0x23aa198c8070661 0x201c19748eb900e 0x3e403800e865f 0x6200ac8070029) (w 0x201c4624019900e 0x228e40388a2918b 0xdaa321c8070c85 0x201c4ec436b900e))))) (q (q (q (q (w 0x5e6403817893b3 0x18e235dc8070d75 0x168c1354807868a 0x1bba135c1e904fe) (w 0x6d44e94a3d8032 0x13f428349d38abe 0x2c40ac817a947f 0x5451e40b18226)) (q (w 0xc8431c4159801e 0x160c28d4a3d8636 0x66c0cb82b89483 0x142627e85088337) (w 0x5a404d814b0451 0x27c2521c33102de 0xd4411449f18372 0x5240bc435186a6))) (q (q (w 0xc840d482a482f3 0x75e12a81d6948b 0x239a086c10d02f1 0x3cc314417986fa) (w 0x5c086425581c6 0x1aa427e880a821b 0x237c114480b903e 0x8cc0d748df86a2)) (q (w 0x239e4f785348467 0x27be3b880ef0ed5 0x17ea202c4050f39 0x188c3f84a478ac6) (w 0x292e30d88129493 0x29362b4827d13b5 0xb8617482e10f39 0x1d223cec5a30a61)))) (q (q (q (w 0xbe42464a4f89aa 0x9f40ee821485f3 0x294e30f880e94a3 0x187c3f74a558fde) (w 0x296630c881094af 0x295652a8a5b89de 0xcdc15e4a5d901e 0x298652d880e94bf)) (q (w 0x2972531c25f02f5 0x13bc3f84a658c46 0x2974532ca651496 0x2974534c61d14cf) (w 0x26ce2f389b294d7 0x8a2536c7511241 0xadc15e82950366 0x95c30a4a6f91d6))) (q (q (w 0x29c63ab881084af 0x123236ec6dd0261 0x15c302448d8e12 0x57e0af81308e13) (w 0x293a539c70511ad 0xe2c28d44df89be 0x22041b74a4f8b0a 0x7c612e81f094eb)) (q (w 0x59a53bc321061d 0xf8c10a4167829a 0x6ba1f1c1e30e9e 0x6be15382a90642) (w 0x201a53cc2891361 0xc640b743418682 0x29ee3ce8228900f 0xd4416e85df0532)))))) (q (q (q (q (q (w 0x21b41c24a7d8be6 0x2426223890894ff 0x1cac391868b14fd 0xa2427e81a50a0e) (w 0x27b64f686da94ff 0x5e2540c5c910d1 0x133c3b8417986ca 0x144c51d85169507)) (q (w 0xe4c0df85169477 0x13e0278534950b 0x1b9c39981a70709 0x13f435986b7103e) (w 0xaaa0d3c289034a 0x18743d94a8791f6 0x9fc4224a898c42 0x295630e8a54908b))) (q (q (w 0x282a1d8c5a10761 0x69e1a3853f034e 0x4e251fc53f147d 0x13bc3f749f793ee) (w 0x136c3074a8b8c3e 0x264411444db8c06 0x2a3e1a8817a951b 0x1b4a43dc54910f5)) (q (w 0xe7451d4a91849a 0x25a614489689477 0x139c228809d084d 0x11ba2c7c58f0716) (w 0x230418b80db0986 0x1cc3e140db8532 0x230601989308987 0x2472498c4a31399)))) (q (q (q (w 0x1574527491d8526 0x22e629f88b8939b 0xec24c8c5f31321 0xda430043b18aa2) (w 0x1546118873e86d3 0xd9a300c5431421 0x66c53743678be2 0x66e0cd88be8e7f)) (q (w 0x2c21b2c3650da9 0x15641f140b18022 0x156629f86bc87c7 0xe1235ec53f14fd) (w 0xcdc4294385834a 0xf9c1f28a508dab 0x8a42418423073e 0x90c0e1835b052a))) (q (q (w 0x121c28889390012 0xadc2ed860f0bc2 0x70e19b82bd09ca 0x2862058c4030161) (w 0x1b409942438d52 0x21b4373838486b7 0xf9e4f1876087cb 0x214e1a8891711bd)) (q (w 0x512292c7510a49 0x21dc3314145860e 0xbe42e4870c8ea3 0x1ac36e42f9820a) (w 0x21de03f813a8dbb 0xe7245fca631175 0xb5a1efc3df083a 0x131246fc5d10bbe))))) (q (q (q (q (w 0x280c35d415782ae 0x1aee11285a313ae 0x5400c800f06e5 0x24e64798810922f) (w 0x1daa501c61d0f11 0x20640964a118c3a 0x293e30e87da9033 0x8a2528c61d14b5)) (q (w 0x6ec47b425f84be 0xc9431c4a5b89fe 0x10741cf4a63863a 0xaac116836294df) (w 0x155447a422d8642 0x2a4e13b820894ff 0x101c00a801906d9 0x121a1cac39b072a))) (q (q (w 0x3c451801906e2 0x183a451c407002a 0x28ac1b04a958b56 0x8265098208952f) (w 0xd8c1af83430f75 0x2a6623283949427 0x826367868b0411 0xa92521c1811485)) (q (w 0x71c45b4a9b8b96 0x2a40614a9d869a 0x2a7e17d89b28187 0x25e250bc289142d) (w 0x160c1c7855d1382 0x1d8403687ce9383 0x19144bd898e9543 0x1af451f872b0d16)))) (q (q (q (w 0x734144853f034a 0x2a1e54381328d7b 0xf6a551c32301da 0x18fc09646678cce) (w 0x18fe144832301da 0x1c3416385c70a49 0xaaa17cc2f90b96 0x2cc21e45259302)) (q (w 0xe9c08282f88e1b 0x6945514105839a 0xe9e203837085f3 0x2542082c5410209) (w 0x134427b440794c6 0x9bc1b049518886 0xd1620383451303 0x2602203c06f1525))) (q (q (w 0x9fc11449818692 0x134e34c84d29527 0xab234cc0730271 0x9cc1b14aa580ce) (w 0x110c1fb4aa7864a 0x15941c783ea9553 0x2aae49e8a628acb 0x2ab61f8804907d1)) (q (w 0x2abe225844f001d 0x23b649e88ed0c69 0xaea49ec4230c1d 0xc8c0ba45118a22) (w 0x2ac630e87ce82eb 0x290a559c3430da5 0x131c135c78904d6 0x2ad625589be8f13)))))))) (q (q (q (q (q (q (q (w 0xdec20a85cb10d1 0x2022434c1a50a86 0x15ca55bc8050c3a 0x1684495457386f6) (w 0x2ae644984789257 0x14ba55dc0f50259 0x16a411d4abd8aaa 0x8ee11083f9089e)) (q (w 0xf0a0e3c1c70395 0xb642d084911102 0x7b20e5c5310a6a 0x7b6298852f00a6) (w 0xd5a440c0390265 0x14c16e435784d2 0x2afe1bd896280a7 0xf123f1ca550fc5))) (q (q (w 0x11fa560c435002a 0x19b40798133004a 0x2b0e38b86a90e42 0x4b409980390d39) (w 0xbc108469d8f02 0x14ba3c0c1bb0a2e 0x2b162f384ff0a96 0x11e401c802506d1)) (q (w 0x2b1e096813308fe 0x124a564c2710891 0x145a565c36f06e2 0x107446c4acd8a96) (w 0x15dc2df441d87f2 0x1e5600287948aef 0x236643485c71431 0x2b3e0cc819d0a69)))) (q (q (q (w 0x14c2501ca030f19 0x160c43d4ad18b56 0x66400988e695a7 0x65c28a4013833a) (w 0x3ec00348e7833a 0xbfa56ac28901d2 0x27ca32ec13d0cba 0x10ec0bb49f381d2)) (q (w 0x212a56bc4950f4e 0xf12425c19d032e 0x65c37f4ad9886a 0x1ddc51546ff833a) (w 0xd2e1a587b095b7 0x1aaa3d8c0f511b1 0xf9614486a507ca 0x1252429c12510a5))) (q (q (w 0x2b7625288d9822a 0x2b7e07180f30c69 0x2b862f385550db5 0x92428c823f111d) (w 0x2c60c280b0847f 0x24f20c2c45107d5 0x1bca124c5d70842 0x1482087c10f022e)) (q (w 0x30a08bc4fd04b2 0x1184242407780ee 0x182c15b40c3932e 0x192c23b42598bb6) (w 0x29fa210c6a9103e 0xeec49544618bce 0x182e1c789768a43 0x30606584370181))))) (q (q (q (q (w 0x25e221bc55b11a1 0x2abc1f8460b8c16 0x7543a881308c97 0xd40c946f380be) (w 0x160c4ec419388c6 0x223e2f884928ea3 0x90249ec4390929 0xfc098424180e2)) (q (w 0x13c36d4a7f80be 0x138c26c800e809f 0x2b96233848495c7 0x2b32086c17f0219) (w 0x12ac2944acd89fe 0x2ba626c848295cf 0x15844bc85dd0a2d 0x234a2b0c4b1071e))) (q (q (w 0x18e2575c28901da 0x126231cc9810eee 0x100c2754aed8222 0xebc0074aef87f2) (w 0x217429b436b86d6 0x2bc6038878290bb 0x1a440e6893f10b9 0x57a29bc5370e6a)) (q (w 0x12ac54f473581fe 0x48c08f8aca90bb 0x1a14218493f831e 0x1cc42194a9f8206) (w 0x141450c44338d22 0x1d62282c6a9103e 0x10ce30a875d0866 0x178a398c29d01b9)))) (q (q (q (w 0x120c25f818f01ae 0x35e27f85f108c6 0xc9a25fc5f10a41 0x1d661ca85218b0a) (w 0x35a40cc81909ed 0x17d424e4acb8016 0x17c3164af3824a 0x17d43f94af580d2)) (q (w 0x4544de47f38952 0x1afa57bc5e90956 0x2a5235fc5e90942 0x2be62ee895d0bb2) (w 0x1fda57dc11510fd 0x27c21347f7810e 0x152425f438d871a 0xf7401d83ac897f))) (q (q (w 0x6044294afd87aa 0x2bfe0bc847690a7 0xb624b7c3c112dd 0xb662fa829b0242) (w 0x159603e83b30ac9 0x25ba580c5f1092d 0x21c2581c4630246 0x13640b3415382a6)) (q (w 0x2c161cd897082cf 0x232a4cec3471339 0x191407c88939126 0x232e38b86a90e42) (w 0xe72583c7690905 0x1db2019c033084a 0x97a584c79b05f6 0x1da11ec30b047a)))))) (q (q (q (q (q (w 0x10d42bb407788a2 0x9f436086bb07f2 0x182442f85df0c86 0x179c17884610ad2) (w 0x114609289c884bf 0x118631987390afd 0xee62f983b91469 0x18ea2bbc46d1115)) (q (w 0x15fe14982b7059e 0x7a444a826905b9 0x24a41e142698be6 0x1d2c21c86438032) (w 0x11b4235801109fe 0xc2c16682b68d77 0xec400c42cd8526 0x145c28a8423073a))) (q (q (w 0x17cc06d881b0566 0x119c2ec800b09fe 0x2e23680d908d6 0x2c16686bb0a61) (w 0x190a005c4ff0be6 0x14c416e84390242 0xc4430380110e96 0x13fc149800b0bc6)) (q (w 0xc4c186857f0be6 0x13fc2f9800b0bc6 0x20fc114400b8526 0x2c00b84ff03d2) (w 0x145412382ba81b3 0x36453d80db837a 0x13fc2f980170016 0x11bc491400b8526)))) (q (q (q (w 0x161c20182bb0452 0x6fc54285150786 0x65c56940178012 0x5c1b740d98f1a) (w 0x14bc44a819903d6 0xa4c27f85f30a62 0x13fc06d40178016 0xe744e340db8526)) (q (w 0xc442f1846f07fa 0x7ac3a5805105ba 0xa4c27f85f30772 0x271a123c0170016) (w 0x2c27f824706da 0x91e06d8229002e 0x13fc12381bf13a1 0x2a141e14247802e))) (q (q (w 0x9a43a5805106de 0x13fc12381e90b4e 0x91e00b800b0526 0x5c123819713a1) (w 0x212c009401789fe 0xe544688014848f 0xb7418885e308ca 0xa4c29683c300a2)) (q (w 0x13fc4c8883f0452 0x16842f98017048e 0x145c47b836c84d3 0xb344a989c6859b) (w 0x13fc134853503d6 0x17cc00b82470016 0xdbc0df82cc84d3 0x13fc298852f03d6))))) (q (q (q (q (w 0x17cc00b82470016 0x9a41c789c683d7 0x5e27f801703d6 0xdbc28985ab0a5d) (w 0x2c16681bf12a6 0x239a0f5c5f309fe 0x13fc0f5819915a2 0xf0451a41998be6)) (q (w 0x168400741eb8be6 0x238c4e3836d0732 0x2b3c0f480db0452 0xa4c2f985350a5e) (w 0x13fc00b81eb0016 0x3c4718a8c83d3 0xdbc0df85170732 0x2c14985f301b6))) (q (q (w 0x7a41dd84ff03d6 0x1bfc4d3400b802e 0xed4005800d032e 0x5c0f5819903d2) (w 0x11a4464400b89fe 0x2e2a4800a802f 0x36e0de83350575 0x1f920ccc3950a25)) (q (w 0x119424241e994aa 0x6642c98acc848f 0x9a62a584ff072a 0x2b4a166c0ed0265) (w 0xb762c18327079a 0x1452089c1130d31 0x65c186c5830aba 0x75c1634335833a)))) (q (q (q (w 0x153452d41d7858a 0xec62f48ae6858f 0x54a087c11b021d 0x61c4864153853a) (w 0x11b62f38abc879b 0x2bb2237c5491255 0xeec447454d88d6 0x164e2f8893e8aff)) (q (w 0xe12230c56f08c1 0x108c20e43858512 0x9062a08240883b 0x1b72210c37b0841) (w 0x1034388442384ee 0x87610e8ac8881b 0x19720e5c5f30395 0x40c37945a78952))) (q (q (w 0x87610e82748bc7 0x1e7a13ac23715a9 0x14822f9c76d01ea 0x9740f646438716) (w 0x95232ec5bf0a62 0x4cc09886998206 0x22c41fb8af50d77 0x110c51446dd89e2)) (q (w 0x18a412a8a1c8de7 0x95635d806900be 0xc0e18283030589 0x1f843f581050f95) (w 0xe6c0fa8acd0ac2 0xefc2374105837e 0x179c27f8437002a 0x1de04e8076860b))))))) (q (q (q (q (q (q (w 0xf9401280210829 0x73406788a9040a 0xf960d284fd0512 0x6fc0dc83df0cb9) (w 0x21ec27f85f10a5e 0x26ca1efc549064e 0x274c114441585e2 0x11be2ef8299086f)) (q (w 0x5622b0c4c7100d 0x150c502465d95ee 0x1ce6043813a8e23 0x21844c780f10709) (w 0x1adc39986e70d66 0x1c1c2e487408e97 0x3d40d287b110d2 0x1e7e54088648e83))) (q (q (w 0x13160a684d50989 0x72a26ac4a915f5 0x203a0e5c1e307c6 0xf0c36d43e38c4a) (w 0x6161c581848f63 0x1bba3f5c2771331 0x1f9a403c1190222 0x60c089481b94ca)) (q (w 0x16d62da895c8227 0x11e422e845f02f1 0x12a44e1445d88fe 0xa4c439488b8232) (w 0x223e01686ee90e7 0x203c25582f30279 0x1f9c08a8a670fce 0x223c4f2489594ce)))) (q (q (q (w 0x4d424b804508d6 0xbcc2f484ab112a 0x1164078a670fce 0x1f9c25582f3027d) (w 0x203c022811514ce 0x25c2022ca670fce 0x153c36d413589ca 0xa0e1418a9285e7)) (q (w 0x2222343c08d0d0d 0xb62ee8977005a 0x2bfa444c34706bd 0x9541fb488f8d52) (w 0x11041d288ee912b 0x26e04d87b69153 0x289a3dbc0330495 0x132464c44306ee))) (q (q (w 0x181c18b404d8876 0x10ee07c891a862f 0x20fe27f8549107d 0xbfa468c4cf0fb9) (w 0x23be09d813d0116 0x109a125c19f0495 0x25ba213c4550b12 0x299c3f348f78232)) (q (w 0x10c4035827a921b 0x8142b78231153a 0x8e4067874b07ca 0xa240d2853f0d7a) (w 0x1efc45840cf839a 0x8e62e587548463 0xfa213dc5ed1379 0x15f434e43b38766))))) (q (q (q (q (w 0x15be497881687cb 0x12722bec0450ed9 0x13c4b7469d86d6 0x1440bd404f8782) (w 0x99e18d82668d7b 0x1c8451b86f30c72 0x19ac33688610d9a 0x1c407a81330cca)) (q (w 0x260451e8a128e97 0x1f7425083888eab 0x20243e2874b1247 0xdb425387ae9253) (w 0x152c27f83b9121a 0x1194574436d81b2 0x1dcc3ee81990773 0x1c44948aa30e96))) (q (q (w 0x204c40487c50b42 0xdb43e8819f0b3e 0x16ac2898515006a 0x10142a584ff10be) (w 0x24321b6c79b0016 0x72a2cfc9bf0956 0xdb4174882108de 0x3642d9859f0eda)) (q (w 0x13fc2a5899110be 0x72e2bb801881b3 0x1f243c9861d01b1 0xb3e167849881b3) (w 0x27ea1b6c399001d 0x2922237c607097a 0x36606c84bd8c3a 0x1baa2bbc8e106c1)))) (q (q (q (w 0x167e03789090412 0x199a3d7ca730d59 0x1c424b80ff0af6 0x199e00284048af7) (w 0x1e7e43485c70f3d 0xb3a410c5dd1081 0x1e4c25e85e702aa 0x150c0d2879e859f)) (q (w 0x1a6c3e3479f86f6 0x2b8c241486989e2 0x16841dd853291c3 0x16cc4ed836e9253) (w 0x153c42f874f03d6 0x1e4c17482d9097a 0x1e4c2a78ab483d7 0x11442ef81ea8e9f))) (q (q (w 0x1146470865083d7 0x128423182cf1252 0x1d043b987dd0c12 0x14038840505f2) (w 0x1db406c87fb0a9e 0x18743e887e70e9e 0x78c0f540d9897a 0x1f9c06c879b05d2)) (q (w 0x1f2430e87930f1a 0x125206cc4bd09de 0x243425383b5024a 0x23cc06c861d0f26) (w 0x7ae2f387f481b3 0x11c167c5b107dd 0x36415f886315c2 0x77c3ce45b189fe)))))) (q (q (q (q (q (w 0x21dc03983708e9f 0xbdc4d947f58276 0x24440dc89d085ef 0xfc13a486389fe) (w 0x29e446382a904eb 0xa241a386910c8a 0x6be50c81ae9257 0x1d72497c61d1219)) (q (w 0x9d4161493f9256 0x224213ac289058a 0x101242ec92f10ba 0x18742be456f8ade) (w 0x29543da495d880a 0x1afe1dd86be92df 0x2b324d3c00f1475 0x18ac06c468d8d1a))) (q (q (w 0x3fc164462b8f92 0x268a164c4990a66 0x36415f84a71042 0x249c158860e9043) (w 0xac630184d708ca 0x12f42d089110321 0xe5423189de924f 0x64449388910d4e)) (q (w 0x23cc27787d49367 0x14a413447d5897a 0x2400a87d5096a 0xafc2f389b30f62) (w 0x249c448885d01b2 0x9a60c8854b09fe 0x14841cc8807031d 0x22442558a030c3a)))) (q (q (q (w 0x63c4d38158831f 0x9a4238892f0762 0x249c0c884ff0a96 0x5620c7c89110ba) (w 0x16c421c86430fc6 0x36415f89111372 0x6442aa84bd10ba 0x63e448818f096e)) (q (w 0xe72134c61d0711 0x239401a895301ae 0x11a402785ab0a2a 0x244449784ab1372) (w 0xff40c884ff0a96 0xafc2f38891031e 0x280c25e885d01b2 0x63e2d0865c809f))) (q (q (w 0x1f744f0892b0e55 0x6460d287d10a86 0xeec46686b10591 0x64440b845106ea) (w 0x63c42f85dd09f6 0x153c3e885030bce 0x1f2447981750ee6 0x69406c82890c56)) (q (w 0x1e6c0278045080a 0x63e24584bd10ba 0x177427d88c50321 0x24fc30a42c98a06) (w 0x6943ee81910b82 0x64423184508323 0x140c164885f0b2e 0x23cc0ba87730a9e))))) (q (q (q (q (w 0x364144862b0f92 0x21743cd804f034a 0xfe41fe848b097a 0x24340228405031e) (w 0x12ac497404f8c3a 0x2082027c891009e 0x21743b6890d022a 0x124a027c61d009e)) (q (w 0xed415f89a30bba 0x1e6a0bac0d90bce 0x5d4497418f800a 0xe9a0bac405082a) (w 0x191c3ca4191801e 0x2bba164c04f082a 0x17742e943898c3a 0x16ac47380048733))) (q (q (w 0x153c00985310916 0x1b141b9836f02aa 0x105402785e70036 0x1c42a1848c8027) (w 0x1e5c3e587e10fd2 0xe6c21c89ff02ab 0x118c24483c306ea 0x4c241845b0bba)) (q (w 0x105402780d90746 0x17741794013935a 0x36415f85e70906 0x2922009c013082a) (w 0x2c0c16487e114aa 0xe5418242f38026 0x178428843a78b42 0x120c23283a68763)))) (q (q (q (w 0xbce00982f3158a 0x5521e1c3950911 0x11941e183750592 0xe8c00983c1077e) (w 0x36420a845b05e6 0x4e2418489009e 0x4a0aac3c10a65 0x4e0ba84050c46)) (q (w 0x66411482af08dd 0x168c2d588e710f6 0xabe41f84ff0a9e 0x2bbc15789111491) (w 0xbce277818e8593 0x187447982c91492 0x13c009862303d6 0x13a0f5c405082a))) (q (q (w 0x2924479841505e6 0x119c05f89fa8593 0x7b400d8225052e 0x4143f685a1140e) (w 0x36415f85e70f2e 0x6e27f854f009e 0x6c48885a1055d 0x153c30d85fb0592)) (q (w 0x138c31184150bce 0x4c0f584e509b2 0xdb45664013880a 0x8dc36e401b837e) (w 0x9cc31c40bf89da 0x20e4366834b06c2 0xd1c11b86630cd6 0xcf408080be820b)))))))))) (q (q (q (q (w 0x63c5244105820a 0x13c30e890d0916 0x164a0f5c405082a 0x16ac43d8197037e) (w 0x108c3af41ed9222 0xcc01780ff02e6 0x2b344de85b70b72 0x164c0df801b0a2a)) (q (w 0x1e5c3bf84bf09fe 0x188c0f687ad068e 0x179c2a78625009e 0x243447980d9082a) (w 0x5d4009861d03d6 0x13fc3464013880a 0x27ac30241738a96 0xa54189831682eb))) (q (q (w 0xe9c475822908ca 0x20fc48889ed0b46 0x12843be879509fe 0x13c06c82bf0bce) (w 0x153c25e8013080a 0x23ac189882c83d7 0x238c25f8015060a 0x101441f8229052a)) (q (w 0x4a425c89110b46 0x12f42798013009e 0x7b627f85e70792 0x23ac0f685d90e8d) (w 0xf2453481eb052a 0x168c202883f0452 0x3720f6c4bd1222 0x123c248836f0626)))) (q (q (q (w 0x238c00d81ed0db6 0xafc2f38229052a 0x20fc27f854f01b2 0x7ac25c84bf080a) (w 0x4c027812914d2 0x24442d183c909e6 0xe74566401b897a 0x6c00681970dfe)) (q (w 0xf2453481eb0a9e 0x13c25e8405031e 0x172c442400d94d2 0x3630e800c8037) (w 0x12425c889f06e5 0x168c4eb8a4d04be 0x88c0ef86c10e9e 0x13cc00981290442))) (q (q (w 0xbc42f3861d0792 0x342ab804f080a 0x7940aa40dd897a 0x5562ab885f06e6) (w 0x101417880dd0e7d 0x218c25e40dd801a 0x3740c7c557080a 0x227c0aa400d801a)) (q (w 0x240c12f81b70972 0x217c2ef819d1166 0x13cc009804f0252 0xbc430e8557097a) (w 0x1cfa06ec18f080a 0xbc41e480dd0b46 0x11a425c40dd880a 0x15588ca))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(3,51509329287318229683920247373133037572),(5,127008962437301),(6,9187518984685420617780),(7,119860593524869),(9,136904701575220),(10,119860593524871),(11,9335160511064878801074),(12,119860593524883),(13,11437553328486693134374),(19,10773132750418941878293),(22,4706086068968265568331064403099785),(25,116561655931021),(30,1139547059999326365),(34,16912916633),(38,126457260597391),(39,16711999512),(41,74356280566225577106915463),(42,64987179143083960426365063),(59,7564070381717485133959),(65,6493974569610130817159),(71,1117003217700716560),(73,314468205850118613582657953800),(75,1139540462862303419),(77,7674624745370176069774),(83,101709120864280),(85,4422080338314117699579800034803847),(88,1013423726082072711),(90,571993285661066193087746924678),(91,13023869716791220813832),(93,2398355975300804935697),(94,1117011469273710724),(95,46525555980964327229692167684995883026),(96,7637744768020833730696),(97,8597155632980245938341),(99,936844940499099788),(103,314467903544872230031234244633),(105,12544200348019135275027),(106,124824616366432827151122451),(107,4685803661178187157829537433280644),(108,16711999542),(109,1139536611954278573),(110,9187518973140548526132),(126,207993875794555024665588318212),(130,172881721430954386079823057342740604198937),(134,120956816400531),(135,824242854582845526),(137,101165338599559),(139,108210667240147478123126831),(142,115461003124883),(154,1139528917520515229),(162,1270064577035599899),(169,14429937811),(170,8265127752651446485144),(171,1126020867820241083),(172,138553096519884),(175,31435023117832309941911560),(178,15436906723),(179,986405427121201292),(185,1121523316177871012),(186,4990005140191114357483867111366664),(188,262470492295739760873408970758),(194,70126147069782688925884552),(199,1121523316177575988),(200,8043730788922128744582),(201,1121514519010779269),(202,8117490733720645378193),(204,71335183677961896652873934),(205,1107986675685302422),(208,11363433064927097757716),(211,314467903544966811121101479977),(213,11363649242107861958661),(214,15089914069593136472110),(215,3791545960144798584258030474167350529907392516),(216,6004316231099598000573751083728900),(224,810742502202318980),(225,1139527816062607517),(227,2150098843603716459575852614696964),(229,74357276762474696936931475),(231,31133566403654604560826376),(235,767611684168060962188527058950),(236,10847144912193109417990),(244,16980574422),(247,1035923583082487942),(248,1035927981732978822),(250,136903627808964),(254,136903963369685),(260,1072087508490764745174706987016),(270,17614096561584327188257083269163991089),(271,32038784983802034472189980),(275,176478126571600),(276,102266259734690),(278,11807303351597028188180),(280,2576128492271345972481354520256516),(281,10773348932546904498180),(283,67),(284,3394583743570108399636),(285,76775349870719781553152165),(286,105016045478050),(287,69219342092158518741434525),(288,89464311009554755215458329),(289,15385039467770878173204),(290,767606847874518221259964350482),(291,120411020501188),(292,1139535514053419196),(293,8707709976289488240677),(298,123622995615123215393153049),(299,14093884496541143916583),(300,139105066746037),(301,124825649438156246720233486),(307,11363577191111498047513),(308,136903559995489),(309,76473708716138327721615505),(314,767548819398283230912360677397),(316,12130544221903226470881691335905116169),(317,1148538315999994006),(321,102266460979345),(327,1396149973305188390),(337,227799103071384261606796066828),(342,1261037034399662085),(344,5132058767558347808823805551747237),(352,1585320400853245969),(355,1040457422299537541),(357,89464237222577360865640473),(358,1261037034668236808),(359,8818588621107461931144),(360,16913473600),(361,855785096552431766),(364,968375087236694163),(365,16711860310),(366,9335092958719869878472),(367,1117010918041362486),(368,101717107875892),(374,89464237222577360865640456),(375,101715093651496),(378,3449141),(379,1121523315305357481),(380,30527775260712291088408584),(385,1396149423549374486),(390,1139536614974365860),(391,314470321470415540720478142508),(393,1108009767241474203),(394,1441187618913329169),(403,129757876101316),(405,117110270566547),(407,1139514621721690274),(408,1139514621251829917),(410,139103590490275),(414,1261048030589820950),(416,14905446628856175190060),(418,122113314174702019078856733),(421,1720444884026351671),(423,1531277205727518788),(424,105015642783906),(427,9372022455321329352886),(429,1261048029516038161),(430,11806208974138462560295),(434,262473514794756239832910438404),(435,8560329699925943435414),(436,32039670540121858879045636),(437,8043748802220925706402),(438,1031444175261311109),(439,896305396087570564),(440,950348591616016516),(444,881519697280694527872081698889),(447,2031809),(450,886454532439467932373360123908),(451,11953940561512800755716),(452,1121519467350319260),(454,71334740861516989435453573),(458,1031444175731146949),(460,1022435876964737157),(462,954875284611965060),(463,1026932878649892996),(464,1026937276964839556),(469,12027664488512367419398),(470,12027736550504854511622),(472,8744788131264694026421),(473,70125667467950870096281735),(476,120411020501149),(478,9076766473647597731975),(482,1035941177416278150),(483,1035945575865442438),(486,8117414155484079988869),(495,589330793846625478553500041397),(497,2064577),(498,58492928527080002236423596970835386388),(499,10331293653152525656084),(502,8560262142083443769477),(506,2398355985748178911254),(507,15053020595190753755202),(509,923326993851793540),(511,846777897297813668),(512,932334193106534532),(514,1474612),(515,89464347903048400192700433),(518,262471399174598938578800623644),(519,15385052987366054699085),(525,126034501605920164077404172),(526,76775349870719781284741294),(528,126034354072506568654004260),(529,2398355975300804952081),(531,9335043405928150999180),(535,1612345848116297807),(536,1396149423549374502),(537,314473646274736963220564008998),(539,8449626701541020082338),(541,102762421323924269041098781),(548,262470492148165809933201719312),(552,68916741670855888661446813),(558,841831266642862133021270769670),(560,490947338857463852),(566,9187550532427432140998),(574,227806659927749087301724176396),(586,118761685827734),(589,1148536666665328775),(606,2039904),(607,127008962699471),(609,9150274191577006022788),(610,1126023616599310493),(617,262471399174598936929398964252),(618,118210990121105),(621,1139540462795194525),(623,1117016417478754461),(628,5132068671078403787905528015323292),(640,99135754568056224505602065),(642,8458666056507144258757132888342548),(644,13134550211474074664996),(645,107598382910851808959569961),(647,7969961814928219381907),(656,127008962617540),(657,954875284611965065),(658,1607818055877165076),(659,11474370266987869290534),(661,136901614051380),(667,38387453520386983515840553),(678,9076770979995400216723),(680,490934144717955118),(684,33249260523574189116170278),(688,720662261438062653),(690,69218862422775455957721223),(695,65289927318511757613383732),(696,2150190453584585897409895756611588),(697,13134563722822712729673),(698,70125667467949770584162437),(699,2398355979149095649300),(700,1144045712428294318),(701,4990007617582793113785403001085977),(702,16912916504),(703,1040450275608510671),(704,200118431744044),(711,9335083938325132976273),(714,1121500773102297238),(716,1751936540138848260),(718,1648378493358686254),(719,17281931519695260432695030251784413201),(723,5030569956678113783770644405756054),(724,1144045712428351662),(730,70126220951342273258922161),(738,8560262140434175893637),(742,1769950938648330244),(753,3800358072196891090951),(754,1261048029516054545),(759,9408695262138332397718),(761,1135006072345108501),(763,11437445232199360462895),(764,228702781161532),(768,107598198429891477224464425),(770,2287643984011888607240),(772,1121523864994226360),(773,574473397201542202149601345668),(777,127008023158985),(788,1842008532686258180),(790,1787965337157812228),(791,8523368657784785150088),(792,3449113),(793,1751958533056086060),(794,1823994134176776196),(795,3318039),(797,945855437886111891),(798,2398355982998929981462),(799,2398324456700751585302),(800,1134992874514653269),(801,127008962617545),(802,3547445),(804,136354073288905),(805,70125741290952663082532997),(806,3350799),(807,2031680),(808,8412688192243150422148),(809,262474118076930293647676858374),(810,1026939476592099475),(811,3186967),(812,25994340200031293565616132),(813,3252503),(815,4685765758937930792998),(816,3350807),(819,8412152194057900466201),(821,3514649),(822,3547417),(824,3350811),(826,3514653),(827,9076770979996205965513),(829,3252517),(831,3350821),(833,3252519),(834,252559716987521837668862312452),(835,7969898749689559433361),(837,3547433),(839,1108005919353659590),(840,3547447),(841,3456759802610970293228846808983953707041439748),(842,14499618272979467206722),(843,1783483730447679532),(844,123615801299356177391607829),(845,1842030525603495980),(846,609132393718621912320921845910),(847,14942340130748496445506),(848,14314894102872073764880),(849,56494056015493839418056447216622551044),(851,16711843924),(852,3416405),(855,25994340335139282386731012),(858,4686022490505305563183),(861,123622995615119366364012552),(862,896320790189949063),(863,1121523315238412495),(871,3547457),(872,135254427492499),(873,262470492037476332793191841836),(874,1139511872942481555),(875,3318085),(882,3449161),(883,3481897),(884,163279154610184),(886,981897982156210240),(887,138548264091780),(888,14508622639546173006970888),(889,1585320400853246025),(890,126034354072493372836585513),(891,1134992872366907445),(892,51177427936563469212387987540404125700),(893,9076838534540707905737),(896,29319587378408007435190284),(898,3514709),(900,5054687129612434219030),(901,3579082728199984545812),(902,1071971074416623791),(903,1441187618913361937),(904,89464237222577361335427080),(905,8449581680390435315848),(910,3514721),(911,1031448024021803144),(914,126034501659974905484714052),(915,3481957),(918,1121523316177961144),(920,945858736420995219),(921,3481959),(922,45640786973547689859555336),(924,7969898751338826875013),(928,3726625148993387438105),(929,564565947324812474809859645590),(932,136354073264332),(933,21103644608689586547965367765665390617),(934,1139534415280120018),(935,9076843046387410395305),(936,76473007690298641351983261),(937,8117540287060575830148),(938,122113314269300151913193513),(939,2089208),(940,8523427206229543993549),(946,3449173),(947,1139528917520589001),(948,119311306506264),(954,3394583752915957235732),(955,14942434715138039316546),(957,3394583752915957219336),(960,70126147164344535259332741),(961,3579051193653321211912),(962,31435650392705809278074888),(963,15089819494550180372486),(964,76473708716117985011572829),(965,1585320401322975249),(967,972895730502123655),(968,8302025743848468701344),(969,16711598134),(974,9076843046387410395302),(975,3726625148993387438100),(978,8458230325794783761826883509592132),(979,7600779218981177393286),(983,11400542751698107121737),(987,584371778990724007074964283556),(988,15384967400829514850324),(989,14905446628855839596585),(990,1139534415280120004),(991,14647012062339038109700),(993,136349240836228),(995,123314344747336099095494722),(996,2039872),(998,7969961814929762943129),(1003,1044961021390258340),(1013,31434469665955660219686920),(1017,968389382095954073),(1018,534853873785734690390368469137),(1019,7785431311701242953865),(1025,1121515068900688019),(1027,1135025313866244228),(1029,126034354081518715711144013),(1030,9335178527112722612397),(1034,626473226892776360596723966005),(1035,118761685950660),(1036,3579082725447514112020),(1037,16913473750),(1038,1031445275444158597),(1039,3416421),(1041,11363577188362450542617),(1042,3383607),(1043,2547993),(1044,2287643992258225815572),(1045,3136225745947647483926),(1047,2629913),(1048,138003475005653),(1049,1148536666665402518),(1050,1148536666665402521),(1051,118211795779737),(1052,3383679),(1053,981885336094474395),(1054,2531613),(1055,127008962420909),(1056,8523368657784919367830),(1057,2629943),(1058,936844940499099784),(1059,972894631259349149),(1060,707149814161391758),(1061,125908377215139),(1062,11363577185613537116185),(1063,16711680064),(1064,25692072022796618007199769),(1065,7932924204995788906641),(1066,7933005284632488460420),(1067,120960709206169),(1068,1531274456948449348),(1069,1139528917520195737),(1072,3416373),(1074,25692699239112873404039188),(1075,119307279974472),(1076,2576128492271973247354303093784620),(1077,9076770979996205916295),(1078,3383655),(1079,139102919516317),(1080,118209446625427),(1081,7932928714644005372054),(1082,4685765761687045423142),(1083,7969714099905612619909),(1084,16711745608),(1086,1117010917370028164),(1087,972888030699503761),(1088,1261021641102753799),(1089,1108004270019092630),(1090,11437553318590417354790),(1091,2629929),(1092,1441221704109490231),(1093,7933005276386017091719),(1094,8560262140434176311432),(1095,69288159443514898147943011749539758086),(1096,16711352344),(1097,841892317581220102634742194196),(1098,46525130010744942251767835077227503641),(1099,2924825),(1100,9187311814706059346072),(1101,2892105),(1102,31435650392705809278091272),(1103,118209647976595),(1104,1261038134985170951),(1105,68916889267328125742186696),(1106,3449129),(1107,1135017066924613713),(1108,31435871776159289402007620),(1109,1130533264211607716),(1110,101167352160420),(1111,2398355985746165415956),(1112,14610393321811267387458),(1113,124806919266468),(1114,1441221704109449264),(1115,1396149973036736550),(1116,13134545706772720951337),(1117,76773873915004057493356686),(1118,136901480063140),(1119,76773873915005706760798350),(1120,108313439338637),(1121,89464348029142593159110694),(1122,68916815471344631917691080),(1123,11437553318590417379366),(1124,812120101421570639296444309529),(1125,13023838211936069525533),(1126,107598124629397786098835497),(1127,1531274456545656883),(1128,1135023660840230941),(1129,2398355985748044693524),(1130,3514697),(1131,12544240884268099321929),(1132,118761685827737),(1133,1531274456545517588),(1134,6789122479188201316485),(1135,1022421581367271574),(1136,7969952822025702842501),(1137,9076816018191838306482),(1140,14610298737421724516418),(1142,1002816059322052934992117514246),(1143,5030572429837740316498609529077905),(1144,17047691390),(1145,2039934),(1146,9187586561773334503608),(1147,8523368657784918974599),(1148,1139538264443338916),(1149,2531609),(1150,1040457422433755271),(1151,7969961830873688367239),(1152,15384967400829044949012),(1154,11363577184513824161817),(1155,3481929),(1156,99135754568056224505733137),(1157,71333560125763489279221905),(1158,2064598),(1159,1878051627853185044),(1160,1121527164602982497),(1161,3579082725447514095624),(1162,9187586561773468721336),(1163,124809201172684),(1164,1121522215726686392),(1165,12544240884268099248148),(1166,1031424932129742981),(1167,9076622342514455814294),(1168,13208364209916567396390),(1169,9298280528762364502100),(1170,8117414159882596360325),(1172,1044962121573064870),(1173,8782597821146193141130257970266136),(1174,3579051193653321211926),(1175,2040022),(1176,118211795673241),(1177,1396149973036507155),(1178,564567156693471051244406833309),(1179,108202698242201285109932073),(1180,2080894),(1181,118211795820727),(1182,1076479072627450006),(1184,12544222866020157857817),(1185,990910679573143685),(1186,118761685852295),(1187,7969961829224622252167),(1188,990910129817403593),(1189,120960709206217),(1190,136353871487108),(1191,1720444884831576111),(1192,1585320400316342301),(1193,108312969494662),(1194,4021795574921199894572),(1195,14094708658021262041135),(1196,140202162692249),(1197,200118431744049),(1198,16710533144),(1199,10293760624173689438274),(1200,1396146124343336982),(1201,13134568226422474448964),(1202,118761685704851),(1203,1261054627659587589),(1204,11363577191111229612061),(1205,968378385771675814),(1206,14093884496544365289527),(1207,12885614656),(1208,120960709206212),(1209,76170591758970140204089500),(1210,1261048030589820948),(1211,70126147096801536703266948),(1212,1031443076219551945),(1213,10920940888539839766533),(1214,9335178530960543547549),(1215,120960709206085),(1216,1441221704109383721),(1217,4706083592785844862203511947985028),(1218,127008023109777),(1219,136903627808918),(1220,76471494859125663271723153),(1221,9334908288592877338781),(1222,27807507699143586152136724),(1223,11363649242107862130708),(1224,1044962122311065775),(1225,74961075566961964667256977),(1226,11843246591219194896409),(1227,118761551708365),(1228,31434469665959508711882760),(1229,1135043460573167743),(1230,11806488200064608313361),(1231,15680200877151237996552),(1232,118761685901447),(1234,1108012516356276359),(1236,8560262141533687939208),(1237,1031445275242733721),(1238,120960776315027),(1239,1031441426146336915),(1240,11437553318590417354774),(1242,2695489),(1243,1040449724912705683),(1245,7563957791726800871560),(1246,1108005919353659542),(1248,1139536614303375561),(1250,7932955736241568268438),(1253,7969880750134456926341),(1254,125907840344228),(1255,6247591281854808555426213886599188),(1256,1076487869660151972),(1258,1121522215726538905),(1260,76473265944715673285705885),(1262,9076838533990616522902),(1264,107598235323386772274618404),(1265,1261030437329993745),(1267,125908511531209),(1268,1108003719927218247),(1271,1116978479696093205),(1272,1031427681043259561),(1273,14647097636781151133702),(1274,8560329705974398263431),(1275,6004048852978029629298392831410212),(1276,954875284611965093),(1277,9224493560170953719986),(1278,1648378493358686257),(1280,107598124516805045628854313),(1281,163),(1284,74356870835014338048475289),(1285,11437445230550093045801),(1286,2150190453584401461496005454520324),(1287,257513593465923043311625748505),(1288,16979787800),(1290,1002816059063748984961352482820),(1291,11363649245956488470569),(1292,12544240880419607224340),(1293,102762421292397422382063641),(1294,1261038133911388179),(1295,126034243319974085320417305),(1296,3991977687542609296293890848450006720660520964),(1297,2150098845719447346883892655210500),(1298,106397573658627413568462856),(1299,99135754491495030840434713),(1301,14905541226988472623148),(1302,38387416599864594888409132),(1303,13208422760010325221414),(1304,93091014645392451370721300),(1305,11363649248705133256724),(1307,11363487112520941248532),(1308,1139536613296603300),(1310,14905446628856040955950),(1311,13134568225872583925796),(1312,1139538264443093156),(1313,9335043388883439165585),(1314,11363649248705133297709),(1315,9187586560124268249257),(1316,16913473632),(1317,16913473662),(1319,16980279380),(1320,16979337303),(1321,2031841),(1323,16980574304),(1324,16980574334),(1326,2031703),(1327,1139511872942538909),(1328,16643792983),(1329,14905446628856040898589),(1332,2039895),(1333,87),(1334,11474370266987869544486),(1335,1026935627428962436),(1336,2031742),(1338,609126650177158998776142250116),(1339,21103746035594396545697033529974014005),(1340,11437553318590417379350),(1342,70126220757663846895992982),(1343,1261048030455603207),(1345,1116978476005171285),(1346,8560320698774204096645),(1347,2213847999418284015624),(1348,2072640),(1349,139104864952407),(1351,6752283039184784113806),(1352,433311053604868139712348897324),(1354,1139548160719028412),(1355,122113314269300151913152556),(1356,1031441426817859781),(1357,1387154318989631524),(1359,3456754351945318668136057155427783325559963652),(1360,1117002668414541833),(1362,1261037035473543173),(1363,1441187617906696221),(1364,1010191112170163810792387452994),(1365,2150098845719558013830939430526982),(1366,8560262142083443753095),(1367,119860794826885),(1368,16980181064),(1369,21103644591356310488466182758950354988),(1370,1121523864993980569),(1371,107),(1372,102770058275970783923052564),(1373,1261054628464893974),(1375,107598382910852910686052425),(1376,8486484173537817460935),(1377,1589821251701121029),(1379,6896712543703496560642099014475796),(1381,571997517233665424539738456211),(1382,1121523316177797284),(1385,139103724937380),(1387,65289927079802283383455878),(1388,1035942826683719814),(1389,314468810091717037657086746668),(1390,123709488152729),(1391,14942245541958624911366),(1393,995412629462950021),(1394,118761551593619),(1397,19647332235249081842376729),(1400,29319587400947447055491097),(1401,118211594469559),(1402,14647043593583743614985),(1404,626467786099326739774585774268),(1406,6653437518339196800118881595760708),(1408,1040450275608510614),(1410,1031445275377049733),(1411,990909030103433240),(1412,1135044007710490648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713900,get4 s2713900 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713900 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72c0c8c0150321 0xc44471840913f6 0x165c1ab8105052a 0x12fc27f89110fba) (w 0x20243f380050942 0x4c20285e70f36 0x189402780dd001a 0x23cc3e480d9057e)) (q (w 0x13bc30e84bd0c36 0x412006c4bd11e6 0x20243ee878306ee 0x36447980710ee6) (w 0x24442cb804f001a 0x4c250861d097a 0x13c497848b000a 0x238a06ec4bd080a))) (q (q (w 0x14843768229052a 0x2b340de85a10b46 0x1dbc3d4878306ea 0x13fc48880dd0ef2) (w 0x10142f38071000a 0x12f40278625001a 0x4c49784a10916 0x37630e879a800b)) (q (w 0x15cc4584005800a 0x110c1e9872715ea 0x1dec38587030202 0xdec11b891b0eea) (w 0x4140778772820b 0x23cc49187fb0c82 0x4c06c818f0c3a 0x1425e804f001a)))) (q (q (q (w 0x243425387d0800b 0x4c002861d001b 0x4e26783e4800b 0xc844ab81f90ca5) (w 0xd7c18d88b50266 0x63e1448347110a 0x1ea20cbc32315d5 0x218441c890512da)) (q (w 0x67614486650cc6 0x6aa0f2c6a908b9 0x6ae03482ad11f6 0x75c22f82430d65) (w 0x8dc34187bf0c5a 0x1ae4335812e83af 0x1efc0eb8a7900be 0x1d0407a8289046e))) (q (q (w 0x6ae07881aa825f 0x63a0ebc31b11a5 0x63e41c866b0d92 0x24ba0e5c29d0395) (w 0x83416741eb876a 0xbf40f5846d0a6a 0x4a406c82bf0c4a 0x17ec002829f009e)) (q (w 0x1bea0f5c5550bce 0x7ac40d85dd0bce 0xf2430e800d0c3a 0x1ed41a3819683d7) (w 0x364002862511e6 0x6620cbc61d009e 0x23f437785ab01ae 0x13fc1638911097e))))) (q (q (q (q (w 0x189417e861d0f1a 0x1414f80d9057e 0x179c250854f0bf6 0x238206bc04f0252) (w 0x7b623184a10d7e 0x118c25081eb0ca1 0x226206bc0d703da 0x13c09480d9057e)) (q (w 0x2fa0f6c005053e 0x67c2fe88f3033a 0xa74204817313f6 0x36400285e70396) (w 0x13c488859709fe 0x1bbc3a78437019a 0x15fc0f682f713ea 0x7ac3e8878d0bce))) (q (q (w 0x13fc30e87dd1012 0x7b205fc72d0a96 0x2fc235837111fa 0x2fe396861d0f1a) (w 0x27420cec1ed0e59 0x244405f819d0376 0x22c205fc4ff0a96 0x8dc0978105099a)) (q (w 0x23cc14481ab01ea 0x202406c851d020b 0x13c30e81eb0fa2 0xbdc3da412f800a) (w 0x1fec3a0879b025e 0x13c00281eb0fa2 0x18743ee80bf0c3a 0x202408287fa817f)))) (q (q (q (w 0x1430e81eb0fa2 0x1ed428e80d9009e 0x18743ee86250c3a 0x20940c7410581ae) (w 0x4be35286ad10c2 0x5543c0852d0939 0x14541ce81590b5a 0x21340cf8acd02e6)) (q (w 0x3fc081879b025e 0x23cc1a3882b0e96 0x8dc2f3851d0b42 0x202427980d90252) (w 0x1f7407a81eb0fa2 0x13fc05f80050c3a 0x1ed402789110a96 0x1dcc06b81050c4a))) (q (q (w 0xb6c25e81970c3a 0xbc4202400594d2 0xa241a388d2809f 0x35e53688c6817f) (w 0x55a06cc4d70905 0xadc202410588d2 0xebc25488d8825f 0x55e34c83f682ab)) (q (w 0x228a08fc11f0929 0x25c4582839702ce 0x2660c08ae30132 0x5662c18395064d) (w 0x21da0b3c5950809 0xa5c20241738306 0x65e076822c831f 0x67604e80c70661)))))) (q (q (q (q (q (w 0x10120ddc3330809 0xad420241b38366 0x7ae15c84048397 0x10120f6c2e50809) (w 0xaf4202420d8576 0x6de0db84048447 0x1012112c2e30809 0xa7c19d42438526)) (q (w 0xa4e14a840484bf 0x101214ac32d0809 0x6f420241b98372 0x6fe0df8404837b) (w 0xbfa14bc29f05f9 0xa7c0e0429d853e 0xabe15984048383 0x1012159c3370809))) (q (q (w 0x66c20242b587fe 0xade45e84048337 0x101215cc32f0809 0xb7c20242bb9166) (w 0xb1e44f8404857b 0x1012164c7a50809 0x18ec20242cf8e86 0xb8e14f897685bf)) (q (w 0x1012172c8ad0809 0x247420242f1923e 0xbde4f8840485e7 0x101217eca5f0809) (w 0x1b5420241c38386 0xc16542840485ff 0x1012188c29f0b4d 0x2c202425984b2)))) (q (q (q (w 0xc5e14f85f28017 0x101206dc0db0809 0x21cc202432d87be 0x1160228404865f) (w 0x1012016c29f0059 0xa7c47743338afa 0xa7e14f860a866f 0x101219dc83f0809)) (q (w 0xec420242b18562 0x11ec2e5890486af 0xe5e012802306e7 0xe9e3ed80050fb1) (w 0x832166c06d0599 0x24da1d7c293052a 0xaec28b43b190da 0xf064ba87ce877f))) (q (q (w 0x21b416185c9126d 0xf0e2ea81ea8587 0x2ae21e9c5430841 0x144a1efc8610d52) (w 0xf961c585850aba 0x1ec25481190275 0x29e4181821e87fb 0xd1c367869106be)) (q (w 0xffe2ae864a8607 0x10cc202c733145d 0x18743f244158d6e 0x1c9c28444338fce) (w 0x22e40148384886f 0x2aca014c289131e 0x11b61af8981154e 0x1ada237c2b3025d))))) (q (q (q (q (w 0x10545054405880a 0xda450d4415839a 0x1fdc2598712891b 0x642247c9af1096) (w 0x1194247841f0896 0x12cc4bc89ab135e 0x245c2c18198891f 0x11944bc419989d6)) (q (w 0x115c22581990923 0x15741c783e9083e 0x2240168978883f 0x2704407402d871e) (w 0xf1c31183888927 0x107c4f38493000a 0xf9438f84ea8713 0x270414f85dd00fa))) (q (q (w 0xe24004824712f2 0xe3c244855d071e 0x1f44d48014848f 0x1194171837107ca) (w 0x120440e89ad0bba 0xa7e2ae838f1096 0xb8c1b8844b0ac9 0xe3c42584670322)) (q (w 0x112c1d942e38aba 0xb8c4bc4389802a 0x91c14f84e309b2 0xb8c01683fe85c7) (w 0xe3c123829f09b2 0xc14200402d8aba 0xee42ee81910712 0x1574425884712f2)))) (q (q (q (w 0x6461c7802d15ca 0xfa424084570331 0xdbc1fd840106e2 0xe3c572855d1096) (w 0x113c55641918322 0xe6418241998712 0xe3c0cc8190848f 0x12442ae802d048e)) (q (w 0x1460288052805b 0x1f942568a610fdd 0xb6016849f0962 0x14e0fb8a0d0551) (w 0x83201dc03b0c51 0x1a4c3294191837a 0x37606e87988333 0xdca0fbc00b0659))) (q (q (w 0x144c28a8375033e 0xcc065424781ea 0x1cc08c81388197 0x9d607a8274853f) (w 0xb8e1bb844307a9 0x28ba196c0f907bd 0x1a721b7c94f049e 0x175c2ec860307ca)) (q (w 0xdce19180be86e3 0x17d423581210939 0xd340e888b68713 0xe3e4ca888883a3) (w 0xe6623f840b158d 0x1c0a1d9c2250335 0x246c1bd853d086e 0x1f3c433878e878f))))))) (q (q (q (q (q (q (w 0x3721f4c1190916 0xfee29d854313ea 0x209441c8257116d 0x18d43aa4257869a) (w 0x1d43e1434d954a 0x2712040c0dd0102 0x79e09381e706a6 0x1faa17bc2f701b9)) (q (w 0x14f455f43ff80de 0xf54010803a883f 0x40c2cc402187ba 0x23443b9403b8202) (w 0x1454183a6886f 0xdb43eb43a78a3a 0x104357436d801e 0x3c40338a868897))) (q (q (w 0xc3c490838688af 0x7e436b84cd10ca 0x117c1a1827303fe 0x1d54276828d01a6) (w 0x115c1a6835f06c6 0x21b4543807100ba 0x218436487050d4a 0xaac356866b025a)) (q (w 0x1c4374824083f3 0x2544034823083ff 0x19ac38e8133025a 0xe041c182308483) (w 0x10c1ec4383915e 0x37222bc061070f 0x177c0974217842e 0x6e60dc80dc88cb)))) (q (q (q (w 0x112233c5e1025d 0x143c3e144898c42 0xbc2248c4a91116 0x111c38542f18236) (w 0x4643e1449386f6 0x119c24c44ad8222 0x119e08c813f0092 0x14d224cc44d0e91)) (q (w 0x372259c5390b5e 0x1e406e44b5948e 0x12de2b480dc80f3 0x12e625581111005) (w 0xdaa109c21301b9 0x366231876701b2 0xd8c1a182730d35 0x13ae4c081ad06be))) (q (q (w 0x1f0a284c8ab0c1d 0x45a287c6ef0c3a 0x134a288c6cf10da 0xde421784f709da) (w 0xb3627e82cd088e 0x4121bcc56b01b9 0x61c46e41058c0e 0x1de0c08076885f)) (q (w 0x26221fcc3f90eb1 0x12a434345178672 0x94e129836e8a43 0xdc21b7c1870fe9) (w 0x3cc1cb4335866a 0xe5e13b859e86e3 0x37217dc2fb01b9 0x6cc06e42818502))))) (q (q (q (q (w 0x14a62b180dc8367 0x372296c56d01b9 0x154c06e45318abe 0xba617480dc8a67) (w 0x372142c28501b9 0x22c06e427d84fa 0x24604880dc8117 0x372042c08501b9)) (q (w 0x1f406e407580ea 0x6de0db80dc80fb 0x372173c2e701b9 0x76c06e42e185c2) (w 0x7760ee80dc83b7 0x3720efc1df01b9 0x6d406e41e383c6 0x22604480dc836b))) (q (q (w 0x372105c20b01b9 0x13c06e41e183c2 0x83e10780dc809f 0x37210ac21501b9) (w 0x7cc0f740dd8422 0x7060f981c083df 0x252108c1f30601 0x7cc14b409583e6)) (q (w 0x7ce0f9829c852f 0x17ea009c0ef0025 0xa762f484ab05f6 0x372180c0611445) (w 0x282229ac281036a 0x125a29cc5f505ce 0x14542e8849d07c2 0x146c1c9894d0a36)))) (q (q (q (w 0x152e29885be87c3 0x1c144a084171161 0x1abc31688230d5a 0xf7c33281330072) (w 0x208a20bc0d101ea 0x105c3578163107a 0xf7c33281330072 0x11f20b1c0d101ea)) (q (w 0x9400f82a30b96 0xbd4449401f8046 0x58c0b086730eca 0xf7c3328133003e) (w 0x13c43e3402381ea 0x219c24a402589ee 0x9f41144163822a 0x158437a42a38502))) (q (q (w 0x150c0d2837b07a6 0x1b7c1c283ac85eb 0x10ac16c87870f42 0xf741ec81c50086) (w 0x1a24371872f040a 0x3ec2a181a506f6 0x6404e82f48087 0x25540b4842902a2)) (q (w 0x131c26683190642 0xf4c37a834f0a16 0x143c02186a9103e 0x15c09b807f00e6) (w 0x10cc25287ef046e 0x61c2a181a506f6 0x219c3cf80f90ee2 0x10e09487690fb6)))))) (q (q (q (q (q (w 0x4e40f9826b101d 0x1d840c383cd095a 0x131c18c87ff072e 0x207c1e986f50c02) (w 0x6941bd87ef06b2 0x1e7c07c87710a86 0xbb418088c2826f 0x1e243b841518a86)) (q (w 0x694203876101f2 0x71c3d0880f0a86 0x1a240a885710ffe 0x2014074831b0642) (w 0x9aa176c79f01f6 0x1dc44748429007a 0x694203876101f2 0x71c3d0880f0a86))) (q (q (w 0x1a240a885710ffe 0x2014074831b0642 0x142a0e3c79f01f6 0x216438187270b02) (w 0x150c1bd82ed038e 0x1e7c4f9873b0642 0xfcc2218afc838f 0xdec3c386df038e)) (q (w 0x5442b886e30a86 0x3a418d83210d12 0x115c3cf80fb100a 0xdec402831b02a2) (w 0x1e7c07d80e90a86 0x8120e3c6e30d12 0x1b8c3448061070e 0x1f1c3d782a484d7)))) (q (q (q (w 0x110c215828b06d2 0x1c441ee83d90f76 0x1e1c2a181a506f6 0x1e7c07480fb0c6a) (w 0xeb41f9858085db 0x1aac39386010a16 0xdec10c828b054a 0x12ca10cc543034a)) (q (w 0x1aac39388cd09f6 0xd740ec42f586f6 0x1ffc2f882f5142e 0x1a043648433074a) (w 0x18d43dd83a30b9a 0x1b7c10c8151038a 0x9ac4f9873b0f0e 0x71c1bd81a50a86))) (q (q (w 0x1e7c07480fb0d12 0x235a0a8c237100a 0x1c9c38186ab1536 0x5443e38afd1172) (w 0x1e7c3c386df079e 0x6942a1826b05da 0x1a2437181c706f6 0xa920a8c237100a)) (q (w 0x1c0c32287271402 0xda43e384770e0e 0x5441ea82e30882 0x1b8c0e3826b0f0e) (w 0x6941bd8805046e 0x3ee3cf80fb0a86 0x4dc02183970ec1 0xdec3cf854301f6))))) (q (q (q (q (w 0x4a43b487db10ce 0x10e21984a50fde 0x244254811b027d 0x7cc048413785ce) (w 0x143a0a8c13d0276 0x3e00c8015001e 0x143a00ac0310381 0xa34154401980f2)) (q (w 0x2b8c4a1403181c2 0x476235811c838f 0x143a0a7c14f0e61 0x205a03ec08900fa) (w 0x8ec0e040898736 0x85414c82a283b3 0x223210ac2e70a72 0x20da10cc38b0aba))) (q (q (w 0x18743f8423b8736 0xa960db822284d7 0xaa653a88ff0a1d 0x17ea0c9c193056d) (w 0x7aa171c2e90a5a 0xbbc32a818f0372 0xb5c13081ee85db 0x98614d812105b2)) (q (w 0x7c610b81f10425 0xb92109c1db0451 0x9ac3f742e58372 0x1eec1a0828e85eb) (w 0x14b447a427384e6 0x1d603a8082851f 0x20e16a823d041d 0x8f62f584b105c5)))) (q (q (q (w 0x15d20e3c1c70a1d 0x6cc10b42d5955e 0x6ce0ee80470452 0x77e29981df0f39) (w 0x7da171c1d508b9 0x1bdc19641f78b06 0x6cc10743018ee6 0x16440da85148367)) (q (w 0x1e4042850e865b 0x784093832e8683 0x6b41fb412785c2 0x3a423a8020865f) (w 0xd3e057800e81d3 0x55408a827b001d 0x114c007427b8952 0x72e14981ca86bb))) (q (q (w 0x185c2f7826503dd 0x98c0f7438580a2 0xe162f0838484c7 0x8320cac1870329) (w 0x6ec0c84387924a 0x6f42c8890a8323 0xe1424a41bb8566 0xe1608d85ed0fe6)) (q (w 0xec09586790361 0x12c131403b92f6 0x18d456f8a1c8097 0x119c2b7412b846e) (w 0x6c625188570c1a 0x9e2091c1230779 0x135c007406d80da 0x143c04e807484c7)))))))) (q (q (q (q (q (q (q (w 0x1d60c08099001e 0x26602686bd0789 0x26ea13cc39512e1 0x128c4cb438b830e) (w 0xe8c1c443bd88c6 0xe2602b834107b6 0x19ec57a82330061 0xdc427888b1091a)) (q (w 0xb641a0403180be 0x8ce29981e3042a 0xb66173811b0271 0x6044dd834f0191) (w 0x22c1a7c2850193 0xf3e226800e879b 0xf5614289bb0192 0xb5c14d834105b1))) (q (q (w 0xd0214dc2e70bea 0xb620b4c1690292 0xd444e743d98712 0xf76501822b0642) (w 0x214a1f9c32d13b1 0x2a3a203ca030672 0x49422680af0136 0x1f1a04dca030302)) (q (w 0xfda20bc4f109d6 0x10ae276844309d6 0xcc11f80150a11 0x56307816f0bae) (w 0x2644019833102dd 0x162427f8549064e 0x694210423f9406 0x8fc4fc832688a7)))) (q (q (q (w 0x8fe16e8ad30b06 0x21bc00784e70329 0xa9a22bc09b080e 0x42414680d5028a) (w 0xdf423983a90c52 0x1324037890907b6 0x111c07486610ce2 0xba4173876a81ab)) (q (w 0x51614581d68213 0xb4c11582990425 0xba448a41d785ae 0x1daa109c5f50a5a) (w 0x502145c213026e 0xd040a0c17f022a 0x209c2fb42a78972 0x1f1c51e845d84aa))) (q (q (w 0x3d405f84f10eee 0xd92233c289099a 0x191411643658056 0x6041ea44738d9e) (w 0x9d2246c05708fb 0x12c61a3835f1086 0x267a259c7771479 0x1b6457a8669075a)) (q (w 0x1a54474817904aa 0x13c426684c90f8e 0x20ac081810108ce 0x201425943ad868e) (w 0x74c29344678f82 0x127225cc30f0bee 0x1ffc1da8af90be2 0x1a5436c83ab0972))))) (q (q (q (q (w 0x133426484c70916 0x1f3c14487c1100a 0x1f3c1bc846709e2 0x40c18c8321075a) (w 0x20ac428814501fe 0x1f04402848b01ea 0xd1c14484cd0c3a 0xeb625980be8757)) (q (w 0x17dc0e984050d69 0x6ba202c289061e 0xd8436488610d52 0xd041ea876104e2) (w 0x41c066800308be 0xe3b5828902fe 0x14cc2c184ff07e5 0x267c35b41af9406))) (q (q (w 0x1060e880390082 0x122c020886f0005 0x1aca001c37b068e 0xdec00182c50a0a) (w 0x1fe2001c3470512 0x10143ff8003035e 0x1a7c33f86610e7a 0xeb412684f10f8e)) (q (w 0x201405f81450642 0x1324266861d0f82 0xe1d58347098e 0x24ac22087210049) (w 0xc6c19081ad0da6 0x241c27a80e88083 0x1f1c3c381d10d6e 0x12c4150804109e2)))) (q (q (q (w 0x1f04402848b0006 0xeac26484cd0c3a 0x18bc34786488007 0x6be04885f1076a) (w 0x6bc3ff84050965 0x201405f81450642 0x1ffa0e8c3470f82 0xc6c0d78467080a)) (q (w 0x1f3c0e884b10642 0xeac3b5800310ce 0x133430e87c10916 0x18743d08a590992) (w 0x4cc24687608007 0x14c452041af86b6 0xaac3fc8375033e 0x218407a8a1f0f72))) (q (q (w 0x1a6c220802483a3 0x1b34390822d0da6 0x1994335866d10c2 0x20141a1886f035e) (w 0x1b22012c0f50f82 0x12cc0e8c35f03a2 0x963e08805004a 0x1aa4483803107b5)) (q (w 0x199433483a310c2 0x13d409281af092a 0x3d43e08805099a 0x2044012834903a2) (w 0x133430e80030c32 0x4a425d886f0992 0x18743e7847109e6 0xcfc0bf829a8063)))))) (q (q (q (q (q (w 0xf7436941d18236 0xd7c36484f110c2 0x12cc0a287c1100a 0x46c2fa87c1100a) (w 0x1b2c37283d8858b 0x1d84223827106c2 0xd6e0e8845702fe 0xb12119ca030465)) (q (w 0x186440881d106b6 0x1324266861d0006 0x1d8422380e8858b 0xd7c36584570dca) (w 0xd6c3e08805035a 0x74427887c7058a 0x201400186191022 0x183a074c61d0f82))) (q (q (w 0x5a416c41d18bb6 0x5fc14d83530662 0x1daa0b4ca030236 0xc018810901d2) (w 0xd92018c61d0f9e 0x21843dc82ab1466 0x23c064876081d3 0xd8c387826d0537)) (q (w 0x1b4c0d680e90d92 0x201426684c90f8e 0x192407a83c90f82 0xd24155c86f09e2) (w 0xa2c30c88110686 0xb16001861d0062 0x1b4c0d680e90bf1 0x51426684c90f8e)))) (q (q (q (w 0x1f0440280e989e2 0xb141e486191022 0x1874018828b01ea 0x18c444041ad8006) (w 0x22bc14686cb0216 0xa6a1adc8d306be 0xa6e324826d04e2 0xdac42a85890719)) (q (w 0x33423d837507d6 0xe41b8810b06d2 0x1aa4318813300ae 0x15dc36486cb10c2) (w 0x21bc324829b06c2 0x3d41bc88050916 0x131c3e386611406 0xafc3e08805099a))) (q (q (w 0x21bc14d410b8516 0x42e278810a86cb 0x204401882c5035a 0xe30e80030c32) (w 0xc63e088050759 0xc425882a10081 0x1d42018c7c1100a 0x14f42fe87f9101a)) (q (w 0x280c12683310d6a 0x111c1e687608083 0x9d450c41ad887e 0x209412b86a90b86) (w 0x9c41b086c70d92 0x4341a083d50ec2 0x21bc0bf80410a8a 0xc4278869f0e6e))))) (q (q (q (q (w 0x1334264848b0ed6 0x20441a387c1100a 0x1e8426380030c32 0x1cdc0d585448063) (w 0x1043e3869f0c52 0x94080810309e2 0x20441a380311056 0x13243d082890c32)) (q (w 0xc3e08805099a 0x5a43b54031898e 0x133426480250083 0xc430c8811098e) (w 0xc42638040804b 0x27642eb832c8083 0xcc43fc85830c1e 0x92c48041699406))) (q (q (w 0xa042c586650142 0x21bc53e81af0e92 0x3d40f18929024a 0xcc401880411406) (w 0x5a429e87ff06f6 0x131c29d8025049a 0x2fa012ca030006 0x13c436940318962)) (q (w 0x1f0440288688083 0x122c018831b0642 0x1b1c1b283608143 0x1cdc2a385f7104a) (w 0xd1c05084f10d3e 0x1e8430c82891022 0x1f0440284cd0992 0xe01287cf0006)))) (q (q (q (w 0x1924047834f0ec1 0x20441a182aa811f 0x1f3c001828b0c32 0x1f0440280e9004a) (w 0xa2c07a86191022 0x28601287cf0006 0x204405083490215 0x943e780030c32)) (q (w 0x13c44af835a8007 0xdc41564025956e 0x18a443086a90cd6 0x17dc3e386b30d72) (w 0x3a4080810309e2 0x187400140a19056 0x29140368a248007 0x1c741b085f71266))) (q (q (w 0x1b3c348864511aa 0xa244b1872b0e52 0xd7c2e7881481d3 0x1bac07f86cf093a) (w 0x1d84550850102be 0x16942a5844d1582 0x5a413e886f0e92 0x3a43fc85310b06)) (q (w 0x103420484130832 0x1ffc27884ed09a6 0x118c3e0880502b6 0xd1c42d876b0f9e) (w 0xc3ed86191022 0x13c426940e9898e 0x2a8439a849c8217 0x21bc3a489850776))))))) (q (q (q (q (q (q (w 0x110c125c5f10f9e 0x13b408584090826 0x1f04402815b01d2 0x1f3c30c881108c6) (w 0xc3ed885b0ed6 0x1f04402810a81d3 0xa1404d80748217 0x13b440840758656)) (q (w 0xb343fc42578c32 0x207c436871b160a 0x1b8c37089070cda 0x48c280850f0dd6) (w 0xcac03a87490ec2 0x118c3e0880510de 0x17d442d876b0f9e 0xa2e3ed86191022))) (q (q (w 0x110c145824b0ffd 0x95c08584090826 0x56c3e780e90f42 0x204442d876b08c6) (w 0x131c00187db0c32 0x1b2c37283d681d3 0xd1c43a835f0a3e 0x144c01a894c8517)) (q (w 0x173c2eb849d11f2 0x2b04550828b102a 0x9f42d285bf089a 0x14f43fc81690b06) (w 0x216c3b584630ffe 0x252c3e786191022 0x21bc3a482890a76 0x2a840e281748517)))) (q (q (q (w 0x26141dd89290be2 0xd1c43787490516 0x18644a5881108c6 0x5d629d885b0ed6) (w 0x12742d284350b7d 0x9f443781250e92 0x14f43fc81690b06 0x5a62fa853b08c6)) (q (w 0x78c494886f0e91 0x5d43d081690ffe 0x1f3c20484130886 0x1f6c4a580e90a76) (w 0x42a074c4c70006 0x186440880e904ae 0xe30e800302b6 0x3a644482410d99))) (q (q (w 0xc4c11481db1389 0x28ac0be822b1076 0x122c0b28025067e 0x4942fa80ed0646) (w 0x1a7c20187710f42 0x280c40287c10852 0xa040c68a8e8217 0x152a0b2ca03050a)) (q (w 0x2b6421c810b0b06 0x1e84579804d078a 0xcfc0c680988217 0xe7c2128025018a) (w 0x1f04279835914de 0x1343b880ed0646 0x41412f860e8133 0x160c13c85350c06))))) (q (q (q (q (w 0x1244b880990a62 0x42c004812303c2 0x13cc245804d02ca 0x1e8457981250bea) (w 0xd643e780ed01d2 0x118c40287c10646 0x263b886191022 0x22c4515865b06b5)) (q (w 0x78c53e822b0eee 0x1e8409280090a66 0x1da425180ed01d2 0xc8c3e088050916) (w 0x1f3c3b886191022 0x252423184831406 0x134426587db08c6 0xc2638771099e))) (q (q (w 0x2640780038c3a 0x2c243b684ab054d 0xcfc0eb8a2a8133 0x1edc28d41059406) (w 0x42e1408587036a 0x4120b2c4c703f9 0x41617485e90eee 0x107c39585110e45)) (q (w 0x8a414c82d682d3 0x5a20baca0306a2 0x5d408587fb0a7a 0xc844aa86d3049a) (w 0x9427881450632 0x1e8c1748125020a 0x1f1425b85e90916 0x1f4400288011012)))) (q (q (q (w 0x1b4a012c7dd01ea 0x51419087c708ba 0xa241a3803109e2 0x132426680f5004a) (w 0x1f1424581650fba 0x1f4400288011012 0x26421b402591e6 0x12dc0128b090c12)) (q (w 0xa241a380a0804b 0x3d447982130f46 0x1f1426381fd0fba 0xf2400288011012) (w 0x50421b4099804a 0x2c243b6828f0122 0x17a401284a70132 0x1d22001c0030012))) (q (q (w 0x1fe2004c4bf07f2 0x29fc28782cb160a 0x4cc07086af006e 0x22943188aa5067a) (w 0x9603887c10916 0xde0d285251171 0x2662a180090ff1 0x134c20484130495)) (q (w 0x204427684f509e2 0x1f3c43780990c32 0x201400187ff0c26 0x203c23184710f82) (w 0x12404a40998ee2 0x11342d280c9087a 0x9e4582827f0166 0x126501886f1486)))))) (q (q (q (q (q (w 0x214c0d281cf0f41 0x1241ba82210ff2 0x1d8450189711486 0x1bac3368133072e) (w 0x13c42698413144e 0x1d5c40884ed09ea 0x131c3e780710a82 0x203c3e088050006)) (q (w 0x2643b884710252 0x1fe2024c4c71296 0x2a1c17c819f15a6 0x3b419187cf00e2) (w 0x13c423640999296 0x19ac30c86cd1022 0x20143e780710266 0xdd401b40a18f82))) (q (q (w 0xb424f87f90902 0x3b404c87ff0142 0x12426884cb0646 0x203c00184c708c6) (w 0x15242c18246806f 0x2184354804989fe 0xf043a086650ff2 0x143a04cc0f50f9e)) (q (w 0x1dc1c6816b0292 0x6043a48589013a 0x3a050c45910de 0x2ce2c1864309b6) (w 0x2840c0819d001d 0x280c4378649130a 0x105c365863107ce 0x1f0440286191022)))) (q (q (q (w 0x264267877101ea 0x203c01b87db0ffe 0x96a04cc4c70006 0x28ac02e8053014a) (w 0x278c18787bb0da6 0x99c51b8aa50266 0x1f1c43086310c9a 0x1ddc36386c90d96)) (q (w 0x1864408841709e2 0x203c3e088050006 0x1f6c07a84cd0992 0x2c1a01bc099006e) (w 0x131c24587db08c6 0x115c0f94053806e 0x10c1cb813d0ec2 0x5fc1ac848b0a86))) (q (q (w 0xce40e04043822a 0x160c1938015006a 0x5fc02187f915a6 0x56238880f0f9e) (w 0x4541fe87390a1d 0x544db84a902fe 0x1dac00184c708ea 0x14c2678771006e)) (q (w 0x10e22b87a0806b 0xdd448086c9082d 0x160c193819f1022 0x1e7c3fc8ad30c32) (w 0x1f0440280030f9e 0xd601a8053101e 0x192442087f70c5d 0x26dc254886f022a))))) (q (q (q (q (w 0xdc3b5880f006a 0x1ffc02984cf0ee2 0x43428740359406 0x115c0f98113085e) (w 0x15041cb8761022a 0x203c0018359098e 0x133c3b880370ed6 0x1760298475006a)) (q (w 0x1ce40a8811d0a1d 0x219c0bf811507fa 0xd64245805d0f9e 0x133c3b880370ed6) (w 0x1b9406a405d80a6 0x1b2436587c710c2 0x1d8420b84f10d8e 0x201424582bf08ae))) (q (q (w 0x1dc401b876b0f82 0x204401a8541099e 0x203c00180530c32 0x2fc0a28a768133) (w 0x2643d08347082a 0x150426684c90f82 0x14c30c8811006a 0xd6407800300ba)) (q (w 0x1ce408683e90a1d 0x1f3c433817f022a 0x1dac263848b006a 0x14c2678771006e) (w 0x12ac17587cc806b 0x1430e8800806f 0xda02ec03500a7 0x1b1c20b409982fe)))) (q (q (q (w 0x2960e688c7104a 0xc3c2ac81c90081 0x1043bb87ba8083 0x6940fc83210636) (w 0x19ac36684168083 0x131c0fe86a68193 0x32409940d5806a 0x864007410580e2)) (q (w 0x4cc3b180570136 0x4944de80c913c6 0x1f440068919052e 0x1f142f48359020a) (w 0x1db43fd83171012 0x292a064c8f30c3a 0x202418b876d0082 0x1324064861d0f8a))) (q (q (w 0x2944094041899a 0x8dc4ea861b0f46 0x29630e88090082 0x292c0d380990f45) (w 0x10430e80a50ff6 0x10430e84368083 0xd402e80d508e2 0xd625e80038006)) (q (w 0x143a020c82f0629 0x3c2e2807712ca 0x1044f1405d8136 0x4944de805c8083) (w 0x98202ec5670bd2 0x462f480050022 0xb4c19681db02e9 0xc52b407791be))))))))) (q (q (q (q (q (q (q (q (w 0xe01a880f006a 0x11a44de85cf0989 0x45427c879106ba 0xd60c584a515ba) (w 0x26609481090f99 0xb42052c0031511 0xb4a001c0a50006 0x4c2064c17503b6)) (q (w 0x269206acaf50f7e 0x29440741058be2 0xd6454440038006 0x19241f680bc814b) (w 0x3664a584d701b2 0x4261be80690f05 0x3a06cca0301b1 0x244a085c4e309b2))) (q (q (w 0x1f3c3b08aa1088e 0x2b0c35486a2821b 0x3a453841138e2e 0x1ecc19187c1100a) (w 0x4f63b5877101da 0x65c1af895115b5 0x19b443086cd0e42 0x50619186650cd6)) (q (w 0x1abc14680d11319 0x4b4099803900d2 0x29c407683230282 0x1f0440280030916) (w 0xdfc3b8813d0f66 0x1a63e787ef0ed6 0x13c41278443065d 0x13b41af88b509ee)))) (q (q (q (w 0x20943668721118e 0xd1c331866b0cda 0x1c7422184f6825b 0xd7c3df86cd1162) (w 0x290a09ec34707ea 0x1d8427684431522 0x20143c584f709e2 0x6620a8ca030f82)) (q (w 0x29e446389570206 0x1b3c3488839116a 0xc6c0a887210e2a 0x3c4070813d0642) (w 0x203c272886f035e 0x1f044028003025a 0x1fbc3d98a710512 0x4b443781ae82cb))) (q (q (w 0x3d43e088050006 0x1f6c4078a59101e 0x1f3c3f787b302ca 0x1d6437807482cb) (w 0x5a6001810d101e 0x1b942f2844b07ad 0x111c39087190cda 0x1d43b08aa10f16)) (q (w 0x1e843e787c10916 0x38431384e512fe 0xc308816901e2 0x29c40b287a10fde) (w 0x1dec1ba842680eb 0xf43a48057013a 0x26f40c0809b07aa 0x3d4086880f024a))))) (q (q (q (q (w 0xc03a87db0976 0x5943d085f50fde 0x1a63b5837f00d2 0x2fc07f88331021) (w 0xc8c231849f0c7e 0x1c141cc407581da 0x13dc3568665085a 0x1f6c465896907be)) (q (w 0xc8c402800300ea 0x1e8203ac0ed0f66 0x1d603a810d9276 0x7c32284730df1) (w 0x4cc38382510072 0xe641af83631576 0x13dc3648665085a 0x1d43ed88cb07be))) (q (q (w 0xc8c3e088050006 0x203a00fc0ed0f66 0xe61bc849f01b2 0x13dc015840b06d1) (w 0x1c84426847908fe 0x199433688610d52 0x89c1b0402b81ea 0x1a5c474829b088a)) (q (w 0xac09980630f7e 0x21bc08184f1011e 0x13b441581450642 0x20140018347017e) (w 0x1d640780f50f82 0x102c3bb821d152d 0x11fc27b84ed09e2 0x1b34390822d04ce)))) (q (q (q (w 0x19ac33688610d52 0x2a5a06cc0f50cca 0x2e436784730eee 0x34c27b8707088a) (w 0x16403186af0226 0x23c06c8abb0266 0x2014001848b10de 0x203c07a83c90f82)) (q (w 0x203c30c881100ea 0x1dc43d980390fb6 0x1fbc3b58069003e 0x199455d403986fe) (w 0x8e07a83df0046 0x218435488db131d 0x203c0a08a8880b3 0x1c409987571022))) (q (q (w 0xe43e088050f9e 0x18e3b580ed0fde 0x1e8430980cf0ffd 0xe401687f91276) (w 0x20443b880630ed6 0x2fc08640698c32 0x186440880690646 0x1dc4031876b01da)) (q (w 0x19dc0e34063901e 0x118c2fa832b128e 0x10ac4084069893e 0x1d627b86190882) (w 0x19b43668721101e 0x1f3c03881330cd6 0x23e3e088050006 0x33e40784e51295)))))) (q (q (q (q (q (w 0x1fbc3b5864f011e 0x542047c0630072 0xc8418d86cd0e3a 0x4b409e88a1069a) (w 0x1f3c3e088050512 0x13dc278842a81a7 0xcac01286cb0e32 0x139440880d30f42)) (q (w 0x1f0440280030c32 0x193c067880f0f9e 0x18c04780f101c2 0x9601c87ef0ed6) (w 0x117c1e883cb1441 0xc7c27b87ff0b8e 0x1c8402481a108f2 0x218435483df10da))) (q (q (w 0x1994331866d0ff2 0xf043a08af10212 0x3d43e088050f9e 0xd6400f4049901e) (w 0xe400180490c9e 0x1dac01287db0fde 0x1264de800e803f 0x1d2031c5f50136)) (q (w 0x19ac33686cd0e42 0x1f0440287cf0782 0x28203ac80f01ea 0x101c04d808f807a) (w 0x1043d087610143 0x10630c8811017e 0x116c482819f07c1 0x218435484790b96)))) (q (q (q (w 0x1e82067c0f50006 0x1d843df808f0136 0x259c55d89e30d2e 0x201436486651302) (w 0xc6430c88110f82 0x1d4020831b0642 0x10607a880f0006 0x1fe42ae8583019d)) (q (w 0x203c07a804100b2 0x1dc4327800300ea 0x1dac01287db003e 0x271200fc0390fde) (w 0x13457985e10096 0xe65018228804b 0x1002020ca030571 0x280c1b5404b9406))) (q (q (w 0x16650189d8809b 0x290a03aca0306a1 0x280c56540cf9406 0x3c650187f681a7) (w 0x1a72086ca030505 0x280c1b741419406 0x5465018752828b 0xaa20b2ca0310a9)) (q (w 0x280c10a41699406 0x5f650182a282d7 0x20a0c5ca030365 0x187c00f40839406) (w 0x34c287401f901e 0x5ee012817a81a7 0x65e30184c10c1d 0x13da0b1c48b02c5))))) (q (q (q (q (w 0x17641c241999196 0x6762548355106a 0x4a43b484631189 0x22406941a18916) (w 0x4a43b488f70012 0x1a004c4630916 0xdcc14480e501ee 0x21d436381d5104a)) (q (w 0x186440883471112 0x7c09487c10916 0x203c3b882890646 0x34e3ff864f000f) (w 0x34c3d08931003d 0x110c516896281cb 0x1c0c38588a90e4e 0x246c1bd853d0352))) (q (q (w 0x10741ce40f7878e 0x6d410b851b010a 0x1dc1a980750502 0x1de2c182e70a62) (w 0x66427886c90855 0x66607c832307be 0x1f0403b80f70ff1 0x20443ed87ff0f9e)) (q (w 0x20144088199101e 0x1f3c3ed80f90f82 0x1e842fa811b0c32 0x1fbc001801f01a6) (w 0x203c3b880e50c9e 0x24a44de81a081a7 0x71408a84a30012 0x204401888750fb6)))) (q (q (q (w 0xa242f8801f0916 0x34c19186190013 0xc6407864f0ee2 0x1e84072c2e70465) (w 0x34c00f85330062 0x10ec4ac87da8343 0x1c1436488891022 0x1fe450b86ad10c2)) (q (w 0x7c00180310a92 0x34c3b883230f9e 0x1f6a018c64f0342 0xc40881991262) (w 0x193c3e788050f82 0x1e840d087ef0ee2 0x203c30c801f0062 0x16fa018c80f0c3e))) (q (q (w 0x5d42d4858d0502 0x244173816b03b6 0x17d40aa811506f2 0x5ae49d803081a7) (w 0x8644e6808703b1 0xc242a840878aba 0x28fc0b0835f06c6 0x1c9c33a86c9022e)) (q (w 0x1aac356886110da 0x69429f8a310d4a 0x1f6c07c80870ff2 0x1d2420480d302d6) (w 0x1e842fa89bd0c92 0xc08a8155000e 0x1ffc00f80310952 0x1f0a043c7710646))))))) (q (q (q (q (q (q (w 0x9ec368844f0aea 0xde42f684a90936 0x21c00f80310122 0x6743d040d38c9e) (w 0x193c04380d3000e 0x1e00f80310ffe 0x210432480f10c5d 0x17c42548115137a)) (q (w 0xc40038087936e 0x11ac0a24007803e 0x9d41714031892e 0x34e1a388c709e2) (w 0x1fe416c853d0711 0x34c3d085f500ee 0x1c6434886a90dca 0x6b427b87210e2e))) (q (q (w 0x2014001848b10de 0x193c40887cf0ffe 0x1c0bf84a30fb6 0x1de407801f022a) (w 0x145c01c80ad02ed 0x67c235814f0292 0x81c10287c304da 0x1d8402b807300fe)) (q (w 0x1b9c38e878b0272 0x7cc44286b70d72 0x5fc15f81cd0512 0x20441ac8115000e) (w 0x1ce2a0801f0006 0xea41d2820903c9 0x1e2c44e87210e2e 0x1504037844704ee)))) (q (q (q (w 0x7c0398042815b 0x20140568761000e 0x1dc021c80f0006 0x1f3c00f84a30fb6) (w 0x2b5a039c7ff0c9e 0xcdc1a080790292 0x5fc08a80990276 0x1de1ac8007003e)) (q (w 0x1c00f885b101d 0x26402187da8133 0x1f3c3ff807300ee 0x10e3f787570c9e) (w 0x1ce03d811d0f85 0xff43e181490f4d 0x4540aa873910fe 0x12a400387b30312))) (q (q (w 0xc4203bc01f0086 0x7c003817f022a 0x1ee1ac801f026e 0x1d8404681870285) (w 0x221441286c7133a 0xafc14481cd03e6 0xd6400f84a9000e 0x1ce4039813a8133)) (q (w 0x46c254800702fe 0x204404c87a1003e 0x1ffc021807700f6 0x4540ce831080e7) (w 0xd6400f800702fe 0x1cc021807700f6 0x2d40bb404394a6 0x52443885df03be))))) (q (q (q (q (w 0xd0403c808b08d6 0x1ecc0c485f10272 0x1c0218129014e 0x1ce00f8115003e) (w 0x22144ab803f0ca5 0x1a4441c836114f2 0x13dc39087150d9e 0x21bc190831b035a)) (q (w 0x20441a3880f0012 0x147400388050006 0x1f3c03982890a66 0x7c02180e50f42) (w 0x11fa004c7ef0eae 0x24ac1ba8707002a 0x1e840cf8811064e 0x8fc56986190b06))) (q (q (w 0xc24587f905ba 0x5fc00480430252 0x216c3ed837f0f66 0x563f7801f000e) (w 0x122c2a1845301f5 0x1fbc3e780090006 0x7c42d87db002a 0x203c1bf87b3000e)) (q (w 0x2b741dd84de8013 0x10c003801f006a 0x21c02140078012 0x8a003c01f000e) (w 0x17c08940098646 0x19b435480d30266 0x13dc39087170d22 0x4940bd40159032)))) (q (q (q (w 0x7241298206803f 0xd6417842a8047 0xfe36889a10095 0x10e0258119092d) (w 0x222201bc187006d 0xdc3b9404b8646 0x148a01bc7a30ec6 0x6d410b851b083a)) (q (w 0x17e11082810b0e 0x261a039c7c9000d 0xd1c414807781fe 0xfc1ca40799026) (w 0x7d404487730772 0x12842f4807901da 0x182430e82e90f46 0x954554403f8ab6))) (q (q (w 0x4b400a84ed09e2 0x1f74409880901ea 0x56029861d046e 0x17c03a81250191) (w 0x17a400287a305d2 0x122c00a861d0ab6 0x224425e8879007e 0x1c401a8132802b)) (q (w 0x4944c340358882 0x156c1ac8609052e 0xd4489403f802a 0x1f143ee80f500e2) (w 0x2adc30e8813006b 0x12f443c803f002a 0x74c06b40159122 0x4f431a8a3d0b36)))))) (q (q (q (q (q (w 0x178c03c81ab01c2 0x1e8c404853d0512 0x1440082370ff6 0xba43e88813007f) (w 0x1e625b86090c3a 0x3d43fd87c501ed 0x1f4440980530fba 0x12f400a80790c3a)) (q (w 0x187400340539122 0x1dcc04d845080f3 0x15ec3fd88a705f2 0x1c401f88010a82) (w 0x118c2f480050006 0x1e43e880070942 0xc0038053002a 0xfe00388f100e6))) (q (q (w 0x1e43e88ab70069 0xc003807300a6 0x1d043fe4035807e 0xfc01a87d30fbe) (w 0x1c0398053002a 0x1e452440158006 0x1db200ac015000e 0x1c30d801500f2)) (q (w 0x1bdc07680be802b 0x7f43d1810b0ee6 0x19dc11e861d1026 0xd62f48463094e) (w 0x143c026805705a9 0x251436884950266 0x40c27889bd0056 0xc5c1a3882901fe)))) (q (q (q (w 0x17a43ee88131012 0xae30e84a70ace 0xd401582130f45 0xd630e8a490c3a) (w 0x49403489bd12e5 0x159c47a82970c3a 0x118c25386250bd2 0x278a01fc4f3006a)) (q (w 0x1dcc02e876301b2 0x1f7440983170012 0xd425383c90f8a 0xac3d1848b156e) (w 0x1cc524803f0c3a 0x1c00a861d0006 0x1c30d80071122 0xbec25b85fa8013))) (q (q (w 0x220a00ac4ab0bd2 0xae08a84ab0bd2 0x2b418080310ec5 0x1f743e888090d66) (w 0x1e8c1a388011416 0x17a4002861d1026 0x4543e480150956 0x2b401b40318056)) (q (w 0x2adc11b87d10332 0x1a9c15f80051002 0xac018861d1026 0x186c25e87c9002a) (w 0x542b3829c802b 0xc62b38ab48057 0xfc42908393100d 0x1d8c3b9808d08b2))))) (q (q (q (q (w 0xa44ce804b0ff6 0x207c37387330d8e 0x1acc35b882510c2 0x200440981cd118e) (w 0x159c30e84ab000a 0x1e8c01587c9002a 0x186c00a861d0062 0xe00180070012)) (q (w 0x1e0018a5d0fc9 0x2602b847d1541 0x264a00ac08108f9 0x4e2014c459050a) (w 0xae3b081830116 0x1a018c07f0985 0x2922001c00305b6 0x1c001861d09de))) (q (q (w 0x902001c00711e6 0x1efc3374007846e 0x2bf401086de806b 0xde4a887768043) (w 0x98a01fc4bf02b1 0x1d44b5404b89c2 0x17625f80b280a7 0x143a034c1210a1d)) (q (w 0xe4402689a1023e 0x252c24284d70096 0x2c02039c463093e 0x12203cc4a308c6) (w 0x126254811502aa 0x1ee27f85f107ca 0x1d32039c76700e5 0x23e203fc7bd1532)))) (q (q (q (w 0x298c23640818576 0xf0c0214089806e 0x123c0dc82ef05da 0xc11d84630946) (w 0xeec2a6850e8087 0xeca045c5f111ee 0x18408340998236 0x16fc136863d0126)) (q (w 0x298c10686370186 0xd1c2a081cd0632 0xec436340618006 0x18443a88890b92) (w 0x3340a98039049a 0x26841d18ad90f86 0x2014231848b017a 0x1ffc3e78541039a))) (q (q (w 0x24f42ea80db0f66 0x204425687a1092e 0x160c30c861d0ee2 0x216c24784890252) (w 0x215c025808b0086 0xc25184630476 0x14ac2f481b08087 0x17d402140618006)) (q (w 0x8ec03084ad092e 0xc02284a308c6 0xc159897c8087 0x184159835680c3) (w 0x2944219408b8006 0x54404580b08137 0x1ef43a68831103a 0xbd425784dd00fe)))))))) (q (q (q (q (q (q (w 0xc02280430136 0x116001820c8087 0x1fe00182e105c9 0x17c401f82b115a5) (w 0x63201fc0030b06 0xb1c12e88c1018a 0x2b64287809503de 0x2bcc00f802500a2)) (q (w 0x4942fa84630736 0xc121805300ea 0xc02784b480a3 0x1c403b86048117) (w 0x17a404581cd0fa2 0x1db400288010942 0xb41a3880f0086 0x1de4078a4b0f6a))) (q (q (w 0x7b40c9801102d1 0xf8c03b87a30486 0x203c25085e90116 0x17a404540118006) (w 0x10c3b5876900ef 0x354474409b8916 0x18c438e84ed12a2 0x1b2c36680df01d6)) (q (w 0x1dc418c835f01d2 0x177c2788061008a 0x160c29888f90bae 0x6e440287b3068e) (w 0xc0168ab1046e 0x1de250807680c3 0x1e8430c80611021 0x4404d807f00ee)))) (q (q (q (w 0x1dc52b80110c42 0x10c50840618022 0x2aac43a40778022 0x4bc0cf828703fe) (w 0x1504049826f0446 0xd1c0e686050206 0xea03fc00300e2 0xc640748889110e)) (q (w 0x18140e1877100fe 0xafc0e683470422 0x1f0440280430a06 0x204403b87b300e2) (w 0xfc3ff85410c32 0x18401687cf0022 0x64402840778006 0xfc2798043026a))) (q (q (w 0x90c030802d0022 0x1fe00180770f42 0x7bc0c6827f0189 0x7c0128ad9012a) (w 0x12c0518af30246 0x14c03a848709c2 0x36c0df887d00a2 0x1842318043041a)) (q (w 0x4401f84f3005a 0x1dc3d082430bea 0x22200fc00300fe 0x13c401184ed12a2) (w 0x20e437386cd0e42 0x19a4335866d10da 0x121a011c5410cc6 0x36c00f80510c1a))))) (q (q (q (q (w 0xfc03b87a10486 0x18400884630086 0x295c001802d09e6 0x7e008861d0022) (w 0x42012c5f113b9 0x1f92008c01f014a 0x29c440780111516 0x29240088268803f)) (q (w 0x186c00f4011803e 0xb40088812805b 0x4430e801e8023 0x21141c584988023) (w 0x212445d88bf029a 0x2094161401f8306 0x7341af86c7005b 0xc2fa8098807f))) (q (q (w 0xc177876a8087 0x14c40dc80808097 0x2140f840518006 0x14419940618a1e) (w 0xcca025c0030096 0xdc1a240518006 0x6541e7884480ef 0xc1598183019e)) (q (w 0x20604b803880ff 0x2b4c19d85a3055e 0x160c00882dd03ee 0x12b424b40858006) (w 0x28e42e885dd0726 0xb7a044c4a9061a 0x594026846b032e 0x23422c821907de)))) (q (q (q (w 0xc2ae84a90b06 0x16c0328658811b 0x229444282010522 0x1b1c365863d104a) (w 0x16e3b0899d04ee 0x6fc15784ad011a 0x1ffc0e68089033e 0xc408834700f6)) (q (w 0x1d840c380c080cb 0xe744838909005e 0xf435b83750066 0x23e428c85bd09ce) (w 0xa1c2ef81d1110a 0x1f3c2c182b3041a 0x32a019c0030022 0x1464018810d0b76))) (q (q (w 0x177c0c7829311f2 0x23600185830022 0x1a7c38b8377121d 0x13b4267834500ee) (w 0xc046820c8127 0xa441d4888e811b 0x21d401f86c90b96 0x60c04683191112)) (q (w 0x13b427883ff0ec2 0x20140198771099e 0x73400887db068e 0x7a019c7cf0a82) (w 0xb1c28780310152 0x1d8401981bf095a 0x1ffc0e6854107fe 0x20441a387cf010a)))))) (q (q (w 0x7e00183590f42 0x5741bb84430835 0xc7434f84610e2e 0x2a9c03b89810126) (w 0x13b42678889068a 0x80c01b8272807f 0x1b3441288a50e3a 0x13c401f86c70d96)) (q (w 0xcc0cf801f0ee2 0x1f3c3ff81cd0a82 0x1e844088065010a 0x140c02887db100a) (w 0x7e02582370022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,53),(2,2040039),(3,8701468188776658315394179276152852),(4,74961444497329386017726473),(5,127008962437172),(6,138555176984648),(7,14631420108),(8,1876181),(9,7140250064340820585500926894383129),(10,9150566931600166232104),(11,9335160511064878801074),(12,689131016531509288),(13,11437553328486693134374),(15,345768095504746980643508320895177041911832),(16,446467747433235197410917116260408625373202),(17,382498484063758381426629907528258643271688),(18,1040449725517127830),(19,10773132750418941878293),(20,9150490370406500933672),(21,9150413807014079954960),(22,1022569908321378652671854321702),(24,1116976830026489993),(25,2821381865775317665714550209198765142721355817),(26,10441154413533260341252),(27,1002837821979234539649605582877),(28,12483674284),(29,402911604426740729721984663035303086448661),(30,1139547059999326365),(31,29231448988234505950672609066955654866357459427357),(32,139100905914420),(33,14429905049),(34,12617924772),(36,1108003719524982937),(37,136354810101784),(38,981902929958609095),(39,136901613223976),(40,2064408),(41,968374537145385126),(42,64987179143083960426365063),(44,9335115471767049961629),(45,2765488428364382613844570013469593743594389528),(46,76473081517829874771263645),(47,5152306513027436895630176055304232),(48,4706088536082561869072449536049192),(49,65289927277976610376171665),(52,968374535333134468),(54,1480779323962796200058800211902473),(57,139102651064521),(58,12819292332),(59,479170744320641245462582891568752690012189),(60,1040449725718012054),(61,1040457422434017433),(62,110510717607976),(63,76472675639888768201269384),(64,9335115471767989502124),(65,4990047223805073543605530114949160),(67,1117019715610943641),(68,76473708707128380895821977),(69,1121531562515169320),(71,626472621212246329839670501521),(72,110511187370024),(80,76473708644070288323223697),(85,4422080338314117699579800034803847),(91,13023869716791220813832),(93,2398355975300804935697),(99,936844940499099788),(106,983009018693486864887382687748),(109,1139536611752910900),(110,8560081975006121230376),(116,172881056634355380324332343279085395582996),(126,207993875794555024665588318212),(130,127008023134343),(132,3579051196402100281349),(135,824242854582845526),(147,968374534258720808),(149,122414069795498687861932036),(151,103366442500148),(154,1139528917520515229),(160,74356981655105213906362518),(171,17614096571487847502513097820594167829),(175,31435023117832309941911560),(177,118210788794440),(178,968384434159108228),(179,1121500773102043188),(185,972861642219069573),(186,9076626847213527859350),(188,262470492295739760873408970758),(190,12483698728),(194,70126147069782688925884552),(197,574460400068223070638363279400),(205,1107986675685048372),(219,90718635196456),(220,125905154768936),(221,76473007492139706985095220),(222,125905692565556),(223,125905155432500),(229,846779546632224820),(232,1139540462862303411),(237,100617059360808),(238,96218475716648),(243,968374537145409671),(244,16980574422),(245,101167016476724),(246,136901614297140),(247,1035923583015108649),(251,76473339781261803480842292),(261,101716034101288),(262,103366039732276),(263,8560118009300832780328),(264,9150449853405433364521),(267,8560118009300698333224),(271,32038784983802034472189980),(273,103366442385460),(274,101717107744820),(280,2576128492271345972481354520256516),(283,67),(284,3394583743570108399636),(288,71282427402458384919758670520064876564),(289,12282388532),(290,767606847874518221259964350482),(292,1139535514053419196),(298,123622995615123215393153049),(300,139105066745908),(309,16711942240),(313,1000349247404609903721594560550),(330,103916399468596),(335,7932928701997742432391),(338,846777893941313576),(343,103916265316404),(345,139100905775156),(346,846777897297674292),(347,136901479923764),(349,124806919127092),(350,1117010918040322100),(352,1585320400853245969),(355,118208037281844),(356,8458230325791942949723785084305460),(359,564565947324812473158914457652),(365,16711860310),(366,9335092958719869878472),(368,101717106917416),(375,101715093651496),(376,9076766458802043297844),(377,1031424930250530868),(378,1835104),(379,1031427681042202664),(382,1139511871801630772),(383,1139511871331786804),(385,8782597827190084324399510781657110),(386,8560320698774203703348),(390,1139536614974365860),(409,16911859736),(410,76473819464161714339651734),(413,127008962355252),(418,122113314174702019078856733),(421,1720444884026351671),(435,8560329699925943435414),(438,8560320694376492990597),(444,15638011944),(449,11601851323299758885951953082403995035301037940756),(451,66497856856305024539598900),(455,2576106205723566224386490624090137),(460,6896712543703496560643748416135188),(463,1026932878649892996),(464,1026937276964839556),(467,1040448072624906333),(471,102815344336948),(478,118211795853465),(479,8560320682280388689972),(480,10331293683938851233812),(489,126034243351505880654094372),(496,614089594669226572198767567012),(507,15053020595190753755202),(509,69823804979414295523401801),(519,15385052987366054699085),(526,76775349870719781284741294),(527,13134568225872584286281),(528,126034354072506568654004260),(529,2398355975300804952081),(536,1396149423549374502),(537,1753174),(548,262470492148165809933201719312),(562,124807187726388),(567,1139511872741154868),(580,12953264180),(584,74961333821383394848874628),(585,30528956027997586175721489),(586,118761685827734),(598,1117010915356762244),(603,16712015912),(617,262471399174598936929398964252),(618,118210990121105),(621,1139540462795194525),(628,5132068671078403787905528015323292),(640,99135754568056224505602065),(647,9798992004),(660,136904835899432),(664,15638241320),(667,38387453520386983515840553),(700,1144045712428294318),(704,200118431744044),(711,9335083938325132976273),(718,1648378493358686254),(724,1144045712428351662),(730,70126220951342273258922161),(770,2287643984011888607240),(772,1121523864994226360),(790,1787965337157812228),(791,8523368657784785150088),(792,3449113),(793,1751958533056086060),(794,1823994134176776196),(795,3318039),(804,136354073288905),(807,2031680),(808,8412688192243150422148),(811,3186967),(815,4685765758937930792998),(819,8412152194057900466201),(821,3514649),(822,3547417),(827,9076770979996205965513),(834,252559716987521837668862312452),(837,3547433),(840,3547447),(843,1783483730447679532),(847,14942340130748496445506),(848,14314894102872073764880),(851,16711843924),(852,3416405),(861,123622995615119366364012552),(871,3547457),(872,135254427492499),(873,262470492037476332793191841836),(882,3449161),(888,14508622639546173006970888),(889,1585320400853246025),(896,29319587378408007435190284),(900,5054687129612434219030),(902,1071971074416623791),(910,3514721),(914,126034501659974905484714052),(948,119311306506264),(955,14942434715138039316546),(957,3394583752915957219336),(961,3579051193653321211912),(962,31435650392705809278074888),(965,1585320401322975249),(969,16711598134),(989,14905446628855839596585),(991,14647012062339038109700),(995,123314344747336099095494722),(996,2039872),(1029,126034354081518715711144013),(1039,3416421),(1042,3383607),(1043,2547993),(1051,118211795779737),(1052,3383679),(1058,936844940499099784),(1063,16711680064),(1077,9076770979996205916295),(1079,139102919516317),(1082,4685765761687045423142),(1084,16711745608),(1086,1117010917370028164),(1090,11437553318590417354790),(1098,46525130010744942251767835077227503641),(1099,2924825),(1101,2892105),(1104,1261038134985170951),(1106,3449129),(1112,14610393321811267387458),(1114,1441221704109449264),(1117,76773873915004057493356686),(1124,812120101421570639296444309529),(1127,1531274456545656883),(1142,1002816059322052934992117514246),(1145,2039934),(1148,1139538264443338916),(1156,99135754568056224505733137),(1158,2064598),(1164,1121522215726686392),(1174,3579051193653321211926),(1175,2040022),(1177,1396149973036507155),(1178,564567156693471051244406833309),(1180,2080894),(1186,118761685852295),(1190,136353871487108),(1191,1720444884831576111),(1192,1585320400316342301),(1193,108312969494662),(1194,4021795574921199894572),(1195,14094708658021262041135),(1197,200118431744049),(1198,16710533144),(1200,1396146124343336982),(1206,14093884496544365289527),(1207,12885614656),(1217,4706083592785844862203511947985028),(1221,9334908288592877338781),(1225,74961075566961964667256977),(1228,31434469665959508711882760),(1229,1135043460573167743),(1230,11806488200064608313361),(1240,11437553318590417354774),(1242,2695489),(1246,1108005919353659542),(1253,7969880750134456926341),(1264,107598235323386772274618404),(1268,1108003719927218247),(1271,1116978479696093205),(1275,6004048852978029629298392831410212),(1278,1648378493358686257),(1287,257513593465923043311625748505),(1290,1002816059063748984961352482820),(1316,16913473632),(1319,16980279380),(1321,2031841),(1329,14905446628856040898589),(1333,87),(1336,2031742),(1354,1139548160719028412),(1359,3456754351945318668136057155427783325559963652),(1371,107),(1377,1589821251701121029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713900 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1bc13b80b70f15 0x7c30c833280cb 0x104040401f8006 0x60c02d406f8b46) (w 0xd1c3ff8491039a 0x204403d819f037e 0xc19986190112 0x1d840c3829e80b7)) (q (w 0x1ffc0e6854100ca 0x74428784c705ba 0xacc23782ff037e 0x160c00887cf05fa) (w 0x22944fb407b8006 0x1d8425686cb0306 0x1940cf81bf007e 0x7342a0803309e2))) (q (q (w 0x20443e788050a06 0x443ed84cf0c32 0xce001807b0ee2 0xb740fb833b00dd) (w 0x1442c180330ffe 0x4400f87a100b6 0x1f94001804b046e 0x39c010401f8ed6)) (q (w 0x12243d9402188fe 0x29ac001801f0ed6 0x73427889fc803f 0x22d43dd82730696) (w 0x2252019c745156e 0x177c106403f89da 0x14c440782b311f2 0x183a025c0030372)))) (q (q (q (w 0x203c2c182b304b2 0x2ea02dc003098e 0x196222842302ae 0x13405785b30879) (w 0x1d842c7808f1326 0x201427b84f100ca 0x1864408834709da 0x136c32480110fb6)) (q (w 0x19600182b30b06 0x22d4450812b04e5 0x2b0c36786910cda 0x1ffc0e680650e42) (w 0xacc40287db00ba 0xc00886191022 0x20e4366803280bb 0x1ddc331866b104a))) (q (q (w 0xce27886f3007e 0x18b40fd88c91161 0x24cc450812b04e6 0x1a4433686e5116a) (w 0x1c8438c8ac30d9e 0xd1c02e87cf0066 0x1f9430c82ff1022 0x84402d8a6b101e)) (q (w 0x201400887db06b2 0x4a411b87a10096 0x12e3278003003e 0x160c18685dd07c1) (w 0x1f940dc880f00b7 0x176001855d09de 0x3440a380670069 0x1e0c496838f060e))))) (q (q (q (q (w 0x1124208840b0e02 0x13b426784f709e2 0x285201ac3470176 0x1a4433683451266) (w 0xd43908ac30d9e 0xd1c40283c900ba 0xd600887db099e 0x1a5c3df82391361)) (q (w 0xc9418e88b512ae 0x3a436686b90eb6 0xd43e781090482 0x443ed84cf100a) (w 0x8dc3d0864f14e2 0x4a402589ef0ee2 0x7e00887db003e 0x233a01ac00312b9))) (q (q (w 0x12e36488750d52 0x143a01ac035003d 0x1760018305128a 0xfc2032c0110d4d) (w 0x26f42db80ff0e12 0x6fc1c9836d0a36 0x177443586770a1e 0xd1c368800300ba)) (q (w 0x13c4098801039a 0x246430e84a70c36 0x29ac16d87c90bd2 0x1e4c001855b000a) (w 0x10c202ec035003e 0x8bc10786d3038a 0xd841af826d12ae 0x19ac41288390d9a)))) (q (q (q (w 0x13343e382550cc6 0xa540e54067868e 0xbc1df406f8006 0x5f40c582170a1e) (w 0xc0dc82c700de 0x3a418c8222805f 0x34017877301de 0x22c30e88f31012)) (q (w 0x17a42ad81b9009e 0xc0328a6b05b6 0x9544138272805f 0x1be26687c70d3e) (w 0x1dec390868b0075 0x40c0bc806f0066 0x13c43028a0f0202 0x200440481cd0a82))) (q (q (w 0xc1a384ed00e2 0x21e400285030c3a 0x213c017806511e6 0x8dc02e87930c4a) (w 0xfa00fc01f006a 0x18c438e802f8de6 0x7aa019c6cb0d9a 0xc19440358006)) (q (w 0xfe00182428077 0x6fa02ec0030379 0xc15740658006 0x1ee00182b280df) (w 0x59a040c0030569 0xc0cd40858006 0x22e00182b68113 0xaea020c0030081)))))) (q (q (q (q (q (w 0xc15e408d8006 0x24e00182c6811f 0x87a04ac0030591 0xc07e40978006) (w 0x26e00186668133 0xb3a051c003025d 0xc17940a58006 0x2a600182fc814f)) (q (w 0x36a056c00305fd 0xc00540b18006 0x2ce00182248017 0xeba05ac00303d9) (w 0xc02740b78006 0x2ee00181b8809f 0x119205ec00305dd 0xc0db40bf8006))) (q (q (w 0x30e00182e08183 0xbda062c00305e1 0xc15240c98006 0x9e00180268197) (w 0x6ea066c003024d 0xc1c340cf8006 0x7e00f82f48007 0x294a016c1cd0059)) (q (w 0x7e00f80d18c46 0x34e486892f03d1 0x14c402081db0105 0x30c05d803f101e) (w 0x21206bc01f0192 0x17c01c830b024a 0x2464041861b03b6 0x442fa80d70a52)))) (q (q (q (w 0x30c05d800b007e 0x17e069801f0192 0x104040805d02e9 0x29c059810f018a) (w 0x10600f85f50916 0x2060088a4f0fb9 0x1bf438a839909ed 0x2c405540838cc6)) (q (w 0x16a402381850806 0x16fc13281ef0af2 0x9dc3b084590142 0x7c005803f04da) (w 0x11e2ae858300be 0xe202dc55d00b5 0x24c28781e71316 0xcd42744085807e))) (q (q (w 0xfac0c2850d002e 0x2142ae85830022 0x17d401f82d700de 0x1740328075024a) (w 0x5e22c801f00b6 0x7bc13f82650b7d 0x1d8422c8017076e 0x17c005805700d6)) (q (w 0x174029855d0b06 0x1bc400f803f00b6 0xb5c037808513de 0x14c03a81c5008e) (w 0x16c0cf805d00ca 0x17d402f803f024a 0x1043b58611003e 0x31c02c40178102))))) (q (q (q (q (w 0x33c22a84e7013a 0x4942c180630302 0x8c1e04047803e 0x1c43e089ef0ee2) (w 0x1d82011c76b0f9e 0x17c1368277008e 0x7140588052808f 0x1504038803f1332)) (q (w 0x7c00587ff0f9e 0x194042405380be 0x14c19f80b1008a 0x12ec011807b008e) (w 0x17c01f8011002e 0x7c00587ff156e 0x203c020876b0fde 0x2e5298a710102))) (q (q (w 0x2d42fa81250111 0x10cc00f800b0023 0x23c3f2400b94d6 0x2c00f82bf0f66) (w 0x7c008801794d6 0x2c4b7800b0f56 0x292005c0170c4a 0x272c32880490baa)) (q (w 0x20dc1de84a3022a 0x4e2008c00b08c6 0x24c0bf80c10032 0x5e05e81150152) (w 0x1d8426a81730ca1 0x14fc01686c7133a 0x1e424a87ff0746 0x1da408a8011017a)))) (q (q (q (w 0x1fe43b5834708c6 0x10cc00587a10fb6 0x254c02240118f66 0x165c29781050bbe) (w 0x1d741eb896d0746 0x111c1ba84630dd6 0x1cc40740198be2 0xe7c00e8098803f)) (q (w 0x40c33684090266 0x1e140af86eb09a6 0x111c28084ed09e2 0x241ba81810ec2) (w 0x13944378135126a 0x1f3c402846302b6 0x1efa011c00b101e 0x1a5c47681310002))) (q (q (w 0x24cc4ab8a6300da 0x22d411786910cda 0x61a3835f063a 0x1ae400380270a0d) (w 0x16044a789570b82 0x254433e873d14c6 0x4390872b006e 0xd1c1af88b5045e)) (q (w 0x298c11889608083 0x1c01b895101d6 0x1d6c34880478e3a 0x8c3b880410eba) (w 0x7c3e787f9100a 0xd1c1af8319116a 0x9241fd40418016 0x9400e800f0a1e))))))) (q (q (q (q (q (q (w 0x10c407f81030d0a 0x6434883031266 0x1d8413880970bfe 0x4d449a80090302) (w 0x56c04984e510de 0x8bc407880508c6 0x14f43ff853b0632 0xd1c00f87cf0ff2)) (q (w 0x11c3ad40198016 0xd7c45a86910002 0x37c06a4001868e 0x22c4335800701d6) (w 0x254453189570d72 0x4390875d006e 0xd7c02080190ee2 0x7c3e78805116a))) (q (q (w 0x1ec0114001868e 0x3544584019901e 0x1c74003895101d6 0x111c4f483d6800f) (w 0x1ffc3b080ff0be2 0xdd429e81810262 0x4d400c89350012 0x1dc4272807b10de)) (q (w 0x1b943188933000e 0x1b1c36586cd104a 0x7c3e7880f0002 0x1e8440287f9068e) (w 0x4404d823708c6 0x1ecc3f287db0016 0x30401a40018fde 0x1c43e8088800f)))) (q (q (q (w 0x10c3b5809b0186 0x401f85f5000f 0x63f787e50016 0x113405788451175) (w 0x12a4048813e8023 0x91432b86788033 0x172c22f8235004e 0x11dc23f87250842)) (q (w 0x18ba00ec37b0d52 0x18410b808d0b6a 0x46408884ad0182 0x2f4048801906f2) (w 0x13543b040198952 0x58a00fc7a1133a 0x7c363802d0746 0x1e841a380870ffe))) (q (q (w 0x7e3b580190792 0x7c29f80870ffd 0x2c3b587f90032 0x1dac00b80508033) (w 0x1c5c348801c802f 0x1e2c015401d8e42 0x5c3b884cf003a 0x1dac08a80bd0ff2)) (q (w 0x5e3d083470016 0xc4437803d00fd 0xc400880510126 0x26744da89088023) (w 0x4540498010803b 0xdec00e87610306 0x18443b587a10ff2 0x1a4400d40118016))))) (q (q (q (q (w 0x1ddc39087171016 0x298c025401b806e 0x7342cd801b068a 0x133c1bd83470a6e) (w 0x254444d80208037 0x1c940d18955081e 0x133c1bd86a907a6 0x1b2438b8076803b)) (q (w 0x1dc400d84f1003a 0x201411b84ed0022 0x2c00b87f90f42 0x2fc1fd850e8023) (w 0x2f403d80ad0196 0x1ffc3b580510a86 0x5e00587f90a7a 0x298c2e586370489))) (q (q (w 0xd841af847704e2 0x39c36786910d52 0x1e2c24987210e2e 0xe9c08a802b06f6) (w 0x2f43ff80170ee2 0x11c400885430a7a 0x1fe43d08347100a 0x643e7800b0ed6)) (q (w 0x260a008c7ef0002 0x50200bc00b02ca 0xc04f85d50bc2 0xe049816f002e) (w 0x5f402a81dd0839 0x5b41d0814b02e2 0x594287801707d6 0x2c049807d06f2)))) (q (q (q (w 0x7442c48140802f 0x5a00cc5d50bc2 0x82c060816506ce 0x1f41bc8003008a) (w 0x1ec00c86490126 0x1ec00c80a310de 0x1c3401c400390de 0x16242c5804d001e)) (q (w 0x1142ed81d1152a 0xc4a680c1016e 0x203c03d886f0c92 0x1f3c2388611098e) (w 0xfac27383a0801f 0xde44a681650006 0x21bc324809300fa 0x2e435d40038016))) (q (q (w 0x1c7416084f707ee 0x221432f86b90cd6 0x5f414380dd038a 0xc06080b7008a) (w 0x1d84278899b00f6 0x3c049807d0052 0x13b4402823708e2 0xde43d086110fde)) (q (w 0x543b040038f9e 0xd2c20f859c801f 0xec40f88390436 0x256c11786650cc6) (w 0x1d141b0835f04aa 0xcc3e386c30e7a 0x201426684f10eee 0x2c0ad83470ff2)))))) (q (q (q (q (w 0x1a4454f8302802b 0x1e1439080970a7a 0x8bc223878b04e2 0x1dec07980e3001e) (w 0xd7c407886f0012 0x13c4049803306c2 0xd1c4028237002a 0xdec1e4815b0f42)) (q (w 0x1fbc001800b0ff2 0x18d456182c08007 0x133c18e8a630da6 0xd1c1c1838e8013) (w 0x40c1c0892c801f 0xc9418e80090da6 0x18c438e80128013 0x1b2436586cd0d52))) (q (q (w 0x18cc00486a08027 0xc94009836112ae 0x20e4499800f063a 0x133c2788083104a) (w 0x13b4001877113de 0xd1c00881290136 0x1e8440287f90fde 0x1ecc00582370002)) (q (w 0x17d400387ee8003 0x1f940058001007e 0x1fea000c80f0c42 0x225c4f040038016) (w 0x1a2003c19f04aa 0x33404580890182 0x17ea004c5e9009e 0x12dc02785e9001a)))) (q (q (q (w 0x14f40038066801b 0x200440483f709fa 0xba003c7b5099a 0xc6404a86650e2e) (w 0x20241a3803306be 0xc006837b0f92 0x182402887dd046e 0x2002007c04f096e)) (q (w 0x34003800f0a7a 0x13c430487dd0006 0x13c028823709da 0x1e8c0008005096e) (w 0x2001c0010012 0x4524800305b6 0x2001c0010c3a 0x142001c0030c4a))) (q (w 0x1874001800b0136 0x9ac00040038002 0x60688a6b0006 0x449c400394e2) (w 0x30c36 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h44 h47 h58 h59 h62 h64 h74 h79 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713900 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4152 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1010 u28 28),(R u101 Z1894 101),(R u57 Z3124 57)⟩,⟨Z179,(R u120 Z1221 120),(R Z2164 u122 122),Z3500⟩,⟨Z515,Z1445,Z2537,Z3710⟩,⟨(R u79 Z805 79),Z1729,(R (R Z2777 u56 56) u62 62),Z4001⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1060 85),(R u101 Z1936 101),(R u128 (R u120 Z3305 120) 128)⟩,⟨Z293,Z1305,Z2252,Z3545⟩,⟨Z554,Z1511,(R Z2615 u59 59),Z3764⟩,⟨Z894,Z1763,(R u120 Z2838 120),(R Z4062 u60 60)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1108 85),Z2016,Z3335⟩,⟨Z400,Z1358,(R u101 Z2311 101),Z3602⟩,⟨Z616,Z1554,Z2657,Z3820⟩,⟨Z930,Z1811,(R u57 Z2923 57),(R Z4097 u60 60)⟩⟩,⟨⟨Z151,(R u85 Z1166 85),(R u57 Z2083 57),Z3430⟩,⟨Z462,Z1422,Z2372,Z3652⟩,⟨(R Z694 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2687,(R Z3915 u60 60)⟩,⟨Z970,Z1846,(R u121 Z2944 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4158 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1015 u28 28),Z1905,Z3155⟩,⟨Z183,(R u57 Z1239 57),(R (R Z2169 u74 74) u122 122),Z3509⟩,⟨(R Z537 u15 15),(R u21 Z1461 21),(R Z2565 u58 58),Z3716⟩,⟨Z815,Z1749,(R u120 Z2793 120),(R Z4012 u60 60)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 (R Z1075 u69 69) 85),Z1958,Z3317⟩,⟨(R u79 Z331 79),(R (R Z1312 u28 28) u58 58),Z2258,Z3566⟩,⟨Z565,(R Z1525 u62 62),Z2630,Z3782⟩,⟨Z901,Z1775,Z2858,Z4068⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1112 85),(R Z2034 u56 56),Z3372⟩,⟨Z404,(R (R Z1366 u28 28) u59 59),Z2330,Z3615⟩,⟨(R u79 Z645 79),Z1562,(R u120 Z2674 120),Z3841⟩,⟨Z943,Z1818,(R u57 Z2927 57),Z4104⟩⟩,⟨⟨Z156,(R u85 Z1170 85),(R u121 Z2102 121),Z3436⟩,⟨Z469,Z1429,Z2377,Z3658⟩,⟨(R Z720 u74 74),(R u37 (R u1 Z1677 1) 37),(R u120 Z2691 120),Z3930⟩,⟨Z980,Z1865,(R u121 Z3028 121),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4166 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u37 Z1909 37),Z3211⟩,⟨Z187,(R u57 Z1251 57),Z2205,Z3515⟩,⟨Z542,(R u85 Z1488 85),Z2586,Z3746⟩,⟨(R u21 (R u1 Z842 1) 21),Z1753,Z2797,Z4019⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1080 21),(R u37 Z1970 37),Z3322⟩,⟨(R u79 Z344 79),Z1319,Z2263,Z3572⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1536,Z2642,Z3787⟩,⟨Z908,Z1797,(R u128 (R u120 Z2893 120) 128),Z4074⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1131 21),Z2050,Z3399⟩,⟨(R u1 Z417 1),Z1378,Z2344,Z3620⟩,⟨Z651,(R u79 Z1591 79),(R u120 Z2679 120),Z3868⟩,⟨Z953,Z1830,(R u121 Z2936 121),(R Z4112 u62 62)⟩⟩,⟨⟨Z161,Z1190,Z2117,Z3449⟩,⟨Z473,Z1435,(R u47 Z2390 47),Z3665⟩,⟨(R u79 Z752 79),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),(R Z3958 u60 60)⟩,⟨Z988,Z1870,(R u121 Z3039 121),(R Z4139 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1046 21),(R u37 Z1913 37),(R u128 (R u120 Z3292 120) 128)⟩,⟨Z284,(R u121 Z1274 121),Z2220,Z3522⟩,⟨Z547,Z1500,(R Z2592 u122 122),Z3760⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,Z2823,(R Z4031 u60 60)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1085 21),(R u101 Z1996 101),Z3327⟩,⟨Z372,(R (R Z1338 u74 74) u122 122),Z2271,Z3578⟩,⟨(R Z612 u74 74),Z1546,Z2646,Z3810⟩,⟨Z924,Z1801,(R u128 (R u120 Z2900 120) 128),Z4084⟩⟩,⟨⟨Z146,(R u21 Z1144 21),(R u120 Z2056 120),Z3424⟩,⟨(R u65 Z447 65),Z1391,Z2362,Z3644⟩,⟨(R Z669 u69 69),Z1606,Z2683,Z3883⟩,⟨Z962,(R Z1842 u44 44),(R u121 Z2940 121),Z4117⟩⟩,⟨⟨Z175,(R Z1205 u56 56),(R (R Z2140 u44 44) u58 58),Z3488⟩,⟨Z478,Z1439,(R Z2483 u111 111),Z3672⟩,⟨(R (R u79 Z773 79) u111 111),Z1724,(R u101 (R u85 Z2742 85) 101),Z3988⟩,⟨Z995,(R u101 Z1889 101),(R u128 Z3097 128),(R Z4145 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4153,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1011 u28 28),(R u101 Z1895 101),(R u121 Z3137 121)⟩,⟨Z180,(R u120 Z1224 120),(R (R Z2166 u74 74) u122 122),Z3501⟩,⟨Z520,(R u21 Z1449 21),Z2541,Z3712⟩,⟨(R u79 Z808 79),Z1732,(R u120 Z2790 120),Z4002⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1065 85),(R u101 Z1937 101),(R u128 (R u120 Z3307 120) 128)⟩,⟨(R Z298 u69 69),(R Z1309 u28 28),Z2253,Z3546⟩,⟨(R u79 Z556 79),Z1512,(R Z2616 u59 59),Z3775⟩,⟨Z896,Z1765,(R u120 Z2839 120),(R Z4063 u62 62)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1109 85),Z2022,Z3337⟩,⟨Z401,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3603⟩,⟨(R Z617 u74 74),Z1557,Z2663,Z3823⟩,⟨Z932,Z1813,(R u57 Z2924 57),(R Z4098 u60 60)⟩⟩,⟨⟨Z152,(R u85 Z1167 85),(R u121 Z2093 121),Z3432⟩,⟨Z463,Z1423,Z2373,Z3653⟩,⟨(R Z697 u16 16),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2688,(R Z3916 u62 62)⟩,⟨Z971,Z1853,(R (R u121 Z2945 121) u122 122),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4159 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1017,(R u37 Z1906 37),(R u128 Z3188 128)⟩,⟨Z184,(R u57 Z1242 57),Z2170,Z3510⟩,⟨(R Z538 u15 15),(R u85 Z1475 85),(R Z2567 u58 58),Z3721⟩,⟨Z816,Z1750,(R u120 Z2794 120),(R Z4013 u62 62)⟩⟩,⟨⟨(R u1 Z45 1),Z1076,(R u37 Z1959 37),Z3318⟩,⟨Z333,(R (R Z1314 u28 28) u58 58),Z2259,Z3568⟩,⟨Z567,Z1527,Z2636,Z3783⟩,⟨Z903,Z1787,(R u128 (R u120 Z2887 120) 128),Z4069⟩⟩,⟨⟨(R u65 Z126 65),Z1128,(R u120 Z2043 120),Z3384⟩,⟨Z405,Z1369,Z2333,Z3616⟩,⟨(R u79 Z647 79),Z1566,Z2675,Z3854⟩,⟨Z944,Z1819,(R u57 Z2928 57),Z4105⟩⟩,⟨⟨Z158,Z1180,(R u121 Z2106 121),Z3437⟩,⟨Z470,Z1430,Z2379,Z3660⟩,⟨Z721,(R u37 (R u1 Z1678 1) 37),(R u120 Z2692 120),(R Z3937 u60 60)⟩,⟨Z982,Z1867,(R u121 Z3029 121),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4167 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,(R u37 Z1910 37),(R u47 Z3231 47)⟩,⟨Z188,(R u121 Z1265 121),(R Z2217 u111 111),Z3517⟩,⟨(R u79 Z543 79),(R u85 Z1490 85),(R Z2588 u122 122),Z3756⟩,⟨(R u21 (R u1 Z847 1) 21),Z1754,Z2798,Z4021⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1081 21),(R u47 (R u37 Z1972 37) 47),Z3323⟩,⟨(R u79 Z346 79),Z1325,Z2264,Z3574⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1543,Z2643,Z3789⟩,⟨Z920,Z1798,(R u128 (R u120 Z2894 120) 128),(R Z4076 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1133 21),(R u120 Z2051 120),Z3401⟩,⟨(R u1 Z421 1),Z1388,(R Z2354 u62 62),Z3632⟩,⟨(R u79 Z656 79),(R u79 Z1596 79),(R u120 Z2680 120),Z3875⟩,⟨Z954,Z1837,(R u121 Z2937 121),Z4113⟩⟩,⟨⟨Z172,Z1193,Z2122,Z3454⟩,⟨Z474,Z1436,Z2435,Z3666⟩,⟨(R u79 Z755 79),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),(R Z3959 u62 62)⟩,⟨Z989,(R u37 Z1873 37),(R u121 Z3040 121),Z4140⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1050 21),Z1931,(R u128 (R u120 Z3295 120) 128)⟩,⟨Z287,(R u121 Z1277 121),(R Z2221 u111 111),Z3524⟩,⟨Z548,Z1501,(R Z2593 u122 122),Z3761⟩,⟨(R u85 (R u65 Z873 65) 85),Z1758,Z2824,(R Z4032 u62 62)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1103 85),(R u101 Z1997 101),Z3328⟩,⟨(R Z374 u16 16),(R (R Z1339 u74 74) u122 122),Z2275,Z3579⟩,⟨(R Z613 u74 74),Z1547,Z2647,Z3813⟩,⟨Z925,Z1808,(R u128 (R u120 Z2902 120) 128),Z4086⟩⟩,⟨⟨Z147,Z1154,Z2064,Z3425⟩,⟨(R u65 Z450 65),Z1392,Z2365,Z3645⟩,⟨Z671,(R (R Z1627 u16 16) u28 28),(R u120 Z2684 120),Z3885⟩,⟨Z967,(R Z1843 u44 44),(R u121 Z2941 121),(R Z4121 u60 60)⟩⟩,⟨⟨Z176,(R Z1206 u56 56),(R (R Z2141 u44 44) u58 58),Z3491⟩,⟨Z479,Z1440,Z2488,Z3689⟩,⟨(R (R u79 Z775 79) u111 111),Z1726,(R u101 (R u85 Z2745 85) 101),Z3992⟩,⟨Z996,(R u101 Z1890 101),(R Z3102 u122 122),(R Z4146 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4156 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1013 u28 28),(R u101 Z1896 101),(R u121 Z3138 121)⟩,⟨Z181,(R u120 Z1227 120),(R (R Z2167 u74 74) u122 122),Z3505⟩,⟨Z522,(R u21 Z1452 21),(R Z2562 u58 58),Z3713⟩,⟨(R u79 Z810 79),Z1734,(R u120 Z2791 120),Z4008⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1066 85),(R u101 Z1938 101),(R u128 (R u120 Z3308 120) 128)⟩,⟨(R (R Z322 u5 5) u15 15),(R (R Z1310 u28 28) u58 58),Z2256,Z3563⟩,⟨(R u79 Z557 79),Z1514,(R Z2618 u59 59),Z3776⟩,⟨Z898,Z1771,(R u120 Z2842 120),Z4066⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1110 85),Z2026,Z3339⟩,⟨Z402,(R (R Z1364 u28 28) u59 59),(R Z2325 u111 111),Z3613⟩,⟨(R (R Z642 u5 5) u15 15),Z1558,(R (R Z2669 u56 56) u60 60),Z3824⟩,⟨Z936,Z1814,(R u57 Z2925 57),(R Z4099 u62 62)⟩⟩,⟨⟨Z153,(R u85 Z1168 85),(R u121 Z2096 121),Z3433⟩,⟨Z465,Z1424,Z2374,Z3654⟩,⟨(R Z718 u74 74),(R u37 (R u1 Z1666 1) 37),Z2689,Z3922⟩,⟨Z972,Z1858,(R u121 Z3026 121),(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4160,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,(R u37 Z1907 37),(R u128 Z3200 128)⟩,⟨Z185,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),Z3512⟩,⟨(R u79 Z539 79),(R u85 Z1482 85),Z2577,Z3722⟩,⟨Z829,Z1751,(R u120 Z2795 120),(R Z4014 u62 62)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1077 21),(R u47 (R u37 Z1960 37) 47),Z3319⟩,⟨(R u79 Z334 79),Z1315,Z2260,Z3569⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1532,Z2639,Z3784⟩,⟨Z904,Z1791,(R u120 Z2889 120),Z4070⟩⟩,⟨⟨(R u65 Z127 65),Z1129,(R u120 Z2047 120),Z3390⟩,⟨Z406,Z1372,Z2340,Z3618⟩,⟨(R u79 Z648 79),Z1571,Z2677,Z3861⟩,⟨Z945,Z1822,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4106⟩⟩,⟨⟨Z159,Z1182,(R u121 Z2109 121),Z3439⟩,⟨Z471,Z1433,(R u47 Z2385 47),Z3661⟩,⟨(R Z722 u74 74),(R u101 (R u65 Z1692 65) 101),Z2693,(R Z3938 u62 62)⟩,⟨Z983,Z1868,(R u121 Z3037 121),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1040,(R u37 Z1911 37),(R (R Z3233 u59 59) u64 64)⟩,⟨Z191,(R u121 Z1268 121),(R Z2218 u111 111),Z3519⟩,⟨(R u79 Z545 79),(R u85 Z1493 85),(R Z2589 u122 122),Z3758⟩,⟨(R u21 (R u1 Z849 1) 21),Z1755,Z2804,Z4024⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1083 21),(R u101 Z1985 101),Z3325⟩,⟨(R Z349 u69 69),(R Z1336 u122 122),Z2265,Z3575⟩,⟨Z596,Z1544,Z2644,Z3792⟩,⟨Z922,Z1799,(R u120 Z2895 120),(R Z4077 u62 62)⟩⟩,⟨⟨Z139,(R u21 Z1140 21),(R u120 Z2053 120),Z3417⟩,⟨Z429,Z1389,Z2359,Z3635⟩,⟨(R u79 Z657 79),(R u79 Z1598 79),Z2681,Z3880⟩,⟨Z956,(R Z1839 u44 44),(R u121 Z2938 121),Z4114⟩⟩,⟨⟨Z173,Z1196,Z2135,Z3456⟩,⟨Z475,Z1437,(R u47 Z2437 47),Z3668⟩,⟨(R u79 Z771 79),Z1712,(R u37 (R u21 Z2720 21) 37),Z3982⟩,⟨Z990,(R u37 Z1880 37),(R u121 Z3041 121),Z4142⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1052 21),(R u101 Z1932 101),(R u128 (R u120 Z3301 120) 128)⟩,⟨Z288,(R u121 Z1280 121),(R Z2222 u111 111),Z3525⟩,⟨(R u79 Z550 79),Z1503,Z2594,Z3762⟩,⟨(R u85 (R u65 Z875 65) 85),Z1760,(R Z2829 u56 56),(R Z4047 u60 60)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1104 85),(R Z2009 u111 111),Z3331⟩,⟨(R Z378 u16 16),(R (R Z1340 u74 74) u122 122),(R u101 Z2307 101),Z3598⟩,⟨(R Z614 u74 74),Z1550,Z2650,Z3816⟩,⟨Z927,Z1809,(R u128 (R u120 Z2903 120) 128),Z4087⟩⟩,⟨⟨Z149,(R u85 Z1156 85),(R u57 Z2070 57),Z3427⟩,⟨(R Z455 u74 74),Z1393,Z2367,Z3649⟩,⟨Z688,(R (R Z1628 u28 28) u64 64),(R u120 Z2685 120),Z3886⟩,⟨Z968,(R Z1844 u44 44),(R u121 Z2942 121),(R Z4122 u62 62)⟩⟩,⟨⟨Z177,(R u120 Z1215 120),(R Z2142 u58 58),Z3495⟩,⟨Z484,Z1441,(R u57 Z2490 57),Z3707⟩,⟨(R (R u79 Z776 79) u111 111),Z1727,(R u101 (R u85 Z2746 85) 101),Z3998⟩,⟨Z1001,(R u101 Z1891 101),Z3105,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4157 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1014 u28 28),(R u101 (R Z1904 u69 69) 101),(R u121 Z3150 121)⟩,⟨Z182,Z1235,(R (R Z2168 u74 74) u122 122),Z3508⟩,⟨(R Z534 u15 15),(R u21 Z1455 21),(R Z2563 u58 58),Z3715⟩,⟨Z814,Z1735,(R u120 Z2792 120),(R Z4011 u60 60)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1068 85),Z1957,(R u128 Z3313 128)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1311 u28 28) u58 58),Z2257,Z3564⟩,⟨Z558,Z1517,(R Z2619 u59 59),Z3780⟩,⟨Z899,Z1773,Z2851,Z4067⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1111 85),Z2029,Z3341⟩,⟨Z403,(R (R Z1365 u28 28) u59 59),Z2329,Z3614⟩,⟨(R (R Z644 u5 5) u15 15),Z1560,(R (R Z2672 u56 56) u60 60),Z3830⟩,⟨Z941,Z1817,(R u57 Z2926 57),(R Z4100 u62 62)⟩⟩,⟨⟨Z155,(R u85 Z1169 85),(R u121 Z2100 121),Z3434⟩,⟨Z466,Z1428,Z2375,Z3656⟩,⟨(R Z719 u74 74),(R u37 (R u1 Z1672 1) 37),(R u120 Z2690 120),Z3925⟩,⟨Z979,Z1859,(R u121 Z3027 121),(R Z4131 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4165 u60 60) u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,(R u37 Z1908 37),(R Z3209 u122 122)⟩,⟨Z186,(R u57 Z1248 57),Z2198,Z3514⟩,⟨Z541,(R u85 Z1487 85),Z2583,Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),Z1752,Z2796,Z4017⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1078 21),(R u47 (R u37 Z1969 37) 47),Z3321⟩,⟨(R u79 Z335 79),Z1316,Z2262,Z3570⟩,⟨(R (R Z589 u28 28) u44 44),Z1533,Z2641,Z3786⟩,⟨Z906,Z1796,(R u128 (R u120 Z2890 120) 128),Z4071⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1130 21),(R u120 Z2049 120),Z3394⟩,⟨(R u1 Z408 1),Z1375,Z2342,Z3619⟩,⟨Z650,(R u79 Z1585 79),(R u120 Z2678 120),Z3866⟩,⟨Z946,Z1825,(R u121 Z2935 121),(R Z4111 u60 60)⟩⟩,⟨⟨Z160,Z1187,Z2112,Z3445⟩,⟨Z472,Z1434,(R u47 Z2388 47),Z3663⟩,⟨(R Z723 u74 74),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3946⟩,⟨Z985,Z1869,(R u121 Z3038 121),(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1041,(R u37 Z1912 37),(R Z3263 u111 111)⟩,⟨(R Z272 u5 5),(R u121 Z1271 121),(R Z2219 u111 111),Z3521⟩,⟨Z546,Z1496,(R Z2591 u122 122),Z3759⟩,⟨(R u85 (R u65 Z862 65) 85),Z1756,Z2806,Z4025⟩⟩,⟨⟨Z88,(R u21 Z1084 21),(R u101 Z1988 101),Z3326⟩,⟨Z353,(R (R Z1337 u74 74) u122 122),Z2269,Z3577⟩,⟨Z611,Z1545,Z2645,Z3799⟩,⟨Z923,Z1800,(R u128 (R u120 Z2899 120) 128),Z4078⟩⟩,⟨⟨Z141,(R u21 Z1142 21),(R u120 Z2054 120),Z3422⟩,⟨(R u65 Z446 65),Z1390,Z2361,Z3639⟩,⟨(R u79 Z660 79),Z1601,Z2682,Z3881⟩,⟨Z959,(R Z1840 u44 44),(R u121 Z2939 121),Z4116⟩⟩,⟨⟨Z174,Z1199,(R (R Z2138 u44 44) u58 58),Z3458⟩,⟨Z476,Z1438,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3670⟩,⟨(R (R u79 Z772 79) u111 111),Z1723,(R u101 (R u85 Z2736 85) 101),Z3986⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),(R u128 Z3096 128),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u128 (R u120 Z3304 120) 128)⟩,⟨Z291,Z1288,Z2251,Z3536⟩,⟨(R u79 Z551 79),Z1506,Z2604,Z3763⟩,⟨Z883,Z1761,(R u120 Z2837 120),(R Z4048 u62 62)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1107 85),Z2011,Z3333⟩,⟨(R Z379 u16 16),Z1341,(R u101 Z2310 101),Z3601⟩,⟨(R Z615 u74 74),Z1553,Z2651,Z3817⟩,⟨Z929,Z1810,(R u120 Z2908 120),Z4088⟩⟩,⟨⟨Z150,(R u85 Z1157 85),(R u57 Z2074 57),Z3428⟩,⟨Z460,Z1421,Z2370,Z3651⟩,⟨(R Z693 u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u120 Z2686 120),Z3909⟩,⟨Z969,Z1845,(R u121 Z2943 121),Z4123⟩⟩,⟨⟨Z178,(R u120 Z1218 120),(R (R Z2143 u44 44) u58 58),Z3496⟩,⟨Z512,Z1442,(R u121 Z2516 121),Z3708⟩,⟨(R u79 Z804 79),Z1728,(R (R Z2775 u56 56) u62 62),Z4000⟩,⟨Z1008,(R u101 Z1892 101),(R u57 Z3118 57),(R Z4151 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
