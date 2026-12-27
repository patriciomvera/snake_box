import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2755213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658213859356) (lf 57349) (lf 57349)) (lf 4094009381) (lf 1035945575462789254) (lf 1941613)) (node (node (lf 1216014783430647814) (lf 125359358771296) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11289668611578937106450) (lf 12396644407632502292552) (lf 16577781943)) (node (lf 1270064574820999186) (lf 9224227824150620029082) (lf 136904298930391) (lf 3227913)) (node (lf 55528088969221) (lf 140200551833775) (lf 9371954918371161194702) (lf 3227975))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 745551) (lf 69826438291535)) (node (lf 7674638247921714299016) (lf 103916265447589) (lf 123709085524113) (lf 16980598971)) (node (lf 270233571774644236) (lf 68723570810909) (lf 16846151899) (lf 3326231)) (node (lf 1368103) (lf 7121298999747529801888) (lf 1013431976714764448) (lf 3318163))) (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 13758931085) (lf 1958125)) (node (lf 1220629) (lf 34088551759894) (lf 1744981) (lf 139104999932092)) (node (lf 14966841499) (lf 139101174472861) (lf 121510330736797) (lf 3309863)) (node (lf 127004935774343) (lf 11953940561512800755716) (lf 59380406452260) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 126457259802696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702673) (lf 14027448519) (lf 2023635)) (node (lf 117110136283269) (lf 136902151184553) (lf 52232641372183) (lf 1148555359906676926)) (node (lf 1297089473536073744) (lf 96114251527134608856891438) (lf 123710025195735) (lf 3244349)) (node (lf 26391030824968) (lf 47833655336967) (lf 131407143297191) (lf 1572928)))) (node (node (node (node (lf 1106053) (lf 139648446742556) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 44535120453641) (lf 1639370194458083372)) (node (node (lf 113811198713999) (lf 126459138850916) (lf 113811198713999) (lf 113811198713999)) (lf 12550856883) (lf 14027448521) (lf 16712130745)) (node (lf 14698127515) (lf 68723839311931) (lf 136903762026697) (lf 3211535)) (node (lf 10773348923201055662084) (lf 35738356260913) (lf 6510329888) (lf 3162443))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 1794255) (lf 1648386740299874350)) (node (lf 1204243) (lf 846777897163571364) (lf 5839167571) (lf 68727732019261)) (node (lf 103914654638229) (lf 95509714816837451367415836) (lf 139103322218715) (lf 3178785)) (node (lf 30239321546759) (lf 869299194036617376) (lf 1859683) (lf 3228003))) (node (node (node (lf 13355835527) (lf 116561118134336) (lf 13355835527) (lf 13355835527)) (lf 26941189333009) (lf 8707854109071898083468) (lf 1941681)) (node (lf 29139004465157) (lf 9076653869361651925158) (lf 46734747664404) (lf 69827243663455)) (node (lf 999903581619568790) (lf 139100905906333) (lf 9298167940976811278492) (lf 3244331)) (node (lf 127005875298439) (lf 117111478853765) (lf 130307497435301) (lf 3342715))) (node (node (node (lf 110510650499205) (lf 117661971955796) (lf 110510650499205) (lf 110510650499205)) (lf 12953460909) (lf 14966972615) (lf 2056371)) (node (lf 47832446984211) (lf 1116998273120764072) (lf 51682885550102) (lf 3187075)) (node (lf 12953329809) (lf 12953575611) (lf 140202833862871) (lf 3211583)) (node (lf 483373) (lf 12027664488512367419398) (lf 15504023721) (lf 1835104)))) (node (node (node (node (lf 1089541) (lf 109962437656616) (lf 1089541) (lf 1089541)) (lf 11879686285) (lf 43985364631560) (lf 16980484301)) (node (node (lf 26940249612297) (lf 136354877866086) (lf 26940249612297) (lf 26940249612297)) (lf 1482805) (lf 14027448465) (lf 8389615707)) (node (lf 14698373275) (lf 35738221977645) (lf 1794139) (lf 3277077)) (node (lf 125906229469349) (lf 35738289143856) (lf 123710025212065) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 139650057355316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243471) (lf 7315529805) (lf 17114718415)) (node (lf 3422740499) (lf 846777897163456660) (lf 5839151123) (lf 68727664902204)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 139103053766813) (lf 3178789)) (node (lf 56628540137479) (lf 55530505183301) (lf 15436906723) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 126456722931776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605713) (lf 7449747535) (lf 1007699)) (node (lf 10182836931262867980292) (lf 9076653868811560468630) (lf 121510330671253) (lf 69827176546398)) (node (lf 1318945) (lf 35738356244535) (lf 53332690001999) (lf 3178801)) (node (lf 1384489) (lf 125908377182341) (lf 61029808365607) (lf 125353990062096))) (node (node (node (lf 9887797121271134789636) (lf 136353669906516) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879653521) (lf 16040714383) (lf 1126035161941164210)) (node (lf 12282159251) (lf 8254890043) (lf 9076798002144061571222) (lf 3252619)) (node (lf 123705863938193) (lf 140200686117047) (lf 17114603743) (lf 3350935)) (node (lf 1532077) (lf 118210990497927) (lf 2040037) (lf 2064508)))) (node (node (node (node (lf 2483200005) (lf 126455112319016) (lf 2483200005) (lf 2483200005)) (lf 15906218149) (lf 119311039013001) (lf 139104127590573)) (node (lf 2951695242168969052168) (lf 32988906012708) (lf 15101206733) (lf 8255135803)) (node (lf 33537319477275) (lf 68723839311917) (lf 8255135771) (lf 3211543)) (node (lf 125906229436549) (lf 106115691389089) (lf 123709890961569) (lf 3342673))) (node (node (node (lf 4764803079) (lf 117659958689846) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 14832771277) (lf 140203773452463)) (node (lf 12013707411) (lf 34638307581975) (lf 14295916691) (lf 139105067049149)) (node (lf 14966595735) (lf 106115557138589) (lf 139103322218701) (lf 3309861)) (node (lf 100617059377319) (lf 55530236715013) (lf 59930162274341) (lf 3285391))) (node (node (node (lf 22541129293829) (lf 116561655005256) (lf 22541129293829) (lf 22541129293829)) (lf 106114751783081) (lf 7449862223) (lf 679987)) (node (lf 117110136283283) (lf 106115288719529) (lf 990909030104334484) (lf 572024230268092478)) (node (lf 53330676293649) (lf 69823350956079) (lf 69825364418639) (lf 3277107)) (node (lf 26940786647049) (lf 1630279) (lf 60480052543526) (lf 1277980))) (node (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 53331750412305) (lf 17114783975)) (node (lf 14429642887) (lf 4501284810151336230938) (lf 123709622509781) (lf 3326211)) (node (lf 29140078370853) (lf 12819325111) (lf 140202699579599) (lf 3293509)) (node (lf 3288703013) (lf 127007486173319) (lf 2040009) (lf 100066027552796))))) (node (node (node (node (node (lf 155653) (lf 123155772080156) (lf 155653) (lf 155653)) (lf 3020201997) (lf 1646665) (lf 68726792429645)) (node (node (lf 9731956871) (lf 126458870415456) (lf 9731956871) (lf 9731956871)) (lf 12282405043) (lf 12396576851988690042896) (lf 16577650871)) (node (lf 1270064576834265106) (lf 1548349) (lf 136903762043081) (lf 3293449)) (node (lf 55528894341157) (lf 17114325175) (lf 1843297) (lf 3260743))) (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 181425459019852) (lf 69826438291503)) (node (lf 7674638256168252850316) (lf 103916265447573) (lf 14027399313) (lf 17114816731)) (node (lf 121506572230805) (lf 68723570745373) (lf 14967070875) (lf 3244315)) (node (lf 30239724216359) (lf 869299194305118384) (lf 1013431976714698912) (lf 3342687))) (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 15906611405) (lf 1958097)) (node (lf 29139004465171) (lf 105015777091735) (lf 46734814781461) (lf 1139548160517701820)) (node (lf 14966513807) (lf 103915996946589) (lf 139103053717661) (lf 3326247)) (node (lf 100617059360903) (lf 11953940565911115702276) (lf 15906676933) (lf 3195259))) (node (node (node (lf 92918464454791) (lf 136352864600136) (lf 92918464454791) (lf 92918464454791)) (lf 106114751766697) (lf 14966989007) (lf 2023603)) (node (lf 810733704834072708) (lf 864792845495992488) (lf 51682885648454) (lf 1148553160883421374)) (node (lf 10805813393) (lf 11732696719620923932718) (lf 140202833862875) (lf 3277117)) (node (lf 12416524453) (lf 56629748359175) (lf 9076870067985174806694) (lf 1638472)))) (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (lf 3984766962290204639244) (lf 44535120437257) (lf 1639378441399271468)) (node (node (lf 11745222791) (lf 136354743648356) (lf 11745222791) (lf 11745222791)) (lf 12282388627) (lf 114912858284177) (lf 136905708208312)) (node (lf 120407060603027) (lf 33539064504349) (lf 1117012018962530504) (lf 3244303)) (node (lf 10773348927599370608644) (lf 35738356260897) (lf 53332622835744) (lf 3195211))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 14631420108) (lf 17114718439)) (node (lf 1543675923) (lf 846777897163571348) (lf 6107603027) (lf 8389607532)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 123709890977949) (lf 3211553)) (node (lf 56628540153895) (lf 869298094524989600) (lf 6913040483) (lf 3309923))) (node (node (node (lf 11208417415) (lf 117660629778496) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 1695823) (lf 15906513073)) (node (lf 46731190509573) (lf 9076653869361651925142) (lf 5704810516) (lf 69827243663423)) (node (lf 999903581619568782) (lf 7084401006900703232156) (lf 1826911) (lf 3260715)) (node (lf 819750800968704134) (lf 125908377247941) (lf 1062975421309026468) (lf 1179664))) (node (node (node (lf 110512261177481) (lf 123159530176596) (lf 110512261177481) (lf 110512261177481)) (lf 11879686289) (lf 16040714439) (lf 1859795)) (node (lf 47832446984199) (lf 1531963) (lf 119311441649815) (lf 3195139)) (node (lf 15100813457) (lf 140200686117051) (lf 15101321431) (lf 3277119)) (node (lf 483375) (lf 12027736546106405347334) (lf 2040039) (lf 1867876)))) (node (node (node (node (lf 1409359877) (lf 116559507521576) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 43985364615176) (lf 16980484269)) (node (node (lf 2951623176328392572936) (lf 138553901154406) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 33538661834773) (lf 123709085556937) (lf 8389615675)) (node (lf 981886983818403986) (lf 35738221977629) (lf 6376087635) (lf 3293461)) (node (lf 99517413499013) (lf 35738289143840) (lf 123710025179345) (lf 3178833))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 7315497029) (lf 17114718383)) (node (lf 5570224147) (lf 1499191) (lf 6107586579) (lf 8389492796)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 123709890928845) (lf 3195173)) (node (lf 10846928735012546469894) (lf 42336097181701) (lf 1876069) (lf 3342701))) (node (node (node (lf 1122313) (lf 136352327729216) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 6375989319) (lf 1007667)) (node (lf 10182981046450943836164) (lf 106115288719541) (lf 990910679573217476) (lf 69827176546366)) (node (lf 35736342732817) (lf 69823350956091) (lf 69825498701911) (lf 3211569)) (node (lf 26940786663461) (lf 954875284611965060) (lf 56631493189671) (lf 126453501706256))) (node (node (node (lf 86321394720901) (lf 138552693194836) (lf 86321394720901) (lf 86321394720901)) (lf 12953460881) (lf 8781650092566125265038) (lf 17114800375)) (node (lf 14429642899) (lf 4228341787) (lf 9076770979996205891734) (lf 3260675)) (node (lf 123708011454621) (lf 12953575599) (lf 140202699612375) (lf 3178821)) (node (lf 1532079) (lf 127007083520135) (lf 1876169) (lf 2080894)))) (node (node (node (node (lf 4630683653) (lf 136350717116456) (lf 4630683653) (lf 4630683653)) (lf 12684992653) (lf 7969930299079227113608) (lf 130307497500845)) (node (lf 97316511015049) (lf 32988906012692) (lf 123709085556881) (lf 13946306041455445753914)) (node (lf 33537051025429) (lf 68723839311901) (lf 549490837693284378) (lf 3227927)) (node (lf 810742502202318980) (lf 106115557171377) (lf 123709890896033) (lf 3211615))) (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 15906513101) (lf 131407143362735)) (node (lf 14161191059) (lf 34088551858214) (lf 14698602707) (lf 139104127525053)) (node (lf 10403111055) (lf 139101174472885) (lf 123709890863261) (lf 3326245)) (node (lf 96218610196615) (lf 55531042086981) (lf 59380406698052) (lf 3309935))) (node (node (node (lf 40134925950981) (lf 117661166649416) (lf 40134925950981) (lf 40134925950981)) (lf 97318524493969) (lf 6375989263) (lf 67076786634802)) (node (lf 99516339626117) (lf 136902151184567) (lf 990910679573102740) (lf 1148555360443678942)) (node (lf 1297071879269613584) (lf 69823216705591) (lf 12913153249393756520526) (lf 3309875)) (node (lf 26391030841380) (lf 47834058006599) (lf 56631426072614) (lf 1376296))) (node (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 3557187603) (lf 53331750395977) (lf 17114783959)) (node (lf 14429905047) (lf 12819341499) (lf 119311441764553) (lf 3350935)) (node (lf 55528357437477) (lf 140200551866551) (lf 14967038159) (lf 3342661)) (node (lf 4094042157) (lf 127008023044231) (lf 2039977) (lf 105563585773596))))) (node (node (node (node (node (lf 155655) (lf 125354795368476) (lf 155655) (lf 155655)) (lf 7315234853) (lf 44535120453701) (lf 68726792429613)) (node (node (lf 11745239183) (lf 138553498501216) (lf 11745239183) (lf 11745239183)) (lf 12550840499) (lf 12396644407632502292496) (lf 9372063017957162926262)) (node (lf 10537361555) (lf 35738222026805) (lf 123709622493385) (lf 3178765)) (node (lf 55528894275589) (lf 17114325167) (lf 6510329936) (lf 3293511))) (node (node (node (lf 13221568645) (lf 109963242962996) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 1695949) (lf 1648386740300070990)) (node (lf 7674638256168252850312) (lf 101716973625493) (lf 15101206673) (lf 17114816699)) (node (lf 103914386186381) (lf 95507501207548606221221916) (lf 9224371956933029675162) (lf 3277083)) (node (lf 25841275035655) (lf 869299194305118368) (lf 1013431976446263456) (lf 3162467))) (node (node (node (lf 13355786375) (lf 139650191573046) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 14832738445) (lf 1958065)) (node (lf 46731190509587) (lf 135802102669463) (lf 5704925252) (lf 139104060407996)) (node (lf 855771900466610318) (lf 139100905971885) (lf 139103053652125) (lf 3162411)) (node (lf 127005875364007) (lf 117111747322053) (lf 15906676901) (lf 3219847))) (node (node (node (lf 110510650499207) (lf 138551887888456) (lf 110510650499207) (lf 110510650499207)) (lf 97318390276241) (lf 16040730831) (lf 2056419)) (node (lf 954848892909928580) (lf 1116994424628740264) (lf 51682885648406) (lf 9408965512754617893054)) (node (lf 12953329821) (lf 11732696719070832541742) (lf 15101321435) (lf 3309885)) (node (lf 6789194545579406164104) (lf 56630687948871) (lf 1892581) (lf 1736788)))) (node (node (node (node (lf 1204359) (lf 100066832859176) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 43985364631620) (lf 16980484325)) (node (node (lf 13892968591) (lf 138553766936676) (lf 13892968591) (lf 13892968591)) (lf 12550824083) (lf 15101206735) (lf 2056315)) (node (lf 12550627475) (lf 68723570860085) (lf 1117015867454570696) (lf 3178773)) (node (lf 99517413531813) (lf 35738356162593) (lf 6510215200) (lf 3244363))) (node (node (node (lf 13221666949) (lf 136351522422836) (lf 13221666949) (lf 13221666949)) (lf 3154436111) (lf 1679437) (lf 16040911055)) (node (lf 3422724115) (lf 828761849185206420) (lf 5704933395) (lf 68727664902204)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 139103053766869) (lf 3244321)) (node (lf 56627600613383) (lf 1613893) (lf 194620404039779) (lf 3342691))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 35737416605737) (lf 5436465223) (lf 130857723101360)) (node (lf 46732801187861) (lf 9076626847213796245654) (lf 121510599237829) (lf 69827243532351)) (node (lf 999903581619536014) (lf 9298023808194401632412) (lf 53332690034775) (lf 3309867)) (node (lf 1035923583082487942) (lf 117111747289221) (lf 1892455) (lf 85771570872336))) (node (node (node (lf 900812293645844612) (lf 125358553464916) (lf 900812293645844612) (lf 900812293645844612)) (lf 106114751733905) (lf 13893165199) (lf 1859763)) (node (lf 1252030384766599174) (lf 4228358203) (lf 9076798002144061571270) (lf 3219847)) (node (lf 15101075617) (lf 106115691372719) (lf 140202833862863) (lf 3309887)) (node (lf 163831125229612) (lf 118211393167559) (lf 1892553) (lf 1884262)))) (node (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 119310502125765) (lf 15906480301)) (node (node (lf 2951695233922430500872) (lf 139653412798566) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 29140480991253) (lf 14027432137) (lf 8523833435)) (node (lf 1286173) (lf 68723839311925) (lf 8255168603) (lf 3326229)) (node (lf 125906229502117) (lf 35738289045536) (lf 123710025179297) (lf 3211601))) (node (node (node (lf 1543577607) (lf 109963377180726) (lf 1543577607) (lf 1543577607)) (lf 4058562945784431820814) (lf 5167947789) (lf 16040714415)) (node (lf 10134659219) (lf 34638307680295) (lf 14430150867) (lf 139105067180253)) (node (lf 10805764239) (lf 139100906021021) (lf 139103322218709) (lf 3227941)) (node (lf 10847144907794660253702) (lf 55531042054213) (lf 59930162520133) (lf 3211631))) (node (node (node (lf 22541129293831) (lf 138551351017536) (lf 22541129293831) (lf 22541129293831)) (lf 11215841098488869093392) (lf 7449731143) (lf 811091)) (node (lf 99516339626131) (lf 101717107974313) (lf 990910679573217428) (lf 69827176415294)) (node (lf 53328528777233) (lf 35738356211759) (lf 69825498701903) (lf 3244337)) (node (lf 22542605918217) (lf 1026932878649892996) (lf 61029808136231) (lf 138548129792016))) (node (node (node (lf 95117487743109) (lf 139652204838996) (lf 95117487743109) (lf 95117487743109)) (lf 1466419) (lf 1712209) (lf 16712130775)) (node (lf 118209782145171) (lf 8254906427) (lf 9076798002144061472918) (lf 3293443)) (node (lf 1008911880453062800) (lf 140200686117039) (lf 14967070935) (lf 3195205)) (node (lf 12483674284) (lf 127008023109831) (lf 1876137) (lf 92369446043676)))) (node (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 647245) (lf 139104127393965)) (node (lf 6493974569610265067656) (lf 29140413874196) (lf 14027432081) (lf 17114833147)) (node (lf 33537319477269) (lf 33538661785629) (lf 14967087323) (lf 3277079)) (node (lf 1026915284316102788) (lf 106115557171361) (lf 1013431976714764496) (lf 3277151))) (node (node (node (lf 4764917767) (lf 125356540198966) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 14832738501) (lf 140203773255855)) (node (lf 10403111059) (lf 34088551858198) (lf 14430134419) (lf 139105000063196)) (node (lf 12819062935) (lf 106115557073053) (lf 139103322218653) (lf 3211559)) (node (lf 100616656707719) (lf 55531042021381) (lf 59380406698020) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 123158724870216) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783057) (lf 7449731087) (lf 2056439)) (node (lf 117108525670533) (lf 106115288703145) (lf 1761367) (lf 1148555360443678910)) (node (lf 1297089471455658000) (lf 69823216672815) (lf 12913288357932669026382) (lf 3326259)) (node (lf 22542538801160) (lf 56630151028807) (lf 60480052314150) (lf 1474612))) (node (node (node (lf 918828891648401540) (lf 138552827412566) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959873587) (lf 53331750395921) (lf 17114783927)) (node (lf 118209782145159) (lf 12685107355) (lf 136903762043093) (lf 3178761)) (node (lf 29139809902597) (lf 17114325179) (lf 17114587351) (lf 3162439)) (node (lf 3288702989) (lf 963883583378350214) (lf 1646761) (lf 109961632350236))))) (node (node (node (node (node (lf 141838207991812) (lf 126454307012636) (lf 141838207991812) (lf 141838207991812)) (lf 4094009357) (lf 40136939708425) (lf 68726792233005)) (node (node (lf 13892722831) (lf 139653010145376) (lf 13892722831) (lf 13892722831)) (lf 12148170899) (lf 123709085573321) (lf 2039929)) (node (lf 12550643867) (lf 35738222026781) (lf 136904298930389) (lf 3244301)) (node (lf 10773132750418941878276) (lf 1581121) (lf 53332622835744) (lf 3342663))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 1794253) (lf 1648378493358686254)) (node (lf 7674638256168252833928) (lf 103915996881045) (lf 1728595) (lf 2072701)) (node (lf 121506572230797) (lf 95509714830349899919622172) (lf 123709890978005) (lf 3293467)) (node (lf 56628003282983) (lf 869299194305052832) (lf 1013430876934635680) (lf 3195235))) (node (node (node (lf 11208351879) (lf 109964048269376) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 15906480269) (lf 1941713)) (node (lf 46732801122323) (lf 7010591510958326464662) (lf 5704925204) (lf 2089087)) (node (lf 999887088542466190) (lf 139100905971869) (lf 8265136760400524181660) (lf 3195179)) (node (lf 127005338427527) (lf 125908377215173) (lf 15369543845) (lf 3309947))) (node (node (node (lf 92918464454789) (lf 139651399532616) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 14027448463) (lf 2056403)) (node (lf 1237015) (lf 1116998273120780456) (lf 47834259308566) (lf 3162371)) (node (lf 15100813469) (lf 106115691405495) (lf 123710025162959) (lf 3326269)) (node (lf 385069) (lf 56630687883271) (lf 15504023753) (lf 1753174)))) (node (node (node (node (lf 9798992004) (lf 105564391079976) (lf 9798992004) (lf 9798992004)) (lf 12685025453) (lf 40136872591368) (lf 15906676909)) (node (node (lf 927837190414786694) (lf 139653278580836) (lf 927837190414786694) (lf 927837190414786694)) (lf 837769598330101906) (lf 123709085573265) (lf 8523849851)) (node (lf 14698111123) (lf 68723570860061) (lf 1117015867454554312) (lf 3227925)) (node (lf 99517145063557) (lf 35738221944865) (lf 123710025212121) (lf 3293515))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 5436448837) (lf 16040911023)) (node (lf 5570207763) (lf 846776247694688404) (lf 6107619411) (lf 8389607484)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 121510733455517) (lf 3293473)) (node (lf 56628540203047) (lf 46734412161093) (lf 15504023779) (lf 3178861))) (node (node (node (lf 13356032135) (lf 125357211287616) (lf 13356032135) (lf 13356032135)) (lf 26941055115281) (lf 6376005711) (lf 1007715)) (node (lf 46732801122309) (lf 9076653869361651826838) (lf 121510599237781) (lf 69826438225983)) (node (lf 999903581216882830) (lf 1564735) (lf 69825498701915) (lf 3326251)) (node (lf 1035927981128999046) (lf 125907840311429) (lf 61029808365639) (lf 117657408552976))) (node (node (node (lf 24740957921293) (lf 126458065109076) (lf 24740957921293) (lf 24740957921293)) (lf 12953460905) (lf 16040845519) (lf 1728691)) (node (lf 1252047976952643590) (lf 4094124083) (lf 8191327264458147414166) (lf 3227907)) (node (lf 106113677893777) (lf 12953575607) (lf 15101321423) (lf 3326271)) (node (lf 1433773) (lf 127008023060679) (lf 1892521) (lf 2031736)))) (node (node (node (node (lf 4630585349) (lf 125355600674856) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 14564270277) (lf 139104127590605)) (node (node (lf 2951695242168969052172) (lf 139654889193596) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 33538661720085) (lf 114912724066449) (lf 8523833403)) (node (lf 18143888236565) (lf 35738221912093) (lf 6376087579) (lf 3162391)) (node (lf 125905692565637) (lf 35738154827808) (lf 123709890961617) (lf 3293521))) (node (node (node (lf 2617319431) (lf 116560447045686) (lf 2617319431) (lf 2617319431)) (lf 11879702695) (lf 14027432133) (lf 140203773452495)) (node (lf 10403094675) (lf 30239992635415) (lf 14698586323) (lf 139105067180221)) (node (lf 12819112087) (lf 106115557138605) (lf 123709890928797) (lf 3260709)) (node (lf 10847144912193109417990) (lf 46734143692805) (lf 55531981545509) (lf 3244399))) (node (node (node (lf 40134925950983) (lf 139650862661696) (lf 40134925950983) (lf 40134925950983)) (lf 11215908654132681342992) (lf 5302181903) (lf 811059)) (node (lf 117108525670547) (lf 136901614297269) (lf 972894631594852500) (lf 69826371108926)) (node (lf 53330676293661) (lf 69823350956087) (lf 69825364451415) (lf 3227955)) (node (lf 26940786663433) (lf 1026937276696404100) (lf 60480052543558) (lf 139647641436176))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 53331750412361) (lf 16712130743)) (node (lf 12282159239) (lf 8254873627) (lf 9076798001593970114710) (lf 3318163)) (node (lf 1351717) (lf 17114341567) (lf 17114587355) (lf 3227973)) (node (lf 1417261) (lf 118211393151111) (lf 15369576617) (lf 98966515908636)))) (node (node (node (node (lf 9463472261) (lf 139649252048936) (lf 9463472261) (lf 9463472261)) (lf 15906218125) (lf 745549) (lf 1957999)) (node (lf 7674566190327676371080) (lf 32988905898004) (lf 15101206729) (lf 16980599003)) (node (lf 33537050976269) (lf 68723570810925) (lf 16846135515) (lf 3293463)) (node (lf 1026919682362613892) (lf 106115557105825) (lf 8302034753247350751392) (lf 3293535))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 15906480325) (lf 1144045712428351662)) (node (lf 7748434236364146507923) (lf 30239925518358) (lf 14698569875) (lf 139105000063164)) (node (lf 14966546583) (lf 139101174472877) (lf 139103053717709) (lf 3227943)) (node (lf 127005875314855) (lf 11953868503918762827780) (lf 55531914428452) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 125357748158536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12953460911) (lf 4058707078566841466894) (lf 2023651)) (node (lf 117110136348821) (lf 136902151184565) (lf 52232641470487) (lf 1148555360443547838)) (node (lf 1297089473536073756) (lf 11732417495893935570990) (lf 12913288357382577635406) (lf 3178813)) (node (lf 26391030841352) (lf 56630687899719) (lf 16040911047) (lf 1490998))) (node (node (node (lf 918828892453707908) (lf 139652339056726) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691405331) (lf 53331750363153) (lf 16577781975)) (node (lf 1270046982634954770) (lf 12819325083) (lf 123709622509769) (lf 3211529)) (node (lf 55528894308389) (lf 12819292335) (lf 17114587343) (lf 3211591)) (node (lf 7315267629) (lf 1035941177416278150) (lf 1117019166727536808) (lf 116558702215196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x138a44cc3df09c5 0xb3a44dc3e50aa2 0xac2163c2c70cc6 0xb3e06d81930686) (w 0x1b5244ec2830595 0x12a4272489f8d1e 0x228e32884c49143 0xdd40fa48a58d56)) (q (w 0x194436a436b86d6 0x1f6220807c914f 0x22a633d857909d9 0x22ae2ed8657057d) (w 0xaea456c3df09d1 0x6240f6835d0346 0x1ba437887310e92 0x22be00386e70dde))) (q (q (w 0x22c633086670db5 0x1354306802d07a9 0x12dc34f86bd09a6 0x15bc2b2842a9167) (w 0x22de32c84e4916b 0x1af445cc66709a9 0x22f613b82bc9177 0x131a45fc69d0d79)) (q (w 0x19ec27848c18952 0x41406a812a9187 0x13bc33084f4918b 0x13d62b383ed09df) (w 0x135a162c2c50555 0x232607088c78792 0x232e14582890225 0x23361b4837303e9)))) (q (q (q (w 0x1f92467c5ab0bad 0x14263f787e30a12 0x90a468c69d0d81 0x183445f48d38c66) (w 0x215442b884f11ab 0x207446a881691af 0x1f143c5481d903e 0x236e19d88d091b3)) (q (w 0xb1a46ec38503e9 0x19542df48df8706 0x19f41c182ca91c3 0x1f6c16c87e091c7) (w 0xbdc08148e58fbe 0xfbc27942f78a32 0x1f8417087ee8a33 0x15ac27842e18fb6))) (q (q (w 0x23a632886d091cf 0xb743f048eb89c6 0xf1426948ed8fb6 0x23c634e86be91df) (w 0x1b52479c3f109dd 0x1c6407648f586ae 0x23e60c681f491ef 0x7d247dc71901dd)) (q (w 0x8b415d48fd84c6 0xf1426d422d8462 0x240613783aa91ff 0x1b12481c2770539) (w 0x1bdc38f49058c1a 0x1c7e33486be8def 0x108c3a687a10f1d 0x18cc0fa490783da))))) (q (q (q (q (w 0x1a2a484c32f067e 0x6f4166490b8cea 0x243e33b868a921b 0x364488c2870555) (w 0x245606c800e9227 0x117622b845d11d5 0x3a475c26f0745 0xcec360491787e2)) (q (w 0x7b437d874e9233 0x246e25a84d48e9f 0x16fa48ec67d0595 0xd1c360491f8cae) (w 0x248e35081f49243 0x135238dc7bf0e35 0x150421549258a86 0x1bec39049278a5e))) (q (q (w 0x24a610681f48e43 0x1514495c6110d89 0x24be1f884f2925b 0xf142a080d709b5) (w 0x24ce1a382aa9263 0x7d249ac1b9058d 0x1804362493786f6 0x24ee34a86d49273)) (q (w 0x24f6330866f0599 0x167249fc69f0a49 0x14c421549418a72 0x251632c84c89287) (w 0x1a2a3a6c74d03d9 0x14f449049478ce6 0x252e21e842a9293 0x42e25f810b0a49)))) (q (q (q (w 0xb324a6c8a709c9 0xa0c499494f8d06 0x2546189829a9267 0x24524a9c3210d5d) (w 0x9dc14d495581c2 0x147e28f867092af 0x1aba4acc54111fd 0xb5c3ef495b8d1e)) (q (w 0x1a34357495d8fba 0x25861ab82ba92bf 0xa6a4b1c6530d5d 0xd3c15d49658cb2) (w 0x25a62a984e292cf 0x1ed24b5c0b5001d 0x25b6313842311b2 0x23d24b7c17703b5))) (q (q (w 0x154c4b089718ca6 0x25d6189839692e7 0x1b6a4bbc1590b15 0x1743e549798d3a) (w 0x25f63df86ee92f7 0x7d24bfc0070e92 0x1e324c0c333068a 0x25f6211800712fa)) (q (w 0x23da4c1c01d03b9 0x1bb600386eb0dda 0xa6247bc6690dc9 0x1efc3c6498584ee) (w 0x262614182ac930f 0x14924c5c3b50989 0xaea4c6c1090a62 0xd240fa498f84ee)))))) (q (q (q (q (q (w 0x15144a14335866a 0x264e0bf85be9323 0x1aaa37cc6fb0df1 0x19542dd46fb8c02) (w 0x8540fa4995898a 0x227415682ab06f2 0x35400749978506 0xa24338499981b6)) (q (w 0x244606a89109337 0x7d24cec17f03b5 0xd5c4c7499f8512 0x268e06684c69343) (w 0x10aa4d2c6530575 0x26a634f89a78c22 0x1b6a4d5c3150d5d 0x1a940fa49ad8afa))) (q (q (w 0x26c62ba84f0935f 0xeac1d4833d1199 0x11d42c649b382ca 0x26de34786aa936b) (w 0x1a4dcc68f1355 0x131a377c6f10dde 0xed426546f18cb2 0x26f6378829c9377)) (q (w 0x26fe11d8237074d 0x5224e0c36f0595 0xed420749c3820e 0x271e07382c0938b) (w 0x272641e83b51069 0xb2a4e5c4330d55 0xaa24e6c1c5133e 0x25fc0f649cf8506)))) (q (q (q (w 0x27460ca89ce92ff 0x16324e9c2d71311 0x1d240f649d588fe 0x275e32b82ba8e93) (w 0x276626386510d55 0x108a4edc6530d55 0xcac0fa478d8f1a 0xd0c19881f48657)) (q (w 0x277e32886ae93bb 0x42429249e1898a 0x2796351857713c7 0x1b24f3c9450539) (w 0x85415549e98046 0x27b603b822093d7 0x22724f7c2d7139d 0x194c36a49f185ae))) (q (q (w 0x1ba4373800693e7 0x1ba607384e88dcf 0x16224fac3830dc9 0xa2418049f78a96) (w 0x27ee34e86dc93f3 0xafa4fec4a909cd 0x5fc0ee49ff84ee 0x280e2a985889403)) (q (w 0x28a502c105025d 0x258c14d4a0780ee 0x282e32c89689413 0x28a506c68f12a5) (w 0x11fc2c54a0f84d6 0x25de23f89769423 0x284e25c828b0ce1 0x285606b8105017d))))) (q (q (q (q (w 0x1b9250bc4b90516 0x4240974a1986fa 0xc84066829a9437 0x287e25a84f0943b) (w 0x1e6a510c253072d 0x157c46cc42311b2 0x28663528a189447 0x138a047c23d011d)) (q (w 0xcdc1954a258ca2 0x289e10a834c8657 0x136a514c177053d 0x12d426b4a2b875a) (w 0x28be25e8670945b 0xa74518c6570b79 0x139c32a85d69467 0x1afc2e282a8946b))) (q (q (w 0x1716345865d0cc6 0xaa251bc5011215 0x84c35f8669041a 0x28ee12f83a89473) (w 0x88251ec0850149 0x1a2a51fc2690c82 0xdb40fa4a418a0e 0x1dc0994a4386ce)) (q (w 0x291e2b384ec948b 0x292625d856109d9 0x1a0c07a84bd09e5 0xed447084c89497) (w 0x293e07a800e949b 0x1a0c1b885690dbd 0xcb419e81f494a3 0x29562b886de94a7)))) (q (q (q (w 0xeaa52bc26903e9 0x1f143ba4a5984d2 0xa140ce82a88eeb 0x13c1664a5b83e2) (w 0x188c4834a5d809a 0x19542ed4a5f8c42 0xb2c11d81cc94c3 0xcaa531c66f127a)) (q (w 0xcdc52c4a6584be 0x14e424985a694b3 0xeac13488cc94cf 0x12342d24a69874a) (w 0x29b62b585a494d7 0x29be24685670b49 0x29c62b0852b0b41 0x29ce0d080e70599))) (q (q (w 0xab415582fb144d 0x29d611b83a8944f 0xe941d582671199 0x29e6042824294ef) (w 0xeac1b3836d14ad 0x7141644a57874a 0x29f653084e694f7 0x7d253fc3d90bb5)) (q (w 0x41c1804a8186ce 0x19f41b882c89507 0x287e27c8a1e950b 0x2a1e01080230561) (w 0x1afa544c107025d 0xf7c2734a8b8c1a 0x24a611c8928951b 0xeac15582b1050a))))))) (q (q (q (q (q (q (w 0x2a461b58a3a951f 0x1a549c62b0db5 0x17420946f98df2 0xdb453a82c8952b) (w 0x2a5e0e482cc94eb 0xeac1d4836d0655 0x2a6e1ef85dc9533 0x29254ec0850299)) (q (w 0xe0449b4a9f8106 0x2a860f9834c926f 0xb22551c1990559 0xe0436e823f847e) (w 0xb32552c67d0d3a 0x2a9e141889d0476 0x2aa632e86a103ea 0x29ea555c5ab0bb1))) (q (q (w 0x1a0444e4aad8d02 0x27ae4f582ac955f 0x4ca461c5691185 0x16ac2ed4ab1804e) (w 0x265a55ac3df1567 0x19f444e4997954e 0x21c2394ab786e2 0xa0c55289809573)) (q (w 0x2aee4d786dc954b 0x2af602180470139 0x2afe0b688cd0751 0x392560c3df13f9) (w 0xb22561c00d0012 0x14d426a4ac58096 0x7d41b68a3a958f 0x7d251dc33f065e)))) (q (q (q (w 0x1b72564c33f065e 0x1a3c3694acb8cd2 0x210c18d87f8959b 0x1b7c31989ae959f) (w 0xc6c4034ad18dc6 0x261c3bb4ad39126 0x2b424c3c3c10846 0x19e43158a1911ba)) (q (w 0x2a645328a569433 0x2b5633285ca9533 0xdf436f4ad78d7a 0xe9256cc9af03ea) (w 0x1b8a547c33b151e 0x2232370c6e10cba 0x672371c865076a 0x1f256dc027042e))) (q (q (w 0x11c047407d8052 0x13d627f84f4811f 0x2ada4f8c67713e1 0x198c1624ab785a6) (w 0x28e61a28a38858b 0x29da4e6c6811399 0x19845314add82d2 0x11762ac845c94c7)) (q (w 0x1a37ac6f5000d 0x1bcc00346eb8dd6 0x1bce3a281ec800f 0x7b23a2c74703d9) (w 0x1d5c14041ed8e96 0x1d2e3ac82808e8f 0xa023abc75b0501 0x1e2421142818eba))))) (q (q (q (q (w 0x1d6e3c584228eb3 0x108a3aec78f0845 0x1ea42d644238f22 0x1e2e3d685ac8f13) (w 0x16b23c7c7a70b59 0x1e942d647918f56 0x1e963e4869a8b5b 0x1a6a3d3c7c30d35)) (q (w 0x1f0438b469b8f8e 0x1df63e0877c8e2f 0x1d62379c7c10de5 0x1f042d647598f82) (w 0x1cce3e287328b5b 0x1d12375c7c50dd5 0x1f143ad47458f8a 0x1e3e3e2878e8eb7))) (q (q (w 0x1c023d3c7c50f4d 0x1efc38747018f7e 0x1cd63df87348e1f 0x1dda39fc7bf0e7d) (w 0x1efc3c047778f7e 0x1d1e3df87468f03 0x1cda3c4c7bf0f11 0x1ee43c147378f72)) (q (w 0x1e3dc80068f07 0x1c0a0f6c7b903d9 0x1e8438947038f42 0x1c9e3d087268e27) (w 0x1de2397c7a10e5d 0x1e843c247798f42 0x1e5e3d087968f0b 0x1bd23cfc7a10f3d)))) (q (q (q (w 0x1e843ae46f58f42 0x1dbe3b8876e8ebb 0x1d0a39dc7710e75 0x1dc438a47438ee2) (w 0x1d9e3b887668e2b 0xb1a140c7710501 0x109c4594771939a 0x1ea60bf8a328f43)) (q (w 0x1eae45886310855 0xa623d6c17f0b81 0x10aa3dcc17f123e 0x12dc30887ab0ada) (w 0x1eae29a84d51176 0x1efe13d827912fd 0xab44f580230339 0x27ac1a682aa8f83))) (q (q (w 0x24721a6c6690d4a 0xeb426b47c3926e 0x10cc48347c5894e 0x1f1e2de85bf03fe) (w 0x1f2641283df1055 0x13a425883e10ddd 0x63c15648b389ca 0x3a519c283139b)) (q (w 0x167256fc93d037a 0x2b8e2b68ae1891a 0xe9412e82671501 0xdb41d44a818756) (w 0x2b961d684d886db 0x1a0c07e8abd0599 0x2ba630f86d295cf 0x2bae332868d0bc6)))))) (q (q (q (q (q (w 0xa14576c02b0551 0x8e40fa8a5b94b6 0x2a3c1d583a51472 0x2a3e56d81329473) (w 0x2bbe2de864f0d55 0x2bc625684ab12f9 0x195415881770b7d 0x2bce26584c50182)) (q (w 0x248a57ac9450535 0x84e36286c10426 0x248e33a84fd0d15 0x2bde0d381ad12fd) (w 0x28e257cc69d0dbd 0x8640ce4a398676 0x19a415482ab0056 0x76a57dc6c50d82))) (q (q (w 0x296c1554afd8342 0x9740fa4a5b850a 0xd3c1d0426784ce 0x24ee2a7893a95ff) (w 0x2aaa580c66709e5 0xa145414b038356 0x15d425d898c960b 0x3cc05f498d8d3e)) (q (w 0x4141438b07897a 0x5a43e84b0981aa 0x2c36003871c9617 0x2702587c27f0579) (w 0x1a0c14182d301f6 0x2c462da865a9383 0x2be2589c54f0b11 0x2be258ac67b0afa)))) (q (q (q (w 0xddc4224b178cf6 0x15cc2154b1986de 0x2c7632c82bc9637 0x1d8a58fc6a10d81) (w 0xca6194876383da 0x2c862be8377162d 0x1fa591c20d0339 0xbc1ea4b258882)) (q (w 0x6ac2ed4b27887e 0x1352595c5ab1653 0x2cbe2a18b2d81be 0x23ba454c3ed1151) (w 0x38426a48ef8a7e 0x2cce2ba842a9663 0x29a59ac1a9057d 0x2a7a59bc07300d2))) (q (q (w 0xddc1d34a9f80ca 0x20c03b809c9673 0x2cf616982ca9677 0xc92479c0f911e5) (w 0x7b43b54b3f8ebe 0xbb45a1c3631683 0x110401483d4968b 0x2d1e06f813309b2)) (q (w 0x37c5a4c4fb09a9 0x24be07c892e9697 0x1aba5a6c27d0cb5 0x2d461878b4f8d26) (w 0x3a5a9c67b0dc9 0x293a5aac0f301f2 0x8a43694b5781fa 0x1a345744b59844e))))) (q (q (q (q (w 0x2d6e30f864c95d3 0xa0c1734b5d8da6 0x2ce25afc2b1055e 0x1ebc3054b6182ca) (w 0x2d962188b638eb2 0x2d625b3c1ff16c5 0x26961138225134a 0x95c5b4c6f30ea1)) (q (w 0x1afc574864c96d7 0x1e4e3ac879295d3 0xd6c15d4b6d8906 0x19fc1f784ec96df) (w 0x2dc60ff860a87df 0x1dea5b7c27d16dd 0x2dce00d83bf0df2 0x2dd614182d30555))) (q (q (w 0x2dde25a84fb09e1 0x2be253cc37f14f1 0xcdc5684b798706 0x2dee16983710746) (w 0xb025bec6570bb5 0xaea5bfc227044a 0x7ec3594b81844e 0x180c1dd89949707)) (q (w 0x2e1e1848b4e970b 0x215a5c4c1691671 0xf42ed4b8b8afa 0x8a41128aaa971b) (w 0x1b843158892971f 0x2e4e19d82ae9723 0x2bc25cac5ab0b79 0x2e5e26384cb0776)))) (q (q (q (w 0x114c5ccc4590bad 0x2e7619d8b749737 0x1b7a5c6c03b1719 0x1a741c1867b0afa) (w 0x215442b8833173f 0x2e8e21783be9743 0xd8a5d2c57d112d 0x16ac2dd4ba785ea)) (q (w 0x2eae4c082ae9753 0x2eb6169833b139d 0x2ebe34180fb05a1 0x23325a4c4b51691) (w 0x19a43604bb18c26 0x1eca5dac2af1767 0x1b525dbcb710e9e 0x1b825dcc3530d2e))) (q (q (w 0x16ac5c64bbb8c56 0x2efe25a84d8977b 0x17025e0c3030725 0x11443684bc38c0a) (w 0x2f1e2aa858b178b 0x2d2a5e4c3530725 0x15f44224b4b896a 0x2cf61418b3c9797)) (q (w 0x6725e6c02f001d 0x640ee4bcf8c26 0x2e0e0ff8b8297a3 0x14625e9c62b0dc9) (w 0x136228cc4b509f6 0x2d7a5eac4b501be 0xd3c36a4a8f951e 0x2f660bb85c097af)))))))) (q (q (q (q (q (q (q (w 0x2f6e21784311329 0x1aca5eec7b70c4d 0x155436a4bdf8b72 0x2f8e34b86d297c3) (w 0x2f9626b843d0a91 0x23c25f3c63112f1 0x28a5f4c3450c26 0x15ec2488147024e)) (q (w 0x49e07c80830856 0x2fae04384910145 0x124431683f508e5 0x1f525f6c57b010e) (w 0xb423eac7cd0a86 0x22925f7c0e70342 0xe9a5f8c42f0862 0xddc0b28ad104d2))) (q (q (w 0x1d743d8860897e7 0x189a5fbc20917eb 0x1a443574bf98f7a 0x2f261848bc897f7) (w 0x2ff6123824d0e99 0x23425ffc3590729 0x9a45684c01868e 0x2dee33e837116f6)) (q (w 0x300e169836f0745 0x16321b2c76b06c9 0x143c278476b88f6 0x301e1aa8394980b) (w 0x302618483510725 0x1a0c1f880fd09e5 0x2fa449b86de87e3 0x12d427b4c0b8d3a)))) (q (q (q (w 0x303e5dc8906981b 0x131208dc11b0a35 0x25c415e4c118956 0x304e1b58ad092e3) (w 0x9a412f836b1575 0x30562d585be9577 0x2dd619c80df16e9 0x1aaa3ddc7bb0c4d)) (q (w 0x5a41d34c178862 0x11542ed4c1984e6 0x306e0d585ab1606 0xfbe27d84b507dd) (w 0x13ba60ec61f0da1 0xf5260fc0e707b2 0x308626a84d7087a 0x27a611c00b01b2))) (q (q (w 0x21c248854902c6 0x1a8435f4c258852 0x25e41208ad8984f 0x227a614cbe9162e) (w 0x18044ca4c2b86ae 0x260430986be985b 0x5ec5e14c2f83ea 0x30c60d281de9787)) (q (w 0x252e26a894b09ad 0x2774619c38515a1 0xc6c3574c358686 0x29fe53f84f6986f) (w 0x30e62aa854f0eb9 0x91c6034c3b8daa 0x15542a7878c980f 0x30fe3298960987b))))) (q (q (q (q (w 0x1352620c4770b15 0x24b2621c4b509fa 0x3ec4714c45868e 0x312623e858c988f) (w 0x312e134825f03e9 0xab2626cbe906d5 0xf6427b4c4f8cd2 0xc0c4f04c5181ce)) (q (w 0xfb42154c5395e6 0x315e13080a298ab 0x232262cc31b0725 0x1a4435548c9896a) (w 0xfb42bd84ec98b7 0x148c1e28c5498bb 0x2fc26b8b7709e6 0x12d414380d901e6))) (q (q (w 0xf16079800e817f 0x140c05f88c9001d 0xd5c4b840bf8cea 0x25c657682aa8a47) (w 0x3a576c9c709dd 0x1a3c3684c5f897a 0x12d449780be98c3 0x4ca05fc5030cea)) (q (w 0x14fc45f450380f2 0x214051492f8c22 0xe1436e4c6384c2 0xdfc53d4c658c66) (w 0x37c4ee82aa94f7 0x31a6041809c98cf 0x2b6e56d866f055d 0xaa2635c4d1055d)))) (q (q (q (w 0x198c35f8971179e 0x114c2c54bcf8cba 0xe5a636c477081a 0x2e3c1ca4c6f8632) (w 0x2e661ee8b9898e3 0x31ce1d886030b75 0x2e6263ac43f07a9 0xf742064c778b56)) (q (w 0x2e6e5cd858a98f3 0x18241e087790f61 0xd540d782ba98f7 0x31fe0d882be98fb) (w 0x3206228844d0bad 0x1ed43144b9b9736 0x29400f80a29907 0x321e1288396990b))) (q (q (w 0x1762644c57309d9 0x1a3432786e50c3e 0xc543564c8b8d5e 0x323e23583fe991b) (w 0x1ebc30445df8bbe 0x7c03f4c918de6 0x162200fc0a3014a 0x121c2d24c9382ae)) (q (w 0x27ea64bc56f192b 0x152c36a4c998cfa 0x327610c88f09937 0x1af264fc53509b5) (w 0x28ec52b4ca18c1a 0x295e3408a969477 0x2a5e33c862b1575 0x1aba2efc5df0db5)))))) (q (q (q (q (q (w 0x18042dd4ca38606 0x329e0e182c6994b 0xffa654c6130d89 0x13cc655c4f108d2) (w 0x29641b583a4995b 0x1b9c3b983c0995f 0xab44f5819c9963 0x32d603b80a69967)) (q (w 0x68465bca611131 0x22b41a780e7058e 0x11dc38a84229973 0x21411b809c9977) (w 0x8fe120823e997b 0x3c465fc0f7001d 0x330e25a84f29983 0x27c2662c1a11569))) (q (q (w 0x2b161418677158a 0xb1a663c04b0399 0x99c4d94cc98342 0x8145b1432d865a) (w 0x117622e845e9997 0x117e0c387350f19 0x134a666c3df0821 0xcb456e4ccf896a)) (q (w 0x33463398af8865b 0x1b8436f823f135d 0xed42df4cd3926e 0x335e12f83a299ab) (w 0x336628283c709a5 0x73248dc4f91235 0x14d43624cdb846e 0x27461a189d099bb)))) (q (q (q (w 0x330a66fc0db1545 0x4fc0964ce181fa 0x15342c4413f8272 0xc645c1839699c7) (w 0x13fc24f85a499cb 0x33a628984c699cf 0x1352480c2dd1201 0xafa675c4d3005a)) (q (w 0xc6c4ad4ced8356 0xaac1438bcc99df 0x1b82678c4d90562 0x13fc2ce4cf38c66) (w 0xf2426d4cf5893e 0x12942d14cf781ba 0x2f4e33c8bd299f3 0x1b82549c6791525))) (q (q (w 0x33f63188cfb8ada 0x9dc4a8c0cd12a1 0x340633f84f299ff 0x1b02681c3410d89) (w 0x172426c4d058682 0x34262b886e09a0f 0x342e318857f0dc1 0x1afa686c5430d85)) (q (w 0x343e30c869d067e 0x3192688c69d1291 0xd5c1c84d138d3a 0x13c423484f29a2b) (w 0x19d427e84f09a2f 0x239e28088e69a33 0xe4a68dc2df0555 0x10f426b4d1d86ae))))) (q (q (q (q (w 0x2f9426a4d1f89aa 0x3486129839497cb 0x1692691c1730b45 0x3e44614d2582d6) (w 0x13b402684f09187 0x3e41fb84ee9a4f 0x12d427e8d269a53 0x3e427b4d2b8cea)) (q (w 0x34be24c85a69a5b 0xf52698c1670b41 0x25ca699c60d0c22 0x154c61549738356) (w 0x12d427d88ee9a6b 0x34e61fb84f69a6f 0x161269dc3210535 0x199c6934d3d88ea))) (q (q (w 0x15ac4794d3f8cba 0x34ee13b8d3a9a83 0x168a6a1c56919cd 0xcec4824d45893e) (w 0x240619d89009a8f 0xe5a6a4c5690b39 0x18346134d4b82a6 0x353611c864c984f)) (q (w 0x24fa6a7c56f0b3d 0x1a8c292493f8ac2 0x11943704d518ac6 0x349c007446588c6) (w 0x355633386bc9aa7 0x10ee21b843b09a6 0xaf26abc2771439 0x15c46924d5986ae)))) (q (q (q (w 0x356e25d8d269a4b 0x3ba6aec34f0291 0x1e40534d5f8e36 0xd1c4824d61893a) (w 0x1a741a38a8a9ac7 0x359e38787609acb 0xe4a6b4c1d10bfd 0xffc2764d6b82ae)) (q (w 0x1196232864c9adb 0x26c2667c3c7199d 0x12ec27849b18976 0x35c634182d09adf) (w 0x27d26b9c22f0c51 0x14d426949f58cfa 0x35de29a88be9aeb 0x2de26bcc1bf0599))) (q (q (w 0x187c4fd4b798cfa 0x15b45f34d7b8cfa 0x19f41c182d097cf 0x35fe16a82aa9afb) (w 0x68430f88f71af9 0xe4a47bc5db0bae 0xdf45824d81862a 0x2c160fa89af13ba)) (q (w 0x317a6c1c26b04c2 0x19fc27784f107f6 0xd44055897e98bf 0x361615d8c7d057e) (w 0xb2247ec25911f9 0x19fc28c4d878d02 0x266e340899a8a33 0x36261ad835d120d))))))) (q (q (q (q (q (q (w 0x2ae26c5c3470ff5 0x37c156448b8916 0x2ce255cc28305ae 0x33c37c4d8d82da) (w 0x12ec49f4d8f818e 0xbfc089493f8a52 0x326649b8c989b23 0x1af410e82fb03e9)) (q (w 0x1efc14d4d938d82 0x19ec25d8c888f7f 0x365630d85ca9913 0x365e33283410d7d) (w 0x1cd40758b350311 0x36663a687490dea 0xa646cdc2050d65 0xfc2734d9d863e))) (q (q (w 0xfaa6cfc0eb057e 0x154c4a64da1889a 0xd3c1c94da386ae 0x273607089cc9b4b) (w 0x2322486c0fd1219 0xdfc16348c989f6 0x29ea6d4c1b91b4f 0x18042de4a7b8d02)) (q (w 0x23a647484e49b57 0xab26d6c61111e1 0x19e452a4daf8cde 0x36ce1a78b149b63) (w 0x18ac6dac67913f5 0x36e6219840c9b6f 0x36ee30f854b0dc1 0x1b946dec66709ed)))) (q (q (q (w 0x370633384f09b7f 0x23d26e1c501128d 0xed46294dc58aa6 0x371e202858498a7) (w 0xcaa6e4c15113ed 0x2a466578a591522 0xe9a657c30316c1 0xa241644dcb82de)) (q (w 0x24e618189389b9b 0x28aa6e7c66709b1 0x150c3604a2b8182 0x374e23185a69ba3) (w 0x169a6eac6950cb5 0x2a0a6ebc49f0a0a 0x11d42c54dd98512 0x37763158c989bb7))) (q (q (w 0x377e25a84f9158d 0x2b126f0c3411259 0x12d468c4ac585ae 0x350627f8d409a33) (w 0x28ca667c4fb199d 0x9cc5c44a3385aa 0x10ee21c843a9713 0x1b7a473c67511cd)) (q (w 0x1a0c6704de38ce6 0x2436341890c99c3 0xd323d0c52d0f41 0xb4c54c434d8d3a) (w 0x302e33e8c0a9533 0x3092575c65d15d5 0x19f46694c25884a 0x49e0b1812699a7))))) (q (q (q (q (w 0x30a2611c4b91845 0x5fc4814c298cf6 0x264e2d589929bcb 0x341a6b1c53d1ac5) (w 0x1b043628bb50cce 0x341e06f83470a86 0xaac01781e30339 0x199c334821909b2)) (q (w 0xd1c4908bb50d8a 0x1f8a0f1c54301be 0x2e344bf497b92f6 0xa6411382ed0156) (w 0x263c15f81db053a 0xa626f3c1ab04ee 0x9dc6f381db03f6 0x2e3c0ed4de78356))) (q (q (w 0x379c009829c9bd3 0x16ac0d581dd04ee 0x18a26f5c17f1bcf 0x61414e4ded8f6e) (w 0x37c6254898a9bdf 0x1fea6f9cd1315b1 0x14c44904df58a7a 0x10fc36249218d3e)) (q (w 0x37e60d58ab49bef 0xaea6fdc2d7121d 0x1762177c2ed05de 0x8a411389d793ae) (w 0xbc2e383d49bfb 0xf7c2eb4dff9a3e 0x2b92701c5ab1c03 0x138c2068e05894e)))) (q (q (q (w 0x382634e8bd29c0f 0x382e34e867d0ce1 0x383630983450d89 0x14a4707c5390855) (w 0x14dc0b985a69c23 0x1572709c49f0a0a 0x135270ac75b0f36 0x10564aa84d9082a)) (q (w 0x385e33d84bb09ed 0xafa70cccb10989 0x131270dc0e904fe 0x1c340684e1d9396) (w 0x7e40c54e1f8dce 0x388e398818a9c43 0x1632712c5531159 0x1682713c47f02aa))) (q (q (w 0x3ac70f4dd39ba6 0x15a427b4e2981d2 0x14ec2d14e2b8cf6 0x13e46ba4e2d8932) (w 0x38c61bb8a549c5f 0x1aba6bfc2831afd 0xec0774e338632 0x13ba71ac2bd0576)) (q (w 0x1b4271bc041008a 0x51a71cc6950aae 0x1e1c1f54e3b82d6 0x155c2ac89069c7b) (w 0x126c247842a9c7f 0x1fbc27e87e68937 0x1bd43a081b49c83 0x39161f185da9c87)))))) (q (q (q (q (q (w 0x9465b68251120d 0x391e3438e410fc9 0x1ce2724c6e70df9 0x6ca725c1890dea) (w 0x25e20d9c7490e7e 0x154c36b4e4d8ce6 0x39462d58cd49c9f 0x2ff2729c44d12f9)) (q (w 0x39561c9839706a2 0xe1c3ed88ed11d5 0x1fa45d185869caf 0x2e5c2a585910ee6) (w 0x187c1f386e10dce 0x2c0c60d85db156a 0xabc3f380c11c36 0x5442d586630cf6))) (q (q (w 0x11bc2154b978356 0x110c60989fb0a3a 0x313419d88f111b6 0x19241d34ba397d2) (w 0x5dc0c085bb172e 0x2e8c33e87df172a 0x36dc72b87ed0b56 0x23c430088db189a)) (q (w 0x1a7454587eb0676 0x195c2ec4b978676 0xd744c74ba3857e 0x3d42784c4d835e) (w 0x37da72bc4bd0d06 0x1a7c2a34df7887a 0xa7272cc6bf0d8a 0x24244fd4e5b82fe)))) (q (q (q (w 0x397633486bc9213 0x87e10f821d0265 0xa6414d80191c95 0x15641ed84e29c97) (w 0xf846c7878a9cbf 0x7cc1a54e6187be 0x7b41b24e6383de 0x39960c1829886cb)) (q (w 0x387a733c2d5139d 0x15343c64e698156 0x8a43134e6b8aa2 0x39be0668a089cdb) (w 0x314738c3af12f9 0x12a446084c50196 0x35e2739c3e107b6 0xb544e64d798d02))) (q (q (w 0x39d607084d8939b 0x227a73bc17f1379 0x1e041f54e798aa6 0xfec6964e7b8f1a) (w 0x39f62e882ba9a5b 0x77a73fc1ab0575 0x9dc73f4e818356 0x3a0e075897c9cff)) (q (w 0x12d46b64e8581d2 0x2672743c6751a56 0x331c1654e898356 0xf7c2064cc78592) (w 0x3a3633c86dc9d17 0x38f2747c16d0299 0x1d3c5fc4e3d8df2 0xb441ec86e897f3))))) (q (q (q (q (w 0xf4a374c6810bc6 0x3a42724e91805a 0xb405b800e9d27 0x2de4f982ba805b) (w 0x33aa717c4b51c5d 0xb0274ac535096a 0x3a665598e9789c2 0x16f20c3c019030d)) (q (w 0xe4274dc2010412 0x229c44c4e9d862a 0x9e413d8af69d3f 0xc540be82989d43) (w 0x6ac5be89609d47 0x3a9e18c89069d4b 0x23ea754c3b51325 0x3aae13f88fb8dd6))) (q (q (w 0x32da756c17d03c1 0x39240304cb787be 0xf9c0758a7c9c93 0x3abe0d58cb694fb) (w 0x2952758c7350e91 0xaea52ac67d0706 0xaa25bec1ab16fa 0x152c05b4eb38cc6)) (q (w 0x3ade06386ec9d6b 0xd5c7528e97016d 0x13c1ff4e978356 0x3aee34786ac9d73) (w 0xa6275ec6f50e81 0x19547004ebf82fe 0xee42df4ec19132 0x1241ff4ec38302)))) (q (q (q (w 0x66e015819a8093 0x1b42762c2790531 0x167a763c5550c42 0x1bd2764c56b09f2) (w 0x14dc7644ecb977a 0x3b361da8c109d93 0xf7c257855709c5 0x3b4637a8bfc9d9f)) (q (w 0x3b4e0bd824d03c1 0x28523c9c7930909 0x285625c828b01e2 0x3b560c083bd0b7d) (w 0x3b5e0d683e71565 0x1bba76cc22f0e9d 0x1ab276dc7490352 0x227276ec693061a))) (q (q (w 0x4c3774edf85aa 0x3b8e06084d49dc3 0x3b961ac83530e99 0x3b9e32a86cf09c5) (w 0x77c07580150ddd 0x3872774ce1b03b6 0x5e47724eeb8952 0x94c02e839103c2)) (q (w 0x3bbe29e8d029ddb 0x386a778c64f0bb1 0x15344834ef38356 0x3bde07586ee9deb) (w 0x176277cc1b114f9 0x391277dc22b0466 0x15f45e94e45835a 0x263c0e982989dfb))))))))) (q (q (q (q (q (q (q (q (w 0x38d277fc2770722 0xed44704b0d961a 0x56469048e19316 0x254432c89a29e03) (w 0x3c0e02284f692a3 0x77a782c0cf0ddd 0x3c1e1f58039007e 0x3c261cb83171dc9)) (q (w 0x2284271803d1cd1 0x2ac4fe4f0b8952 0x1c543c080d11e0e 0x2de2786c4230f1a) (w 0x740f04f0f8ae2 0xe5408e83909e23 0x3c5622984e69e27 0x1dec21183c11821))) (q (q (w 0x77c01a89fc9e2f 0x7324fec1ad07ce 0x3c660a68047047a 0x18a278dc3bb0989) (w 0x74c5558ab308aa 0x1ecc3de8b71172a 0x11546304b71971e 0x15c41c186e0971f)) (q (w 0xe0c6db4f1d8c56 0x15647368be29e3f 0x1572736c7491dca 0x14f45474f218f3a) (w 0x3b341f54a8f868e 0x2a3a791c7870846 0x18143564a8f82ce 0x6ac70d897c9e4b)))) (q (q (q (w 0x3ca62b7842a9e4f 0x215a6c5c33b1b15 0x3cae42688331e1e 0x7740f08225036d) (w 0x2eb401580e49e5b 0xce416240e5973a 0x2a1416382c91012 0xfc0ee42c585a6)) (q (w 0x3cc619d8afa9e5f 0x1d5a704c3771c11 0x221a799c18b03d2 0x21126b1c88f1ac6) (w 0x3cd641e87f91aca 0x6da79bc6930d59 0x38840c581df03ce 0x10bc2c64f399e5a))) (q (q (w 0x3cf61ab86d29e77 0x32841a3869d1011 0x1a6c32d4f3f920a 0x1cf439c8f388d37) (w 0x38f27a0c6eb0dea 0x6a47a1c423075e 0x155c1ab8e970582 0x3d1625484e708a6)) (q (w 0x6ac7408e2103b9 0x3d1e37a8e3d0e72 0x358e44b8d631011 0x3d260ee8e2103bd) (w 0x3d2e00b84071961 0xe527a6c273074d 0x2ee45fe8f099e12 0x209c78788309e9f))))) (q (q (q (q (w 0xa7a417c821105e 0xc9a7a8c17f0626 0x1bd43ab47638ec6 0x2fcc19e8ad08eaf) (w 0x1a3c7758422867b 0x10aa5f9c5570ab2 0x185c34f850b090e 0xd0436085a30b42)) (q (w 0x142e0b9853d1dde 0xa7a7a9c341074d 0xb427aac3110306 0xe9c32e8213137e) (w 0x1e143dd4f578d82 0xc6479247bb87d6 0x3d660bd81da9e4b 0x1fcc3ec8d110fe1))) (q (q (w 0x1f7a688c7dd0fd2 0xe144fd4f5b9e1e 0x1d324fdc6790c72 0x5ec3118f5d84fa) (w 0x16ac5ca8b030cb6 0x38f422589a69ebf 0x1f7c07486f51ebe 0x1a3434f82d30c02)) (q (w 0x246479887f30d8a 0x1f743f88b970676 0x1f8a7b0c5b3007a 0x158c2154f638be6) (w 0x1cc43a18f389ecb 0x76a3a1c5ad0f16 0xc2479b4f678316 0x6ac4c18cb09e6f)))) (q (q (q (w 0x25f24c1cf4b07be 0x241a7b4c3b707b6 0x1d227b5c3e5034e 0x74c2de4f599eb2) (w 0x9f417c82bb0c9e 0x3db65fe838d071e 0x1d341c882f10cb5 0x68c15c82b70b6e)) (q (w 0x182c7b681df03c2 0x5c7884f6d9da6 0x1fc45cb87f29e23 0x3dbe3f08b978fba) (w 0x19743468bd70595 0x3dce52182ca9ee3 0x1b145da860117b1 0x2f460098bd0976b))) (q (q (w 0x7825ecc0cb0dd9 0x3b27bac0130032 0x3d3c5fe811d1a2a 0x3d3e05587e11772) (w 0x1b627bbc03d0dd9 0x3de621086950c4e 0x38f421186951ebd 0x7744c583bb0b72)) (q (w 0x1ce437c84c51e92 0xebc2114f5f8dea 0x6ac7bc8f429ef7 0x3df60d182b91e87) (w 0x1bd437587191e9d 0x131400d8e690156 0x228425484e3007a 0x1d227a7c2911182)))))) (q (q (q (q (q (w 0x227c5a883230466 0x1f7a7bfc95b18c2 0x262c7b04b9d973a 0x138c4508d470fd6) (w 0x230425484c50036 0x351e3538f4f0522 0x9f47b0c2490e91 0x3d7c15d840700c2)) (q (w 0x1bac37f86ef098a 0x3d7c0d18f429ebf 0xe9c1a788cd03ee 0x1be43de84c5048a) (w 0xaec0898d5c9e87 0xabc13a8285050e 0x3d0c7be81db02ee 0x14a4215844b0ade))) (q (q (w 0x1fa40b68d470a72 0x1ef4734811501ce 0xf4262801b0df2 0x228405584a909c6) (w 0x3047a78b9d0676 0x1fc26a3c2911182 0xae47bc4d5d9efe 0xf7c7a48f690346)) (q (w 0x1be43de83b5075e 0x138c01e86f50e72 0x35727a1c8a10952 0xf473486ef1a8e) (w 0x2ac26284e30036 0xa4446084a91142 0x7841c489f29a8f 0x5c00e829d053e)))) (q (q (q (w 0x131c0678eb69abb 0x228425484e3007a 0x34527a7c7dd1d6f 0x1bd43a48bfd0622) (w 0x35742644f5f8dde 0x26840d18f5f019e 0x1f845dc8f4f01d2 0x138c01e8d470fba)) (q (w 0x7826aec8a10952 0x39846ea4f4f83fe 0x12a41da83af1ed2 0xed47a04dd5818e) (w 0x11543134f418036 0xaec36c81ab1ebf 0x7ac1ad827d0d2e 0x16bc2f987c88db3))) (q (q (w 0x101c7a14f798b96 0x1f727a1c4a909c6 0x2ecc7ab4d479a8e 0x3d5e2f687ec9767) (w 0x262c5ca8f7d8fc6 0xd0448287eb02fe 0x1f6477786010a7a 0x3dfe25488c1019a)) (q (w 0x3cb620383df1e59 0x78404bc0971c91 0x81e0fd82071f03 0x1d2404081790532) (w 0x38f473f835d06b6 0x37541e0841d085e 0x1bbc3858d8f0ef6 0x375613b80c7019e))))) (q (q (q (q (w 0x3e0e13b8179115d 0x35766a38f7f1ab9 0x3e0a7bfc6190b95 0x35743f44f8382fe) (w 0xc7c1ae87489abb 0x20c0284f85913e 0xa647c287f080a3 0x1bbc3de86d91f06)) (q (w 0x3a446080cf1b1e 0x35746a38eb704ee 0x12a445084e3007a 0x2f660558bd89a8f) (w 0x3c2c6aec01b0989 0x138c01e8bd91f0f 0x120a5ecc8a10952 0x5547a1844d085e))) (q (q (w 0x16243cc84c50b0a 0x138c01e8e690df2 0x2f6445080ab0952 0x351c25488c11aba) (w 0xc9c0fd81da97b3 0x3d7a6a3c3570572 0x39fc4c786d70346 0x3e0c14c8f851a8e)) (q (w 0x1bbc3de87610db2 0x3a446080cf1b1e 0x2f644d18eb704ee 0x228425484e3007a) (w 0x2204787888e8db3 0x12642154bd9907a 0x1bb275bc48d1a8f 0x1d743c84f4382fa)))) (q (q (q (w 0x3e161ed83df1ebf 0xf6c7c2875d0d35 0x3e2633e82d08d37 0x3e2e3fc83411065) (w 0x20127b0c24f1ec1 0x201a7c6c8810a7a 0x2a2c2e585af066a 0x37d44264f8f8c1a)) (q (w 0x89472481dc9beb 0x3e4637787491ec2 0x3d02762c30d1d89 0x1ac27a0c3df080e) (w 0x1f7a7c9c693061e 0x3e563f087dd156e 0x1204049c09304ad 0x25e04b81de9f2f))) (q (q (w 0x3e6657b8f9103b5 0x7ec32d85d303b5 0x3e6418f83270f4a 0x1bb27cdc6ef0ec2) (w 0x138c01e8f9d8156 0x357445084a91f3f 0x24a7d0c4a91182 0x68c3a44fa383b2)) (q (w 0x8d27d3c1db1f4b 0x2ff41aa81a3045a 0xebc7b486991b32 0x230473084c50cb6) (w 0x12a41ed83df0c4a 0x9dc37c87bd0dea 0x36127d4c17902fe 0x107470c4fab8356))))))) (q (q (q (q (q (q (w 0x3ebe17887a49f5b 0x76a7d8c6bb0b95 0x5f44814fb38346 0x3ac7d48fb5819e) (w 0x2ff47d34fa981d2 0x9dc14c8311060a 0x1bd43778fa91f6f 0x3ea607480eb1f6a)) (q (w 0x77a7dcc1d5131d 0x36640d1898f044e 0x101c1d784230d32 0x9dc2548179098a) (w 0x101c0f04d9987b6 0xbc419384c503f6 0x9dc2548d990532 0x3dec2624d99819a))) (q (q (w 0x398432d8d990d22 0xf6c3b084a904ee 0x1be42548fa91316 0x3ac4608fb50dde) (w 0x1c47cb4d9981d2 0x3e5e11880809ef7 0x10d404b8dfd1f45 0x57c2628cb1085e)) (q (w 0x1cb413b81791f56 0x39fc7cb81ab0eaa 0x12a40668fad1c7a 0x3e427d1c6ef0e16) (w 0xa647d4c1fb05de 0x38f40d58fa303b6 0x3e8e25482771f5a 0x24e7c081d70125)))) (q (q (q (w 0x1c419381eb05de 0x57c1dd8457040e 0x3edc2628e3d1b42 0x3e8c0bf8de70532) (w 0x1e1c37a84a904ee 0x1d5439687070df2 0x3e8e06686ef0ec2 0xe4417a83550e91)) (q (w 0x5743c882530cb6 0xc540bc8e551f56 0x3eee39682771f6e 0x1c43498fa5012d) (w 0x1e4420e84570cb6 0x1e1c37a8e3d1b42 0x3e9637787070df2 0x13147dec4330d65))) (q (q (w 0x89c3a44fbf9c32 0x12a414b8fbe9f83 0x3e447cc8fa49f87 0x3f0c14c830d063e) (w 0x12a413b8fbb02be 0x334377872d0dea 0x115c7c88f809f4b 0x3684038830d02be)) (q (w 0xa647db8d9d1c7a 0x3e940bf8de7170a 0x23040668d991f46 0x1bd43c387070e5a) (w 0x9dc7da86f90dde 0x286222bc0eb01d2 0x1c1e44788890ae2 0x3ec432f8d131301))))) (q (q (q (q (w 0x3666545860d1ef2 0x3de60f084070989 0x40c72481530241 0x32c420e841f1e8e) (w 0x1bbc39184a9098a 0x2c0a081c0eb01d2 0x1be43de8e3d0c52 0x3e9617a865a9f47)) (q (w 0x46c3584fbb8576 0x3c9c0ed86910b72 0x3f0e2718e3d0356 0x138c7e183e51ef9) (w 0x2e1445080eb01d2 0x3df62548f0b098a 0x196c0b082f70241 0x25415c82b70722))) (q (q (w 0x131420384051e92 0x80410181e70102 0x1c8c3858f790316 0x1bd439c86ef0e5a) (w 0x2ff434c8f688407 0xebc7a482b70cb6 0x80c39c84c5080e 0xf6c37a83df0f22)) (q (w 0x1b6422b88c11e16 0x228407480eb09c6 0x482202c4a91f42 0x7ec0fe870b82c2) (w 0xbdc34c87491ec2 0x3d240d182b70cb6 0x131420383af1ed2 0xf7c3c88203080a)))) (q (q (q (w 0x115c4608f0b07b6 0x1c8c36c84a909c6 0x1bd439c86ef0e5a 0x3e8445080eb01d2) (w 0x10d4100810283fb 0xd4465881db0e92 0x3c4c26282b906aa 0x3ac07486ef0952)) (q (w 0x3c2c25484e31ede 0x3eb47a341039142 0x3ac07482531c92 0x115c46081fd0206) (w 0x3e8445084a909c6 0xbcc09041038db2 0x3d8413e82ef0576 0x3d1c0d58e490122))) (q (q (w 0x32c420e84351c7a 0x40c7b740918dde 0x228425484e308ae 0x46a081cfa10db2) (w 0x46e2548bfb0d22 0x3efc0d583231ecd 0x32c4048841d1e0e 0x40c262811b1ce6)) (q (w 0x138c22b88c11e16 0x1be43c386d90952 0x3ac07486f50e72 0x3d62081cfa11142) (w 0x3c4c15c835506a2 0x3c2c08186ef1ede 0x138c36c84571182 0x228407480eb0952)))))) (q (q (q (q (q (w 0x45c7b641fd9f42 0x39241a883070726 0x1ecc37a825317fa 0x37c41dd8f6f0df2) (w 0x115c4608f0b0206 0x3ac25484e30db2 0x7f47d088a101d2 0x3df20fec4a9098a)) (q (w 0x276c15d42039be2 0x68c11385b905e7 0x3d845fe8b6b1f22 0x13145a882031706) (w 0x1bd40818df103fa 0x3ac0748f0b0dde 0x12a427184571182 0x357436c8fa11142))) (q (q (w 0x1312081c4a91182 0x7f625484e31b8e 0x1ff2101c5f3108d 0x10162f98a8b0682) (w 0x14c422bc57f0855 0x312c083812f0292 0x20144278341074e 0x10bc2c24699911e)) (q (w 0x131405580cf1962 0x12a4271803d098e 0x7f608181fd1142 0x162400d81571e15) (w 0x3e72391c4a9098a 0x3922396c03d0036 0x10bc7a3858702aa 0x1cb46e38cb1083a)))) (q (q (q (w 0x138c00d803d1e16 0x12a445080ab098a 0x7f60fe88c10206 0x1bb2396c4a91f0d) (w 0xf437a86ef1f6e 0x357645084a909c6 0x3d5c43083771b6d 0x10ac2988a1a9b8f)) (q (w 0x371e6e388091bc2 0x371c37185ed1125 0x112c2c381510fc2 0xa6471e8da10606) (w 0x1b647bb82771bce 0x1e1c06089a30b66 0x33c0638d5d1b1e 0x138c450803d098e))) (q (q (w 0x40c262898b02fe 0x2fea2c3c1fd0952 0x36847cc8423061a 0x262c2c28605089a) (w 0x1e1c2c38b8515de 0x131c0678d8f018e 0x5fc45084e3007a 0x161e0fe81030952)) (q (w 0x1b8e4118bab10a9 0x1be43c38da10b09 0x262c26283bd007a 0x7f446080ab09c6) (w 0x2eae45084a90206 0x5dc13a8b970dc5 0x8cc0ed82230576 0x2dc458181ab1f46))))) (q (q (q (q (w 0x1b647bb8bab1136 0x40c391898b0182 0x13141de86f90776 0x12a4271803d03fa) (w 0x161c46088a10156 0xef408d8e528db3 0x2e14262872d0b0a 0x2ac271803d0db2)) (q (w 0x7f408184a91142 0x20f2081c5871182 0x28a456b411b96f2 0x7f630689050606) (w 0x161e1d783e11ed1 0x187c31985d71f1d 0x11d42e5864d0b52 0x774208824502ee))) (q (q (w 0x1bb401d803503be 0x1b66306869d09c2 0x139a371cb791069 0x17cc37186d90b0e) (w 0x1b661d6854b0952 0x1f7a371c0391e5d 0x772391c54b16f2 0x1c8c3f8472d806a)) (q (w 0xec396489b8206 0x1fca371c6e309ce 0x3bb4242472d9136 0x15c3718411052e) (w 0x261c6c787950b0e 0x12a4211875d0eb6 0x57244dc0c7019e 0x3b941c8839304a6)))) (q (q (q (w 0x35120aec179052e 0x1f643f1853d02ce 0x226c450c3af0fd2 0x131c2a584c5019a) (w 0x40c2a985570ab2 0x226e3f884a90e5a 0x1be4514cf1b0845 0x230437180cf018e)) (q (w 0x155c2ac889b02fe 0x226e08184a90e5a 0x2be4478867d1f15 0x2f6458c87f30c1a) (w 0x1fc4066854b1e56 0x46c36c84c496e3 0x15343f8854b0952 0x33c06387f316e2))) (q (q (w 0x340a36cc8c1019a 0x21344018b718c1a 0x142c3f54bab9102 0x142e5d587e10fb2) (w 0x16bc6cb8b8d100d 0x1b8c0bb85cb0b52 0x261c2c38d8f09ce 0x3e346fa860d0846)) (q (w 0x12a426e84c10a16 0xeb406380cf019a 0x33425484c51142 0x155c2ac84c70fe2) (w 0x152c25486d90aa6 0x155c2ac8a288a17 0x1b8c2638d8f0e5a 0x1a1c44d850b02fe)))))))) (q (q (q (q (q (q (q (w 0x2be2285c1030952 0x20ca36cc67d06e2 0xc7414f472d96f2 0x9ec37c489b82f2) (w 0x28a613c8f989143 0x10425d5c0e909cd 0x113c7d683511f72 0x1e8c2ae87a508a6)) (q (w 0x1e2c32d815d0a2a 0x3347db81791f56 0x1ca437786f51b1e 0x367c46080c70dce) (w 0x5767da84a904ee 0x351615f81ab1c79 0x39fc2ee82330c51 0x39843c88d5d8356))) (q (q (w 0x107c28a8f170cb6 0x1ef425482770842 0x196c17a87a49b2f 0x9dc4c785dd0f16) (w 0xa647d7865a9b43 0x36840d581d50f16 0x113c22c8fad0822 0x1e8c13b855d08a6)) (q (w 0x31c37a8d8f1b2e 0x1a5c17c4dc78952 0x5e414b88af06b6 0x1b3c2ee4de784ee) (w 0x81a6fac1ab1cfe 0xbc419381e70102 0xa646fa878b0cb6 0x108c1d7842f1bce)))) (q (q (q (w 0x37542ab85590202 0x12a413b815f1b8e 0x1d7c3948d8f019a 0x1c2400387250dce) (w 0x57426280c70dd6 0x367c7da81031182 0x40628584a904ee 0x368415c81d30721)) (q (w 0x3eac1f5862509ce 0x1bd47db8179052e 0x15342a987bd0f0e 0x363c2a884c5075e) (w 0x230406386ef1cd6 0x12a413b8d9f1f6a 0xc9e2708d4482bb 0x1a62101c203109d))) (q (q (w 0x10144478b0b06ee 0x3a32202c0e70406 0x224c1bb86258c56 0x254202889710aa) (w 0xa644c781d503a6 0x7ac17882f50102 0x1e2c32d868d0f4a 0xc9c2738d5d04ee)) (q (w 0xebc217843502ba 0x1534735842d098a 0x1c2408085510aa6 0x363c37586ef0f7a) (w 0x230406080cd018e 0x9dc6cf8fb50206 0x3dea080c50b0952 0x81c0388f8103ae))))) (q (q (q (q (w 0x1b9c3a887050902 0x201c29e888282bb 0x1a7436f86790d82 0x68c040815c85eb) (w 0xeec375870902fe 0x1b9c394815f076a 0x5fc7d4899c82bb 0x10143cc815c880b)) (q (w 0x1c4049415d876a 0x574227845b040e 0xeec0af84050346 0x363c066817f076a) (w 0x1b9c3a887290e0a 0x1c625484c5018e 0x3edc0388f1b1cd5 0xa6406386f50dde))) (q (q (w 0x367c080817f1206 0x12a428582771f6a 0x2ff461840718206 0x261c3ae890700ae) (w 0x1ebc12386f28127 0xd401d860903be 0x24e049845309ce 0x32c43768f2d09cd)) (q (w 0xa4c32986b10866 0xa5437186eb0e7a 0x131406380cf0952 0x1822080c8c10952) (w 0x57e359815d8866 0x81e3d983151b3a 0x398414ac5150cb5 0x33c37684e70b0e)))) (q (q (q (w 0x1b7a202c4a9018e 0x38f2240c67d06e2 0x139c14b830d1f36 0x107420f86ed1f7e) (w 0x2fcc10384050782 0x33c4d18d8f0ef6 0x23042548101018e 0x1acc21980928203)) (q (w 0x24e2548b8717f6 0x1ec4202c6090d65 0xd420883c10ef2 0x3854229844f09ce) (w 0x1b8c14b8179019e 0x256c5fd8fbd0952 0x12a408086e3052e 0x142e08180711182))) (q (q (w 0x1534359843317e9 0x5e414b850b0aa2 0x1c446081010dc6 0x139a080c4a90206) (w 0x108c38e845301da 0x33c2548d8f000e 0x15c20740ed818e 0x404262450b87c2)) (q (w 0x181451441018952 0x38f42d58b950cb6 0x262c210851509ce 0x33c06380ed0dda) (w 0x5fc5c286e31182 0x1c408184a90202 0x4060d585dc81db 0x3ed406386f51b2d)))))) (q (q (q (q (q (w 0x367c4608d8f17e6 0x1d32210c4a904ee 0xa5c1868f611f66 0x16346ce86b302b6) (w 0x108c2ae842f0866 0x101234cc7a304ee 0x107413b829902f2 0x263c11381da880b)) (q (w 0xa5c18f874d0346 0x1e2c32d8693080a 0x1a6422984590202 0x1ca426282070842) (w 0x1bd437787b317e6 0x23040638d8f0dce 0x3ed403889a30206 0x3b425482771b3e))) (q (q (w 0x2674113898e840f 0xc7c37a874d0346 0x240c14c80c7061a 0x3ed46cf820702fe) (w 0x12a403880ed04ee 0x2a342038f3880e3 0x1ce479940ed89ce 0x101646a87f2840f)) (q (w 0x54c784442197b2 0x1de439c469984a6 0xec2088f490782 0x114c22784e7006a) (w 0xec27347058002 0x1ce41f080571e92 0x4382875d130e 0x1ce43a080ec8e3b)))) (q (q (q (w 0x302c79a40ed8156 0x17cc41a47419ac6 0x139a3a8cc0b107a 0x6c25486ed1e82) (w 0x3ec432f8df28ebf 0x2a2c3af86e302ee 0x12a434e875117d2 0x1d040628bd9075a)) (q (w 0x1fcc3f8882f0842 0x1d063af8cb08843 0x152c25484210989 0x1d74076875e8843) (w 0x12a400d83af0e3a 0x1d4600d898701db 0x3b43cccf630fd5 0x1312417c5570ab2))) (q (q (w 0x10844178a298952 0x20be5ce87e08843 0x230403884210205 0x20c45bc88208843) (w 0x2f662a9854b1617 0x154c2a58c0b0fe5 0x16340ab8f349863 0x15446188751085e)) (q (w 0x12a4262854d0aa6 0x3045ec882f17b2 0x40c46084210fe2 0x187c080442180e2) (w 0x19e4370882b0f92 0x20be34e8e3106ee 0x25e25ecc6cd0cb5 0x2604618c6790c72))))) (q (q (q (q (w 0x87465087069a8b 0x87634e86c10d7a 0x1a7410e8ca11101 0x223c2f28894843b) (w 0x1164080821d1abb 0x3a45874d6388a6 0x23446a28850961f 0x2f6458748db91b6)) (q (w 0x5c0ee4bd984fe 0x351670d86f9003a 0x365e00d85871c79 0x6a46d0c0391e91) (w 0x6a46d084e69b8f 0x368639986eb01d6 0x8726eac0710fb9 0x6ac1f54de7951a))) (q (q (w 0x1dcc6e38d450efa 0x107c78b83c10e76 0x1c1c0bb8d989be7 0x2ff43a681e103ee) (w 0x196c7a4827d0346 0x1b9c37a878b0e62 0x1a7400d83ad0df2 0x201c1a78db09b33)) (q (w 0x379c6cc80c5161e 0x2a341f0869d1292 0x28624a4c4070952 0x35744a4888317d2) (w 0x12a42708df3151a 0x252628a801b0a96 0x187c32b89670dc1 0x28660d581010bb6)))) (q (q (q (w 0x172c32f8c6515b1 0xabc0fb86bb0e0e 0x2ff40ed81770316 0x196c13a827d056e) (w 0x30450c878b043a 0x1cc437a86f9075a 0x1a7400d80ab0dce 0x2ff44b785ca9abb)) (q (w 0x16bc13e82b70c2e 0x874441865b0a8e 0x35744408a190f16 0xeb4081854b0982) (w 0x38a408a86f50df2 0x139c07580ab00e2 0x25243f9801b0952 0x1c408185110a2a))) (q (q (w 0x14461d783ea843b 0x386c27381ab1c2a 0x36843c1800501d2 0x8742ae879b0f3a) (w 0x6c03881030952 0x358c70887e8843b 0x1084460821d0896 0x12a42628dd50206)) (q (w 0xb040d486f8843b 0x151e1ab8b0f1e8a 0x3c4c123824d1cd9 0x3ac71486ef0dea) (w 0x6c6d087b50a8e 0x3a5c1ab8b0f0952 0x230425485af898a 0x252410e87f09293))))))) (q (q (q (q (q (q (w 0x87608180710842 0x1c1c4a4c5e50fd9 0x68c3a481f70fd2 0x1cc432d8f4904fa) (w 0x1be437786e70f16 0x14546f983e1080e 0x12a46d0879b0aba 0x19e46c5882a8e0f)) (q (w 0x2c3c1a78af905ea 0x6c2a58707018a 0x37cc79042f58fe6 0xf9c5468e1b000e) (w 0x12a427082f50356 0x18ac4bc42f58036 0xbd450c87ed0cf2 0x208a17ac7f30a96))) (q (q (w 0x384446d4707905e 0x32c420187e90e0e 0x1c142738a190156 0xbd4225841d08a6) (w 0x6c2a584a90fe6 0x20a42f2882a85eb 0x3d840fc8b6a8e0f 0x3c1c13e873516fe)) (q (w 0x161c6cf86e31b8e 0x12a46d0877f1b2e 0x14443ae482f8036 0x145ec87910f0a) (w 0x15642ab84a9105e 0x144646082f509c2 0x87425482f50989 0x1c435384211182)))) (q (q (q (w 0x3d8217ac1d10206 0x1bbc72481d716de 0x3d840fd870a83af 0x196c34b82f71f22) (w 0x38840eb8f49056e 0x1cc400387250dde 0x474105470b8dce 0x754040874d1f02)) (q (w 0x1a5c36682bb0346 0x80a0eac6f50cb6 0xadc0ed81771726 0x2540b0478584ea) (w 0x68c10080810242 0xbdc0f081df115e 0x1e1432d81d50d2e 0xebc21984350e16))) (q (q (w 0x1be40608423085e 0x6c05580070e4a 0x1c24395878b0e0e 0x3ac7148da10df2) (w 0x6c28884e70156 0x108446084a91452 0x155c353821d00e2 0x74408182f50ab2)) (q (w 0xaec36781008103 0xcec1578275064e 0x75c0ed81770406 0x30410e8423075e) (w 0x351417a85590aae 0x29f437387311e92 0x6c04081ab1c36 0x108408180711182))))) (q (q (q (q (w 0x1c43ee81d10d4e 0x20625484c503a2 0x196a04ac27d1f75 0x2543d28f610f0a) (w 0x1be43538f491c92 0x58637387310dde 0x554724825703c1 0x7a4178818b0242)) (q (w 0xadc32d87a505ee 0x1be435381610346 0x1b9c39880070e4a 0x108c27383af086a) (w 0x387c37c8d970f16 0x2042a685530aa2 0x36843a980c10206 0x1c435384210036))) (q (q (w 0x139a003c4a903a2 0x12a400380eb105e 0x1544353842100e2 0x74408180810a9a) (w 0x20c4704882a800f 0x2e9c32d41219046 0x1e1c3c7876f02c3 0x3e9434d41d58efe)) (q (w 0x7541f583af1f0a 0x386c58784e70346 0x1c00280e9015a 0x152c03884a90242) (w 0x154c2a886a70842 0x74408180810a9a 0x195c11982ba800f 0x6ac08085db0c52)))) (q (q (q (w 0xb047cb80968243 0x55409084e10122 0x10bc1d784351c92 0x15342a985510846) (w 0x1ef470f81030102 0x12a46d087091a8a 0x29f437387311e92 0x6c0d580711c36)) (q (w 0x1c0e886a70842 0x12a426384a9098a 0x55c79d8422800f 0x24600d8e1f0df2) (w 0xebc2c6838d1e0d 0x1c7427382c1085e 0x1dfc04880eb0352 0x108403884a91b42))) (q (q (w 0x40c2a685510d4e 0x6c040800703a2 0x1e3c3d3865a83ab 0xfac1d7869a83af) (w 0x139c1a881d70efe 0x1407480ad161e 0x1a9c21084a903aa 0x2042a685530aa2)) (q (w 0x131400381d10206 0x75625484c70952 0x3d24217840b1961 0x55c39884c50b1a) (w 0x131c5e88e1f0dce 0x7540d58e1b14fa 0x1a9c2108081000e 0x1e0e880710952)))))) (q (q (q (q (q (w 0x68c0568161161d 0x1dbc00d8d450df2 0x1c4439b818a8103 0x756102818a82c3) (w 0x3443048f930e95 0x16b438987b30cb6 0x1ce439d873703f2 0xec7a481df0e62)) (q (w 0x141f0805709ce 0x81c32d41d78dc6 0xf043b987790b5a 0x1b8c002801b03ae) (w 0x75c28a875083af 0x1c408184a90e0a 0x1d0a0ebc1d10842 0x2b4273865b080e))) (q (q (w 0x1c4254875f0156 0x196a101c01b03a2 0xf0405687730b5a 0x1d4428a82031c32) (w 0x74403881030952 0x3c52101c1d70036 0x40c0eb82031f3a 0x75e25481d10036)) (q (w 0x139c01d80351e91 0x80e3718e211e0e 0x3e74103c3eb09cd 0x1e7439987830406) (w 0x10cc4db855d0f36 0x75c20e841f075e 0x108403881030952 0x1f7a0ebc01b03a2)))) (q (q (q (w 0x25243f5420385a6 0xbc63498b4c84af 0x1aac35783230c11 0x2a343d78b8d0c9e) (w 0x108c4c387590df2 0x163408e86b285eb 0x31417a842f0866 0x744081854d0aa2)) (q (w 0xbd625484c50036 0x1c5454680ab01a1 0xbde00d8423130e 0x1b8c4fe87371c41) (w 0x12a40688e1f0e22 0x76a193c1d100e2 0xac41d08177048a 0x68414182c487d7))) (q (q (w 0x80c54883eb108a 0x3bcc3ee87e11632 0x1acc0a88303064e 0xbdc21784330b1a) (w 0x12a4262801b05ea 0x154412b80c100e2 0x744081854d0aa6 0x1f7a162c0070fe2)) (q (w 0x152c3f982f596f6 0x1fa217bc1d10206 0x3e7427343eb82da 0x10d620e84530e0a) (w 0x1c43ee82f70fc1 0x3bac3a842f783a2 0xbdc2ab85590d1e 0x1c408184a9098a))))) (q (q (q (q (w 0x116409042f783a2 0x37cc2ae41218202 0xb14090845307be 0x2fcc6d087b50f36) (w 0x2f4426281030df2 0x386c53e81d100e2 0x12a417b82570356 0x39ea090c0070fe2)) (q (w 0x12a438e85871306 0xb160e880710206 0xb1a090c1211181 0x69c78342f781ee) (w 0x1bf43a2877d0a23 0x3e7403084e70dfe 0x161e37181db03c2 0x184273851103bd))) (q (q (w 0x1c4c06880050156 0x1ce43be86f30e06 0xe3c2c3818b0e62 0x1acc0ab81590632) (w 0x3b421784330b1a 0x15342a880710ea2 0x4840e88b870206 0x3b625484c50036)) (q (w 0xc6c0488ce50125 0x154403880c502ae 0x74409081030a9a 0x24e25484c50036) (w 0x242288cef3064d 0x161e58782c10352 0xc640f081d50d65 0x241c39a8bfd080e)))) (q (q (q (w 0x1544735875d130e 0x1aca203cb870a9a 0x10bc219858d0716 0x139c2c38355080e) (w 0x6c07680931c52 0x12a42a8854d098a 0x4840e880710206 0x10cc38e87408127)) (q (w 0xc6c2628bfb0d66 0x40c25480c50196 0x3b609081d100e2 0x1d140c581a703b5) (w 0x1ccc5fe86b30632 0x38543cd879f0866 0x1c408181d70aba 0x131400d8b870126))) (q (q (w 0x101e25481d10242 0x14371816101a1 0x75412381da82c3 0x3c5c2e9873b0e9e) (w 0x38cc2738a8d0cb6 0x145462d80ab015a 0x75c2038327083e 0x3b404980710206)) (q (w 0x484262801b170e 0x6c21a84a903a2 0x1c408184a9098a 0x114c70a40ed83a2) (w 0xae40ed41d789ce 0x1cc45fe81d51e26 0x114c37386f509ce 0x1e6c329855d1b3e)))))))))) (q (q (q (w 0x36845fd86af0d66 0x3140658b510636 0x74403881030952 0x75607680930242) (w 0x1e743c482950ab9 0x386c0d181ed0e92 0x114c0b08e1f015a 0x38520b0ce2909ce)) (q (w 0xc645fd86b30866 0x14445c3809302c2 0x6c71484e708a6 0x3b40ea8071098a) (w 0x74408184a90242 0x12a43a884c48127 0x40c2ac855700e2 0x744049868f1dd6))) (w 0x40c25480930b5e 0x131c09081d100e2 0x938952 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,9334597491833365504041),(15,515044718053547161499015979150),(22,108312298430598),(36,1035941177416278159),(40,7305658333200229924999),(56,6198650992155781668905),(62,108313439240333),(64,556722889611480506161303691476920755724294),(71,113260906021007),(72,1967616584337882825502370532835334),(73,4612231008963720290345),(74,441397847418920998),(75,108902321440319556095613549205903391113220),(91,572008833883758630),(95,1121514519011074229),(114,76472380379407893694480530),(128,495452588557656105),(129,756656420283916329),(133,9224371956933029240979),(141,9408979013656820613174),(144,4464562473634909126697),(147,547235391754325861582085693575),(159,8228238735114278961292),(174,1639370194458026028),(175,13429792690594187280428),(195,10773132750418941878293),(205,810742502202318997),(217,17531416839961858464342022),(235,311989907624873326180309762070),(241,1139536064345972893),(246,220455974060076),(254,9335083946571133788180),(257,106115288703030),(259,807167736432570919158875865094),(265,1139531664621707438),(270,3407751859116919230081986332205097),(271,8744747577974843482260),(278,30239925592079),(287,9076874545743393079471),(296,1825617434191872281639170223775790),(299,835684),(307,106115355779217),(320,15089697890763104739346),(354,1349331212413450808137501107054936133407678482),(355,855785096552431766),(359,828761848849604741),(368,101712879157288),(375,33539064520742),(376,563003834994483255),(377,563009331210412070),(378,1148539963723653174),(379,855785096552431751),(404,37478951172067865758367772),(405,106115557138606),(406,106115221397649),(410,139100905914525),(414,9408947485158948716701),(422,77078282130749907755303060),(434,4648863265240792809516),(437,140200686117036),(438,7121271975400449630368),(482,118207634522244),(501,12953329760),(503,1040453574143418569),(504,7969961829224622252167),(514,139103590645886),(522,66498779337646440900370566),(528,415985334364858299505430675497),(529,224306412503116),(541,1139529467276435661),(555,140202699604172),(558,38387453479846891496267846),(559,222852783928990245327164710916),(562,9408911464059450671280),(576,1148555358832697527),(581,8781650092015966797969),(589,123709689569425),(631,999917878962077846),(634,1013428127551529110),(641,66498484090639526938181777),(644,119305065365576),(645,391853304319385607),(648,20106662772050333829570634569994117124),(652,1040449725718405270),(655,9076816019291618558130),(657,572008834085085206),(675,21103421477425145446304637160251375620),(707,1081708658237763413176746852799298005457092629),(738,76473745600617077198487733),(751,77078245480477032210555014),(786,140204511649982),(844,14905541204446873362449),(845,171522917990551467650971406959234030977074),(876,1148557008100139191),(880,140203706269886),(881,391858250309730311),(883,213856219611140),(884,4827785482278566801817606686490711),(885,216055242866692),(886,243207025469734916),(887,218254266122244),(888,5704671252),(889,213858904293420),(890,222652312633348),(891,3318039),(892,224851335888900),(893,15905824890),(896,3252489),(903,3252501),(905,3318037),(906,3350805),(907,3186967),(909,3252503),(910,16617276999079299553541270505456476167),(911,139104060145843),(912,3350807),(913,140204711862326),(915,3318043),(918,9408979010356272169014),(919,3318049),(922,3252517),(925,3350821),(927,3252519),(930,216057927548972),(931,14646976032994075500562),(932,217707194990636),(934,222105241501740),(935,224854020571180),(939,17531416866987303042596868),(940,213861052039244),(941,216060075294796),(942,222657145061452),(945,37479061866046405432672284),(947,3350845),(949,53331481927712),(951,3350847),(952,8523251547150365327510),(954,3219781),(955,3252549),(960,3252551),(965,224307217989731),(966,217709342736460),(969,3542180230654153293840),(971,3318097),(972,819272),(975,3318111),(976,1139531116745236680),(980,486444288650321940),(981,9408979012007151444116),(982,486444289657053225),(988,454900949786730537),(989,33551454981417354465230854),(991,18135842856281024290144260),(992,68915560935102388437680265),(993,9408668240540568223894),(994,972894627433177157),(995,250093509938992619872183500836),(996,8486403092793753395252),(1002,8154420226473410658320),(1038,8117324066447155822632),(1100,463922444504809545),(1101,238715522013962260),(1102,9076653869361651949718),(1103,69827377741886),(1104,1842001388075270148),(1105,8255086660),(1106,68726725189700),(1107,69825297276990),(1108,9408812373322977894601),(1109,463909248217432086),(1110,463922444504735766),(1112,140203706269907),(1113,14647138180724011745284),(1114,15101321420),(1115,51682885394454),(1116,1130524467246309524),(1117,9335115471769868869780),(1118,34088551882774),(1119,140204713017564),(1120,5839167508),(1121,9408852906269715611783),(1122,6936791011218812985484),(1123,7969952822025367224453),(1124,968391031363379333),(1125,981885336094474395),(1126,12953575596),(1127,60480052568134),(1128,140204712886460),(1129,9408695258289840373902),(1130,140204712960220),(1131,8117432152838212714560),(1132,192970331111500),(1134,140200551858348),(1135,1148519072331514006),(1136,55531042054180),(1137,1148519072331612310),(1138,101709120978984),(1139,1121520016703504534),(1140,572017632124526614),(1141,869299194305118377),(1142,101716972797992),(1143,9335025395928628043977),(1144,140204713017532),(1145,999917878962102407),(1146,572024229194113079),(1147,5172623582532897940802930366758982),(1148,837769048171552933),(1149,387322213545590788),(1150,106115355779241),(1151,8117540287063462060180),(1152,1139516820744904864),(1153,30240126828564),(1154,139103590645948),(1155,3320765255823988736044),(1156,9408979023550479843517),(1157,136903694934200),(1158,7932928714643804070023),(1159,136903694680247),(1160,846777897163399315),(1161,959370087072440467),(1162,959366236432547972),(1163,968384434159108228),(1164,1139548159443738805),(1165,1013430876867567764),(1166,9408695262688423854230),(1167,55529901023268),(1168,139102919237789),(1169,136903627808952),(1170,9335025395928627650708),(1171,121510330744989),(1172,105015844151461),(1173,139102986543292),(1174,139101979771037),(1175,140204712829133),(1176,7969952819276588228755),(1177,9334881264245931221140),(1178,7010591510958125162646),(1179,140200551833772),(1180,139102985756733),(1181,69825498669118),(1182,950360688727212182),(1183,1139534415481462938),(1184,9335065933273479381197),(1185,1139532215585702045),(1186,46733808001044),(1187,140204444418232),(1188,1876070),(1189,8043753310768959438996),(1190,572008835561537558),(1191,7932928714643804045462),(1192,46733606690845),(1193,68727664451613),(1194,117110136283270),(1195,32989040254996),(1196,7969952819276588228756),(1197,8523849788),(1198,136901613240372),(1199,16845348924),(1200,571992890495352870),(1201,8389099571),(1202,45633759518740),(1203,105007051849766),(1204,572010484829143110),(1205,83023128215684),(1206,4095636601008770613294),(1207,90712930852902),(1208,846777897163571333),(1209,38387195238940657437827113),(1210,292763116058705949),(1211,436900845800923153),(1212,1148557009711120606),(1213,109960826789897),(1214,3320765255821304053764),(1215,2140029502323630850052),(1216,139100905971886),(1218,32989040255012),(1219,30226466255621554296102916),(1220,828762948898160788),(1221,55531042127945),(1222,139102919516317),(1223,34088551882790),(1224,139103053660317),(1225,463926291520200745),(1226,59380406591556),(1227,9076626847213997441172),(1228,99516339626118),(1229,9224412492627606724791),(1230,454892702644117542),(1231,100617327853740),(1232,571992890495377446),(1233,46734747541533),(1234,69822679752751),(1235,139104127500494),(1236,139105067180238),(1237,68727664549941),(1238,1148555360443678935),(1239,140204578291884),(1240,1108005919353659542),(1241,106115221553309),(1242,14026547232),(1243,8523849836),(1244,69827377504309),(1245,55531042054164),(1246,46732801245204),(1247,869298093920936096),(1248,118210453495989),(1249,8191210155471317213334),(1250,454910296508121096),(1251,83017289097254),(1252,8412616117598292582454),(1253,68727664648261),(1254,7859137233649826865285),(1255,846777897297813668),(1256,8449437548707872874653),(1257,1121496924677243028),(1258,53331213156369),(1259,495452588020785190),(1260,68726725189652),(1261,8389492787),(1262,103915996954781),(1263,8389287996),(1264,68725181546556),(1265,9224371956933029675165),(1266,1148538865957093533),(1267,382843355278901268),(1268,900812295524917382),(1269,828761849185280148),(1270,71333560125763489279221905),(1271,1121499673590669476),(1272,1121500773102297238),(1273,69825297104947),(1274,1148555359906676919),(1275,14966071328),(1276,9224227824150620070042),(1277,140204712976559),(1279,30240126844950),(1280,454892702174330888),(1281,69825498636320),(1282,8117414157133615890579),(1283,62870636653085369849487502),(1284,68723503702036),(1285,572010484829044787),(1286,69827377405981),(1287,7674624745369370738828),(1288,436900845800652817),(1289,9224480046622218576019),(1290,117110270566547),(1291,959367336481177747),(1292,9408839333338694475817),(1293,8117553784115428565140),(1294,562996686222671901),(1295,9076811516241478590614),(1296,292766963879641105),(1297,4649007398023202455628),(1298,67626274054214),(1299,623979815286658158755778363540),(1301,990910679572062229),(1302,972895731307806868),(1303,9224480046622352752787),(1304,59380406312996),(1305,824258248953725061),(1306,495452589698629654),(1307,136904298913976),(1308,76472970675218802156044448),(1309,1139516820946346144),(1310,7674638264415596716168),(1311,8818412965326952366220),(1312,1121531562246709432),(1313,106115691372716),(1314,66497856833787026402869393),(1315,74357239914028594649227462),(1316,9076811514592278274246),(1317,972895730301067411),(1318,454910296507842580),(1319,968374535333134468),(1320,9408965501208202059959),(1321,106115557081245),(1322,140204511600823),(1323,8523224525002509566087),(1324,869295895300382880),(1325,8412562077158187901096),(1326,9076694401758298259591),(1327,38387490413869084560539692),(1328,56630419439654),(1329,69521019982603231002017926),(1330,106115557138609),(1331,9335065929974206242976),(1332,106115490054304),(1333,1013431976446255264),(1334,1013428677844271264),(1335,1013428677844263072),(1336,8302021240249377882269),(1337,9076626847213795205143),(1338,74356059178275094828277920),(1339,869298094524858513),(1340,8781474434586324025489),(1341,1040432681274720431),(1343,609133602644441497256705409062),(1344,7121289990349184565393),(1345,9224227824150620029085),(1346,9408708773487305965734),(1347,846777897163235461),(1348,8117414171977224265876),(1349,139105000005820),(1350,463918595878494230),(1351,5132063716900431783532682330480788),(1352,1148524020201070752),(1353,140204511650014),(1354,360328106927792145),(1355,140203236270257),(1356,106115154485408),(1357,495452589698654246),(1358,8191210148874247389329),(1359,7674750854956036792455),(1360,9298023808193663434908),(1361,8449437547608159715461),(1362,9408978992213794414773),(1363,9076626847213997645974),(1364,76473819184913246393303190),(1365,60480052568102),(1366,8523251547150365376687),(1367,8523251547150365401238),(1368,66497856797758229383905413),(1369,56631627399206),(1370,463926292795432998),(1371,1148524020133961878),(1372,9187437916045448609949),(1373,1148553160883183793),(1374,6494006103054195196039),(1375,1013416031379914924),(1376,463918596079820822),(1377,116558702747783),(1378,1121500773102297223),(1379,9335065929974743187604),(1380,139101174472878),(1381,1148553160883159219),(1382,69827377872958),(1383,9297978754048064987190),(1384,1148553159809417388),(1385,9298194926832661831741),(1386,1130533264211607716),(1387,9335115476717939490980),(1388,1148553159809286316),(1389,68916557090809215412502669),(1390,106115490054289),(1391,63777626210742464689619076),(1392,1013431976714764495),(1393,1148541614803321039),(1394,990909030103941189),(1395,4361173682034490242070852326752391),(1396,76473265890680174606803006),(1397,9261305965378909757502),(1398,67103352950434537419497510),(1399,68726725320740),(1400,3136320334185749331972),(1401,6936804533558808584260),(1402,382843355748802580),(1403,31131979875570177766735876),(1404,1148557009710989502),(1405,76472970796818191319736488),(1406,91812442480676),(1407,7121289990348714803263),(1408,9261373529272213880982),(1409,495452590638030889),(1410,1148517422460141725),(1411,968371786755506323),(1412,118209647976595),(1413,9335052399378812026932),(1414,25994192765705135744663556),(1415,47832917008403),(1416,4501496501875354673202),(1417,69825498669088),(1418,140204712845502),(1419,1148557008100319422),(1420,106115690905654),(1421,1148540514956067020),(1422,45633893752854),(1423,139102986404027),(1424,140204712845505),(1425,1026918033095172228),(1426,887303695062114436),(1427,1067478469435760805),(1428,463924642386993193),(1429,463926291654434857),(1430,8117540287063797440669),(1431,9335025395928627847325),(1432,8117540287063797440645),(1433,122609976590540),(1434,247725470047715335),(1435,62871559003799854209179781),(1436,1148524020469465248),(1437,53199119357155448965890183),(1438,9076667383459068944534),(1439,117268165960611931365933084),(1440,175375997321260),(1441,4648867771589467684908),(1442,4648867771589669011500),(1443,4624934147632914851794182187778205),(1444,990910129817329812),(1445,8117535783463566090397),(1447,8389099579),(1448,8389091357),(1449,9408965508355497582782),(1450,14429642884),(1451,118209782145156),(1452,69827176046639),(1453,129756332163183),(1454,8707800048278948495422),(1455,74960485212607560323203220),(1456,1148524020469465245),(1457,4575283472122610548780),(1458,4575283472122811891756),(1459,4575283472122610548785),(1460,167679415926828),(1461,2361444477154332344336),(1462,3320778767723590647824),(1463,69822948237350),(1464,1139536614571647133),(1465,25390246441303524251942918),(1466,959372835784401053),(1467,9076798001594171465878),(1468,140204712902839),(1469,1148539963723669685),(1470,463909248687333417),(1471,30239858483222),(1472,247725470584791078),(1473,8389009453),(1474,68726255427661),(1475,8389140539),(1476,140200686092433),(1477,1004420927289540672),(1478,56631425687559),(1479,572025878461669447),(1480,9408974506756511072358),(1482,59380540940324),(1483,106111328813108),(1484,463924644064911433),(1485,463924644199129120),(1486,1139516820744732726),(1487,140204712845495),(1488,7932964712101116903478),(1489,495452587550883862),(1490,1135029716073300092),(1492,59380540940356),(1493,391858252256043027),(1494,1139516820879220900),(1495,968378385771675814),(1496,139104127295679),(1497,626464157919780223451028258966),(1498,76472675504793973183782980),(1499,37480722140567033904218156),(1500,69825297129531),(1501,140203236507838),(1502,56631627014151),(1503,990910129817288852),(1504,103908211408928),(1505,563005483322286121),(1506,572024229194244175),(1507,572024229395554336),(1508,572025876515348512),(1509,1004420926618452022),(1510,108312969494662),(1511,76473671809121789301661864),(1513,1148555359436914878),(1514,8117535783463230546077),(1515,105011884277854),(1517,55531042119757),(1518,1783486482179801134),(1519,563005483389517861),(1520,572024229395554366),(1521,69826370846779),(1522,623989487689483388551901184148),(1523,1148557009711014095),(1524,140204712566957),(1525,932341890627543180),(1526,127008023109777),(1527,9076653868811559428119),(1528,68725181653069),(1529,15053115190025522962517),(1530,4021840617514677665836),(1531,4021840617514677665853),(1532,4095636594410358423596),(1533,8389353532),(1534,1819489987478298665),(1535,571992890025566240),(1536,1148557007965823133),(1537,869298094457921712),(1538,5030646715912979893412611724214422),(1539,292764215503298592),(1540,562985691509088288),(1541,1148557008100057269),(1542,9076798001594171441302),(1543,314465183056012789434441646124),(1544,6107603012),(1545,1148553159809441964),(1546,56631627382820),(1547,68727664681037),(1548,106115624304785),(1549,463926292258414633),(1550,131400163344478),(1551,999917878961037335),(1552,68916741670855888258367620),(1553,8412688192242479177875),(1554,76170591772475986719899784),(1555,139103590383803),(1556,1148557008100319413),(1557,572025878461554743),(1558,130298906583108),(1559,1139548157161939118),(1560,1148557008704356527),(1561,1148553159809294508),(1562,9408947485158680207517),(1563,68727664549917),(1564,1824027674583752780),(1565,14942434723934132338750),(1566,1783495277937418316),(1567,572024777003687974),(1568,436900846203641888),(1569,1121517267924459668),(1570,139101979713693),(1571,1148536114828992690),(1572,53331481591825),(1573,12953534641),(1574,572013781216305199),(1575,1130504673687797908),(1576,9076798001593969074199),(1577,6789217039383924482121),(1578,981902929958609095),(1579,7674633752568625479820),(1580,562985691710226461),(1581,8389492827),(1582,9076770979996205965513),(1583,8523395679932774531204),(1584,69827377872990),(1585,936844940499099788),(1586,140204511772847),(1587,7859141737249454276765),(1588,6493974569610130817159),(1589,66801010733996155004666020),(1590,436892599463739424),(1591,562985690770808864),(1592,3800484178484821090336),(1593,563005485335814217),(1594,1067478469435760772),(1595,463926293332353097),(1596,463914747386470468),(1597,32946918275626545650696196),(1598,463906499438460975),(1599,463901001544548359),(1600,56631426162767),(1601,1765480330611507246),(1602,7674638256168252850309),(1603,292766964148076561),(1604,1148538315999994054),(1605,631423777164660361275428536358),(1606,563017030878896181),(1607,1076486768202145926),(1608,4021840609816753848364),(1609,53332622712861),(1610,8302034751047723458720),(1611,1013428677307343008),(1612,1148557009173799084),(1613,122604070322238),(1614,1148557005818273957),(1615,9335065929974743072916),(1616,139105000005852),(1617,12684599418),(1618,130298906689604),(1619,7010591510958125006983),(1620,139102986404013),(1621,4990042280206309504225034221305990),(1622,609136020532996765652469596294),(1623,1148524019664003133),(1625,68915560935102388437680260),(1626,62870636653085369849487496),(1627,463922444504735782),(1628,455617246613719975830416310335),(1629,10219933115482406223945),(1630,6457112614906776092808),(1631,100615448576132),(1632,12282159236),(1633,9076770979996407218326),(1634,752157769398411337),(1635,609136019573626447386241253544),(1636,855785096552300583),(1637,4575283472122610548773),(1638,463918595744276488),(1639,1031445275377049801),(1640,1148557009912316094),(1641,9408839377876499710124),(1642,454917444139032612),(1643,869299194305118383),(1644,8449622216635707965641),(1645,1035925232349929606),(1646,1139540463198052540),(1647,8449437547608159789189),(1648,7969961830873688367239),(1649,53332421566496),(1650,68723839180832),(1651,1013431976379097248),(1652,52232909922324),(1653,990910679573217413),(1654,463901001544704022),(1655,69827377504285),(1656,544758000333941088814342766726),(1657,140202632265903),(1658,1013431976714756297),(1659,8117540287063193264261),(1660,1013431976714305681),(1661,1148548761964372158),(1662,140202833731774),(1663,382841706145816605),(1664,8523368657784919343254),(1665,1139540462862344349),(1666,1139548159443738781),(1667,1139536614101786781),(1668,140203706294462),(1669,17114456254),(1670,9335178530960543547549),(1671,1148557008569901229),(1672,567521729212481564),(1673,140204713099439),(1674,571992890830938160),(1675,9076770979996205965462),(1676,1121518367436087446),(1677,9187347846801680384148),(1678,571992890830938144),(1679,972894631594926228),(1680,292768063391268881),(1681,8302034753246813757597),(1682,1148541614534819985),(1683,9076798002144061571207),(1684,999917878962151559),(1685,1121518367436087431),(1686,9076838537839242788999),(1687,1013430876934611104),(1688,1013431976714764445),(1689,1139541011276013700),(1690,4686035998007800373303),(1691,1139528917520589001),(1692,74357129229057803783684231),(1693,562980193548083220),(1694,14026547294),(1695,1130525566757953671),(1696,123709488177287),(1697,1148541614467653792),(1698,123615875099843272185790470),(1699,123709689569486),(1700,9408852908468806017232),(1701,292766964349378577),(1702,1071986467646464175),(1703,8302025743848535875744),(1704,9408852908469007302810),(1705,74357129233564152391417988),(1706,139104060408019),(1707,562996686356914205),(1708,571992890495352854),(1709,9076798003793396162695),(1711,1787976332609732614),(1712,7563957791726800871560),(1714,1148557008569802909),(1715,2597141),(1716,1117019166727536681),(1717,436884902144081949),(1718,4990042282019735149658621567631494),(1719,9076798003793396162710),(1720,7932955736241568268438),(1721,1648386740299874343),(1722,9335065929974743187652),(1723,1148557009039925461),(1724,8523224525002509721750),(1725,1148557005952573551),(1726,1148518522240155798),(1727,846777347407683732),(1728,562985691710398496),(1729,1148517422661345425),(1730,2089249138005804045390101610545156),(1731,8523251547150365376678),(1732,38386715538020300621275180),(1734,1148541612991152304),(1735,1842018980395655174),(1736,981889732597473426),(1737,1139548159443722414),(1738,8449626711987856973988),(1741,68723503636517),(1742,68723033915437),(1743,391858251249369095),(1745,4685909891719199383574),(1746,105007723020320),(1747,828762948495523990),(1748,828762948495548566),(1749,130298906689572),(1750,140204712763580),(1751,950360688592978068),(1753,140204712845375),(1754,1148557009174192318),(1755,140204712976574),(1756,490936345016475718),(1757,140200484135007),(1758,9261373532570748764310),(1759,631423777755100336306609701014),(1760,9261373532570816012438),(1761,1148554809278390456),(1762,4686022487208918261815),(1764,14966595681),(1765,7121298999746992775313),(1766,9076653871010986516646),(1767,1130524467044843668),(1768,1139548158973935773),(1769,1013430876934627488),(1771,1013430876733251744),(1772,9224227824150620070045),(1773,114905475432480),(1774,1148557008704037036),(1775,1139534415213011092),(1776,139101979811997),(1777,1148555360644874430),(1778,454893802491289620),(1780,3800484168587807080484),(1781,463926290647785513),(1782,1783494729120989230),(1783,454892702778163205),(1784,55531176370249),(1786,38387195229924111663145001),(1787,139101979844796),(1788,3800484190580187258921),(1789,136903694672053),(1790,463901001477644326),(1791,65289853518031261835501716),(1792,495452590436966473),(1793,495452590638293065),(1794,990909025942659141),(1795,544757998046121431976292982854),(1797,9408979012556504359090),(1798,139102986346669),(1799,1139534415615705294),(1800,139103322218702),(1801,1013427027637182621),(1802,4649011904371877331020),(1803,9408839397120100843670),(1805,47832447107091),(1806,563017029335531597),(1807,1918587496001439842308),(1809,14315123789751604518916),(1810,4685936918815998287894),(1811,53331213131793),(1812,26296165952668867930267652),(1813,9408852905719624155286),(1814,1013431975707672733),(1815,1139534415213011140),(1817,68727664549933),(1818,10256777048639016419346),(1819,999917878961578119),(1820,69826371084375),(1821,8302034716959037333646),(1823,38386900045993434027507756),(1824,119311306784854),(1825,30829305680793252013326340),(1826,463924642588205063),(1827,136903760986196),(1829,247606143699950350403966746630),(1830,1148557009912447198),(1831,572017632325853246),(1832,463926292661215268),(1834,14905261978522136944672),(1835,999917878961954963),(1836,76473265962750964663812252),(1837,454892702778335252),(1838,139104060407987),(1839,572004986935435337),(1841,864795044384989340),(1842,454896551270432813),(1843,846777347407683748),(1844,1918587497101152796676),(1845,1783478785128718412),(1847,562996686692458525),(1848,222854899623056136557652131844),(1850,8117526774614708363397),(1851,454910295165706260),(1852,572025878663061566),(1853,30830929165428868883472390),(1854,4095641109555126394930),(1855,463904850171043881),(1856,463901001410486280),(1857,222855504085979446974875844612),(1858,27204041026120537960800260),(1859,616563660990074482535658275016),(1860,3800484172986658979881),(1861,463918595744276548),(1863,8302034738402198470798),(1864,954875284611965077),(1865,423386199232012307),(1866,9335065929974877429893),(1867,4685936913316963606569),(1868,31133566525269388095316006),(1869,55531914371117),(1870,562985691710398512),(1871,4685936917166730846270),(1872,31131795439656287464644612),(1873,4611978781543580901381),(1874,4685936903971114770473),(1875,309512213530320782689804173358),(1876,3800484189480675614761),(1877,3173087706696638316548),(1878,238717171281231877),(1879,3800452665382795665449),(1880,161082346160172),(1881,1112492474403037348),(1882,1004372540053184550),(1883,15101280465),(1884,1035941177416278183),(1885,69827377856572),(1886,162179173105668),(1887,454896551270432809),(1888,495452590168531017),(1889,454917443333464069),(1890,68723436593188),(1891,572024229798355023),(1892,8302003224201131196573),(1893,14942326625993236824068),(1894,55531444805705),(1895,572013783632502857),(1896,19647184611749197334495236),(1897,454899299512557576),(1898,454917444138770437),(1899,463926292795170823),(1900,1842033274382549031),(1901,143617668984422448746939432964),(1902,68726724976693),(1903,9076653868811761819798),(1904,1787940598146211846),(1905,990910679573217301),(1906,1819524072808636460),(1907,4685972948712528855103),(1908,119989097577945141587787799),(1911,1139540463197888669),(1912,67627347927078),(1914,240189082819664412155060797484),(1915,14647106637931078631428),(1916,56630687752199),(1917,56631426015279),(1918,1148555359436857534),(1919,2398355985748178935849),(1920,436884902143926289),(1921,74357129229057799958372487),(1922,14647097629632178044934),(1923,98531217785703672605704233),(1926,9318076589950828299747797665677641274830341971972),(1927,140204712927415),(1928,37936372719621),(1929,292768063861006357),(1932,69521425837986203972141206),(1933,55531042127949),(1934,140203236532407),(1935,140204712976567),(1937,1010189903391895629105350631430),(1938,563017030409134125),(1939,2089311044680208033113542966165508),(1940,123710025187532),(1944,76472970796820940098805928),(1946,76471273520688934074892316),(1947,68726725025851),(1950,572024230267854903),(1951,9335083946570127753244),(1953,16322454104337234301960198),(1957,30225949715258441121996806),(1958,869299194304921745),(1959,490917101146767368),(1960,3726535066004918345748),(1961,9334921800490532733085),(1962,454899300049461268),(1963,1646694),(1965,140204712927286),(1966,1819484489450373164),(1967,3763586205431351590988),(1968,1783457341564592145),(1969,1876040),(1970,1148541615004565708),(1973,2089311044680134223620899460161575),(1975,69277554573364),(1976,75866884406893704238850142),(1977,74356059178275094828253334),(1978,26391030702085),(1983,9335083949869669654692),(1985,2576009637333004807194080471728132),(1988,9408695262138332397718),(1992,1460477107318442163061161361195012),(1993,68726724976669),(1994,1148500372646969396),(1998,243207025671061508),(1999,28412966863737468869582852),(2003,119685796211885209341468708),(2008,76473007717346079250292900),(2010,382836208453361669),(2014,68724644683836),(2016,1783460090947706924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755213,get4 s2755213 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755213 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242076c3550e99 0x131421780c50e3a 0x12a40ab858d098e 0x40c2a6855100e2) (w 0x4840e88093043a 0xb14056869a8123 0xd442738553130e 0x24400d8e290b0e)) (q (w 0x154425484c7098a 0x1c410e81030a9a 0x4840e880930842 0xebc2f388648243) (w 0x6c28888930242 0x108425484c7098a 0x24c00381d1111a 0x9245b640078122))) (q (q (w 0x77c01a84e68123 0x16340488f070127 0x241c35981a5023a 0x3b5c371817b0b72) (w 0x153473587810dde 0x196a048cb510aa2 0x16e42da86e30eae 0x1fca090c51518b6)) (q (w 0x114c27380e71f2a 0x1c404881211c2a 0x32c06281d10206 0x1314003898b170a) (w 0x2c42048cb510952 0x1a3c5f989b70502 0x12a42628b510122 0x1c0e880710206)))) (q (q (q (w 0x3a6c1924091818a 0x3dac6f489068243 0x1acc2dc860502c3 0x16ac32d86930242) (w 0x2ac05684e71cf6 0x1c3c3b380d1000a 0xed41dd8e6b0846 0x15442a684c5077a)) (q (w 0x74408180710952 0x39ea0eac091000e 0x39a4273845302c2 0x1a4c2dc86050dc6) (w 0x40c5fd86af0d66 0x262c5c281d100e2 0x1c25484c5077a 0x486349812082c3))) (q (q (w 0x1b8c32d80ad1c3d 0x145462d85b90b6a 0x1d9409086aa843b 0x1b8c38985b70b72) (w 0x139c0558f9d01a2 0x58410e8e1508a6 0x2440e8810300e2 0x13141de8b8503aa)) (q (w 0x196a090c0070952 0x1c542da80d1015a 0x4843478bf3136e 0x40c25484c5077a) (w 0x24400381d100e2 0x75a048c4a9098e 0x8ac56641218156 0x1bcc59f41d5845e))))) (q (q (q (q (w 0x8cc780806083af 0x140d38aab03be 0xc640688f0d0e9e 0x584380870f17fa) (w 0x1d744c58b87077a 0x13144608e6b0846 0x40c25485510a9a 0x7440038b8500e2)) (q (w 0x114c0d280928503 0x1c4c3ac86f317fa 0x24e0688e1f0e1a 0x4843478b11136d) (w 0xc6410e8093015a 0x13145c38161077a 0x1c408184a91182 0xa040e88007170a))) (q (q (w 0x1d22090c0910127 0x1bbc78981db0456 0x16e430286e31f22 0x131435980c50196) (w 0xc6c5a888c11316 0x24400384a90242 0x16d417686b08123 0x155c3b7808106c6)) (q (w 0x6ac73d8f230a2a 0x1470d8b0f0346 0x13144c584c7170a 0x114c25480070122) (w 0x77a040c1d10206 0x9f4160817b1f82 0x367c0d486e30072 0x2040688e1f0e1e)))) (q (q (q (w 0x13141de8e2909ce 0x74403884a9098e 0x3e9a040c0070122 0x181417881219f22) (w 0x4820b0c6ef0b6a 0xc8c35841218dde 0x3e4c2de81210c9e 0x1e32090c6e302c2)) (q (w 0x1bbc5c285b918b6 0x131c06280cb0242 0x12a4040898b098a 0xbca0b0c091000e) (w 0x47408f8097044e 0x584227845b0d66 0x40c37787490346 0x16e42db82f102f6))) (q (q (w 0x131c06280cb0242 0x12a426281d11316 0x25e00380910102 0x16e404b89db1b3d) (w 0x131406280cb0242 0x12a404084c71316 0x482040c0070122 0x314065831b17be)) (q (w 0x131c4c584c50126 0x20400380910952 0x1f745ce87f08103 0x2040e880710fc2) (w 0x24625484c70182 0x140748f27040d 0x3c1c113874c8127 0x139c13e82c102f6)))))) (q (q (q (q (q (w 0x367c0d486e31dae 0x1e0404986ef01d6 0x15442a68e6b0eba 0x39ec2ab8d108127) (w 0x31427381ab08a6 0x12a400280e91c36 0x1c40408f6e812f 0xd7471f411f83a2)) (q (w 0x1b8c13e82c102f6 0x1bbc0758d9f0352 0x47c2ab85590f1a 0xef41dd8093012e) (w 0x244263898b098a 0x74403881030952 0x1fc2048c081000e 0x302c3ef40978102))) (q (q (w 0x1fc4585854b0fe6 0x154c040854b00e2 0x24a08fc1d10206 0x262c26283bd0776) (w 0x74400381030952 0x3d6c3f94093823e 0x47e04b80930fd2 0x714130862f14f1)) (q (w 0x5dc3f68b5f1302 0x1bbc3e586e31dae 0x2a3c3ec80c50d32 0x1a1c3ee87e90fbe) (w 0x1e341de83870b66 0x13141dd85590eba 0x30408f87f10aae 0x1c2548091098e)))) (q (q (q (w 0x40c03880810126 0x5ac67c408183a2 0x187c58187ec8127 0x47e57c86e10cf2) (w 0x26040fa8c9d16bd 0x1fcc08f838506fa 0x152c03886870fba 0x2041c380070206)) (q (w 0x12a426380c1012e 0x151a038c1d10122 0x1c1de83bb1d06 0x2c3c08185590aae) (w 0x744048807106ae 0x1f6c25484c50102 0x9bc52c8abe800f 0x20601a841080e3))) (q (q (w 0xeac1d2836711f9 0x2b2447e836c8123 0x33ca048c091065e 0x40e4c08097870a) (w 0xc208fc6050d65 0xc54359412180e6 0x81e329829882c3 0x1d3210ec5ed0fc5)) (q (w 0x1f8a140c3050622 0x1ecc30442958bfa 0xbce10386ae858b 0x383c6c943278b72) (w 0x25e457c86390c6e 0x17f400343678cf2 0xdb6254898b0fc6 0x2aca1b3c69d06cd))))) (q (q (q (q (w 0x1faa203c8cf1ae6 0xdb400384218bea 0xdb61f084e6800f 0x2604331838515f1) (w 0x3343ee4435855a 0x3ac1b6445b8fb2 0x24b44a186c486db 0x24dc31883350c26)) (q (w 0x2342254c3811006 0x39c47141038206 0x1456042809c8a23 0x4bc03b810703e9) (w 0x6222a3c3350266 0x644733455d8e62 0xdfc1bc81f48b0f 0x16be30988be8b5b))) (q (q (w 0x1f6222bc57708ad 0x1a4428d45b79332 0x1a6e1ef82948d33 0x1b0a358c5710205) (w 0xc44732461d8c3a 0x15b42b189a68e03 0x1c161418d788e07 0xbda383c11d12b5)) (q (w 0x16b449a42f7837a 0x5b404847099302 0x1c4e1db8e708e17 0x35fc4f58cc10e11) (w 0x3c400747099466 0xa0c38487f08e3b 0x1c960fc83968e13 0x1faa399c5f30fd5)))) (q (q (q (w 0x8cc31345e98bd2 0x1d0610282988e6f 0x7d23a1c48d0b45 0xe423a5c5ad1386) (w 0x312c1d3475196b2 0xb740b680708ea7 0x1d5e00387ee80e3 0x8cc3acc20903ad)) (q (w 0x1d962fd87568ebf 0x1dbe1558981144d 0x27523b9c07b0255 0x15bc3a1477982b2) (w 0x1e0e31a864c8efb 0x1b823c2c5770855 0x10c420647898aee 0x1e460318b3a8f1f))) (q (q (w 0xac23cdc61903e9 0x152c44c4435886a 0x1e9611181f48f3b 0xaac158828511f1) (w 0x1e4613287908f4f 0x47a417c3771bc5 0x18f4372411f8632 0x211612083348c7b)) (q (w 0x2b62457c53d1a61 0x2ec435f48c19866 0x9dc6ac48db8746 0x1d461ac875091f3) (w 0x2bd247ec3e112f9 0x5642414943803a 0x260e52e800e92fb 0x2bfa4c3c5531131))))))) (q (q (q (q (q (q (w 0x8ac5a249998606 0x27561bf82d09387 0x25fa4fec1090259 0xc440c44a298362) (w 0x62253ec29b053a 0x11d42064a8f9d62 0xff61fe85e295ff 0x3b2585c61303e9)) (q (w 0x96410940ed86a2 0x1c2e16c870a9623 0x10423b1c2010ec5 0xcd43604b3b88fe) (w 0x30c42948d92967f 0xd9e34e8af906ce 0x2b625a6c5450855 0x1afc4c886130afe))) (q (q (w 0x1a7463283350d82 0x2e4e0be8f8295b3 0x84a5cecdf509c5 0x17ac3f642398472) (w 0x2ec62f887ea974f 0x11fc54a4bd19d52 0x16ac0bf85bc97b3 0x2fce2fc87e297bf)) (q (w 0x2aea618cd0f06d5 0x11bc57c46458c8a 0x2bea55dc69d0dba 0x30ce19d8a390b32) (w 0x99a64ec8cd074d 0x5a454083a9065e 0xcec5e74a8186de 0x14742154bcf85be)))) (q (q (q (w 0xa7c49c87a88a3b 0x23c4309836a9963 0x344656483a69a1f 0x36d2698c33f1199) (w 0xcec3ee4d598c72 0x358e06689569abb 0x27e608386a113f1 0x35626b9c27514f5)) (q (w 0x3566564833f06d6 0xe9a6c5c8cd0ea5 0x309c6254b119622 0x65452183a31b2f) (w 0x368622b8a929b33 0x28f26d8c37d03e9 0x37640fa4a3d84c2 0x371e1ab8e7e9b6b))) (q (q (w 0xd246eac6331931 0x147436f4de7866a 0x184464c89370c62 0x1a7447886c10c26) (w 0x115c5bc451d8cfa 0x19063208c989bd3 0x1826f9c0cd053d 0x16b4664406182b2)) (q (w 0x2fcc3f74cc983b6 0x1a7c29886c29beb 0x190630986408a63 0x234246ec37d11b9) (w 0x25ec2074e098a7a 0x37d46f887ea9c1f 0x38562d6814c9be3 0x10aa6f8c5f11be1))))) (q (q (q (q (w 0x37c43f74e198d3e 0x18e631c8c989be3 0x1dc2710c56f0b39 0x11e42c547718b5a) (w 0x38c637a82809c53 0x36d23cdc6a10f35 0x36d636186190b5a 0x151630b85450d79)) (q (w 0x6da71ecb930531 0x1e6c3624e499d7a 0xd2a3cdc3350d82 0x7144ea42fb85f6) (w 0x85610a85ca93ab 0x2752729c1790531 0x15c0ef49d58d02 0x2c960148b249cc3))) (q (q (w 0x273270bc5731c2d 0x13e474a49cd8506 0x1c1616a87049ccb 0x30a2733c1671d91) (w 0x7fc5db4c298afa 0x39ae27e8e86976f 0x1c22048c2d90121 0x6bc6fe470985aa)) (q (w 0x39b63348f709bfb 0x2f8a19ec3770679 0x19e41b34be386b6 0x10fc20b83d486cf) (w 0x1724678800909aa 0x19a4361866f09b2 0x37c15885430556 0x17e41ea4417868e)))) (q (q (q (w 0x134c21f85c319d6 0x14d435e85070cc2 0x78a2e1ca410cba 0xe47a541e39a0e) (w 0x1e460b187908b93 0x36d2678c3211cdd 0xdf46174d07866a 0xd1c29e8afa9b6b)) (q (w 0x1594294859c9cdf 0x39ce12981de9ce3 0x1b0436286a11615 0x39fa73dc3351617) (w 0x19a41684e83869e 0x25c73d4e878cba 0x16b454e874a9d1b 0x27ec6da8db6953b))) (q (q (w 0x44418049fb8d3a 0x3a5608481488603 0x3472758c1570fb1 0x187c5814ebd82ae) (w 0x3bae1998a5a9d93 0x18f62bf83850c79 0x2092776c98b0fd5 0x1e9a779c7fd019a)) (q (w 0x1c6f847a79302 0x37765f48ddc9be3 0x1682738ce710855 0x353a783c5290aca) (w 0x2d343614d4f890e 0x16dc49945318a62 0x2c7c0fa4b4d8fb2 0x19943604b1f9302)))))) (q (q (q (q (q (w 0x32c60bf8cb09e13 0x1efa785c5eb0fdd 0x3c367aa829f030a 0x10aa0dbc037036d) (w 0x3c5e2968f158a7e 0x1fca790c06500a1 0x1b662a585530db2 0x2342681c5431a05)) (q (w 0xac26d4d599ab2 0xe9c12e82129e47 0x7241f98f208427 0xfce13a82d084bb) (w 0xa7c2f2817f0fd5 0x3c9e50187f29e43 0x3cae34e89f71525 0x3c9a6e8cdd10fb1))) (q (q (w 0x341c63a4f279e56 0x143433484d31a1a 0x72412e82cd127a 0x285c09980dd001e) (w 0x7bc03b85430692 0x5643b887d90f96 0x1374793815102ae 0x1f9434085830d0e)) (q (w 0xa6a12ec7e11be2 0x4cc18183351ae6 0x3c2a1807301ba 0x3dc07887d90f96) (w 0x3c9c0a8815702b2 0x1f943f082e904ba 0x9766f886870fba 0x241430087a90fd5)))) (q (q (q (w 0xfca49ec7db0d8a 0x2b2414d8a43038a 0xfce3408303067e 0x97450bc6d90b11) (w 0x1f2c1b78f4c9ae7 0x24f42a187d902aa 0x1f941f98f2782a2 0x1f740738d731be2)) (q (w 0xfce3ef8f0b04ba 0x16246f88f270fc9 0xfcc45b829b0606 0x1f743ef825d0db2) (w 0x91c5ff425d9e16 0x1b6630087a887e7 0x42409d849b013d 0x1ea6043814c8277))) (q (q (w 0x8e41d54d738ade 0x17943f54239874a 0x1f9429a893c8757 0x3c843ee493d9be2) (w 0xc0c49e4f0b8fb6 0x9743f487dd1e16 0x1a7c477842a84bb 0x1ec3d2493d8cce)) (q (w 0x4bc0998281020e 0x1ee00880dd0dea 0x4be03981670275 0x4ee1ac838b1e19) (w 0x1e9618383170e99 0x155c25786950a35 0xc2c18e874c9e17 0x37bc1dc891e9e1b))))) (q (q (q (q (w 0x10dc1ea4185830a 0x18446aa88ee923f 0x33e40a987ca91df 0x3c9e18987d89e43) (w 0xa6a12ec5ef04b9 0x35c5024f2d84f2 0xc44392829e81af 0x28161978c4a8e4b)) (q (w 0x169c6e9843b0855 0x10b44834f2f9e0e 0x155c2ac822f0856 0x2bac47a86d307f2) (w 0x6841ab868d0d3e 0x3a403d800f0d82 0x35c47c89a101d6 0xc0c70481670fe6))) (q (q (w 0x1f642a18311060a 0x1ee6f887e50626 0x1a3434e8dc50fe5 0x1f642a187e90d82) (w 0x1f9418187e10626 0x1f844ab807b1be2 0x390a03dc7dd04ba 0xec11787eb1bde)) (q (w 0xaf458786d30c32 0x2c441a788cd131e 0x1b14172868d03a2 0xfac18182390d82) (w 0x1f7413b82b312ae 0x2c46533842a81af 0x14d46ac80d70fe5 0x37c43f285cd0b06)))) (q (q (q (w 0x161206bc07b04ba 0x1f2c2f387e308fe 0xb946f28add0fd6 0xacc2a985ef0fb6) (w 0x1fa44ab830300f6 0x35e12e87dd01ae 0xddc6ac8abb1e2d 0x35c3f9867904bb)) (q (w 0x1ee03d8df10fca 0x3ac15f803f09d1 0x160c1f58f2e807f 0xc4c6e840d78a6a) (w 0x17ac03d45e78606 0x2cfe2a18b3e80f7 0x19a43468c1d0dd1 0x2f5e3468bd70cca))) (q (q (w 0x397260ec25303c1 0xf2c2154d598c8e 0x19b407b83fc9b8b 0x59c53d87710efa) (w 0x18bc0e281ef0d02 0x10441d888fc87fb 0x3814207466d8826 0x22cc22a8bdc8ee3)) (q (w 0x8e247ec4e911d2 0x290c109423982e6 0xd04099821f00fa 0x84e17483fc80fb) (w 0x3bbc360807d1b9d 0x1f62a1834102e6 0x229a10fc1c517ad 0x23f447484e50466)))))))) (q (q (q (q (q (q (q (w 0x1a7c25b89e287fb 0x1df470c48e98a86 0xd0411c48fd925a 0x278e1d68ca48473) (w 0x150c2d78639167d 0x17bc10946398d3a 0x24b2109c5431cf6 0x15fc7264a7b9bce)) (q (w 0x15dc2bf8f1497af 0x36dc5498c651b26 0x138a5eec6790d3a 0x22cc01a83e10ee2) (w 0x10b4211878d0df2 0x152c2b785650856 0x15be25784e487c3 0x1f6a3b8c1511e41))) (q (q (w 0x1f2c12988b38bde 0x329629a8cf918cb 0xe5c652816b18c9 0x1f9429a83e10ee2) (w 0x3e7c1fe4c659be2 0x2f12652c557095e 0xf6c72f8e070ca2 0x14d463283db8ab2)) (q (w 0xc4c6528df10fca 0x84c3ec80c90186 0x3042e684dd0566 0x1f746f887e500f6) (w 0x6d2109c3870806 0x3c4c14c89a503a6 0x1c3439e80d30626 0xd5c13b86e70dd6)))) (q (q (q (w 0x59c47e41b59342 0xa643ec83030bce 0x3a40da80190192 0x1f7c13b88f901d6) (w 0x14d403d85cd0426 0x6d63ee8df10fca 0x168c4bd84750cd9 0x1f9429a83e119f2)) (q (w 0x32941ed84031be2 0x179406480c30fd6 0x1f438587d90fb6 0x1ec06085cd0566) (w 0x37c43f285350fba 0x17bc172407d82da 0xcfc32588cd0752 0x10ac34f86c10d7a))) (q (q (w 0x5b43be85a30932 0x18bc32642138a6a 0x33743508ac91896 0x164c21586110d7a) (w 0x1df403e82130aca 0x6d43f0816d01ae 0x8746f887e50a6a 0x34a03ec7e90fe6)) (q (w 0xa6206bc6e70e1a 0x3a4a0dac0d70032 0x58c2a342138962 0x39c3e589d507b7) (w 0x129c1d684e517b2 0x150c49284db0cde 0x25a21f0cdf10fca 0x1bb401e850b0f8a))))) (q (q (q (q (w 0x1f6406480c307fa 0x1f9406085cd07c2 0x143415985531be2 0x8742c184dd0806) (w 0x1f7403d85ef0fb6 0xc0c6998d0c87c3 0x6426d86670532 0x35c2a189250022)) (q (w 0x463f280c10fb2 0x11ec23b8f0b0f19 0x1bbc2c48585022e 0x100c28680110192) (w 0x84c2c18df109ba 0x87413b8553007e 0x1ec03e83e10fbe 0x1392008c7dd0fe6))) (q (q (w 0xfe06b8f9d0962 0x1ee1ae81a3131d 0xd9a008c5eb0021 0x37c43f28d770e06) (w 0x9743f2407d8022 0x1f6212ec6791be2 0x179c1a783679ad6 0x9743f08db715b2)) (q (w 0x1f943ee807d0fd2 0x4433c869d1be2 0x976041809e80fb 0x3afa1f0c0eb1669) (w 0x18040bf83fd9462 0x139665086bd1102 0x32c43dc80c115c9 0x1ee4515829e8a17)))) (q (q (q (w 0x184c6c5454782fe 0x164e36086c50d42 0x192e06180c90de9 0x3c32336c3d51ae9) (w 0x9dc75f464b8c96 0x1aec1cf87828e07 0x3246f746bb9592 0xa7c13d8b728e7b)) (q (w 0x14741b889088f8b 0x21446948fd8cfa 0x249613b8cec91a7 0x2b24215852d11a1) (w 0x1b824d0c6330c62 0x24bc1bb89a108ae 0x28ae296842a9343 0x16bc36081110695))) (q (q (w 0x10ac330852d0a4a 0x25c59f8d0b0dbe 0x28c634e892f08ae 0x11d42448e8b108d) (w 0x135c107864d075a 0x22c418189570182 0x10ac309863111e2 0x364c1be852d03ea)) (q (w 0x214422b80971462 0x24bc34e82911342 0x20cc1c18a3095b3 0x2b661488ad91342) (w 0x32c259ac65509c5 0x12443264b3f8182 0x35143de4bc58fae 0xb741d14c658c52)))))) (q (q (q (q (q (w 0x6341544ca584de 0x31ac2e54ced85ba 0x23343348cec98d7 0x9bc16e8ca511b6) (w 0x26843f94ced8676 0xdf61be8d0a9a1b 0x7d26a2cc2f0856 0x40c04b8f1706fa)) (q (w 0x24bc1becbe908ae 0xcfc1b589089b17 0x24263398d0f06d7 0x343e309820f0c99) (w 0x374641983130ff1 0x1e12702c4631a1d 0x1a746c98cd11a16 0x33463398d13125e))) (q (q (w 0x115c21586311c99 0x3c5c3188bd69a27 0x185c2154bd799a2 0x1a741c28d928c2f) (w 0x381e63a84d299a3 0x1bba662ccc50591 0xd6c3a48b6b00b2 0x386c1f0807b03fe)) (q (w 0x3a245ef898f03ba 0x2e9c0bf82770356 0x1f6c1c387f30fd6 0x5941a0859280b3) (w 0x333270cc5431c13 0x1f2c4bd850908fe 0xb6c540890f0bf2 0x1f6c3438df10fbe)))) (q (q (q (w 0x1662f88ba700b2 0x1fca284cab510cd 0x38342d6490f97ae 0x1a2c2e28bce9503) (w 0x236a2e2c33b05be 0x312c2678d1b0cd2 0xb7c2e28eeb15f6 0x17163f085f10676)) (q (w 0x20544408bdf1105 0x199c27248db904e 0xeb43d644e58a16 0x1eb6333860109b2) (w 0xc0c5e7c6c10d8a 0x139665880c109ca 0x1af2666c5351e5d 0x3afc33386571b56))) (q (q (w 0x142e0bf85350a16 0xc0c66e87ad0d81 0x14d465880c10a16 0x14d41ce8f2e8a17) (w 0x136406081fc8f5b 0x11be237864c9a37 0x13626d5c48d0e86 0x36aa0cdc5cb0336)) (q (w 0xe7c3be45cb82da 0x312c3c145cb8b96 0x37a23c1c32f1592 0x38144bc4de9925e) (w 0x3816318867d1932 0x2a4a721c50b0fd5 0x19e42ff4e4d8ac6 0x14d45718be70a0a))))) (q (q (q (q (w 0x101629a84049d17 0x1df2749c57f012d 0x246434f842b02da 0x3c4e1f5877c9dd7) (w 0x199c19d8ae51769 0x18447754ae59232 0x2ed629a833b19ba 0x1ac629a86b10fe5)) (q (w 0x1fcc3ef8dd5163d 0x10d26eac5351c1a 0x12dc2b184d9164e 0x3a2c3d585050856) (w 0xb9c6bb892f0a6a 0x1eae0e987c6886b 0x2ad2585cac91615 0x29ce1ef84e914e6))) (q (q (w 0x342a593c4af1131 0x17bc3424e8b86ee 0x2c2d4828f0ce2 0x13641d683d50b76) (w 0x1804181829b0182 0x1a7c25b86bd0d82 0xa3e0f98535084e 0x10ac30884990c99)) (q (w 0xa3e13785fd051e 0x16a63f68e030fc5 0xa3c30f862f0bfa 0x14d458584dd04ee) (w 0x1f743f582b30d8e 0x22ea147c70b0fbe 0x7d2342c7a1134e 0x158c6a882fd012e)))) (q (q (q (w 0x23442d7842b096e 0x354629a87f3125e 0x18c42b68cd10dc1 0x3c5629a8eeb8fe6) (w 0x19b629a8ceb0cd9 0x1b0417e86130695 0x1a7c25b85250d7a 0x187c76042fd8a6a)) (q (w 0x36ec51a4ec18a96 0x52c05e81129b77 0xfe42f140bd829a 0x16720e3c63b038e) (w 0x2d407143f9890e 0x1414249859c8c77 0x3cbe1698f309e43 0x3cce33b82db0d15))) (q (q (w 0x1b0430886670cd9 0x14d43d68f3999ba 0x31d43338d748f5b 0xa8c0708cdd0d82) (w 0x170c15982e29e77 0x19046bb4f41870e 0x22ec4f18c9e8c83 0x388421548bb8a6a)) (q (w 0x1e8429a86110c8e 0x83c31f864c93c7 0x19b41a584250876 0x4a433386a11cc6) (w 0x22ec4f18cdd0d7a 0xe1c29a8ccd0c82 0x18045ca420f8b56 0xe1c10782e28877))))))) (q (q (q (q (q (q (w 0x83e28385eb0b86 0x17ac107850b1031 0x18fe4bd81e0841f 0x1a1445dc48d1c41) (w 0x14d479d46858a6a 0x185c6aa8d7493c7 0x2d8a30bc5351b8a 0x3afc5ca83b11d36)) (q (w 0x327e2d5817f1326 0x2e7258fce0d163d 0x29860d583df14c2 0x1d325cec48d0f05) (w 0x355637a8ccd86b6 0x22641178b991bd9 0x2dcc3778e03156a 0xa7c32c80ad0036))) (q (q (w 0x17fa5b9c3031d7e 0x21425ccc6870b9a 0x24bc34e8b991b42 0x3a4c6d84d759342) (w 0x2dcc4784d779a16 0x264c5ca84330c02 0x1b1c6f8817f1dae 0x35ec7014b738b56)) (q (w 0x150c4034d7b8706 0x3afc18183130d82 0x3c5c6684db19032 0x36c45498db70afe) (w 0x36844444ded8d3a 0x24bc34e82771bda 0x10ac70288f09b43 0x382c2de84b70c02)))) (q (q (q (w 0x20fc0bf82750cae 0x1a742d888191b62 0x32646e84819925e 0x23c436086130a86) (w 0x1bd264cc69d0606 0x9ec00d8bfd0dc6 0x1ee414f865904f2 0x2032371c17f1d7e)) (q (w 0x32641c886e31e3e 0x20646db862b069e 0x35d45cc8da11342 0x18e40ab88049033) (w 0x2204444883d1e56 0x35d45cc8da11032 0x37e44fd88508c73 0x115c60548199046))) (q (q (w 0x211c40788191066 0x2684497884f1046 0x153459348198c72 0x1dac31487b50eb6) (w 0x6bc3fa81571736 0x202c55a8e0303c6 0x36d2408c5ab1022 0x187c5ccc6e1012e)) (q (w 0x37e4581882508ae 0x24bc34e86c71022 0x25c2968d449023 0x1a7441584570206) (w 0x32665ee8c0b925e 0xdf441448119022 0x20821bec92f1022 0x2e62408c8251af6))))) (q (q (q (q (w 0xc0222bc69d08ae 0x10ac41a828906f6 0x18c47018c2f1302 0x1a7422b861f0c66) (w 0x1fa41be892f1022 0x18e464c88190c72 0x1e8455d842a8603 0x19f45f4850d126e)) (q (w 0xdf4180883d1052 0x24bc31c87e91032 0x229a180c68709ba 0x32dc45688990572) (w 0x12bc3108c9e86f7 0xdf644c8e030cb2 0x1a9c3f985530fc6 0x443f646398fb6))) (q (q (w 0x327a31cc6390522 0xee42ab84231142 0x264c76b837d0866 0x1f4225888311b6) (w 0x21742728f17110e 0xc043538639102a 0x2f3a1bec7eb0522 0xc0c18988090a86)) (q (w 0x207c6f28ebf0182 0x1c040d944e584ee 0x1b8c4ba41b38cb2 0x215a31cc1570626) (w 0x37e43f147019a1a 0x2066008882a9023 0x20a60f78261003d 0x1b1433380e11c0d)))) (q (q (q (w 0x217619d891915ca 0x21c3268613003d 0x10ac3e5862d04e6 0x11fc0a887ed110f) (w 0x14fc2c2858908ea 0x1e840f1855310ba 0x137440c850d0fc2 0x1c043ed88110d0e)) (q (w 0x20463f1837d0602 0x54440cc2031471 0x20443ee87e10b12 0xc041be87010aa6) (w 0x1e9472a48118fd2 0x280a450cc0710bb 0x78c3f988db9d62 0xc041be88110fba))) (q (q (w 0x1d1402d8ed28603 0x8bc31387b50dd6 0x229c36b80b71cbe 0x148c1ab821301d6) (w 0x30721becbb91bf2 0xc043f4452380ba 0x268442843018fd6 0x2b9634e8a931023)) (q (w 0x22fc181860107f9 0xff634e817f0d82 0x1fcc5b985ed1021 0x1c044d088229023) (w 0x20463ed881116e7 0x2044380cd8b0e01 0x3046e748118602 0x38e25ccccb10d7a)))))) (q (q (q (q (q (w 0x1f2c5b6827316b6 0x32043ec847502aa 0x2e5430084330b0a 0x443f685ab1326) (w 0x5fc14886c71c32 0x1f8420185530b12 0x6ac1a780b696b7 0x221c3e587ed1832)) (q (w 0x11d40a887d902aa 0x164c296853f0b0a 0x5443ee81e30676 0x2d6c3f085531406) (w 0x37c3ec48878fb6 0x20643ee4bcf8fba 0x1f6c5ad8a0302a2 0xc0440887e1110e))) (q (q (w 0x1f6a408c7e90fd6 0x13962728da11bd6 0x203640f8de91019 0x20664048b790ff1) (w 0x20621fec3fd0fe5 0x150c78b88090afe 0x203431c83fd1033 0x36d21fec81109ca)) (q (w 0x139634e8d0b1d26 0x202e40f8d8b1015 0x1ed45818c1b0c51 0x10ac30f8788910f) (w 0x33444158d0b1606 0x1e26418892f17ba 0x2c0c60d8c650b75 0x302c2d58ed70356)))) (q (q (q (w 0xd9c1a783551b6e 0x22fc46886010606 0x202c3f9878903c6 0xd3c0d58e9886cf) (w 0x55c685882b0b12 0x20c43fb842b17ba 0x20ae2728f168f13 0xd5423e875d10b9)) (q (w 0x138424582c10fae 0x2c0c559861f07b2 0x152c22581570356 0x17b444a447d8a9a) (w 0x16242c6847d0917 0x20ac404842b02ae 0x150c296853f0f12 0x2de21b3c80b06ce))) (q (q (w 0x11f64108e050f0a 0x74c555861f08ad 0xd3c6db8c0b172a 0x22fc3008393072e) (w 0x1a74360847d0606 0x11f40f18eb1125e 0x115e497869d0d82 0x2de441084e50855)) (q (w 0x20640ab85890a96 0x115e49784570a5a 0x1e9223ec1d31555 0x94c78083971df6) (w 0x1e160ab875d16da 0x1e1421784310b75 0x15442a6848b0b56 0x20240ab85890b1a))))) (q (q (q (q (w 0x203422b883103c6 0xc0420183fd06ce 0x11543dd43679022 0xaec4b485d5045e) (w 0x3ac45386d713e6 0x3ae2a98da306ae 0xfa1fec38f0dc5 0x4ec4f944579eea)) (q (w 0x78401b84571cb6 0x18e42c483fd133a 0x154c6f887db02fe 0x1f7201bc40301d6) (w 0x55c3ec80eb83c6 0xc041b380371406 0xde3f487eb1022 0xd4c367847d0f8d))) (q (q (w 0x4ee2d583970726 0x219c3c183df15fd 0x22541d683c71b8a 0xcfc19d85e50336) (w 0x241433286670d3e 0x1a9c46b88d51942 0x1b7a180c60d0b66 0x5dc1a78fb10cbe)) (q (w 0x9dc57282991cfe 0x133430688f10606 0x152c34e8a9315b2 0xd9c4d0872c86cf) (w 0x3abc42843678a96 0x3ec432f836b108e 0xc0c13b829902ee 0x10ac70288330be6)))) (q (q (q (w 0x179456c84cd1342 0x14b430688f106ce 0x2dcc18087f30a7e 0xd6c71e43018e02) (w 0xd9e13b83e10426 0x118c2c581510179 0x340c3c1847508ce 0x32dc5f788ac817b)) (q (w 0x2f44198851108e 0x17941e38dc506ce 0x19743068e5d1a36 0xc0c34f86a10cce) (w 0x1a3436a834f120a 0x2f618085531942 0x193441287c915fd 0x66c62585f3075a))) (q (q (w 0x183419d833f0bca 0x1a843338665120a 0x187c05e87e11942 0x154c650868d0da2) (w 0x1e0c78b40bd8602 0x187c6cb864c86cf 0xd9c545868d0da2 0x7a1b3c5530c1a)) (q (w 0x1f8210dc0a30436 0x2f42c2847506ce 0xdc3ed83010aa6 0x11d4122864c817b) (w 0x1f2a180c58b072e 0x9843e543678922 0x343c326834b0f36 0x187c180815906ce))))))))) (q (q (q (q (q (q (q (q (w 0x37143f985530da2 0x23541c382911a36 0x1a8434686670c1a 0x24141818ca10d3e) (w 0x2b5c15384d88697 0x9141298bc4854f 0xa9c6e28635072e 0x20c458f8f3f02ae)) (q (w 0x18342d986a7103a 0x328434f866711aa 0x19321b3c9050606 0xd2c3ee43c79bb6) (w 0x187c758830087fb 0xff40f185530da2 0x1a34181834b06ce 0xc063068ca1120a))) (q (q (w 0x1fd40ab8da51a15 0xd2e2a1881f1e2e 0x193421586310fe5 0xe5c2c6824508ea) (w 0x3a0c68543678606 0x202478b88071032 0x55c1b343fd8a86 0xc0c2f2834b07fa)) (q (w 0xc0429f852d0c1a 0xd2c47887f28697 0x3ac42c4434b8c1a 0x150c46d834a86cf) (w 0xd3c232434b8602 0x18c41cb8393048a 0xc0c30688310856 0x115e31a898087fb)))) (q (q (q (w 0xe5c12289b50c99 0xff4215845708c7 0xc0c29f852d0c1a 0x1fda1fec3010696) (w 0x150c0ab88091056 0x11ec2f9886688af 0x16242c6854d120e 0x18d42318317060e)) (q (w 0x112c0ca81f50446 0x2024215883118d6 0x309c47886650cd2 0x183422b83fd1516) (w 0xc0429f852d0a86 0x98410d43fd8696 0x1f544c0808d0922 0x55c0ac87f71e2e))) (q (q (w 0x150c3538a0302a2 0x20a40fa408d8a7e 0x31ac2488087032a 0x5643fb8f170faa) (w 0x19a4501815102ae 0x2345458c270cca 0x150c29f834b07fa 0x183435380bd0602)) (q (w 0x7d201bc7e9006e 0x6dc0ed408d84c2 0x5543e540bd83c2 0x7246c341b78fb2) (w 0xc060d58ba28437 0x380a1a5c34f15d5 0x150c60043fd8c3e 0x2d1c56d813288af))))) (q (q (q (q (w 0x3afc3e287b888c7 0x214414446582fe 0x122e2c1803688fb 0xc5e18b824d072d) (w 0x255a266c7370da1 0xbec51841b5836a 0xa6400c80d7022a 0x16bc360830312ae)) (q (w 0x1a7413b82911be2 0xc4c06489568b17 0x197e0748ef68c73 0x2ad43ad822f1905) (w 0x5c1e146e39c06 0x2eaa380c411081a 0x17c37f86eb0962 0x3be42068411002e))) (q (q (w 0x19942f1405f87be 0x1cb64d087e08dff 0xd440fc8ef912fd 0xa643f680c306aa) (w 0x18e418989570726 0x18e613b815712ea 0x162a39bc54b1d19 0x150c3f68ef9070e)) (q (w 0xa4403e86390fb2 0x9dc0da458b8e5a 0x1cdc109858a836b 0x1f431c87d90a86) (w 0x28aa2c5c72d0522 0x152c497810309ca 0x13962c587dd0b12 0x55c3ee84570fb1)))) (q (q (q (w 0x115e396858b09ca 0xa52272cced0fb9 0xa4400887ed06f6 0x115c3f985530916) (w 0x463f0848b09ca 0x138c2ea85ef0fd9 0xd5c05b88a70dae 0x115c24587f30aa6)) (q (w 0x285c3f040118022 0x28ea14ac0110fbe 0x23943f0829502a2 0x443ef848b03a2) (w 0x10ac2bb8af8852b 0x16bc6f38e0505f6 0xbee33e892f11a2 0xdee1c380110fbe))) (q (q (w 0x24d40de89150f4d 0x115e4e682d5058e 0xb5422b82f70e39 0x443914457939a) (w 0x13962c485530fe6 0xa6c14c8019007d 0x1f642a1837a807f 0xdee14a84e502ae)) (q (w 0xf9c01fc38b007d 0xf9e45b84e9129a 0x19544538b8d007d 0x138a01fc3e70cb2) (w 0xdec3f9803f0d36 0x37c403e87dd0fda 0x13940ab80110916 0xb5420b403f852a)))))) (q (q (q (q (q (w 0x154c17d87f286f7 0x1f642a1837b007e 0xa541c384e502ae 0x46008848b0fbe) (w 0x1f6c3f5850b0fb9 0xa565da87e0807f 0x20ec4408deb104d 0x1faa17dc883102a)) (q (w 0x1f7c1bdc7ed1bf2 0x1f821f3c7e30fb6 0x14d46eb848b82da 0xbea1f3c3e7006e) (w 0x1ac217dc011007e 0x2bec18187df1a3a 0x14d46eb815105ce 0x17fc1f382fb070e))) (q (q (w 0x1f6a17dc0370d0e 0x1f743f187ed14c2 0x1af43338cd9080a 0xdc29a82fb0c1a) (w 0x172c6e2819a87cf 0xf9c419833f09cb 0x199c34f866519ba 0x14d417d860d0d7a)) (q (w 0xcec3f043e7806e 0xbec3068cdd07ce 0x351c2d143e7806e 0x9142a58dab0a17) (w 0xe4c0a88d1511ea 0x1a3466e830306ae 0x14d430686bd0d3e 0xdc17d84050fbe)))) (q (q (q (w 0x12c4376403787ce 0xa6217dc899115a 0x19542588b8d1e86 0xf9e44c88ad0cb2) (w 0x12141e182531d59 0x1d6c3c687950eee 0x155c2078411085e 0x443f443c38ab2)) (q (w 0x199c34f84e4890b 0x2414650833f0cca 0x14d401f87e10c1a 0x13962428295090a) (w 0x25ea01fc03f0909 0xf0c6e2874302d6 0xf9c68d83df0a96 0x37c43ee87e30fda))) (q (q (w 0x241418185b30022 0x14d4650869f0cce 0x85610a819a8787 0xfc20283c30fb5) (w 0x139424280370566 0x155c3b8813a807f 0xc1c3d5413b8a96 0x1b3c09d8771072a)) (q (w 0x3b0c17d854b0aae 0x16a455a82230c42 0x1f6458f85ab1dae 0x1f8c3f687eb1baa) (w 0x78c27285350566 0x1f6c2428037007e 0x18d411b864c8277 0x330458f85ad1d0e))))) (q (q (q (q (w 0xf446e2848d1c1a 0x3284333869f054e 0xfc09d860d120a 0xde2428535006e) (w 0xfe282853511dd 0x127c01f88bb1ce1 0x14d401b803f8a0a 0x12dc4f24037890a)) (q (w 0xa9e07b82d08277 0x24bc1bb8f650dc1 0xbee29a8eeb0fe6 0x1a1c17d8f13051d) (w 0x187c03885350022 0x1fac3f087e31c06 0x1c60b68dd68023 0x14d401b87e10022))) (q (q (w 0x14d401f4011890a 0x380c36788ac851f 0x1b2426f865a85f7 0xf0e2d58e031d3e) (w 0xf0a1f3cb1d1519 0xade55a83e7056e 0x1d2437a865f18fd 0x3542202c35101da)) (q (w 0xfc3f144e59e2a 0xd5c47c83c3007f 0x1fac29a827709ca 0xd5c15b803e8787) (w 0x14d41e187dd0d62 0xfe00884850fd6 0x2ef444c81b30fb9 0xd4c17d86cf08ae)))) (q (q (q (w 0x2ad43ef81d1069e 0x23a417e41b38c46 0xbee3be850a856f 0x5440b38f270725) (w 0xe1c14882b705f6 0x2a0422b42b78a6a 0x6ce0d98e0285f7 0x6cc74f854b056d)) (q (w 0xbec3ee828f0fc6 0x13943f587df0a6a 0xfc2428011006e 0x28d415c85dc8023) (w 0x6ce3278e00807f 0x1fb400885f5006d 0x121201bc07d0023 0x1dc214ac037052a))) (q (q (w 0x1f8c3ec837d0a96 0xd5c1c987db0fd6 0x2bec18187f3056f 0x1a1c159843505ce) (w 0xdc24281e30a6a 0x121217dc295070e 0x4d42d142fd9baa 0xd3c16882430286)) (q (w 0x54c23e87ca826b 0x192409a839302a2 0x4d63ec86110c8e 0xf641d680931c1d) (w 0x87c2f184d90a96 0x1a0429a86650cce 0x50e3f181c50c5e 0x1af436083030269))))))) (q (q (q (q (q (q (w 0x1a040f187db0286 0x440e2862f0506 0xdc2428535163e 0xa5417d82fd0fbe) (w 0x1ac42424143806e 0xb9c57d8303056e 0x78c29a86870566 0xa541c38037090a)) (q (w 0x29741a586bc843f 0xc0c15181350436 0x18bc0e482830d02 0x71c2154135963e) (w 0x1b14784869f0c22 0x3c58f81350d82 0x87c17e87df0d02 0x50c06c80e1052a))) (q (q (w 0xdc29a801103c6 0xa3c2424037890a 0x7241534037806e 0x50e0f98b1e826b) (w 0xde01b85ef0021 0x4206bc0ab01ad 0x2242008c0370bca 0x218c445881b1bf2)) (q (w 0x12bc5b340378022 0x55c4c3844b072e 0x16602c87e0838f 0x78e3ed837b0fc5) (w 0x4442988fd1081 0x1fba0f1c1e317ae 0x78c02c81f38022 0xda02cc7dd0fd2)))) (q (q (q (w 0x14243f5403797ae 0x1f6c3f681ab12e6 0xde02c80370fd2 0x2f5c0088de91081) (w 0x2da412a4037806e 0x10ac18981c683c7 0x150c296853f0fb2 0x18041d683b11732)) (q (w 0x16ac0bf8b950b7e 0x1fb435387eb0fe6 0x16401b87e90fb6 0x203a01bc7dd0fc6) (w 0x141c2e1820f0f5a 0x390c008881b102e 0x3d044ae4059806e 0x141c2e187ad1046))) (q (q (w 0x4401b8059105a 0xa0c33b8a72806f 0x154c4b9895d0fbe 0x17143f487eb121e) (w 0xdc14887db03e6 0x1a1202cc7e30fda 0x7cc28385c313c6 0x17ac01bc059006e)) (q (w 0xd6c36a405983e6 0x13fc27641c78d2e 0x384551420f8ad2 0x87e552851c8437) (w 0x90e25a84f909d9 0x1932147c1591441 0xe74564839f047e 0xa5630886c51cba))))) (q (q (q (q (w 0xb2a153c0fb143d 0x129c27b42b781f6 0xbf64b284c685f7 0x3b6a1a5c01503b5) (w 0x113c59a437b8346 0x6bc555437d9902 0x29a45328abe873f 0xed45d443c394b2)) (q (w 0x14a432386bc886b 0x115e294859d0d3e 0x37c423ec0110fc9 0x139623e87e6890b) (w 0x115c27284f90fc9 0x8f474782e889cb 0xdfc16882cb0372 0x142e02782d08a13))) (q (q (w 0x344228ec33f1951 0x35c22c5c08504ce 0x5342c5808f1ab2 0x10a4088836f01f6) (w 0x158429485a3127e 0x158c240408f82da 0x158e2e187e48223 0x1f9a272c56509c9)) (q (w 0x328401b408f811e 0x28ec16d88710a0a 0x246403e8df102da 0x744047869f0a52) (w 0x206a2c5c16d1e0e 0x24440945a38122 0x19dc16d868b0a0e 0x37c40b6858b0b46)))) (q (q (q (w 0x23c6f884e5011e 0x162e6f887e6811f 0x168e04882d31471 0x16a629a8dd7006d) (w 0x11f443882db1475 0x168c03e85a90b5f 0x18345ce45a98122 0x32842d48e111516)) (q (w 0x290c1d245a98b52 0x2eb4169833b032a 0xe6c6d58dc48b8b 0x2b2435b8a750336) (w 0x1974048808f067e 0x14d42e286690cca 0x1f9429a89050cce 0x374c49e419b8b52))) (q (q (w 0x16bc29a80370a0a 0x16a40cd85a300fa 0x366201bc16d0122 0x1f61698bad0676) (w 0x21a4048ce5701c9 0x3cc461985350b22 0xb4c03e85a31cde 0x146463a419b806e)) (q (w 0x7343f28e2f19ba 0x3dcc16681ef067e 0x34005868301ea 0xe6e01b87e70516) (w 0x2b1a2c8c3ed09d9 0x12d427c8e6501c6 0x1f9429a82390fce 0x66e0cd80370736)))))) (q (q (q (q (q (w 0xfc462a8a4b001d 0x13e473287ad1a6e 0x8e63f3808f096a 0x1f921cdc5670e85) (w 0x66e01b819b0472 0xfe211cc39d0d89 0xb6c51b439d8ace 0x159c72b8d5287f3)) (q (w 0x12d427c8e650c2e 0x1f9404787e70d06 0xde38580370336 0x19320cdcef10da5) (w 0x162c01b45a388d6 0x159c27f85908b53 0xb4c61980908b23 0x16a438580370982))) (q (q (w 0x1f6c73b87ea8123 0x159c04887dd08b6 0x14f42d4870b006e 0x24604785390856) (w 0x1f6c3f58cb10fb9 0x3cbc01b845b0b5f 0x16ba2e2c70b0122 0x16be38580911e5e)) (q (w 0x4cc223839b0855 0x3bbc0b985af0182 0x23c04885c50682 0x3ec5d940918b52) (w 0x18640b985a91486 0x2b221cdc3411dde 0x5245d988cb0a12 0x15ac0b6836f01f6)))) (q (q (q (w 0xfe4341808f0736 0xe6e048807d0b52 0xfe6048807d0fb9 0x2522223c31d0311) (w 0x6940ef82290bb2 0xa6c3ae80571e1a 0x196432a84ab15e2 0x5f426584c7075e)) (q (w 0x10ac3ec844b137a 0x116c1fc87db0fc6 0x1f41cd85390a7a 0xdc385808f0122) (w 0x13fc2b38c9480fb 0x299c24982948123 0x1f427f86830a72 0x1b6435f41a58b52))) (q (q (w 0x116c3ee87330d76 0x395c29e866701ca 0xe7424385910122 0x1f6c0d2842b0ace) (w 0x16a4341807d09fe 0x23c01b84c10e16 0x1f633585e2806f 0x10aa047c67b12f1)) (q (w 0x158422b40e588c2 0x83e33d820e834b 0xa562b5816d19cd 0x4ea1cdc65d1601) (w 0x13ac200413b8a5e 0xfe61268c6e873b 0x100633d856915f1 0x13c222bc31f1ca5))))) (q (q (q (q (w 0x1974333868d1936 0x13ae10081da890f 0x3a9a125c24b16d9 0x246a284c9e1170e) (w 0x2dfc1ca459181be 0x20e46f888368b53 0x17161a78e9e8b5f 0x331a2e5c3151d7d)) (q (w 0x331204bc571012e 0x4443545ef86de 0x1e043a4462f9be2 0x2543a2463987d2) (w 0x191e1f48af10efe 0x5ec5ca81ff03b5 0xafc13e87448c93 0x191c3148b8d0f6a))) (q (q (w 0x22c41074647800e 0xc544c2465f8ad2 0x1a1646c855a8cd7 0x31e234dc569011d) (w 0x6c75046b19902 0x1aee34e8a8a8d6f 0x9dc06380cf1619 0x1b5e22989068d93)) (q (w 0x19ec23684711b7d 0x31c7824471829a 0x1c2e1f186ee8db3 0x1c8e0d883e30bb9) (w 0x1cb606384ad098d 0x13da39bc3031411 0x199c318877187fe 0x1dfe33d86df0dc2)))) (q (q (q (w 0x131a3c0c46107fd 0x15a450f478393be 0x1e2621c85a08f0b 0x16423cac5270b41) (w 0xdbc16845918a6e 0x2a723cdc68301f6 0x13f426b47a781f6 0x1eb603b812a8f57)) (q (w 0x349a3ddc507128d 0x194427347c58ac2 0x1f1e328898a89cf 0xb4c55b804b1509) (w 0x1f1c35547c98506 0x16ac77d8c708f8f 0x1f5e032825c8fab 0x135a3fac9631d7d))) (q (q (w 0xbc79147f79bfe 0x29c233809c9017 0x203625a87aa88cf 0x12d4017802b0f55) (w 0x203e4cf8f728f57 0x291a2afc55f0b09 0x34ba408c67f07ea 0x7fc1cb48138a66)) (q (w 0xc341bd48158412 0x16242278482902f 0x14142cf44838b1a 0x206652d8c4a8b3f) (w 0x35ba40dc31b1a95 0x15d46e2481d8ac2 0x208629784d4903f 0x13522cfc5370b3d)))))))) (q (q (q (q (q (q (q (w 0x1632411c4b901b2 0x30e43a6482597e2 0x10a42a4482787e6 0x187c6844549884a) (w 0x15d462a84f29053 0x3ec25a8d3716ee 0x20ae24e8c6289e7 0x38a416cb5518bd)) (q (w 0x31d468148318012 0x12d42a184d319d6 0x5bc53b484189fa 0xa9e34182a682df) (w 0x338242ec1690751 0x9f41bd486787f6 0x22de2be833c9123 0x75e1ad835d03ad))) (q (q (w 0x294a45dc3d915d9 0x26cc0b28a6904be 0x97c5648d96917f 0x235e083812a9197) (w 0x2e427885210ce1 0x356c1ff40b9816a 0x55c5e045219912 0x3ec34184f691b3)) (q (w 0x75e1ab81d691b7 0x19d427e84b509d9 0x23be5c68c7e91d3 0x23c633d8c311575) (w 0x23a250c4a11a49 0x13222bcc6310af2 0xede0c583b70032 0x1b5247ac3af0989)))) (q (q (q (w 0x115420644cd899a 0x23f62aa84770da2 0x16123d3c1630f4d 0x3182487c55508ee) (w 0x256c17686ab0ebe 0x304a3afc68f113e 0xfec68049158cf6 0x34ac4b58d189237)) (q (w 0x246e07c891a926b 0x1622086c10d160d 0x3bec3694827904e 0x20c60068830927b) (w 0xb6269802d0a49 0xe524a6c52f13f9 0x43c583496383f6 0x28a145c28b021f))) (q (q (w 0x20c0514965893a 0x22de33d88b68147 0x241a4b5c3d1177d 0x9044bc497f902a) (w 0x261e34e86df1b26 0x13f467589351885 0xd5c7804935896a 0x268672084d4933f)) (q (w 0xf4e014844107a5 0x1f5a1bec44d06f9 0x5c1df4497892e 0xefe25f851e802f) (w 0xaba018c0db0061 0x1b0a25fc195068a 0x1a0409a451f8a7e 0x26ce0ca8d94826b))))) (q (q (q (q (w 0x1f924f1c0fd14ad 0x6547bf49e58b16 0x219450e87fc93fb 0xed44ca485990b2) (w 0x1a6625586989407 0x149c50bc5330855 0x206e129881a943b 0x1acc1138431120d)) (q (w 0x33945c383970726 0x1d6617687589443 0x109e21284270b01 0x33e21b6c65906d9) (w 0x19ec3c2417182e2 0x26dc1d9878e8b03 0x188c52f874d0dea 0xe440ff86ac8767))) (q (q (w 0x39f417847858632 0x155c1d984df04fa 0xf7c44f8b0f07ce 0x12bc1d943e79df2) (w 0xd6c36782131132 0xece1ef8ef907ce 0x114430483b90819 0x10c46dc43e78eba)) (q (w 0x20437744df936e 0x12c448383e708a2 0x318427484e3095e 0x1d3c3a48e3f0f66) (w 0x8cc63040818e9a 0xe72257c89f07cf 0xb7c51b439d809a 0xa9e2b582a689c7)))) (q (q (q (w 0x35ca086c28d0219 0x14cc790428d82d6 0x44635181108f1f 0x11c23e2c4bb0f89) (w 0x58c54e44718afe 0x16a61aa85a89463 0x942231c0df08c5 0x1a8c726424b8496)) (q (w 0x28d62958d2284a3 0x373251cc93715a1 0x19f451c4a47926e 0x295e7af865a9473) (w 0xc7c75d82051309 0x296e0f78aa094b3 0x297644089931105 0x21e4436cdf110d9))) (q (q (w 0x3407a877094c3 0x3403647718d06 0x2e040ed4a658016 0x8cc2288bf894cf) (w 0x227c630858514be 0x183456a8a8a94e7 0x125e03c849694ef 0x29b2540c1531a41)) (q (w 0x315a3c4c56b0f12 0x159c5704a9d894a 0x13b424983fe9543 0x1974212859d1a7e) (w 0x1d0c21544938cce 0x2a962298b8e9547 0x1146228844f18c1 0x177255dc0fd1ae1)))))) (q (q (q (q (q (w 0x1e52119c22b0466 0x10e42d247958aca 0x14dc67b45a18b42 0x22ae0d588aa957f) (w 0x1496084852b0a49 0x1b7a202cc7d0809 0x240a563c6a30aee 0x3a7a56bc9850c96)) (q (w 0x2b661ef85531972 0x131c25584ad0e25 0xa0c4a74adb8996 0x2b962a18bd4929f) (w 0x108c6c487211c69 0x2bb632c84ab095a 0x2bc63028e9b1d75 0x16244ad81190ebd))) (q (q (w 0x12ba08cc5531e16 0xddc5dd475f8aa6 0x2bfe76c87bc95f3 0x331a580c3cd09b5) (w 0x9ac046423f847e 0x2c1e6208c0e811b 0x316a58ec4770b19 0x2cd63d984230c12)) (q (w 0x1aba5aac8151d75 0x1d6634789b70eb2 0x266a507c077141d 0x1b924cdc1f5135e) (w 0x8822f0c4f70bc2 0x15f45bb4b5b87a6 0x108a5b3c67d01f6 0x28842c6437d86fa)))) (q (q (q (w 0x17725b4c31b1443 0xe545b9c2250452 0x19f447b4b798466 0x2dfe60b858491ef) (w 0x2a7a5c0c50f09dd 0x2cd254fc2730946 0x30e46304b8f8e9e 0xafc62885da9733)) (q (w 0x2e7632c84a70caa 0x2da25d5c3550de5 0x228c3694b6982ae 0x6ac45d8ea49147) (w 0x11b402448bb86ae 0xcec46588188093 0x241457d446d84de 0x299e0d18a669033))) (q (q (w 0x1f722b6c56d0e85 0x178c2ff4afb8656 0x10ac120874308d2 0x197434f89bf0ea6) (w 0x3c2458f81430c22 0x33746eb8919120a 0x50e480833b0a6a 0x82a120cdb710f5)) (q (w 0x3a6c0bd824f00de 0x30fc369406f8c0a 0xf82105c3570356 0x44436424f86da) (w 0xf862978a1a86db 0x1122234c1770441 0x1f72224c49d0c22 0x9fc448434d869a))))) (q (q (q (q (w 0x21ee675800e90db 0x132a31cc6391651 0x15f4417489182ba 0x26fe52f8bf8905f) (w 0x8d2292c5650a49 0x8b431181af1bfa 0x42c48b422d86ba 0x2d3a085c6a30ae6)) (q (w 0x10cc63d4235861a 0x1b9250dc5b90acb 0x8ac51446ff8dfe 0x28a613b88bd057e) (w 0x13ca47fc53311fd 0x15ec46d44f389f6 0x2eb616987dc963f 0x1f625d9c5691471))) (q (q (w 0x1c3f34bb58642 0xa545e2c7e51783 0x2f5c299807097af 0x2a6654c87dc97af) (w 0xb1a5eec505192d 0x2f725f7c0430082 0x2f765e2842b02da 0x2f145ee852700e1)) (q (w 0x292c40e8c5480e3 0x292e34184ff01ea 0x1c25eec56119e9 0x141447f4071852a) (w 0x30065bd87dc91ff 0x1c63f18bd700e1 0x1f725ebc9c10fb9 0x30bc3ee4c0b96ea)))) (q (q (q (w 0x30761a08c18982f 0xd7a475c2d911d5 0x81414f4c2f8ed2 0x2a22618c31f1d76) (w 0x59412f8c4b14a6 0x2dec09c8ab684bf 0x1f9a544c2d31522 0x1f9400389c19382)) (q (w 0x2dd63ee87d916ea 0x29ca5bdc5531381 0xc8c187811916fe 0x270408cc68f12b6) (w 0x1f745bd8b75070e 0x227c4cc895a9383 0x1fa44e087f09333 0x2a5c66d49c180e2))) (q (q (w 0x1d12539c3a3194a 0x18a43da875b0c0e 0x1a442ec85db08aa 0x1acc3578b510c9e) (w 0x2a2444b8809112a 0xcac5218223155a 0xc0c14182d30342 0x1fca195c3370672)) (q (w 0xcac14182d3150a 0x1f245398a848657 0x270419587f306e2 0xcae3ee828305a6) (w 0xcac19d846d1805 0x3a169c7dd05a6 0x18bc43b432b8042 0x115624287e68677))))))) (q (q (q (q (q (q (w 0x1d4a236c68309e5 0x1fb2242c16513f2 0x13ce3ed87eb17be 0x1f940bf845b1379) (w 0x11b414887db0fd6 0x23ac1698455090a 0x11563f185f306de 0x76a242c5ed09e5)) (q (w 0x3342328bb7035a 0x3afc14f843304f2 0x1f643f6817f0f72 0x17b424287db0fd6) (w 0xd0418186a70fc6 0xb4c22a8ac90446 0x1f8c2fe87e30be6 0x11963a28c2e88ab))) (q (q (w 0x692242c5771d29 0x5fc57744f38a02 0xb6e16d87e08c0f 0x3cca317c3190e9d) (w 0x15ac45748eb8a0e 0x1ffc6f88800915f 0x270667887d88fff 0x27e60bf83211be5)) (q (w 0x1fd2539c9dd0265 0x249c6754a89862a 0xa1c06c82ae955b 0x1a4032800e96eb) (w 0x2dee18a895680cb 0x134a2b7c54d0add 0x30825dbc4b509fa 0x249c5804aad955a)))) (q (q (q (w 0x34d43f04b018856 0x1b2601d86c89807 0xaea617c98d0855 0x1b2613b82bd0d92) (w 0xb02619c5250855 0x33ea61fc2bd10da 0xc5477f4c518c6e 0x25b428b82f898af)) (q (w 0x205a17cc45917f2 0x10c03e4517863e 0x205e57987dc80fb 0x2382579c0e71a2d) (w 0x12dc4104c5f82fe 0x315e1ab8c569043 0x52a632c307120d 0x1eb20a5c085070a))) (q (q (w 0x4140a58b0513ba 0x1dc582438581aa 0x36ba3d6c14b0256 0x202e59880e11016) (w 0x2cc6425831b1001 0x212a637c4590d09 0x1e22638c8491be2 0xebc6c44c7582da)) (q (w 0xc7c3a086ac98f3 0x2eae1a88baa8e83 0x3212524c6751491 0x30a43ee4c7b811a) (w 0x31fe19c87dc9853 0x1f72640c2df1521 0x371426942df85be 0x65419b82a89907))))) (q (q (q (q (w 0xa141b48a82992b 0x180c3c643398672 0x3246cf86ef1c96 0x1acc32886910186) (w 0xc846ce86af12ae 0x11345124a8384ee 0x28961908a830d5e 0x1b6c326868d0df5)) (q (w 0x25c64b887dc8df7 0x1ea264bcc4b16c1 0x199c26b47a98afe 0x326e479800e9933) (w 0xe92617c611185d 0x1f721d2c3a9140a 0x16e426548ed91da 0x11442aa8584940b))) (q (q (w 0x294642806c993f 0x2740228780994b 0x32a60248077140e 0x137c3578bf7136d) (w 0x2fde2aa854f0d1e 0x10aa5aacb551dc9 0x1cc5df83cd129a 0x1f724a6c163124e)) (q (w 0x37c3ee45918b22 0x250624c89409973 0x33463198d4d0db9 0x2822460c57d1181) (w 0x27c43ee4cd9862a 0x10a42b9852093e3 0xa1e14387dc8a43 0x241a676c6590e81)))) (q (q (q (w 0x37c5394cfb9e6e 0x29ce2b8859c81bf 0x25a2680c383158d 0x229e72788a70baa) (w 0xe5c64681f9040d 0x1f72103c311102a 0x64c3ee43438686 0x6360c687dc8327)) (q (w 0x1f72154c2a90fb9 0xb3c3ee42ad855a 0x205644e87dc859f 0x1f72155c2ab0fb9) (w 0xcdc3ee42d785ae 0xabe15787dc866f 0x1f72158c2b10fb9 0xa44071489d918a))) (q (q (w 0x36e06d87dc81c7 0x1f7206ac0d50fb9 0xa8c3ee40d981b2 0x38607087dc8547) (w 0x1f72152c2a50fb9 0x63c3ee42dd85ba 0xb5616a87dc831f 0x1f72141c2830fb9)) (q (w 0xcc43ee4285850a 0xcce19987dc8663 0x1f720c8c1910fb9 0x6643ee4195832a) (w 0xba614882e88333 0xb8a172c29105c9 0xa440cf42e38522 0xa8615087dc833f)))))) (q (q (q (q (w 0x1f721a3c3470fb9 0x24cc3ee4345868a 0x24ce4e787dc918b 0x1f724e7c9ef0fb9) (w 0x27743ee4997932e 0x274e4e987dc93bb 0x1f724f7cab70fb9 0x27ac3ee4a87950e)) (q (w 0x289e51387dc93d7 0x1f724c0c9810fb9 0x2cbc3ee4aa7954e 0x2c2658487dc956f) (w 0x1f723e0c7c10fb9 0x2fa43ee4b2f967a 0x2f565ea87dc967b 0x1f725afcb5f0fb9))) (q (q (w 0x31143ee4b47968e 0x308e61187dc97d3 0x1f7261acc350fb9 0x25543ee4c4598ce) (w 0x2b1656287dc92ab 0x1f72548ca910fb9 0x2fc3ee4b4b9696 0x27464e887dc817f)) (q (w 0x1f7248cc9190fb9 0x35943ee4c6799be 0x232646487dc99bf 0x1f724c4c9890fb9) (w 0x360c3ee4ab99572 0x105620a87dc9a1b 0x1f72687cd7f0fb9 0x27343ee49219242)))) (q (q (w 0x344673a87dc939b 0x1f7268cceb30fb9 0x3cd43ee4c5398a6 0x348e76f87dc9a37) (w 0x1f72554caa90fb9 0x2abc3ee42038406 0xbd617a87dc955f 0x116a081c1030fb9)) (w 0x1c243ee445b8522 0x16de2db87dc8e13 0x382c7050fb9 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(8,139102516093015),(11,11953868503918762827785),(15,515044718053547161499015979150),(22,5071152112789361040432389019574406),(24,59244043621148172366184581),(27,139103321989303),(31,4058747614811174461495),(36,126457260597391),(40,7305658333200229924999),(44,9335079439123485098071),(47,31133049948873632766033936),(48,653661659850430338636724617220),(50,110510717673609),(55,37782658546637556284629009),(56,123708011126856),(61,571987392802971689),(62,74357719596926305678991495),(64,21104030004183221446174349064369717292),(70,12483698833),(71,1148557009174118615),(72,1013428127551529120),(73,123709958094993),(74,441397847418920998),(75,5172623584952040883661242843414696),(81,7674638256168252833927),(91,572008833883758630),(92,609134811717862121814629720211),(94,88859811120687052333850660),(95,1121514519011074100),(106,86321663205428),(107,3099179117818564100100),(108,117107988783156),(109,86321663090740),(111,66498779207027205682208908),(112,117107988668468),(113,702643465285042229),(114,119860794851527),(117,139102516387892),(118,1819489987813892140),(128,495452588557656105),(129,1148557008100360244),(133,631415919036265033522105000068),(134,118210050556051),(135,986406527840714899),(136,1148541614736023735),(140,314474552489441283483764162589),(141,9408979013656820613174),(143,68726255263789),(144,59243416400319521383055493),(147,547235391754325861582085693575),(151,68007870329103000978653317),(154,1040435979809603719),(157,140202431127709),(159,8228238735114278961292),(161,76473708689112882337980576),(165,9408839372927153684625),(174,1639370194458026028),(175,13429792690594187280428),(176,68726725025845),(183,869298094524833937),(184,1013431976714281105),(194,454903698095767557),(195,10773132750418941878293),(198,95119098552372),(199,92919806599220),(200,125905424130100),(201,95118829854772),(202,125905692565556),(204,125905155432500),(205,572017632728301606),(207,1026913085091250229),(210,1139534415481471191),(217,554003234219024457),(218,25389656068923176257732614),(219,85771571437601),(227,69825297080375),(234,69827377356839),(235,38385719337267581029810204),(241,2140043014223769698320),(246,220455974060076),(249,139104865656919),(254,9335083946571133788180),(257,106115287662644),(259,562985691106353184),(261,4685968447310448222249),(263,9408852905719624179910),(265,51682885427219),(266,39216871107069651019518920144669016232),(269,8449568153646822473861),(270,1892424),(271,1148557005549920437),(278,572013781216280623),(281,56629546967087),(282,8389091381),(284,9335115471768325136545),(287,609138741132487128346504085672),(288,9408979005958091751510),(289,9076811516241478590662),(293,222853690697250034379781521457),(295,391853303446970375),(296,140203236532443),(299,835684),(302,7674566190327542120583),(303,990898032773144724),(307,106115355779217),(320,1819489987679658030),(321,12282388532),(322,12550823988),(323,12013690932),(325,986406528176259219),(326,1013423728363749521),(327,436884902009708561),(330,123709488177345),(336,103916265316404),(337,103916265185332),(338,101715899752500),(339,123709488275639),(340,846777896962129972),(341,846777896961998900),(342,828760198978109492),(343,846774597487591476),(344,846777896022474804),(347,9076766462650938220722),(354,1837528578062385196),(355,855785096552431766),(359,828757449729155124),(361,869295341517209652),(362,101717107875892),(363,136901614297140),(365,136901614297152),(366,106115288604724),(367,136902151184436),(368,101712879157288),(369,864792845495894069),(370,1116994424628641845),(372,1116998273120665653),(375,33539064520742),(376,563003834994483255),(377,68723503702052),(378,1148539963722612788),(379,855785096552456327),(380,20272978535754455203817894705942085676),(381,9076798001593164415059),(382,46733271146516),(384,495452587550908438),(395,292758717542432797),(403,4612176966316739493941),(404,37478951172067865758367772),(405,81923415285894),(406,106115221397649),(408,103916399468596),(409,139100906020916),(410,139100905914525),(411,106115557072948),(412,1126006022265544861),(413,1139533865389334624),(414,1148553159809441949),(417,103915459944500),(418,139100905906228),(419,139100905775156),(421,216195324652363781),(422,77078282130749906077515828),(434,4648863265240792809516),(435,85768417296449),(437,1148557009710751933),(438,1139536058171293783),(445,17531453724441157293981700),(446,15053007084392475664460),(450,77077212170040840950014097),(461,1130522268155822230),(462,1035947224730230935),(463,495452590638030895),(466,1139516821349007520),(469,1892452),(473,314474553005990649944881946668),(475,722987209224468274106188791845),(479,9076816019291618295955),(481,1013416031379955872),(482,118207634522244),(483,8781713125361339580448),(489,116561655931021),(493,9335043388883103547537),(496,8080633274370245238932),(499,572025878461538351),(501,12953329760),(503,1040453574143418569),(504,7969961829224622252167),(505,571992889958408224),(508,562985690569449504),(510,1076416942569087049),(512,1148557008301646014),(514,2089303610390326816050881071562756),(515,13503584172140067930182),(522,66498779337646440899985460),(523,1139527816062607517),(528,1384548),(529,224306412503116),(531,1144037465621446861),(538,486445391383535689),(541,130299040931876),(547,722987208338893936035987955716),(548,9335043405928150999180),(552,69827377635407),(554,1139516820878729288),(555,562979093835259945),(557,85767611654165),(558,38387453479846891496267846),(559,222852783928990245327164710916),(561,4624934147632545862865663305187485),(562,2361467000100808409132),(563,7637744768020833730696),(564,8707709976289488240677),(566,1139528917520556215),(567,1062972121566273712),(568,9408807865323961450646),(574,139096341798996),(576,1148555358832697527),(577,12396648908482947579920),(578,9408825870374608806038),(579,9261238420729274294334),(581,15100813376),(585,621515421257923492424256774349),(587,7564070381717485133959),(589,123709689569425),(592,1148541614534762641),(596,631425893412187144059192344604),(599,69827377741871),(607,9335083925129450070164),(614,13503588686185123004494),(623,572025877320769606),(625,1121520016703365301),(626,1139534415480692820),(627,67625804152854),(629,274745968568901670),(631,999917878962077846),(633,1139547610023682263),(634,1013428127551529110),(641,66498484090639526938181777),(644,309512213788584212968776409134),(645,74356280566225577106915463),(648,1148519072331612183),(650,6494042131851214160008),(651,309503447969474753250602401796),(652,1040449725718405270),(654,139102986444973),(655,9335178530960543686844),(656,77078097834465200302645448),(657,328798509677707281),(658,1126023616599310493),(664,9335178530960073785501),(674,1139548160047816861),(675,66498890031566697129222185),(676,1135030266232430748),(686,14315123785353289572356),(687,105785658232685275244003406),(689,1139547610023395412),(690,4021840607618468773892),(694,1148541614803247264),(695,53332421566486),(700,140204712845519),(704,1148541614467752086),(707,1031427681043259561),(709,1753173),(712,1013428127953821748),(713,1139531664957341856),(719,68010268667072701447536797),(720,1013431976446238880),(721,1062963875161890992),(724,292764215503224854),(726,12819292332),(727,117661972742198),(731,81922609283100),(737,1139547610023633080),(738,7047228249940882546761),(740,3689691127350883926025),(741,4612140917727437406249),(751,77078245480477032210555014),(752,42374213577181429352227435052864430230),(755,9335178518306226675765),(756,15503532132),(759,4989950662970815093378419910172745),(771,563009333827641385),(779,76473007712840831697854670),(782,9335178522163913654445),(786,140204511649982),(791,15089999637986056552494),(796,140212619958855378489330408779871489957894),(797,810733704968315012),(798,1148555360443424943),(799,900799093532860452),(800,1148557008301629623),(802,140204242903217),(803,772468305686160139475871241175595027048291459396039655428),(804,463926289976598566),(805,2250741493063529701382),(815,9408911458012673679558),(821,562985691240636452),(822,626466576952128180762808254664),(834,3542202753600629358668),(844,563001636575420442),(845,1148557009174143191),(856,463924642991120452),(859,255036504018761268568699232277),(861,140204712960188),(868,3173222820734921252885),(875,28715308972093318854197292),(876,1787975784867209222),(880,140203706269886),(881,311992023466418580665611681865),(883,213856219611140),(884,4827785482278566801817606686490711),(885,216055242866692),(886,243207025469734916),(887,218254266122244),(888,5704671252),(889,213858904293420),(890,222652312633348),(891,3318039),(892,224851335888900),(893,77078097870495646051860605),(895,631423777755140872551546732710),(896,97926681115946059326627910),(897,454896551404675113),(898,1040432130579152948),(899,572025874367619093),(900,824251650474475572),(901,14647178705423942434820),(903,3252501),(905,27203967239142594794635270),(906,3350805),(907,3186967),(909,3252503),(910,100615448477828),(911,139104060145843),(912,3350807),(913,495452588758982663),(914,292763115857379348),(915,3318043),(918,5704687635),(919,3318049),(921,1646692),(922,3252517),(923,103912237867028),(925,3350821),(926,454892702778236933),(927,3252519),(928,563017027187785773),(929,1013431976714690720),(930,216057927548972),(931,14646976032994075500562),(932,217707194990636),(933,67102135280663800793243798),(934,222105241501740),(935,224854020571180),(936,572024227247915055),(937,869299194305134752),(939,16643711061),(940,38388006747047917942849564),(941,216060075294796),(942,222657145061452),(943,572025878663061551),(945,37479061866046405432614940),(946,11342110805),(947,3350845),(949,53331481927712),(951,475426708082689692630238068884),(952,569519521387309359252769267859),(953,56825896815999337094086789),(954,3219781),(955,3252549),(956,53331213426705),(958,123709823770784),(959,631418941461494533986939224198),(960,1035942826683719814),(961,68725181480980),(962,563017027993190445),(964,1013428677844246688),(965,224307217989731),(966,217709342736460),(967,1013431976244912329),(968,779215654804922503),(969,3542180230654153293840),(970,1013430327178862752),(971,3318097),(972,819272),(973,968380035039117478),(974,1004359347591594057),(975,3318111),(976,1139531116745236680),(978,1819489987679600669),(979,8191322743263783526545),(980,9408771827179080302737),(981,1121514519010779269),(982,5172564151134810630853120736002193),(988,454900949786730537),(989,1148554809278374072),(991,18135842856281024290144260),(992,68915560921586090655162420),(993,9408668240540568223894),(994,9076811514592278274183),(995,563009333827903561),(996,1148524020133961863),(1002,463926291318824992),(1003,7674750846158937096327),(1018,563005482785480745),(1019,7969952822025300254868),(1023,117661972529180),(1029,8117540287062052610181),(1030,1121514519011033236),(1031,74356059178275094559817878),(1032,8523409190731657134287),(1033,1013428677710028960),(1034,9076653869361651695668),(1035,6936804489577269592116),(1036,9335043396581497151656),(1037,562985690300915729),(1038,9076811514592278274198),(1039,8449613206687674122437),(1040,986407079945412756),(1041,990910679572979859),(1042,563003285440143392),(1043,314466089233810109650285436960),(1044,140202833592431),(1045,923334141616988300),(1046,1040453574210543748),(1047,1148555360644817089),(1048,98966516703367),(1056,626472923923357118407934222493),(1058,1139542110183596189),(1068,76170148956014583069712434),(1070,869299194036617361),(1075,8523368657785120546951),(1078,2029371555881054167044),(1085,8117540287063797153926),(1091,118479379365666524575940649),(1096,13429720633001222963220),(1100,463922444504809545),(1101,238715522013962260),(1102,6936696433976699617332),(1103,69827377741886),(1104,14905261975772418277405),(1105,572017631520391230),(1106,68726725189700),(1107,38387195238944507204976679),(1108,9408812373322977894601),(1109,463909248217456662),(1110,463922444504735766),(1111,1139534415280136349),(1112,140203706269907),(1113,1892392),(1114,15101321420),(1115,140202162528413),(1116,1130524467246309524),(1117,549710667369639997507639894057),(1118,34088551882774),(1119,12953518237),(1120,140204243083436),(1121,9408852906269715611783),(1122,9334881264244320534580),(1123,7969952822025367224453),(1124,968391031362986036),(1125,139103590424753),(1126,12953575596),(1127,60480052568134),(1128,140204712886460),(1129,9408695258289840373905),(1130,140204712960220),(1131,6936818032816577216652),(1132,851233660249554973),(1133,999917328870719671),(1134,17114325164),(1135,1148519072331514006),(1136,55531042054180),(1137,1148519072331612310),(1138,101709120978984),(1139,1121520016703504534),(1140,1121518367436087494),(1141,1121520016569147575),(1142,101709120962600),(1143,463924641380319239),(1144,9408979014206107541697),(1145,999917878962102407),(1146,46734747738185),(1147,631416522429119541329473060934),(1148,571992890495377430),(1149,387322213545590788),(1150,4686022487208381456452),(1151,1013427027905683604),(1152,1139516820744904864),(1153,30240126828564),(1154,139103590645948),(1155,3320765255823988736044),(1156,1148557009912078527),(1157,136903694934200),(1158,7932928714643804070023),(1159,69825498570825),(1160,846777897163399315),(1161,959370087072440467),(1162,1148539965200146604),(1163,968384434159108228),(1164,1139548159443738676),(1165,1040450275608510599),(1166,9408695262688423854230),(1167,1026935627428962436),(1168,139102919041076),(1169,136903627808952),(1170,463901001746030614),(1171,121510330744989),(1172,105015844151461),(1173,139102986543292),(1174,139101979771037),(1175,140204712829133),(1176,7969952819276588228755),(1177,846777897297674292),(1178,1121518367771648213),(1179,140200551833772),(1180,139102985756733),(1181,69825498669118),(1182,4686022494356817854511),(1183,1139534415481462938),(1184,1139534415682797773),(1185,3136216737647807332357),(1186,46733808001044),(1187,140204444418232),(1188,1876070),(1189,8043753310768959438996),(1190,64987622045089563243847813),(1191,7932928714644005372054),(1192,46733606690845),(1193,68727664451613),(1194,117107988676660),(1195,32989040254996),(1196,7969952819276588228756),(1197,8523849788),(1198,136901613240372),(1199,16845348924),(1200,571992890495352870),(1201,292768064733552672),(1202,7563957791725995540620),(1203,105007051849766),(1204,572010484829143110),(1205,8449599695888791535749),(1206,4095636601008770613294),(1207,90712930852902),(1208,846777896961876020),(1209,38387195238940657437827113),(1210,292763116058705949),(1211,436900845800923153),(1212,1148557009711120606),(1213,109960826789897),(1214,831925025839625061987854589985),(1215,269898132273188613892830773280),(1216,139100905914420),(1217,74356280539203979342659716),(1218,32989040255012),(1219,1148557009710989532),(1220,828762947757178932),(1221,55531042127945),(1222,139102919516317),(1223,34088551882790),(1224,139103053660317),(1225,463926291520200745),(1226,59380406591556),(1227,9076626847211917049908),(1228,58337459990946486665846878),(1229,77077544414123640489361580),(1230,454892702644117542),(1231,4685909879623900274705),(1232,8117526774611486638166),(1233,46734747541533),(1234,69822679752751),(1235,139104127500494),(1236,139105067180238),(1237,68727664549941),(1238,1148555360443678935),(1239,140204578291884),(1240,1108005919353659542),(1241,8449626711987857039533),(1242,14026547232),(1243,8523849836),(1244,69827377504309),(1245,55531042054164),(1246,46732801245204),(1247,314470320990746151607964385324),(1248,85770296270901),(1249,4648867771589668995111),(1250,454910296508121096),(1251,83017289097254),(1252,8412616117598292582454),(1253,68727664648261),(1254,959367337286344756),(1255,1121499673590530100),(1256,8449437548707335872564),(1257,1121496923536261172),(1258,1040432131183337622),(1259,495452588020785190),(1260,68726725189652),(1261,8389492787),(1262,103915527053364),(1263,8389287996),(1264,68725181546556),(1265,8523364137141049639047),(1266,1753300),(1267,382843355278901268),(1268,900812295524917382),(1269,828760199582089268),(1270,71333560125763489279221905),(1271,1148524020133707828),(1272,1121500773102043188),(1273,69825297104947),(1274,1148555359906676919),(1275,14966071328),(1276,4612140928722553610269),(1277,140204712976565),(1278,9335083949869669720237),(1279,30240126844950),(1280,454892702174330888),(1281,59380406591561),(1282,490947890425143316),(1283,62870636653085369849487502),(1284,68723503702036),(1285,572010484829044787),(1286,69827377405981),(1287,7674624745370176069774),(1288,436900845800652817),(1289,9224480046622218576019),(1290,117110270566547),(1291,1013431426824708302),(1292,9408839333338694475817),(1293,4021714505177957179396),(1294,123709890928846),(1295,9076811516241478590614),(1296,37782510936674313141977120),(1297,4649007398023202455628),(1298,309513422788204303145792503837),(1299,623979815286658157105034461236),(1300,255033179546553311831286497284),(1301,1139532216055480524),(1302,972895731307806868),(1303,9224480046622352752787),(1304,8191178622027387027601),(1305,824258248953725061),(1306,8302034752697057943709),(1307,136904298913976),(1308,140202632208556),(1309,1139516820946346144),(1310,936844940499099784),(1311,8818412965326952366220),(1312,1121531562246709432),(1313,106115691372716),(1314,66497856833787026402869393),(1315,77078097640791172657283238),(1316,9187491979034535583942),(1317,8302003219252859297939),(1318,454910296507842580),(1319,968374535333134468),(1320,9408965501208202059959),(1321,106115557081245),(1322,140204511600823),(1323,302088200883787143912926838834),(1324,572025875844210733),(1325,1135012671898640540),(1326,69521647351997886754103337),(1327,38387490413869084560539692),(1328,125358688600164),(1329,69521019982603231002017926),(1330,109962438271113),(1331,247725470450524196),(1332,106115490054304),(1333,1013431976446255264),(1334,1013428677844271264),(1335,1013428677844263072),(1336,8302021240249377882269),(1337,1148541614803321040),(1338,74356059178275094828277920),(1339,1139536612960993444),(1340,8781474434586324025489),(1341,1148557006959206557),(1342,722987208486467894123423760388),(1343,609133602644441497256705409062),(1344,292768063391244305),(1345,37782141947736998233309213),(1346,9408708773487305965734),(1347,846777894210412596),(1348,563005483121025065),(1349,139105000005820),(1350,463918595878494230),(1351,30225285519868054475153412),(1352,1148524020200898612),(1353,140204511650014),(1354,360328106927792145),(1355,140203236270257),(1356,106115154313268),(1357,495452589698654246),(1358,8301823051074750234764),(1359,905329638712156295),(1360,1013430876934693071),(1361,8302034753247484936352),(1362,69827377619015),(1363,9076626847213594787892),(1364,76473819184913245789143092),(1365,60480052568102),(1366,564565947767651439914572292244),(1367,8523251547150365147188),(1368,66497856797758229383905413),(1369,56631627399206),(1370,463926292795432998),(1371,9335025395928627650612),(1372,9187437916044307701812),(1373,7932955736241568268423),(1374,6494006103054195196039),(1375,8302007727800288780421),(1376,463918596079820822),(1377,116558702747783),(1378,1121500773101920308),(1379,140204243116222),(1380,139101174472878),(1381,1148553160883159219),(1382,69827377872958),(1383,9297978754048064987190),(1384,1148553159809417388),(1385,9298194926832661831741),(1386,1130533264211607716),(1387,2029380564179484909574),(1388,55617339782617703767531593),(1389,382848854179086342),(1390,106115490054289),(1391,63777626210742464689619076),(1392,1013431976714764495),(1393,1148541614803321039),(1394,9335020892328060952733),(1395,4361173682034490242070852326752391),(1396,76473265890680174606803006),(1397,9261305965378909757502),(1398,314462765019928638537383469100),(1399,68726725320740),(1400,572025878931587117),(1401,9076770979996205965335),(1402,382843355748802580),(1403,31131979875570177766735876),(1404,140203236507841),(1405,106115557081140),(1406,91812442480676),(1407,1652882090032988199),(1408,65894427121817113412665477),(1409,495452590638030889),(1410,1148517422460141725),(1411,21103462059577024715205778516656619552),(1412,118208037281844),(1413,139102986444974),(1414,25994192765705135744663556),(1415,47832917008403),(1416,76472860107361944447033504),(1417,69825498669088),(1418,140204712845502),(1419,1148557008100319422),(1420,106115690905654),(1421,1148540514956067020),(1422,53331616145440),(1423,968389382498730167),(1424,140204712845505),(1425,1026918033095172228),(1426,108313439338637),(1427,463922444773285961),(1428,463924642386993193),(1429,463926291654434857),(1430,8117540287063797440669),(1431,9076667383459068690484),(1432,7896071240446439505981),(1433,122609976590540),(1434,15053106169081231933484),(1435,62871559003799854209179781),(1436,1148524020469465248),(1437,436889300727111688),(1438,140204712501300),(1439,9335043375135449325609),(1440,175375997321260),(1441,4648867771589467684908),(1442,4648867771589669011500),(1443,4624934147632914851794180778467380),(1444,990910129817329812),(1445,8117535783463565893684),(1446,9334881264245931032604),(1447,8389099579),(1448,8389091357),(1449,9408965508355497582782),(1450,122106193817057960648998944),(1451,118209782145156),(1452,69827176046639),(1453,584371778990724007074964283556),(1454,8707800048278948495422),(1455,74960485212600413229056052),(1456,1148524020469465245),(1457,4575283472122610548780),(1458,4575283472122811891756),(1459,1148536116775297207),(1460,4612122917074501115933),(1461,2361444477154332344336),(1462,3320778767723590647824),(1463,69822948237350),(1464,1139536614571647133),(1465,56629546852399),(1466,959370086870974611),(1467,9076798001594171465878),(1468,463909248888594464),(1469,562985691240636436),(1470,463909248687333417),(1471,563017030140936269),(1472,614085967522769794792330674326),(1473,8389009453),(1474,68726255427661),(1475,8389140539),(1476,140200686092433),(1477,1004420927289540672),(1478,56631425687559),(1479,37782621563094459889336364),(1480,9408974506756511072358),(1481,314454301432251563378183651334),(1482,59380540940324),(1483,106111328813108),(1484,14942434725584272367692),(1485,463924644199129120),(1486,74357129228998971589320742),(1487,140204712845495),(1488,7932964712101116903478),(1489,495452587550883862),(1490,1135029716073300092),(1491,2039910),(1492,59380540940356),(1493,1751935993403334700),(1494,106115288719412),(1495,968378385771675814),(1496,2039908),(1497,1148541614467506348),(1498,85770296074293),(1499,1121517267924459716),(1500,69825297129531),(1501,140203236507838),(1502,56631627014151),(1503,990910129817288852),(1504,14362288213),(1505,563005483322286121),(1506,14363033721),(1507,572024229395554336),(1508,572025876515348512),(1509,1004420926618452022),(1510,108312969494662),(1511,117107988004892),(1512,9186942466203119427625),(1513,1148555359436914878),(1514,8117535783463230349364),(1515,118210453495860),(1516,436889300593090577),(1517,55531042119757),(1518,1013430877136019657),(1519,486445391383273513),(1520,572024229395554366),(1521,69826370822199),(1522,623989487689483388551901184148),(1523,1148557009711014095),(1524,139101979516980),(1525,932341890627543180),(1526,127008023109777),(1527,855785096552194183),(1528,68725181653069),(1529,2039880),(1530,4021840617514677665836),(1531,38388006909196199111761990),(1532,4095636594410358423596),(1533,8389353532),(1534,1819489987478298665),(1535,571992890025566240),(1536,1148539963723669556),(1537,7084121750183130882103),(1538,5030646715912979893412611724214422),(1539,292764215503298592),(1540,562985691509088288),(1541,959372835784204340),(1542,9076798001594171441302),(1543,314465183056012789434441646124),(1544,6107603012),(1545,1148553159809441964),(1546,56631627382820),(1547,1139548157161881652),(1548,106115624304785),(1549,463926292258414633),(1550,1139516821348786321),(1551,999917878961037335),(1552,68916741670855888258367620),(1553,8412688192242478899252),(1554,76170591772475986719899784),(1555,139103590383803),(1556,140204712845364),(1557,572025878461554743),(1558,130298906583108),(1559,1139541012282720413),(1560,572025875709927444),(1561,9224385462233481183389),(1562,9408947485158680010804),(1563,68727664549917),(1564,1824027674583752780),(1565,14942434723934132338750),(1566,1783495277937418316),(1567,2287643987311497232388),(1568,436900846203641888),(1569,1121517267924459668),(1570,7859141735599918260276),(1571,1148536114828992690),(1572,53331481591825),(1573,12953534641),(1574,572013781216305199),(1575,1130504673687797908),(1576,1148544913673674942),(1577,6788964824609578360884),(1578,981902929958609095),(1579,4686035980413466746921),(1580,562985691710226461),(1581,8389492827),(1582,9076770979996205965513),(1583,454910296507981865),(1584,69827377872990),(1585,936844940499099788),(1586,222852783929048801468572074013),(1587,8449437545957482864692),(1588,6493974569610130817159),(1589,4787215711312250152694669966196900),(1590,436892599463739424),(1591,4095609582160590848076),(1592,117661972824128),(1593,563005485335814217),(1594,1013428677844246721),(1595,463926293332353097),(1596,2576088874563385199977861585756204),(1597,7674683292164526555269),(1598,463906499438460975),(1599,106115556941876),(1600,1148554807130628256),(1601,69219120722233432773116110),(1602,7674638256168252850309),(1603,292766964148076561),(1604,1148538315999994054),(1605,631423777164660361275428536358),(1606,563017030878896181),(1607,1076486768202145926),(1608,4021840609816753848364),(1609,53332622712861),(1610,8449478081654275063981),(1611,1148524020469547165),(1612,1130522268021588116),(1613,8191327264457543008388),(1614,869298093988085920),(1615,69827377766479),(1616,139105000005852),(1617,12684599418),(1618,515043509127709532470593568902),(1619,7010591510958125006983),(1620,569512871704852527901645709457),(1621,4990042280206309504225034221305990),(1622,609136020532996765652469596294),(1623,1148524019664003133),(1624,9335043348743948935188),(1625,68915560935102388437680260),(1626,62870636653085369849487496),(1627,463922444504735782),(1628,117108525670452),(1629,10219933115482406223945),(1630,6457112614906776092808),(1631,100615448576132),(1632,12282159236),(1633,9076770979996407218326),(1634,4989943235330579381096770515427401),(1635,609136019573626447386241253544),(1636,55617339985305522233745444),(1637,4575283472122610548773),(1638,14905541203348301398060),(1639,1031445275377049801),(1640,9408965512754483560623),(1641,9408839377876499710124),(1642,454917444139032612),(1643,869299194305118383),(1644,68723839246356),(1645,1035925232349929606),(1646,1139540463198052540),(1647,1148557008569606196),(1648,7969961830873688367239),(1649,53332421566496),(1650,68723839180832),(1651,1013431976379097248),(1652,52232909922324),(1653,990910679573217413),(1654,563017029201076269),(1655,69827377504285),(1656,68725181423645),(1657,140202632265903),(1658,1013431976714756297),(1659,8117540287063193264261),(1660,1013431976714305681),(1661,309517654139239919536956620844),(1662,140202833731774),(1663,382841706145816605),(1664,140204243116215),(1665,1139540462392582301),(1666,1139548159443738781),(1667,76473782494107423305220253),(1668,140203706294462),(1669,17114456254),(1670,1148515222295814196),(1671,846777346602205236),(1672,8117526774614707970100),(1673,1148557009912283340),(1674,571992890830938160),(1675,9076770979996205965462),(1676,1112492474402897972),(1677,76471273272976657831329820),(1678,571992890830938144),(1679,972894631594926228),(1680,292768063391268881),(1681,9076653868810956357684),(1682,1148541614534819985),(1683,9076798002144061571207),(1684,999917878962151559),(1686,9076838537839242788999),(1688,139101174489277),(1689,1139541011276013700),(1690,4686035998007800373303),(1691,1139528917520589001),(1692,74357129229057803783684231),(1693,562980193548083220),(1694,14026547294),(1695,1130525566757953671),(1696,123709488177287),(1697,1148541614467653792),(1699,123709689569486),(1700,9408852908468806017232),(1703,8302025743848468717728),(1706,314455812589494558115252715524),(1707,562996686356914205),(1710,139101174472756),(1711,1787976332609732614),(1712,7563957791726800871560),(1713,382838957366747165),(1715,2597141),(1716,1117019166727536681),(1717,436884902144081949),(1718,4990042282019735149658621567631494),(1719,9076798003793396162710),(1720,7932955736241568268438),(1723,17114456236),(1724,8523224525002509721750),(1726,1148518522240155798),(1728,562985691710398496),(1730,2089249138005804045390101610545156),(1732,38386715538020300621275180),(1734,1148541612991152304),(1735,1842018980395655174),(1736,981889732597473426),(1741,68723503636517),(1742,68723033915437),(1747,828762948495523990),(1748,828762948495548566),(1750,140204712763580),(1753,140204712845375),(1755,140204712976574),(1757,77076031227103613777657878),(1758,9261373532570748764310),(1759,631423777755100336306609701014),(1760,9261373532570816012438),(1761,1148554809278390456),(1762,1031444175731146949),(1763,4685936901221664596009),(1764,14966595681),(1765,7121298999746992775313),(1772,9224227824150620070045),(1774,1148557008704037045),(1775,1139534415213011092),(1776,139101979811997),(1777,1148555360644874430),(1778,454893802491289620),(1779,1148557005885464733),(1781,463926290647785513),(1783,454892702778163205),(1784,712789),(1786,983112),(1787,139101979844796),(1788,3800484190580187258921),(1789,136903694672053),(1790,56628540219439),(1792,495452590436966473),(1793,495452590638293065),(1796,139102986444957),(1800,139103322218702),(1801,1013427027637182621),(1802,8191178622027588354190),(1803,1148538315932745878),(1804,139102516682909),(1805,47832447107091),(1806,563017029335531597),(1807,1918587496001439842308),(1809,14315123789751604518916),(1810,4685936918815998287894),(1811,53331213131793),(1812,436900846203306001),(1813,9408852905719624155286),(1814,1013431975707672733),(1815,1139534415213011140),(1816,19647295310230786880356356),(1817,68727664549933),(1818,10256777048639016419346),(1819,999917878961578119),(1821,8302034716959037333646),(1823,38386900045993434027507756),(1824,119311306784854),(1826,463924642588205063),(1827,136903760986196),(1828,30829600855720029130375172),(1829,247606143699950350403966746630),(1832,463926292661215268),(1835,999917878961954963),(1836,76473265962750964663812252),(1837,454892702778335252),(1838,139104060407987),(1840,328789163828887559),(1842,1139534415213011077),(1843,1013428127954239645),(1844,1918587497101152796676),(1845,75264118773201901591314632),(1846,9261094287949012394078),(1849,292756518317727752),(1852,572025878663061566),(1853,139102986289309),(1855,463904850171043881),(1856,463901001410486280),(1858,27204041026120537960800260),(1859,1130507972356915350),(1860,3800484172986658979881),(1861,17114456257),(1864,954875284611965077),(1867,4685936913316963606569),(1870,562985691710398512),(1872,31131795439656287464644612),(1873,4611978781543580901381),(1874,4685936903971114770473),(1876,3800484189480675614761),(1877,3173087706696638316548),(1879,3800452665382795665449),(1880,85768417058849),(1882,1004372540053184550),(1883,15101280465),(1884,1035941177416278183),(1885,69827377856572),(1886,4685909879624235933725),(1887,454896551270432809),(1888,1076482913400971337),(1890,68723436593188),(1891,572024229798355023),(1892,1076416942568824873),(1893,14942326625993236824068),(1894,55531444805705),(1895,572013783632502857),(1896,19647184611749197334495236),(1898,454917444138770437),(1899,463926292795170823),(1902,68726724976693),(1904,1787940598146211846),(1905,990910679573217301),(1906,1819524072808636460),(1907,4685972948712528855103),(1908,119989097577945141587787799),(1910,125350030491721),(1911,1139540463197888669),(1912,67627347927078),(1913,7379508363184359145493),(1914,240189082819664412155060797484),(1916,56630687752199),(1917,56631426015279),(1918,1148555359436857534),(1919,2398355985748178935849),(1920,436884902143926289),(1921,74357129229057799958372487),(1926,1819487788119474205),(1927,140204712927415),(1928,37936372719621),(1931,139103053717710),(1932,69521425837986203972141206),(1933,55531042127949),(1934,140203236532407),(1938,563017030409134125),(1940,123710025187532),(1942,32989308690452),(1945,136903694753975),(1948,626466576952146196810786472124),(1950,572024230267854903),(1959,490917101146767368),(1960,3726535066004918345748),(1961,9334921800490532733085),(1963,1646694),(1966,1819484489450373164),(1968,1783457341564592145),(1969,1876040),(1978,26391030702085),(1988,9408695262138332397718),(2010,382836208453361669),(2014,68724644683836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755213 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f72582cb050fb9 0x24443ee476f8ede 0x161e2c387dc9223 0x1f72480c9010fb9) (w 0xa447794417882e 0x27ee4fd87dc9a57 0x1f72697cddd0fb9 0x2d343ee4c6b98d6)) (q (w 0x8561488214969b 0x1f72231c4630fb9 0x87c3ee43c38786 0x35166fd87dc843f) (w 0x1f7231dc2910c75 0x138c3ee48239046 0x32ce65987dc89c7 0x1f72489c9130fb9))) (q (q (w 0xc43ee47c98f92 0x26ce4d987dc8063 0x20c225fc4bf0fb9 0x86c3ee42918522) (w 0x20c64fe87dc8437 0x1f724a7c94f0fb9 0x2b943ee49fd989e 0x28ce51987dc95cb)) (q (w 0x1f725bacb750fb9 0x50c3ee48199032 0xe161c287dc8287 0x1f723d6c7ad0fb9) (w 0x2cb43ee480b9016 0x313e64087dc965b 0x1f72640cc950fb9 0x37c3ee43398672)))) (q (q (q (w 0xef44a28dee81bf 0x1b4c637889e8fbb 0x5b41e149458d1e 0x114455284108787) (w 0x33c4a1829e98df 0x32560bc829e9287 0x16125c9c35b1725 0x28965418551144a)) (q (w 0x29164ee8a451609 0x2a0e27c84b51905 0x18ba606c67b1819 0x52c4ee462f8612) (w 0x398437a414b8f5a 0x13ec45447ad86f6 0xc5c77248a9896a 0x320e0ab875d1ad6))) (q (q (w 0x10aa3c7c56b0f1d 0x33ac31d84f5005a 0x1e3c25a84ff0cba 0x13d421585611ade) (w 0x13fc0068823016a 0x13fc43d402d8f1e 0xb60168d41096a 0x1354016849f1ccd)) (q (w 0x1fc2016c4b509fe 0x3cc27a40b592b6 0xb429985270856 0x106c71b832a8f1f) (w 0x231c007432b89a2 0x35041f684b50656 0x127c3c7802d09fe 0x149c299842b0ace))))) (q (q (q (q (w 0x14e462a402d805a 0x59c716432b8a52 0x227c3c28e3e87db 0x3624566441b8d1e) (w 0x1a8c2b986da89a3 0x7fc75d478f8cf6 0x7fe0bc831f03b6 0x10f43348e91055d)) (q (w 0x241454585f314ee 0x34cc71748239aba 0x21ee0168cdd1cca 0x23ea463c0370fbd) (w 0x196425682bf11de 0x34ce0bc8f4e99bb 0x131c265843315d9 0xe946988a689a83))) (q (q (w 0x12e625c8c20874b 0x26142aecbab0ab9 0x3ba534c0cf0d92 0xb0401e8d3184fe) (w 0x1c6c0d58b7d12c2 0x352e1ab874917f2 0x35363f880110fcd 0x142a25bc4b70855)) (q (w 0x2b1c215404d809a 0x87e16b821e8a17 0x167a08cc5530231 0x2d541c9459f893e) (w 0x354601c86f896ab 0xd0c6a9c193055d 0x356e0ca82ae9ab3 0x3596686807317d5)))) (q (q (q (w 0x1bcc61c83e71275 0x243c3d787b117ea 0x150428143e78c12 0x2da42278c928a07) (w 0x2da635786910b1a 0xf9a6b7c3051e59 0x26dc5bf82ed0412 0xf9e347889f0d5e)) (q (w 0x35ce03980db0265 0x2cd26bac1f91309 0x1f141ff4d7b889e 0x1f1633a85011492) (w 0x3924b1c9630725 0x199c276859d0926 0x104c1f18ee081cb 0x13145f884df095a))) (q (q (w 0x26dc0ae86090996 0x2d641128ef08927 0x17ac21487c49493 0x1f160ca8bb28853) (w 0x1d346bfc6231599 0xec45e4d839dca 0x3674534403b931e 0x29a618a8cd904ee)) (q (w 0x5840c4873b0589 0x1abc32882f311ea 0x336406783150b66 0xb143298d9c858b) (w 0x2b6a162c3150d5e 0x3b946b548f58db2 0xe544d287a499b3 0x58419389e09b0f)))))) (q (q (q (q (q (w 0x334419a4327862a 0x125624a8611125a 0x1b126c5c6a10671 0x14f434d8401108a) (w 0x1f7606787dc908b 0x16fc5b1864f11f9 0x12ac5b145c18b82 0x132657a84c9062a)) (q (w 0x131425589df16c5 0x132610284c9052e 0x1136209844d1389 0xaea47ec3470d89) (w 0x1bc601b87df0de2 0x37d24e2c5391255 0x100c3f389e50022 0x6940488b109b27))) (q (q (w 0x160c6c983eb09fe 0x5b429a877c8123 0x2c461f583a48efb 0x364e33f83f509ed) (w 0x1a1c17285831621 0x3bbc22d4b118566 0x108421a86011376 0x1f8c3be87e51622)) (q (w 0x116c26544218122 0x5cc3a14d95876a 0x1fb42f48d950a7a 0x2443f18b110842) (w 0x1df44f285670fca 0x177660f85dc8843 0xb822f4cea90fd5 0x17ac51b87ed17a2)))) (q (q (q (w 0x1f8c4f287e50fde 0x10843be8091070e 0x1a7c6e282148843 0x241465086650cce) (w 0x38444f280590c1a 0x16621080910fce 0xe1c3f782e10ac5 0x1f9c6f8805903a2)) (q (w 0x856210842a80b3 0x14e430882390b4d 0x28dc2798eb7042a 0x16602c87ef0a02) (w 0x255c10ac45b0fc9 0x18446f086c50606 0x139421542398a72 0x1fac6828d9485c3))) (q (q (w 0x10ac294869f1942 0xb8421080910fc6 0x8e602c84210472 0x69430b8c750cd9) (w 0x443f384b509f2 0x108404880590472 0x206416f814280b3 0x1646ae816d1202)) (q (w 0x3920a1c7e50a6a 0x199c32e85671022 0x357448c86c5134e 0x10aa072c1a500b2) (w 0x6940b6823994de 0x1faa072c0e50a72 0x5b448042e1876a 0x2240fa442180b2))))) (q (q (q (q (w 0x20c200fc425003e 0x99c00f819516b6 0x357435f86650d42 0x1040898e3a8113) (w 0x10960528ca514ca 0xda61b4808704ce 0x26546088b650825 0x7dc3f187eb076a)) (q (w 0x1a9c1b4897b119a 0x163c2cc85290fb6 0x14f422580e50b2e 0xda604881430842) (w 0x39c0d58d930fd9 0x196425382bd0576 0xb8426544e59dda 0x13ce3d6874c85c3))) (q (q (w 0x13cc3f5817b11c1 0x1fcc7ba835d06b6 0x3bb427284ad05c2 0x10041d382450fc6) (w 0x24402c8d5d06d2 0x16640a184210fb6 0x232c1b4c0e50b1e 0x35740728599193a)) (q (w 0x3982272c1f700b2 0x6a437844f38352 0x10843ed814315b6 0x16641228c9c8ac7) (w 0x7dc02c8d5d01ca 0x2b6c06287d88b4f 0x99c00f4617800a 0xdec04482eb0c32)))) (q (q (q (w 0x7e0f081db12f6 0x62c39884f30dcd 0x166426084e5003e 0xda42d980e50b2e) (w 0x112c21087db0c2e 0x50c04880590a7a 0x14c053897a803f 0x5dc0cc81dd00fe)) (q (w 0xaec13a82af097e 0x1e2c17d865a80a7 0x1be434b83f50cfe 0x6a41bd886d0fda) (w 0x3043f980530356 0x158c61f80e70b66 0x9142d383a7069e 0x163c2cc8539003e))) (q (q (w 0xda447880e50b2e 0x10843ed86171aba 0x24402c853d0896 0x32c3ec401f8286) (w 0x14f400f800115b6 0x2443f181430896 0x7e29c85290856 0x357436289a91231)) (q (w 0x1d0a029c059003e 0x14c00f856702da 0x279200fc1430b16 0x12c454640538022) (w 0x95202cc4050572 0x3ce203fc75502a6 0xf7c08040898a6a 0x32e33d88c08123))))))) (q (q (q (q (q (q (w 0x27744888971001d 0xb5417b82831b52 0x330406d8a3281cb 0x3744a640e581ca) (w 0x3c5548a2e8287 0x24cc4b885b1031a 0x24346bc89810b0e 0x9563418aa70506)) (q (w 0x2f217bc90d149d 0x26dc301841b0712 0x1d240bb87db0e7e 0xc0c18482af1a1e) (w 0x1a3c79282830566 0x1f942e68cb912b6 0x1f842f287eb000e 0xbee67787d8817b))) (q (q (w 0x118a05ec7e1017a 0x32e429b859f1a1e 0xc0c18d81510fb2 0x1d443f4854b072a) (w 0xd643af84af16b2 0x1f8400387e5017a 0x106a05ec5e50d1e 0xda618482470712)) (q (w 0x5c0d3862f0ef5 0x272c1b481e103b6 0x343c0bb87db182a 0xc6c3ec8cb9055e) (w 0x130434782830606 0x100c2f987eb016a 0x10163f687f10fc2 0x5dc3ed83690c7d)))) (q (q (q (w 0x256c18182af1a1e 0x1f841ef84df0506 0x106e05e87ed0fc6 0x1d740d3808118b5) (w 0x10ac1b4844b03b6 0x140c6c181770fb6 0xc641578d0f07c2 0x137c14183030612)) (q (w 0x1f840b18cb907be 0x1fb465c841b12b6 0x1c02040c7e3017a 0xda63c687930eee) (w 0x1144310855908b9 0x101404082fa8837 0x2063f880bd0fc2 0x20405ec0070fc9))) (q (q (w 0x14e26e80530fe6 0xb5438289cd05ed 0x278c4aa40818506 0xbde2f282831966) (w 0x133c1a78aeb0d81 0x7244338abb07f6 0x101614189550546 0x2604309851f0855)) (q (w 0x2fb44ea85ad0aea 0x2bac3f48f010f96 0xfec27c834f09ee 0x72407e88671576) (w 0x1f8425a86830506 0x1f2a0e4c0810fb6 0x14fc3bc842b17da 0x5dc2e083ad177e))))) (q (q (q (q (w 0xabc0fb8b130ed6 0xa2c4c081f51d62 0x1fa408689d5142a 0x14643f18c2109f2) (w 0xbdc202800f01ea 0x1fac25a86a70506 0x72404087e10bca 0x1dac18b8826821b)) (q (w 0x7d43ec8eb105d6 0xabc5e6819315ca 0x1fa407d89d51302 0x2c4648e650fc6) (w 0x1f6c0e4810d12aa 0x2e14187e10102 0x255434384bf0bfd 0x7263d28cd8821b))) (q (q (w 0x2a450a86f50fb2 0x28475889b48517 0x3c5e6802715ca 0x25ec02b805b0516) (w 0x76c0ee8223049a 0x6840e68cdb047a 0x2c08685ad175e 0x27a43f187db02ee)) (q (w 0x1fcc43d87e908da 0x343c02987e70fc2 0x4361418955055e 0x1dac61c8c410845) (w 0xa2e3a6874f1626 0xe4c1cb8353049a 0x2d5a175c7e11d62 0x19c468b85b107a2)))) (q (q (q (w 0x347c29686b90856 0x12d43418a2d09aa 0x1c2417587da85ef 0x1fa417b84fb0fc6) (w 0xd1c4c082231bbe 0xa0c4aa810d0606 0x14c3f3800b0d4e 0x88c175410d8fe6)) (q (w 0xbae18183471302 0x3f40e1837f1ae1 0x2efc2e385fe85ef 0x15ec2ba842b0a7e) (w 0x12d4341804d09ee 0x1a34763440581fa 0x19c42df843316c6 0x1fac2d885ab172a))) (q (q (w 0x16b449d81f7097e 0xabc0bb8405069e 0x1a1c27d87e305d6 0x1fb425a86a70506) (w 0x377c3f487f30016 0x1a0c4cb82d50fb6 0x14c3f3810d01fa 0x347c68b8a2a85d7)) (q (w 0x12d434182eb09aa 0x14c3f3810d01fa 0x21ec1b387e885d7 0x349c4c1854b0546) (w 0x1a0c14187e119c2 0x32e4004800d096a 0x297c34686d2880b 0x258c30983070d86)))))) (q (q (q (q (q (w 0x2c4c1a785ad0726 0xc5c2a58b068843 0x1343ed84f707e6 0xbdc4c084211a46) (w 0x1fa47588b130ed6 0x133c27d84f90fc6 0xbac65c87d9080a 0x2c3f6810d01fa)) (q (w 0x1a0c14187e10fe6 0x2e02987e7096a 0x1f8a010c0211459 0x180c2f686851d9a) (w 0x1c56689b708b2 0x5dc04689ec821b 0x8bc78081db0f96 0x1c145fc87db16b2))) (q (q (w 0xc5418480fb0c02 0x26dc56687d90606 0x30dc35785550fce 0x1734347810d0aa6) (w 0x16b41bc889f03ee 0x4361b787e1069e 0x196c3a380ad098d 0xc243a48a5f0a26)) (q (w 0x188c3018605062a 0x227c56689b712b6 0xd3c08687ed0b56 0x1a3c1b787e10566) (w 0x1d243d98492815b 0x1f8c4ad83090c5e 0x1e1436986230be6 0x1fac2f287ed0d1e)))) (q (q (q (w 0xdbc3f0834f015a 0x30e426f87e2815b 0x13dc3f48b7707b2 0x12d42c8854b0586) (w 0x1f9c44f82ab0d06 0x1f6414180531972 0x1d34181831b062a 0x1f841a78b870d5e)) (q (w 0x1f9434786c706de 0x2b343118785015a 0x1a3c1b787e1069e 0x2d7c4b787da821b) (w 0x32e45ac822f0102 0x14c3ec8bf90fce 0xc0c18d83090632 0x2b344ad84591372))) (q (q (w 0x1b1c3f08687113e 0x1f9408687ed0d1e 0x2061b7834f015a 0x1fca056c5870fb5) (w 0x3542040c0810706 0x436209840d0026 0x103400980391c3d 0x296466640398826)) (q (w 0x37c443f42c386ba 0x1c41c42eb90ea 0x99c42e4405906e 0x7c01b88388843) (w 0x18bc5ac8bfe88bb 0x2c4c3ae842316aa 0x118e34781591892 0x2e3a249cc7f0561))))) (q (q (q (q (w 0x9bc3ed44e59c3a 0x6460c887da84df 0x2c12279cc9f15d9 0x140e51e8d0d196a) (w 0x2202289c5fb0fb5 0x1f6a28cc83b0e06 0x19ec4d645638bfa 0x9a411045878d3a)) (q (w 0x116622c8bf88b1f 0x165e32989f31e7a 0xec06bc01901ad 0x32f22d3c8bd0b3f) (w 0x3c58280730046 0x16dc07889d313d6 0xb5c56289f10592 0x16fe1c1867d0506))) (q (q (w 0x6e411b87c10139 0x319c0398b05010a 0x3c42db800f059e 0xa0c47182c901ee) (w 0x7322e0c3830cfa 0x1e9c0a681ef0106 0x25922e3c3830afa 0x150406f8085046e)) (q (w 0x171c3f380070fca 0x12143d4842b00f2 0xe0c33e828305a2 0x249c09f40df8fde) (w 0xa84090413f8afe 0x143409983cd00d2 0x1cc58089270856 0x1f9409d8d650243)))) (q (q (q (w 0x1f9c2db800f000e 0x37c07d80f701e2 0x16fc3f785c105aa 0x55c0ac87cb1d62) (w 0x344206fc1510b06 0x1f945468537094e 0x1a401280070fc6 0x52c2df812f0fde)) (q (w 0x3ec3f380e70ae2 0x3dc00780db022a 0x141455f406981e2 0x103c1d68d108543) (w 0x25ec54683df094e 0x27343ed82a10fc6 0x3dc00780e70a6e 0x15fe07d87e701e2))) (q (q (w 0x1fbc16b8a33012d 0x1a42bf87e5000e 0x1fb433e828301b6 0x3c07d87e70706) (w 0x8fa034c0f101ee 0x1fbc16b8d090eca 0xe0c33e8283000e 0x8fe16b87ba812f)) (q (w 0xa0c4b88a5b198d 0x1e5424d8d248aff 0x16fe4ef8a8c8937 0x126c3f485050fc6) (w 0x54c3e580970fca 0x1f9c03487d90636 0x1fb40a880e701f6 0x37c3f48f0f0fe2)))))))) (q (q (q (q (q (q (q (w 0x348c78c82d080d3 0xa0c2b8838300d2 0x37c3f4867d02a2 0xaaa04bcf1d00d3) (w 0x257c1818d650242 0x4ec09f87f117a6 0x1f2c3f280730022 0x16dc3f48159000e)) (q (w 0x3c43f787e7001e 0x5441418383026a 0x25c07d80690bd6 0x3ac43f440df822a) (w 0x37e04b80df0243 0xb460348f1d0241 0x1dc44e8d53001d 0x1fa42db81590f96))) (q (q (w 0x27745828151022a 0x25c1c1813513aa 0x1a406f828305a2 0x25e33b899680d3) (w 0x1f9c034838700a5 0x1f9a168c68301bf 0x4bc095405380a6 0x972095c073150e)) (q (w 0x25ec0ee40438086 0x5dc494821715ce 0x3c27f89330fb6 0x260c46d84ef15be) (w 0x16b41bc89dd059e 0x253c40a8aa70342 0x37c07d856b1612 0x37e0a8828305a2)))) (q (q (q (w 0x2b9a097c1590fd1 0x1dc141800f04d6 0x2c2440a85ad059e 0x1f2c0a8868301f6) (w 0xe1c02980df025e 0x2c8c4e740df80d2 0x274403b8791157a 0x16b406d85b713ba)) (q (w 0x27c404b82cd154e 0x54414187ef0cee 0x4bc3e580df022a 0x8c65e82c885a3) (w 0xab403985ad13ba 0x3c33b89eb0556 0x45414187ef0b6e 0x1f2c16880f701e2))) (q (q (w 0x8e06f8151025e 0x330404280731539 0x330406d812a85a3 0x54401182d113ba) (w 0xb241298afc8257 0x28cc2d681770fb6 0x16dc00789eb13a6 0x1f2c33b80f701e2)) (q (w 0x37c08a82830fde 0x94c0ed412b8256 0x6f44e787db02ee 0x2a9c2db81a113ba) (w 0x1f2c33b8097059a 0x37c08a82830fde 0x1e412e40df8256 0x16b45188bef116a))))) (q (q (q (q (w 0x9762528083141e 0x149463180790855 0x39432e8661039a 0x205455782c7051a) (w 0x3a072c25d094a 0x16b44ee82cf1222 0x37c12e80e506fe 0x8e0a880230256)) (q (w 0x14c1538ac313d5 0x48403483870506 0x2b0a06fc0230b5a 0x1fbc33b80971482) (w 0x8c07b812101be 0x1a0c02987ee812f 0x3dc04b881513e2 0x1f8a04bc069070e))) (q (q (w 0x13fc3f580df949a 0x3044168177032a 0x1dbc4b88933039a 0x2043f8898104aa) (w 0x2a9c40a87e50b5a 0x3ec2b582a7129e 0xe1c14180530d06 0x25c011812100d2)) (q (w 0x239c2fd8a6281cb 0x732095c5eb01f6 0xa0c1668aa70bf6 0x15fa12ac5eb0cee) (w 0xa0c4aa85c3144e 0x17ec4f286770bd6 0x4ac12a80f1001e 0x1fbc04b8121070e)))) (q (q (q (w 0x2ea2011c02301ca 0x24a04bc6031396 0x299404f40e58ad6 0x10940a382111b22) (w 0x123c2b5808709ea 0xa3470880e4813f 0x1fbc02980fb01cb 0xe1c034802305ae)) (q (w 0x1f640a987cb0242 0x14a404f842a81e3 0x16b41bc80930a72 0x3ec16a815101e2) (w 0x1f640a987cb0ad6 0x4841c3806900a6 0x27e01182d70fde 0x1f6404f8cef0fe1))) (q (q (w 0x1d2a04fc0690fe6 0x16dc00789dd1aa6 0x15ac0a68047047a 0xa0c6b88b09022a) (w 0x26c01840f181f6 0x64c221843d0442 0x16dc007842b0266 0x21c084834300ee)) (q (w 0x5340a487a7008e 0xa0c6b88b09022a 0xe2c44f403181f6 0xc42a5868f0d5e) (w 0x204078812f0f96 0x1fbc02987f302a2 0xe1c034802305ae 0xe6c30e4031813e)))))) (q (q (q (q (q (w 0x50428781f5009a 0x4c417b8497020e 0x10ac6b98079001e 0x1a0c141857b1322) (w 0x26341a38b0901f6 0x4ae13582208137 0xd1c1ed82a50c26 0x34a2098c07703de)) (q (w 0x281c04e87e30832 0x64c10688e1001e 0x12fc5af87eb02ee 0x264404381470246) (w 0x26c3d380770262 0x544141812f0f96 0x14c58480fb05aa 0x2c3f2809f068e))) (q (q (w 0xe1c03480310fe2 0x2e01182d70fde 0x16b429e861311f9 0xc43f8800b01e2) (w 0x5441c387ef00a6 0x27c01182d700d2 0x20e400885ae8017 0x1b2401d8ada8047)) (q (w 0x2f1c5898c0e8063 0x134c2a180e280a7 0x15ec694406989ae 0x27633e8d008137) (w 0x39aa04fc12f0f95 0x5a454f40f18bd6 0x4be06e8b008247 0x335a098c67b0a41)))) (q (q (q (w 0x12f43b8414186ea 0x846311839e841b 0x292205cc0bb0171 0x37409f40bb8452) (w 0x95634485de827f 0x52a12ec6790bc1 0x58c522414b82c6 0xa961f2841a851b)) (q (w 0x1f6a131c2630fb5 0x6343ed426584ca 0x96612c87da831b 0x1f6a136c26d0fb5) (w 0x17dc3ed42d18bea 0xb6616c87da86eb 0x1f6a16ec2dd0fb5 0x96c3ed427184e2))) (q (q (w 0x1ae03587da84b7 0x1f6a033c0670fb5 0x63c3ed406380c6 0xb5616a87da831f) (w 0x1f6a0dcc1b90fb5 0x7043ed41bb8376 0x6fe0df87da8383 0x1f6a0dec1bd0fb5)) (q (w 0x7440e741e583ca 0x72e0e881ca839f 0x6720e6c1d10399 0x7440cf419d83a2) (w 0xb9e0e882e6833f 0xba2036c1d100d9 0x74417242e983a2 0x7460e882e285cb))))) (q (q (q (q (w 0xb8e18f8d331d75 0xb221bcc6231279 0x13321cdc67d1596 0x15c768439f9872) (w 0x34465d803887b7 0x27840c080af0636 0x238476689bb1316 0x26ea1f2cb85076a)) (q (w 0xed447089e1052e 0xe840dc8a528833 0xb6407d836f058e 0x9bc16c83a88837) (w 0x9f41178596884b 0x2882117c2bd0582 0x110e2c6844f17f6 0x123e62d89b71445))) (q (q (w 0x8ba221c4430b11 0x1a3c1ab8f3d1e4a 0x99403380a6845f 0x72c459407580ea) (w 0x2a4c31586650bc6 0x19a406d8d58814f 0x4f41a187728397 0x4f606d813711ba)) (q (w 0xb3c4fe863d1609 0xb741d1426581b6 0x264c26189bc892f 0xf6c4ce449b82fe) (w 0xc0c443db9402 0x1bdc37980ef0e62 0xa7414083050622 0x1b2415e81b10536)))) (q (q (q (w 0x10aa0c4c2770576 0x16845378ce70852 0x32e424941b18a02 0xa6e23e87f08503) (w 0x42a23ec92719ed 0x22a423e8c890a5e 0x15041e584da8217 0x195c4b38b528797)) (q (w 0x6ac0808b290c3e 0x124e6558cc28203 0x28b227ac2df128d 0x328c155452187a2) (w 0xf161e284ee8a53 0x774104805d16d5 0x5fc3818e8917be 0x1240a6452f8356))) (q (q (w 0x15fe75a88ba8a73 0x165e07087ab13a5 0x168648581d10a25 0xa4473d8e5d05ed) (w 0x30841ea843d087e 0x12d4006800900d2 0x12d424940698be2 0x10f60228cc285ef)) (q (w 0x10f2010c0250041 0x6e40fa40258082 0x1f0c49b8289058e 0x5e41268cc88083) (w 0x6444c4443d83ee 0x7400d89028323 0x124e1868f2c803b 0x291a02cc2b500b1))))))) (q (q (q (q (q (q (w 0x18c63442b58cfa 0xd661ac8d7e8b5f 0x233c6308efb0dad 0x1a3c2d58a5f0da6) (w 0x18140c185bc8b6f 0x118623085a28b7b 0x2daa237c46f09ed 0xdec4ce81dd00aa)) (q (w 0xc741858ad70186 0x1c0c0bf8e5b14ce 0xdaa185c2770e7a 0xddc24b436b8cf6) (w 0x203c02581cc8b47 0x9bc6258269056a 0x5061b883a30282 0xad64428c290675))) (q (q (w 0x1af44c0843919a1 0x10e634e86111b5a 0x3afc55586b71ea1 0xc4c441888114ba) (w 0x2544296886a8b83 0x12a40fb85c111aa 0x220c73f883b1472 0x2c5c549861f069e)) (q (w 0x1a7419d85730f1e 0x24bc4a8886a8953 0xcec2bc84a90856 0x151418185188ae7) (w 0x15cc401892d14f6 0x213415a84a90856 0x221419d85790d3a 0x5fc06689bc856b)))) (q (q (q (w 0x50616c81408953 0x14661ff8c0d1701 0x10d460a86b11995 0xacc5d045458b56) (w 0x161e31585868ae7 0x170650c854b1d5d 0x170e6e28541177d 0x10aa2e0c3df0b81)) (q (w 0x2e9457c45c78f1e 0x18cc0dc839a8bbf 0x39646fb8a768737 0xbf44de830302ee) (w 0x12a4066888f0c1a 0x940f245e18982 0x1b0460b81bb099e 0x3843348285001e))) (q (q (w 0x2dd468c82b10552 0x961378d5d05ba 0x1afa0ddc46108dd 0x6ac4eb41e59aba) (w 0x7c01b883688df 0x230c6b640379092 0x197a2fac67b0ad2 0x14ac2158c550c62)) (q (w 0x14ae2b48cf50a76 0x2acc4678aff080d 0x65c1e78ad4880f 0x11ac2fa41978c36) (w 0x12d427c82430dc2 0x5cc71643cf8ad2 0x28d4321878e8a77 0x1a8c21545f58ad2))))) (q (q (q (q (w 0x19ec2b48cfd0dbe 0x39c4588e2a8bef 0x11bc16083d90c3e 0x17ee2b481ab1432) (w 0x2463f680910fc5 0x29c2f1804b1c55 0x199431588b10cf2 0x1932053c5691526)) (q (w 0x10ac2fec4990c2a 0xa8a2ffc0a707ea 0x16541d483a705ca 0x193421f84d909a6) (w 0x10ac62585330932 0x189462886670d4a 0x22cc31582511776 0x1fc44e087e48b2b))) (q (q (w 0x3f40268e2a8c2f 0x2ecc6b48197001e 0x294410686670cd2 0x33f4215867d0ad2) (w 0x8e2088c11106e2 0x5b40cbc7890f2a 0x13e40cb420d89f2 0x8e63ca8f28832f)) (q (w 0x10aa30dc9250fd9 0x1b7c51f86a3088a 0x8e42d244458dc2 0x63449945a59026) (w 0x18f60c782ac8c3b 0x19bc235804d0a31 0xe0c27889f509de 0x253a235c67d0afa)))) (q (q (q (w 0x3f616a81bd01fa 0xd1616a83450c39 0xc9c42d82c510f1 0x1b2228cc869000e) (w 0xc9c534461d869e 0x34fc64784ec8c7f 0x19ec36f86e10cce 0x272460885448cbf)) (q (w 0x1fe44c888d5107a 0x20f2330c6a7107e 0xb1642182c5064e 0x20d2221c3150885) (w 0x36cc0c442c5858a 0x62613b888918fa 0x255c338cdb30d91 0x26ea342c6bb0606))) (q (q (w 0x1c34281890ce2 0x19c6685842a8313 0x11c623884850855 0x10b42bc8b9f0cc1) (w 0x20d453d87fc890b 0x4c421584850cc3 0x27433844858af2 0x8c3ff8a7b0706)) (q (w 0x6243f14023890a 0x143c4a880230fce 0x10aa011c0070d0e 0x19ec2bc81310872) (w 0x1a1c28780230fce 0x37042354023800e 0x1a1c33d80fb0afa 0x110e22187f08313)))))) (q (q (q (q (q (w 0x11ae003863f0fe1 0xb140c485190fe1 0x1c343850f08d6 0x2c3ef41898046) (w 0x11ae16887ea858b 0x1ac422fc01908bd 0x16ac66a89bb0c0a 0xed45c28ecd0f8e)) (q (w 0x1f8c3f682d10fd6 0x8e01181890fe2 0x15742c48c77120d 0x81c3b58bfb06a2) (w 0x9dc63e83151b02 0x6265bd866b0032 0x1f92242cbf519f5 0x28a2011c7e10046))) (q (q (w 0xd44076855d1d96 0x19ac18a82070726 0x15761d78c908a33 0x1fc21b0cb4106c1) (w 0x2f9c708463f9e1e 0x30bc4224671930e 0x33fc3f887d917ce 0x19ec011863f0fbe)) (q (w 0x3844362468593ca 0x24fa344c5790c26 0x18cc21581f505fe 0x1a6c2bc89c50d12) (w 0xc0c3f882ff8802 0x2044af86de8d13 0x1a1433d8569062a 0x18742fb46978046)))) (q (q (q (w 0x1f6428c81511c5a 0x1f7c4ab80c70fda 0xc5400389430d2e 0x1a1467880230ad2) (w 0x142a011c0070fce 0x30a43f8450b99fa 0x10aa342c0230a33 0xed44f04697810e)) (q (w 0xb8234dc2d10fd6 0x16ac47086b108be 0x1fac1da8b851d9a 0x1fb434d831905a2) (w 0x1492011c6850046 0x1bea170c6a30976 0x117e215848d0c62 0x19ec2b483ed05c2))) (q (q (w 0x1f9c01187e28a4b 0x15a43384023800e 0x8c3f246718cf6 0xd3c414803e8047) (w 0x8e01187e0807f 0x502342cb210fe1 0x19ec3f887df06d6 0xddc2be865e8d37)) (q (w 0x5041cd8a528d6f 0x23943ef87d906e2 0x143c35b4141870e 0x1fc21cdc0230d0e) (w 0x33c40a046b9918e 0xbfa34dc67b0d36 0x1a6c01146bf86d6 0x14ec2fa845e8d37))))) (q (q (q (q (w 0x19ec3f88d570fb2 0x117e35f856904de 0x1a6a2fac3031b19 0x117e011839b08be) (w 0x9bc2d1c3370b45 0x15a448a845f0046 0x2d4a011c0230736 0x8c3f2439b8c3e)) (q (w 0x10aa011c7e51782 0x1a742bc898d092a 0x1b1c2b9445f8cf6 0x8e2b18022892b) (w 0x15ce3ec8cf10fe1 0x240c249831f151d 0x161c42a469b92ae 0x8e45980228b0f))) (q (q (w 0x1b5e2bc84390b8d 0x1fc2378c2850551 0x1c1631586f98dae 0x142384c3f50855) (w 0xfec0e0806301f2 0x169c5d5870c80a3 0x1b7a0e0c01901a6 0xd3c07383d91b7a)) (q (w 0x19ec73f89251432 0x199c1ec810087f7 0x40633d84f109de 0x73239fc92501ce) (w 0x1b643df4743847a 0x1bbc11a87488e8f 0x3ec3ef474b8e5a 0x237c337825c8ea3)))) (q (q (q (w 0x97662380fb0cd2 0xb04180834f0735 0x39a4263439b8356 0x36c55882ae8eab) (w 0xf64333820e8ecb 0x39c2b488ab0736 0x356a080c5690202 0x18644f6420f8686)) (q (w 0x4021cdc347032a 0x12b432d410189fe 0x299c56b461984fe 0x4240a5476f84ee) (w 0x9f45a1414b8aee 0x1d0a3b8c2c1057e 0xd2c0ef4743808e 0xae615c8ee88697))) (q (q (w 0x5f40678f1113cd 0x90612087f082fb 0x1dce3f38b150fe1 0x20ca3bbcdf1069e) (w 0x12566f887e7092a 0x1ebc1158e610dcd 0x5e40ae856506ca 0xbcc1938b8702c2)) (q (w 0x33c06389df098a 0x8c36383151412 0x102c50d415d8eee 0x77c6088c5b002a) (w 0x113c1158a2303b6 0x3394412858906ca 0x2e1c3ef800b0b1a 0x57426e80230d8e))))))))) (q (q (q (q (q (q (q (q (w 0x5763f48bc10eee 0x193c0bc8efb06c1 0x131a3bec6af05e6 0x3bec0ed8655052e) (w 0x1df418f836115ee 0xd86396817d046a 0x1df66008dc91531 0x20cc5e5833d0ff1)) (q (w 0x2eea19ec67b0d8e 0xd3c1b087ed0afa 0x1ddc01186c702ba 0x1f7c3be87e086c3) (w 0x2f040ae83610eef 0x1cb447d415d8fd2 0x3ed47408925006a 0x1e2e58a889286c3))) (q (q (w 0xd843c58db70fe1 0x13740ae834f0046 0x15e421c8b1a8f23 0x10e63f8867b162e) (w 0x32423c8c34f0f22 0x278422b87938866 0xc5413b832702c2 0x1eee5d58e228f57)) (q (w 0x543dd83191b35 0x1f0674081ab03b6 0x16320afc15f13c1 0xe2c41285891af6) (w 0x2eac3a787af02be 0x1fb23edc35506a2 0x1f6c719868d1dfa 0x1e443d5834f0f82)))) (q (q (q (w 0x8c0ae835106aa 0x192476a86468f83 0x2c0c60d85ab1566 0x1403046478356) (w 0x55c2dc80d103c2 0xe5c4f086b31eea 0x1638686fd0f06 0x16d4788861901a1)) (q (w 0x123c608869119d2 0x16242c6844f120e 0x1c34002831b0716 0xf941aa83511756) (w 0x1f0408f8005970a 0xd543c887ab09ba 0x186011815d06a2 0xd443a288870f75))) (q (q (w 0x337c400411f86aa 0x19241cb887902ae 0x541b0811f0402 0x1fc474081ab03b6) (w 0xd3c3638df10482 0x47e030815d0046 0xd543d580050fb5 0x234a002c00706a2)) (q (w 0x34340ed8b050342 0x55c3e782051002 0xc64672828f0d66 0xd3c003800503ee) (w 0xd5408f87ab00c2 0x16011815d06a2 0x18658a868510a9 0x47e1a78df10fce))))) (q (q (q (q (w 0xd447d4241800a 0x27fc0ef872d1f6a 0x8d4396845706f6 0x299a1b0cfb504ee) (w 0x1594379873b076e 0x194c34987af0f66 0x57c35989df1eea 0xe2e3c186af13c2)) (q (w 0x120a1dbc89113b1 0x1b9c3d6882500aa 0xc941db80c5023a 0x1cd43cb87b30ec2) (w 0x62c39887390e76 0xbb44e181db03be 0x3dd4265438b8716 0x299c5a145659e22))) (q (q (w 0x1acc32986930b72 0x2762348c6af13c2 0x2ac15f46fd940a 0x359c068470d84fe) (w 0x16e46084761864a 0x1634227848f1446 0x1c343b0811d0b12 0xbb44e181db0dfa)) (q (w 0xd841c58b850d22 0x56c2c643618aca 0x3141c5c40b00ba 0x1dd4375872f0782) (w 0x6a41b187690eda 0x10cc10281db03c2 0x15943c189e10d66 0x157a205c1e703d2)))) (q (q (q (w 0xe2c1e0841d17e2 0x1db43ba872f0f3e 0x316c45283630ed2 0x804191820903c2) (w 0x79c0f485650816 0x5ec3028aee8403 0x2782100c3610402 0x8021b0c7830036)) (q (w 0x57401186c709ba 0x1fa45e08241000a 0x57620087f0800b 0xd8e0028241869e) (w 0x1c1b1863f1071 0x18243554363800a 0x540c5873b0f66 0xd9411581db03be))) (q (q (w 0x1b1c35783150612 0x10b434683630046 0x19ec36f86a30856 0x141a78cfd0ad2) (w 0xf061f68ad28717 0xc241b2822b1556 0x10ac1c586a70d5e 0x1a34351861f0c56)) (q (w 0x19ec2b486df0dc2 0xd3c0028cfd0d8e 0x2cc4357438b86c6 0x142c52a83ed0d1a) (w 0x14003834f0ae2 0xe2c41c867d070e 0x4421b1c00706c6 0x2154088c0710806)))))) (q (q (q (q (q (w 0xe2e01186871086 0x185a1e9c3d30b1d 0x10ac3f082f50a76 0x15a467e86df0d46) (w 0xd3c205c4010cf6 0x141b180070fce 0x10b464886aa86c7 0x113c58183c0889f)) (q (w 0x1a8c21587f10d5e 0x1b7c30f862b0d1a 0x19ec20085690dc2 0xd543f3802319fa) (w 0xaa21a8c34f06a2 0x213c17383fb032a 0xf4a1e0c2b310a2 0x18546b489b3032a))) (q (q (w 0x4042f9888887a7 0x9a41d182e507a6 0x1a1c35783030782 0x19a433280230566) (w 0x10ac370862b0d1a 0x2b4467e86df0d46 0x1c3f385690cf6 0x1abc13485f48783)) (q (w 0x2b440118b0310a2 0x1b84315861f0d1a 0x1f9c2b4867b0dbe 0x1fc41e9c3c1000e) (w 0xd8c1a887e70802 0xd461a78005000e 0x1f9c33d856915a1 0x14003835103ee)))) (q (q (q (w 0xc541624005869e 0xe541c8877306a3 0x176a1b1c007000a 0x194432a89cb0b92) (w 0x322c14b84c70996 0x2bdc4ce81db03be 0x5f6396817d046a 0x201a200c3630fc1)) (q (w 0x1abc0be830316c2 0x1a345dd802319e2 0x1df43ef417d8dbe 0x1fa448a826902fa) (w 0xd8c030867b0802 0x2e743aa417d8afa 0x159474081ab006a 0xf640738dbe86c7))) (q (q (w 0x11bc5be82c10c3e 0x2e44200c67b0356 0x1cb41bd444f962e 0x1fb2247c98f046a) (w 0x8c200850b9776 0x123a0bec00502fa 0x15f40be44019f6a 0x1fb43ee8af682fb)) (q (w 0x2a4c396811b133a 0xc14181869d0d76 0x46e00280230722 0x2cf22afc3831085) (w 0x15f446e855f0236 0xdc442a411b82fa 0x2c6424a458f9086 0x5f408d84958d8e))))) (q (q (q (q (w 0xe541a883908237 0x17d61c1883286a3 0x17d2304c0570e25 0xd4431fc6c71632) (w 0x46e0be80050236 0x2a4c30f846f0fd9 0x15f434e8023011e 0x1f8c1f287ea86a3)) (q (w 0xd8c3f685ed0bca 0x1fc418a81570cf6 0x8c1ca839106a2 0x159461f857d000a) (w 0x1fa408d80050046 0x224c590885086a3 0x161a348c0231cfe 0x1a4431589790bbe))) (q (q (w 0x11ba2c3c6c70cf6 0x1fc4428808f0c3e 0x1c1401186c7172e 0x11be2be867b0b0e) (w 0x387426285b90b91 0x131c062865313b6 0xd8c15d81db173a 0x31674081ab16fa)) (q (w 0x30121b1c37710a1 0x18ac2f6867b1162 0x19ec34380c506c6 0x39c011800508de) (w 0x3141bb8b8a818b 0x11bc2008565187e 0x8c0be80050d8e 0x1c3f383510236)))) (q (q (q (w 0x1c06587e6818b 0x182062c0c503ee 0x1c3f38061892a 0x1c23787e68237) (w 0xd4613b845682fb 0xd8e35782090d55 0xe4418182ff0abd 0x576062800502ba)) (q (w 0x1f9a17fc00b0729 0xaa20aec00702ba 0x1a9437d82e71252 0x123431886db0cd2) (w 0x38b42fb82e10856 0x5440058303159e 0x8c34383950722 0x15a433d86a7070e))) (q (q (w 0x14062815d1d3a 0xb8417f840485c3 0x576002815d1d3a 0x31400286890721) (w 0x18ac716880685c3 0xbfe2b486e10bee 0x86405384610855 0x24a40ce81ef0bfa)) (q (w 0x1a9417389710552 0x9442f28a930cd2 0xbfc3f685690c56 0x17ec1708e9d0636) (w 0x54415983870d0e 0x5741c88303072a 0x2f040028023018a 0x1b84315838a814f))))))) (q (q (q (q (q (q (w 0x1f820aec569162e 0x163c0ae42198d7e 0xfb43fd415d8432 0x1fe210cc5690bee) (w 0x33c410c853b0222 0x17dc0ae80230d0e 0x4462b486e10c56 0x29c003840b0fcd)) (q (w 0x29c2fa815d818a 0x5760ae86c71632 0x8662b482f50fc1 0x1f9c2b483d3089d) (w 0x1f82170c023000e 0x5741708377014e 0x1600280c5014e 0x37c43f88d2f1071))) (q (q (w 0x276c70e8c90814f 0x15e44c888d4818b 0x5843c989e082bb 0x210c0b0c315046a) (w 0x16cc4a887f902ba 0xbd64fb8b1685c3 0x1fc217fc0070ee5 0x91c12682e1173e)) (q (w 0x3912170c023000a 0x1d2435787470c9e 0x250c1268247170e 0x16cc0b0438b862a) (w 0x14170824d048e 0xb8621c81618046 0x210c35d88d91a35 0xd3c1c185b30d8e)))) (q (q (q (w 0x8c1c382b505c2 0x11dc59a416182c2 0xe3c412858d0906 0x1d3c3cb87af02be) (w 0xb865c3874d0de6 0x16cc123824d0fd2 0x584002802304a6 0x2bdc02a81dc82c3)) (q (w 0x33c14b86d90fda 0x2dac3d783b702be 0x2e0c39687490de6 0x57e0118235000a) (w 0xede3578ef10fd9 0x131414b85c903b9 0x2dcc32a84c71c3a 0x89439685d91de2))) (q (q (w 0x372c42844018452 0xc0c20087d3100e 0x8941148249076e 0x33c4002824502be) (w 0x33c419e415f8046 0x1ddc0afc15f0706 0x1fa40b080610b66 0x3aa422f883482c3)) (q (w 0x20fc41e88430ff2 0x8941c182fe844b 0x58428c802312a2 0x1e5c162848282c3) (w 0xc9c5c283e517fa 0x91c12982e1170e 0x5843f48225849a 0x196a0b0c0050046))))) (q (q (q (q (w 0xa4c3f685ab0936 0x2bbc17989bd0d52 0x1ddc011815f02fe 0x1f9c0b080610fd2) (w 0xbd42214061800e 0x1473f834f071a 0x574403415f8046 0x57667f815f1126)) (q (w 0x1aec36b86331301 0x5760ae87f10cf6 0x37920afc57d07f5 0x57c444878b0c3a) (w 0x57428c8023000e 0x1841c382b51782 0x47c0be415d8046 0x2d0a08fc15d00c2))) (q (q (w 0x8d424782270f56 0x1fb20aecb831f6a 0xb845c283e50c8e 0x5745c18253048e) (w 0x57e3638023000a 0x194c32c827d0189 0x2d0c5a28b4e818b 0x6ac6fe80c50576)) (q (w 0x33744c540c59706 0x2e142d586471daa 0x1fb40d58dfd018a 0x8c00286c702be) (w 0x18408f87e9000e 0x94c12382e080c3 0x157c17f40c59706 0x57e2f28060823f)))) (q (q (q (w 0x198424e8c5f0fa1 0x10ac30885ed0c9a 0x91401185790f1e 0x254408f862b000a) (w 0x8c002825300c2 0x18ac33c86f902be 0x17b442d411f80c2 0x47c053887918be)) (q (w 0x1c030802302be 0xe3c1e340a78236 0x152c2158eff0c22 0x1b5c047878f069e) (w 0x19e412285791b6e 0xe24364408f8c56 0x1fc208dc7031bca 0x29c0308005011e))) (q (q (w 0x46c4fd408f8046 0x23c3f885e514c2 0x29c0038061000a 0x2e94370408f8046) (w 0x5f43f3834f1b6e 0x18431586c7011e 0x23e3f480a7000e 0x29e42788b71009)) (q (w 0x33c405384190439 0x23c11287e700c2 0x57c0038023000a 0x1401182250eee) (w 0x2ac61f40a7811e 0xe3c3c1836101a2 0xf94241838d02ae 0x1d345c2870f0f2e)))))) (q (q (q (q (q (w 0x91c0628b870e92 0x2daa062cb8304a6 0x196417782bb044e 0x262c4f08bd903a6) (w 0x1fac10e83b511c2 0x5745c180c502be 0x1401186c7014e 0x1863f4808f00c2)) (q (w 0x3b3428481d90899 0x2e1412383b511c2 0x1fc43388060811f 0x17fa053c0070fce) (w 0x46e0f7862b04a2 0x1412285250ff9 0x201a08fc061014e 0x91408f838b0a4a))) (q (q (w 0x33c40118061000a 0x17cc402411f814e 0x29c678811f0a56 0x1dc3e5411f80c2) (w 0x257a0afc3430442 0x1f6436f81618636 0x1f1433d815f0102 0x1f7c5d9860f0ad2)) (q (w 0x9140538253023e 0x1fac0118061000a 0x29c0478004823f 0x34943e5408f8046) (w 0x23c3f1849f09fe 0x184002802304a6 0x3c743ef408f823e 0x322a047c08f00c2)))) (q (q (q (w 0x6ac2fd834f0712 0x29c2b4867b0fda 0x1840028023011e 0x57e25087ca823f) (w 0xb9c15489710339 0x180464686ad0606 0xfd421584990c9a 0x1a344d7823b0bc6)) (q (w 0x1b842f286650cd2 0x18ac1288a930236 0x29c1228687023e 0x19ec0028023070e) (w 0x23c15980610ad2 0x18fc088408f9782 0x1c04787e70432 0x262c1e0411180c2))) (q (q (w 0x6ac2fd8b9d069e 0x15a433d80a70fda 0x23c3f380230222 0xf4a08fc061000e) (w 0x29c43085fb069e 0x184003808f0fce 0x29e08f81110046 0x4046a1816d10a1)) (q (w 0x1f9c0118111014e 0x8e0308007011e 0x1b841b8811b1229 0x9143f085690c56) (w 0x1c04787e7000a 0x163f2802300c2 0x15bc3ae85511c51 0xd5407687490572))))) (q (q (q (q (w 0xa3c7808c490612 0x8e0ac83f904a6 0x18631583771a11 0x10fc4ab83030a3d) (w 0x14fc68f84d30182 0x29e2d3866a811f 0x2dea076c0f91a71 0x28ac4c340a7814e)) (q (w 0x40633d892f0af2 0x19c0968105001d 0x35842a0807900c6 0x3214007410584e2) (w 0x124404380f901e6 0xd3c082842b08e2 0x27c053813b04e2 0x3040a881570242))) (q (q (w 0x1fb43f88b7b0312 0x40426087df0fc6 0xf6420340a7800a 0x181407c84f7170e) (w 0xf342dd8b9b001e 0x1fac5ea85ab075a 0x2c2421582d10a82 0x12d433d86c70276)) (q (w 0xc6c5b440f3800a 0xb4420387ea820b 0x13dc1ec8b8719ca 0x1fc425a867b0d8e) (w 0x44622580050202 0xc0c5fd897f0d59 0x1b94334868d055e 0x3024007818f027a)))) (q (q (q (w 0x44407380f90b52 0x2c24079844b0c62 0x1dac08287d91972 0x1408087f10cf6) (w 0x3c03c85ae81e7 0x3a088c1430856 0x21c6b2847307ee 0x9c408886310922)) (q (w 0x48404f83850276 0x1f8c3f680f302a2 0x1fa400280a70fbe 0x12c27b40a78fc2) (w 0x58c08840f39d72 0x19c03984668223 0x4160ab81048237 0x27fc1a781a10dfd))) (q (q (w 0xfd427b80e7117a 0x1425a867b0c6e 0x245c4988c54823f 0x22a427d847d0216) (w 0x29e2b180a68217 0xffc0a7800d0225 0x1f62006c049073a 0x1b7c346868512a6)) (q (w 0x29c33d8377116e 0x1408087f08227 0x44e45981128243 0x105414383bf17c9) (w 0x16c448b89550216 0x17cc4648d2709da 0x9bc2d18c128217 0x22cc089867b014e)))))))) (q (q (q (q (q (q (w 0x37606e896a814f 0x504240832112bd 0x3b72089c2b30fc2 0x2232096c1e917ea) (w 0x224c47b85ab05a2 0x236c1ec83830202 0x4f600284b501f6 0x81c1b286931355)) (q (w 0xc541cb8393044e 0x44c0a882b30d8e 0x236c024814d0cf6 0x3ec1c18005096a) (w 0x145b380a7027a 0x265a089c8b3014e 0x38431e413d92aa 0x3f409e80f5001e))) (q (q (w 0x29c089828305aa 0xf3a053c67b000a 0x16040cb88b3026e 0x1433d80a7005a) (w 0x1c340d58948814f 0x41438181c10fd6 0x130418a866b16f6 0x2efa07ac351000a)) (q (w 0x19340608541086e 0x254c30a8de50fb2 0x1794346842b0fd6 0x18ac549811f0f1e) (w 0x304c1fd82690fda 0x143ef80f50fc2 0x3d609080a70cf6 0x3ec46d81630a71)))) (q (q (q (w 0x41414787d90f96 0x12d404087e1062a 0x1407a80a70242 0x44c1c1825c8227) (w 0x1a1c05380f505d2 0x47e65488da8227 0x7c446d88b70019 0x1204351867b1826)) (q (w 0x1b843188bbb0cbe 0x1425a811306e2 0x4143ec411381ea 0x1faa0a0c7e1027b) (w 0x11120a7c7e11512 0x33ac060802b0e6e 0x304c1b884811932 0x3c1e487f1029e))) (q (q (w 0x22a42f98d271cae 0x19ec07a811309f6 0x1408080a7096a 0x35940a1402b8fd2) (w 0x3e478140f582c6 0x58c28180f5001e 0x19ec23a847f0f96 0x3582089cb09096a)) (q (w 0x3b427b842b008a 0x343407a800f01f2 0x44c2c68151013e 0x4143ec8b090276) (w 0x1425a867b0fc2 0x1f2a07ac1210056 0x22dc60c87d91c4e 0x3d4609833706ee))))) (q (q (q (q (w 0x3d63f1802b0cf6 0x19ec27d83ef0215 0xac35380f5096a 0xae3f48121000a) (w 0x22f207ac1011085 0x160407380f50482 0x3b8a07ac0050056 0x1f844088b7b143a)) (q (w 0xac27c84b50fda 0x16541e74101800a 0x1cfc45e834f0202 0x19ec34380f50fbe) (w 0x160407384f9005a 0x3d605380050056 0x20443ef8a190fd9 0x135468f85270856))) (q (q (w 0x230c05380f512aa 0x90c1ec84f9096a 0xa9c002867b0056 0x2efa015c02b000a) (w 0x15f401540a79b8a 0x21d44a888088057 0xac3f940f590ae 0x42e1ab80308203)) (q (w 0x1e9c72b8075001d 0x42c0b180330fbe 0x11d423f87cb11ea 0x15542a584dd0b1a) (w 0x1fc203ac76b187a 0xc41a782c31ea6 0x9bc0b2841b0fbe 0x143c61c80750fc2)))) (q (q (q (w 0x160c26e86870aaa 0x255a03ac1010ed6 0x1622089c9030ec6 0x2ac53e407580ea) (w 0x1a5c05241218dde 0x1d603a87e4814b 0x2960b18d610149 0xbf203ac0750fc5)) (q (w 0x3344dd89bd088e 0x1ce447a80010fb2 0x15543b5875d187a 0x162403a81010a9e) (w 0x10aa03ac7e30fca 0x3584052814f8922 0x22cc65640a584e2 0x18c033800f097a))) (q (q (w 0x1f7c3a88683014a 0x1fc44c6890f0216 0x1a1c4dc850f013e 0x4040a8858309ba) (w 0x130c52b417d80ea 0x43439183af076a 0x203a0c4c2771b1e 0xe84131825901f6)) (q (w 0x23943ef868306de 0x2d20e0c7e102a2 0xe9a05ac3030682 0x243c0a88031069e) (w 0x2d40e0826f03a7 0x1374080817d0fc2 0x7437540b580ea 0x38d436487190996)))))) (q (q (q (q (w 0x5f639682770076 0x2d63f280b50fc5 0x1f820e0c1b91591 0x23943ef85731476) (w 0x1d405a81511d62 0x3d41ab817c83b3 0x2d401584dd070e 0xc7463c40f583b2)) (q (w 0x358c01884cb0956 0x1fec48780cd1346 0xebc576417d908e 0x9b418181d2840f) (w 0x1f8c22d81b712ae 0x1d426e810102fa 0x1f9407a81d9016a 0x114c118890680eb))) (q (q (w 0xc14188841119d2 0x25dc3b58099052e 0x3c04291805d08fe 0x2660ac8253051e) (w 0x15ec092882b0855 0xdfc04287a7028a 0x58c07d83350692 0x15ec70a40b5931a)) (q (w 0x3ec2488087141e 0x13c46d40f582c6 0xb342a5837f039a 0x199c3348e6d0596) (w 0x1824208404f8d06 0x193c2eb4125881a 0x5f6763862107ba 0x74e02b81ad03b9)))) (q (q (w 0x1fc43f58b710fc1 0x2d4027853083b3 0x1fc43f5860d01ea 0x26e404c82e90f96) (w 0x26607d8687070e 0x1f843e5836f1839 0xeac04c42198fe2 0x87623f82188133)) (q (w 0x13bc1ec8bf7024a 0x1cb42a5854f01f6 0x1612092cc5f121e 0x26409283e7043a) (w 0x4043ef850f18be 0x1f8c03a85830d0e 0x33c42f088968133 0x92c5831012)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17114497145),(3,8120885333),(5,100609676443681),(6,38219808113555790971917850469559910556),(8,139102516093015),(11,11953868503918762827785),(14,37936842579973),(15,139103321989175),(16,972895731307323525),(17,37782510923156366763040785),(18,76472491149949824915636264),(21,17114521721),(22,123709488275657),(24,25995041419527965150470197),(27,1139534415010627648),(28,24181209923200708931395602),(29,34088551882759),(31,77077322499184374258851895),(32,9408668240540165390376),(33,7674597723771606499463),(36,126457260597391),(38,9076694405056833142919),(39,621515420888817453818830643241),(40,1040449721154461736),(41,2576168106353267232478300077391904),(44,2089303612808252278287980057387012),(47,31133049948873632766033936),(48,140203236532417),(49,79723788034088),(50,110510717673609),(51,79723788017704),(52,5132066189153364055153908955275317),(53,110510650499112),(54,900795251014271017),(55,37782658546637556284629009),(56,123708011126856),(58,64987585124560023427915816),(61,571987392802971689),(62,74357719596926305678991495),(63,980468157966578024442530897949),(64,105015642398841),(68,76472970819351584565690556),(70,12483698833),(71,626473225712081155448010891317),(72,8486403054310846292009),(73,123709958094993),(74,441397847418920998),(75,563017030543646797),(76,4361243011813849945744706720153653),(77,118761685901447),(78,17114554551),(79,123154966519841),(81,7674638256168252833927),(82,8043501078399138463784),(83,69219120722232883017269396),(86,1031427681042202664),(90,9335020879133048807569),(91,572008833883758630),(92,74357276821028091041325203),(93,69825900978223),(94,14228070487),(95,1121514519011074100),(98,309514329408709980228730363945),(101,17114521772),(106,86321663205428),(107,3099219652964123844614),(108,117107988783156),(109,86321663090740),(110,8449599695888791609477),(111,900775456515850260),(112,117107988668468),(113,702643465285042229),(114,9335065929423443378321),(117,139102516387892),(118,9076798001593970188423),(120,9187478466036428816584),(121,4990042282019698233650276585496711),(122,968387731620339857),(126,968374534258720808),(128,14429438073),(129,1148557008100360244),(130,68725986828317),(133,314462765019906117789729349685),(134,15089796980401340850194),(135,986406527840714899),(136,4422097672195857611695935171207208),(137,307028474695958181911736844308),(140,38388006895679900590964765),(141,62568405139633267327148072),(143,313096668005384477856430002138355535683729),(144,65968862002038371337840084454058541060),(145,110513871790215),(146,76772545497186835041263657),(147,547235391754325861582085693575),(149,8707709974639616860300),(150,37782621617138756137476149),(151,8043753310768690602117),(152,9408875425917187055816),(154,1040435979809603719),(157,140202431127709),(158,85770296369217),(159,77077249207642526774820997),(160,105563586273377),(161,7933059331675972051077),(165,9408825852231861542964),(167,119860794851473),(174,38085775386715454844575785),(175,1148541614534762512),(176,137997098426397),(183,869298094524833937),(184,1013431976714281105),(190,572013784035090505),(194,454903698095767557),(195,10773132750418941878293),(196,4560668469173280419795134489258326790290710546),(198,95118829191208),(199,90718635196456),(200,8449437548705657290792),(201,95118829854772),(202,125905692565556),(203,123709488275616),(204,125905155432500),(205,572017632728301606),(206,1026915284114505769),(207,1026911433608568873),(210,1139534415481471191),(216,1121520017173307552),(217,554003234219024457),(218,25389656068923176257732614),(219,85771571437601),(220,100617059360808),(221,609137833884810180351634047126),(222,100616522227752),(223,127005875298344),(224,9334921799941246738472),(227,69825297080375),(228,122106193690957169941643293),(229,1130498624762978356),(230,1035923583015108649),(231,1035927981061619753),(232,864792845494951977),(233,463910896545333255),(234,69827377356839),(235,38385719337267581029810204),(236,990878238006607936),(241,2140043014223769698320),(242,1139548160517480500),(246,220455974060076),(249,139104865656919),(254,9335083946571133788180),(255,4686035973815725793318),(256,20937876474999244119758200008595603497),(257,106115287662644),(259,2576078971043255406896597051039788),(261,4685968447310448222249),(262,123709488275649),(263,8449410521610939695156),(264,572013784303329327),(265,51682885427219),(266,116558701961237),(268,824245051793604624),(269,8449568153646620778548),(271,1148557009911996468),(278,572013781216280623),(279,38388006918205595376345110),(281,56629546967087),(282,8389091381),(284,8302039254647753506976),(287,9408960997608440389684),(293,222853690697250034379781521457),(295,391853303446970375),(296,140203236532443),(298,631424987086748312311124402310),(299,835684),(300,106114751782952),(301,97318524297256),(303,990898032773144724),(306,631423776611231038910478983220),(307,106115355779217),(310,106114751537192),(311,12953460776),(312,11879456808),(320,7859182271294428389428),(321,12282388532),(322,12550823988),(323,12013690932),(325,38386973769909437672554528),(326,77077138351537698848776244),(327,436884902009708561),(328,85771907293237),(330,123709488177345),(333,68177841807444),(336,1013427027636887685),(337,103916265185332),(338,572025879065714767),(341,846777896961998900),(342,828760198978109492),(343,846774597487591476),(344,846777896022474804),(347,9076766462650938220722),(353,14905541237433698803765),(354,35737752207393),(355,855785096552431766),(359,828757449729155124),(360,1876008),(361,869295341517209652),(362,101717106917416),(363,136901614297140),(364,106115288719400),(365,136901614297152),(366,106115287646248),(367,136902151184436),(369,4686035973815725793288),(370,1116994424627699753),(371,1116998273120780329),(372,1116998273119723561),(373,139652339761278),(375,33539064520742),(376,563003834994483255),(379,609136020532996767301737037958),(380,20272978535754455203817894705942085676),(381,85770430816321),(382,46733271146516),(384,495452587550908438),(389,3726530563505608007709),(395,292758717542432797),(404,37478951172067865758367772),(405,9335065932723656401095),(406,106115221397649),(408,103916399468596),(409,139100906020916),(410,139100905914525),(411,106115557072948),(412,1126006022265348148),(413,1139533865389334624),(414,9408807851571609518108),(418,1139511322648936488),(419,139100905775156),(421,26391030841349),(422,77078282130749906077515828),(424,562980193548214313),(428,572025879065534511),(433,8389607469),(434,4648863265240792809516),(435,85768417296449),(436,2028478672056640181063602672287760),(437,1148557007630377149),(438,1139536058171293783),(442,15369576488),(444,572024229798363183),(445,17531453724441157293981700),(446,15053007084392475664460),(461,76473007492139706985095220),(463,1002842053219675251196144762956),(466,139101174431904),(469,1892452),(473,314474553005990649944881946668),(481,123708011642932),(482,8191327264457341583492),(485,8449581680390233628820),(493,2048704128861739008102404838277124),(496,8080633274370245238932),(499,4686035999657739141193),(501,12953329760),(502,123709957972125),(504,7969961829224622252167),(505,571992889958408224),(508,562985690569449504),(510,1076416942569087049),(523,1139527816062410804),(525,64986884071754269598130216),(528,869299194170900625),(529,224306412503116),(530,869299193969377320),(531,1144037465621446861),(532,1121520016971981000),(538,486445391383535689),(541,130299040931876),(542,55617339886179601522991145),(548,9335043405928150999180),(552,69827377635407),(554,1139516820878729288),(555,562979093835259945),(556,4095636603756207259692),(557,85767611654165),(558,1139534415145738326),(560,129756265242800),(561,4686035998007196393489),(562,2361467000100808409132),(564,8707709976289488240677),(565,819240),(566,1139528917520556215),(574,7969952819826344042629),(576,1148555358832697527),(578,309515236287600690278607208492),(579,9261238420729274294334),(581,15100813376),(583,309510701782655871854244601860),(585,68723436593172),(587,7121298999746991915048),(596,454910295165706269),(599,69827377741871),(603,117112150016204),(604,68916741670850387210559620),(607,9335083923479846879284),(612,269896621115914097256099651621),(614,13503588686185123004494),(616,314474552969038610054706028588),(623,572025877320769606),(625,1121520016703365172),(626,2535603288052326241976796079046700),(627,67625804152854),(629,274745968568901670),(631,999917878962077846),(633,2576175533993207837397064383651884),(634,1148554808674230324),(641,77076695566629534834950196),(645,140202632265830),(648,1148519072331612183),(649,2039848),(650,6494042131851214160008),(651,309503447969474753250602401796),(654,139102986444973),(655,9335178530960543686844),(656,8449581681490282053765),(657,328798509677707281),(660,6789203541231037005876),(663,2089338275129315352929532280946729),(674,307040263309277058466369314884),(675,66498890031566697129222185),(676,1135030266232430748),(686,269901154845978558897842405420),(689,1646632),(694,1148541614803247264),(697,138548934778933),(700,140204712845519),(703,4381532826992848619902537696616486),(704,1148541614467752086),(709,1753173),(712,1013428127953821748),(713,1139531664957341856),(714,631424381959769236288298270902),(715,9187446939737511731252),(719,207992666979528472166406479893),(720,9187451444437255110709),(722,1013428677710053536),(726,12819292332),(731,314474552710833739215743172652),(734,563005485335617581),(735,4612149937022662311958),(736,9408303396187145691177),(737,567042432382932494873013756052),(738,7047228249940882546761),(739,1148548761293275340),(741,4612140917727437406249),(750,67103352950386161659199511),(755,9335178518306226675765),(756,8412179215107318259753),(759,4989950662970815093378419910172745),(763,1148541614467678398),(766,1071980420131061933),(771,563009333827641385),(779,138552693456949),(780,549493036313665555),(781,1035858154422083606),(786,140204511649982),(791,1842040971433844782),(796,140212619958855378489330408779871489957894),(797,702644564997996597),(800,1148557008301629623),(802,140204242903217),(804,463926289976598566),(805,2250741493063529701382),(815,77077507502624395243356350),(821,562985691240636452),(822,626466576952128180762808254664),(824,140204712927447),(844,563001636575420442),(845,309515234996215998633901981700),(856,463924642991120452),(859,9408875424267852382401),(860,123708011151414),(868,3173222820734921252885),(876,1787975784867209222),(880,140203706269886),(881,311992023466418580665611681865),(883,213856219611140),(884,4827785482278566801817606686490711),(885,216055242866692),(886,243207025469734916),(887,218254266122244),(888,846779546632224820),(889,213858904293420),(890,222652312633348),(891,3318039),(896,97926681115946059326627910),(897,454896551404675113),(899,572025874367619093),(900,1040451375120089287),(901,14647178705423942434820),(902,30239120072723),(906,3350805),(907,3186967),(909,3252503),(910,100615448477828),(911,139104060145843),(912,3350807),(913,495452588758982663),(914,292763115857379348),(915,3318043),(918,5704687635),(921,1646692),(922,3252517),(926,454892702778236933),(928,563017027187785773),(929,126455045546025),(930,216057927548972),(932,217707194990636),(933,37782068048165764304257028),(934,222105241501740),(935,224854020571180),(937,869299194305134752),(939,16643711061),(940,38388006747047917942849564),(941,216060075294796),(942,222657145061452),(943,572025878663061551),(946,66497856856305024539598900),(947,3350845),(949,53331481927712),(951,2029380561430705840134),(952,38083524748825525051768854),(956,53331213426705),(959,631418941461494533986939224198),(960,1035942826683719814),(962,563017027993190445),(964,1013428677844246688),(966,217709342736460),(970,1013430327178862752),(971,3318097),(972,819272),(973,968380035039117478),(974,1004359347591594057),(976,1139531116745236680),(978,1819489987679600669),(979,8191322743263783526545),(980,9408771827179080302737),(988,454900949786730537),(991,18135842856281024290144260),(993,9408668240540568223894),(995,563009333827903561),(996,1148524020133584948),(1002,463926291318824992),(1003,7674750846158937096327),(1006,55531041890309),(1018,563005482785480745),(1019,7969952822025300254868),(1029,8117540287062052216884),(1030,1121514519011033236),(1033,1013428677710028960),(1034,9076653869361651695668),(1035,6936804489577269592116),(1037,562985690300915729),(1038,9076811514592278274198),(1039,8449613206687674122437),(1040,986407079945412756),(1041,9335083942172886859828),(1042,563003285440143392),(1047,1148555360644817089),(1056,626472923923357118407934222493),(1068,76170148956014583069712434),(1085,1139534415213011132),(1100,463922444504809545),(1101,238715522013962260),(1103,69827377741886),(1104,14905261975772418277405),(1105,572017631520391230),(1107,38387195238944507204976679),(1108,1148536116775346377),(1109,463909248217456662),(1110,463922444504735766),(1111,1139534415280136349),(1112,140203706269907),(1113,1892392),(1115,140202162528413),(1116,1130524467246309524),(1117,549710667369639997507639894057),(1119,12953518237),(1122,9334881264244320534580),(1124,968391031362986036),(1125,139103590424753),(1126,12953575596),(1128,140204712886460),(1129,9408695258289840373905),(1131,6936818032816577216652),(1133,999917328870719671),(1134,17114325164),(1136,55531042054180),(1138,101709120978984),(1140,1121518367436087494),(1141,1121520016569147575),(1142,101709120962600),(1143,463924641380319239),(1145,999917878962102407),(1146,14647097643379563339782),(1148,571992890495377430),(1151,1013427027905683604),(1153,30240126828564),(1154,139103590645948),(1155,3320765255823988736044),(1156,1148557009912078527),(1159,69825498570825),(1161,959370087072161844),(1164,1139548159443738676),(1165,1040450275608510599),(1166,9408695262688423854230),(1167,1026935627428962436),(1168,139102919041076),(1169,136903627808952),(1171,121510330744989),(1173,139102986543292),(1175,140204712829133),(1177,846777897297674292),(1178,1121518367771648213),(1180,139102985756733),(1181,69825498669118),(1184,1139534415682797773),(1186,38388006891177951707627582),(1187,140204444418232),(1188,1876070),(1189,8043753310768959438996),(1191,7932928714642998607924),(1192,46733606690845),(1194,117107988676660),(1195,32989040254996),(1196,7969952819276588228756),(1197,8523849788),(1198,136901613240372),(1200,571992890495352870),(1201,35738289020960),(1204,572010484829143110),(1206,4095636601008770613294),(1207,90712930852902),(1208,846777896961876020),(1209,38387195238940657437827113),(1210,292763116058705949),(1211,436900845800923153),(1213,109960826789897),(1214,831925025839625061987854589985),(1216,139100905914420),(1218,32989040255012),(1221,55531042127945),(1222,139102919516317),(1224,139103053660317),(1225,463926291520200745),(1226,59380406591556),(1227,9076626847211917049908),(1228,58337459990946486665846878),(1229,77077544414123640489361580),(1230,454892702644117542),(1231,4685909879623900274705),(1232,8117526774611486638166),(1233,46734747541533),(1234,69822679752751),(1240,1108005919353659542),(1243,8523849836),(1244,69827377504309),(1245,55531042054164),(1246,46732801245204),(1247,314470320990746151607964385324),(1250,139103322087612),(1251,83017289097254),(1256,8449437548707335872564),(1260,68726725189652),(1262,103915527053364),(1264,68725181546556),(1266,1753300),(1269,828760199582089268),(1271,1148524020133707828),(1272,1121500773102043188),(1276,4612140928722553610269),(1279,30240126844950),(1281,59380406591561),(1285,572010484829044787),(1286,69827377405981),(1288,436900845800652817),(1289,9224480046622218576019),(1290,117110270566547),(1291,1013431426824708302),(1294,123709890928846),(1295,9076811516241478590614),(1298,37782510923150869070675997),(1300,255033179546553311831286497284),(1304,8191178622027387027601),(1307,136904298913976),(1308,140202632208556),(1312,1121531562246709432),(1313,106115691372716),(1317,8302003219252859297939),(1324,572025875844210733),(1325,1135012671898640540),(1327,38387490413869084560539692),(1333,1013431976446255264),(1334,1013428677844271264),(1335,1013428677844263072),(1336,8302021240249377882269),(1337,1148541614803321040),(1338,74356059178275094828277920),(1339,1139536612960993444),(1340,8781474434586324025489),(1343,609133602644441497256705409062),(1344,292768063391244305),(1345,69219305198682468769243342),(1346,9408708773487305965734),(1348,563005483121025065),(1349,139105000005820),(1350,463918595878494230),(1352,1148524020200898612),(1353,140204511650014),(1354,360328106927792145),(1355,140203236270257),(1356,106115154313268),(1357,495452589698654246),(1360,1013430876934693071),(1361,8302034753247484936352),(1362,69827377619015),(1363,9076626847213594787892),(1366,564565947767651439914572292244),(1370,463926292795432998),(1371,9335025395928627650612),(1372,9187437916044307701812),(1376,463918596079820822),(1377,116558702747783),(1378,1121500773101920308),(1379,140204243116222),(1382,69827377872958),(1388,55617339782617703767531593),(1389,382848854179086342),(1390,106115490054289),(1392,1013431976714764495),(1393,1148541614803321039),(1396,76473265890680174606803006),(1398,314462765019928638537383469100),(1400,572025878931587117),(1401,9076770979996205965335),(1402,382843355748802580),(1405,106115557081140),(1406,91812442480676),(1409,495452590638030889),(1412,118208037281844),(1413,139102986444974),(1414,25994192765705135744663556),(1415,47832917008403),(1417,69825498669088),(1421,1148540514956067020),(1422,53331616145440),(1423,968389382498730167),(1426,108313439338637),(1427,463922444773285961),(1429,463926291654434857),(1430,8117540287063797243956),(1431,9076667383459068690484),(1433,122609976590540),(1434,15053106169081231933484),(1435,62871559003799854209179781),(1436,1148524020469465248),(1437,436889300727111688),(1438,140204712501300),(1439,9335043375135449325609),(1443,4624934147632914851794180778467380),(1444,990910129817329812),(1445,8117535783463565893684),(1446,9334881264242776244252),(1448,8389091357),(1451,118209782145156),(1452,69827176046639),(1454,8707800048278948495422),(1457,4575283472122610548780),(1461,2361444477154332344336),(1462,3320778767723590647824),(1463,69822948237350),(1468,463909248888594464),(1469,562985691240636436),(1470,463909248687333417),(1471,563017030140936269),(1474,68726255427661),(1475,8389140539),(1476,140200686092433),(1478,56631425687559),(1481,314455812589526081664652034054),(1482,59380540940324),(1484,14942434725584272367692),(1485,463924644199129120),(1489,495452587550883862),(1491,2039910),(1494,106115288719412),(1495,968378385771675814),(1496,2039908),(1498,85770296074293),(1499,1121517267924459716),(1500,69825297129531),(1502,56631627014151),(1503,990910129817288852),(1505,563005483322286121),(1506,14363033721),(1507,572024229395554336),(1508,572025876515348512),(1511,117107988004892),(1512,9186942466203119427625),(1514,8117535783463230349364),(1515,118210453495860),(1516,436889300593090577),(1517,55531042119757),(1518,1013430877136019657),(1519,486445391383273513),(1520,572024229395554366),(1521,69826370822199),(1522,623989487689483388551901184148),(1524,139101979516980),(1525,932341890627543180),(1526,127008023109777),(1529,2039880),(1530,4021840617514677665836),(1531,38388006909196199111761990),(1532,4095636594410358423596),(1534,1819489987478298665),(1537,7084121750183130882103),(1539,292764215503298592),(1540,562985691509088288),(1541,959372835784204340),(1543,314465183056012789434441646124),(1544,6107603012),(1546,56631627382820),(1547,1139548157161881652),(1548,106115624304785),(1549,463926292258414633),(1552,68916741670855888258367620),(1553,8412688192242478899252),(1554,76170591772475986719899784),(1555,139103590383803),(1556,140204712845364),(1557,572025878461554743),(1558,130298906583108),(1560,572025875709927444),(1561,9224385462233481183389),(1562,9408947485158680010804),(1563,68727664549917),(1564,1824027674583752780),(1565,14942434723934132338750),(1566,1783495277937418316),(1568,436900846203641888),(1569,1121517267924459668),(1570,7859141735599918260276),(1571,1148536114828992690),(1572,53331481591825),(1573,12953534641),(1574,572013781216305199),(1575,1148554807130456116),(1577,6788964824609578360884),(1578,981902929958609095),(1579,4686035980413466746921),(1580,562985691710226461),(1581,8389492827),(1582,9076770979996205965513),(1583,454910296507981865),(1584,69827377872990),(1585,936844940499099788),(1586,222852783929048801468572074013),(1589,4787215711312250152694669764755508),(1590,436892599463739424),(1591,572025877454987272),(1592,117661972824128),(1593,563005485335814217),(1597,7674683292164526555269),(1598,463906499438460975),(1599,106115556941876),(1600,8449478081654073696308),(1601,2576106207235092483328596299292701),(1603,292766964148076561),(1608,4021840609816753848364),(1609,53332622712861),(1610,270245117720600596),(1611,1148524020469547165),(1613,8191327264457543008388),(1616,139105000005852),(1619,7010591510958125006983),(1620,569512871704852527901645709457),(1623,1148524019664003133),(1624,9335043348743948935188),(1627,463922444504735782),(1628,117108525670452),(1631,100615448576132),(1634,4989943235330579381096770515427401),(1639,1031445275377049801),(1641,9408839377876499710124),(1642,454917444139032612),(1644,122106193690957170881167389),(1646,255045269948591727323793113092),(1649,53332421566496),(1650,68723839180832),(1653,990910679573217413),(1654,563017029201076269),(1655,69827377504285),(1656,68725181423645),(1657,140202632265903),(1660,1013431976714305681),(1662,140202833731774),(1665,1139540462392582301),(1667,76473782494107423305220253),(1668,140203706294462),(1669,17114456254),(1670,1148515222295814196),(1673,1148557009912283340),(1674,571992890830938160),(1675,9076770979996205965462),(1678,571992890830938144),(1680,292768063391268881),(1682,1148541614534819985),(1685,7379400237759766896661),(1686,9076838537839242788999),(1688,10256777044790457065478),(1690,4686035998007800373303),(1691,1139528917520589001),(1693,562980193548083220),(1694,14026547294),(1696,314469716380293918000402497556),(1698,136903694671924),(1699,123709689569486),(1700,9408852908468806017232),(1701,21103745993500808026670856378685685801),(1702,117662039375993),(1703,8302025743848468717728),(1706,314455812589494558115252715524),(1710,139101174472756),(1711,1787976332609732614),(1712,7563957791726800871560),(1713,382838957366747165),(1714,77076658673141387415822388),(1716,1117019166727536681),(1717,436884902144081949),(1719,35738087759892),(1720,7932955736241568268438),(1721,66497856775238581174181940),(1722,270246217769164845),(1723,17114456236),(1726,1148518522240155798),(1728,562985691710398496),(1730,2089249138005804045390101610545156),(1731,1000293937535716012892723871773),(1732,38386715538020300621275180),(1733,1139516821147459636),(1736,981889732597473426),(1742,68723033915437),(1747,828762948495523990),(1750,140204712763580),(1757,77076031227103613777657878),(1761,1148554809278390456),(1762,1031444175731146949),(1763,4685936901221664596009),(1772,9224227824150620070045),(1775,1139534415213011092),(1776,139101979811997),(1777,1148555360644874430),(1779,1148557005885464733),(1781,463926290647785513),(1784,712789),(1786,983112),(1787,139101979844796),(1788,3800484190580187258921),(1792,495452590436966473),(1793,495452590638293065),(1796,139102986444957),(1800,139103322218702),(1801,1013427027637182621),(1803,1148538315932745878),(1804,139102516682909),(1805,47832447107091),(1806,563017029335531597),(1810,4685936918815998287894),(1811,53331213131793),(1816,19647295310230786880356356),(1817,68727664549933),(1818,10256777048639016419346),(1823,38386900045993434027507756),(1824,119311306784854),(1827,136903760986196),(1828,30829600855720029130375172),(1829,247606143699950350403966746630),(1832,463926292661215268),(1836,76473265962750964663812252),(1840,328789163828887559),(1842,1139534415213011077),(1844,1918587497101152796676),(1849,292756518317727752),(1852,572025878663061566),(1853,139102986289309),(1855,463904850171043881),(1856,463901001410486280),(1858,27204041026120537960800260),(1859,1130507972356915350),(1861,17114456257),(1867,4685936913316963606569),(1872,31131795439656287464644612),(1873,4611978781543580901381),(1874,4685936903971114770473),(1876,3800484189480675614761),(1877,3173087706696638316548),(1879,3800452665382795665449),(1880,85768417058849),(1885,69827377856572),(1886,4685909879624235933725),(1887,454896551270432809),(1888,1076482913400971337),(1890,68723436593188),(1891,572024229798355023),(1892,1076416942568824873),(1894,55531444805705),(1895,572013783632502857),(1898,454917444138770437),(1899,463926292795170823),(1906,1819524072808636460),(1907,4685972948712528855103),(1912,67627347927078),(1914,240189082819664412155060797484),(1916,56630687752199),(1917,56631426015279),(1919,2398355985748178935849),(1920,436884902143926289),(1926,1819487788119474205),(1931,139103053717710),(1933,55531042127949),(1938,563017030409134125),(1945,136903694753975),(1950,572024230267854903),(1960,3726535066004918345748),(1963,1646694),(1966,1819484489450373164),(1968,1783457341564592145),(1969,1876040),(1978,26391030702085),(1988,9408695262138332397718),(2010,382836208453361669),(2014,68724644683836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755213 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb40bb830314ed 0x15cc53b87ea843b 0xbf41d681770606 0x317c22d84cb137a) (w 0x2192110c0750132 0x26f417e885f043a 0x34ac2548cf10996 0x1d404c82210ffa)) (q (w 0x404487810a8133 0xb941d2410b89ba 0x215c1598687112e 0x574100848e8443) (w 0x215c0b2822106a2 0x5767da802b09ba 0x44c56d81a905dd 0x62421141a992ae))) (q (q (w 0x16142a786cf0d9a 0xf44ff4189921e 0xf9c5fb874b0a2e 0x1f2a01ec95b14b2) (w 0x80617287e1065a 0x2f6423f83af0311 0x6a436482010313 0x1cb415984dd0d0e)) (q (w 0x4540ae807b121e 0x317c3968fb5007a 0x1d4085815d00f6 0xec718403d8132) (w 0x42e03d83571dfe 0x30c44ec843309e5 0x1ec26584c70226 0x44e7da872d0216)))) (q (q (q (w 0x132a01ec03d0fc5 0x33444d89a3040e 0x2dac73040cd921e 0x26140d581791726) (w 0x30642f28303100e 0xd6c1a787fb00f6 0xd6c08981890f9a 0x42c0668c5f100a)) (q (w 0x243c0188fb50e5a 0x26401584dd024a 0x217a018c03d00ea 0x358c48184cb043a) (w 0x1ff469588590952 0x26413b803d0062 0x58c052403180ea 0x26628987ee807b))) (q (q (w 0x285413880f50221 0x3361148bf8814b 0x333c21585b10171 0x38c17b8d171a6e) (w 0x2e625a863b0522 0x1dfc33380f31d0d 0xe0c07d8d0b0dbe 0x207a071c6750bd6)) (q (w 0x2e9c3f740f38af6 0x310c67580b88223 0x19d42f584b509fa 0x38e2be80e28227) (w 0x2f74214412583a2 0x47c3d3415d9a8e 0x47e0b184bb0aea 0x15a42ce8ae102b9))))) (q (q (q (q (w 0x4a40cb415d8a02 0x2a8a094cddf10f6 0x6262b5816707da 0x18c00741a98d3e) (w 0x15b41f6842a8403 0x2a84215420782ce 0x15ac10ec941034a 0x10ac12881308443)) (q (w 0x3524571849f0932 0x89e12d8514844b 0x8a65ef89390e05 0xe9a118c31f1929) (w 0x106a11dc16506e6 0x19fc696424182ca 0x15842b38a828487 0xb1c0e083a28493))) (q (q (w 0xb6407d836f0383 0x70616c81c084b7 0x3a052c98d0149 0x28541f88c5d08fa) (w 0x97627d84b50d06 0x2fd2131c5c30855 0x132c35584ab075e 0x1d0c6b84269898e)) (q (w 0x12602488db0cde 0x13e429a82490439 0x13e429a82208523 0xa4e024814c8443) (w 0x9dc06180c91619 0x55c1898d1c852f 0xa4e07d8292854f 0x2ee0d380bb03bd)))) (q (q (q (w 0x1ada154c09b001d 0x285c12442b58bd6 0x2bcc15f42498ace 0x44c3d0853f0856) (w 0x9dc33a888d1082 0x44e3f784fd096a 0x14fc30d8af30855 0x44c3f882290f42)) (q (w 0x13f425a86750bd6 0x44e04c81ab0fde 0x1c0c18682110a5d 0x2e9c08987eb0fe6) (w 0x2643f785f117e6 0x8a675487e48227 0x44c15ccba70fd6 0x1fbc2f88bf30132))) (q (q (w 0x13f479987de8227 0x17c415c81130fde 0x44e3f78bf30132 0x119215cc20d0fd1) (w 0x44c3f042d98c46 0x44c27e82b48227 0x36b458d42e18fde 0x1a741b589091bc6)) (q (w 0x3427b42f38af2 0xddc0f886670d46 0x15f474582b5105e 0x19d42f588b70196) (w 0x9dc0d582bf01ce 0x20dc4fc883c801b 0x1fc400680e3067a 0xb8417985f1174e)))))) (q (q (q (q (q (w 0x363f781130132 0x6c432f8399146d 0x38e2f585010ad2 0x28c2006c00d0fc1) (w 0x44e2ba811f04d6 0xbda08fc54f120d 0x17ac2d0806901f6 0x1fbc27e83870cea)) (q (w 0x345c4a54069801a 0xa7c07d80c11362 0x1fc418a8dc70fbe 0x17ac3f6867500d2) (w 0x1fac289817f0fe6 0x13f425a800d0be2 0x3d443ec40698fde 0x1a411441f1842a))) (q (q (w 0x144c3f687e30fd6 0x1a63f785eb0be2 0xe1c49181250a25 0x1fb45e88512824b) (w 0x4943f287e30bd6 0x17e43f7800d00d2 0x315c449400d8fde 0x127c28285a480d3)) (q (w 0x8566f388d0824b 0x81e29b813b040d 0x2ce4745892704bd 0x89e11381f48453) (w 0x852135c0d71309 0x192c14e42158a86 0x23ac3ef429d8532 0x8060338200856b)))) (q (q (q (w 0x1e5411c8a6b0855 0x2e9a11cc5071026 0x1f9c2a987ef1d5e 0x28443e542bf801a) (w 0x33141448421036e 0x19dc16d836f117e 0x154c5d382bf0fbe 0x1fbc3f0800d0fce)) (q (w 0x2643f787f31762 0xafe2f887ee8513 0x1964258873d0dd9 0x154c4b484e9177a) (w 0x343f3897307be 0xb863f785eb0fda 0x2ad431a81a114f1 0x51421381090856))) (q (q (w 0x21445680e71462 0x39ec0f7837f04c2 0xb843ec854302c6 0x1f7c2c182bf0fd6) (w 0x1fb44bb87cb12e6 0x1f9c2a987ef0bd6 0x38943f34085801a 0x3a8c3764145801a)) (q (w 0x9840d68cb684c3 0x25cc2a989690962 0x51400687e707be 0xf7c04287f11416) (w 0x1fbc2f587e50fda 0x343f382890132 0x22b43f340858fe6 0x2ad43f54145801a))))) (q (q (q (q (w 0x6ac00687e70be2 0x1f2a0d6c7ef174e 0x100c0b4897b1676 0x19141d4826187be) (w 0x6b43ef82db06de 0x19cc00687e70fc2 0x26404287ef174e 0xa2625c800e835b)) (q (w 0xb6e3f78df91761 0x344a170c00d0fce 0xb843ef892f013a 0x154437142f38fde) (w 0x343f382f58a9a 0x10c0e642f78d8e 0x39c2e582751afa 0x58c03c8c63028a))) (q (q (w 0x324c3e587d9093a 0x10ac21682f712ee 0x17ac1c1809d1a16 0x1fac17087df0fde) (w 0x21417987f1057e 0x1f940888099035a 0x1a444a40439bea 0x1faa034c7ef0bd6)) (q (w 0x17c404483030a8e 0x1fbc28384030a6a 0x8e2042c7e90fe2 0x1a2044c7ef0916) (w 0x343f3808905b6 0x1fd43f540698d4e 0x1f8418a85f1013b 0x21403487ef056a)))) (q (q (q (w 0x1a602187e90132 0xacc044838703a1 0x3422042c0990fd2 0x1f9c1c1808987fa) (w 0x1fb42f887eb001a 0x2143ef87ef0bd6 0x1fa42838069128e 0x1f946fa87ef0086)) (q (w 0x2e9c15f85e8801b 0x2fcc04c800d0fde 0x25f42c2400d8fde 0x137c61c40438b12) (w 0xcfc466842080d3 0x1f92042cadd065e 0x3b2018c00d0062 0x36ec45640998af6))) (q (q (w 0x1174425411187be 0xde01b8872828b 0x2b320a2c14510f9 0x6b6232889f08b2) (w 0x7e35c801f0fe1 0x13420c4c98d0311 0x2f1c26686270a9e 0x3aea0e8c68f0ed6)) (q (w 0x133211cc31f0c0a 0x6b215ac7b7187a 0x290c0e042db9d8a 0xb8625985b68383) (w 0xa4a179c173032d 0x31043ae42f78ad6 0xbf63b58b131872 0xe7a17fce190fb1))))))) (q (q (q (q (q (q (w 0x2cec2098aa50762 0x1fb2186c47f0d1e 0x55c17e431f9166 0xcb613a8bae864f) (w 0x3362197c1b705f9 0x1b2219ec313064e 0x35d468a433f86ae 0x39c0a343418622)) (q (w 0x364415e857b010e 0x14fc296834f0856 0x6dc0548593074e 0x3c3417e86f502a2) (w 0xac3f98e190fb2 0x23bc181800d04ee 0xb443f585ab030a 0xc43f8826f12ae))) (q (q (w 0xc7c11684030fd2 0xac3f987e1003e 0xa5a054c277001a 0x1f6406180c91aaa) (w 0x1f9c01587f31c32 0x11ac2d588ef001a 0x1fc413b822d0152 0xc7c20187e90062)) (q (w 0xac3f987e1003e 0x1f7a054c00d0fce 0x1f9c3f880a904b6 0x2e62054c7e104de) (w 0x104c4ff85d508f6 0x540c2c0ef081e 0x8b60018001003a 0x31cc32d82e10de9)))) (q (q (q (w 0x8b434d85ab11de 0x124c3a2874d0e32 0x1a3c62682771206 0x740098184845b) (w 0x1a463040138006 0x2bc32d85d10ba6 0x7613b868f0e1a 0x7406980010025)) (q (w 0x31340f6874d0e22 0x167c15e4001941a 0x4e13b835b1d8a 0x4c3a287190001) (w 0xc450684c1045a 0xac3f98c4d0806 0x4e006831f0fce 0x2b3401d862111e9))) (q (q (w 0x5cc1d387e5069e 0x1d243ec830305e6 0x31342498d3b12ae 0x76006802b0fe6) (w 0x2ef426f86211669 0x1b6451483e30e46 0x8343f280c7019e 0x1fcc62687490e9e)) (q (w 0x7411a800d0056 0x9bc3f380130fd2 0x4e18f80a90fc2 0x1fcc50682410fb1) (w 0x1f7c3f0826f0056 0x1f9c0548013001a 0x196c34685e68027 0x2cc3df81210b56))))) (q (q (q (q (w 0x1cd471a80030156 0x31f43a287490e32 0xd5c01d88f904ee 0x1f9c01587f3063e) (w 0x35ba001c013001a 0xa9c001830504d6 0x1fcc1ab803b11f2 0x3400987e70056)) (q (w 0x121c04740038982 0xd5c14884f90cda 0xc3f4401d896a 0x23e40738403003a) (w 0x343f3802b0fe6 0xcfc4dd40038026 0xc3f282d10fd6 0x4c3f3802b0fe6))) (q (q (w 0x1de43e54003801a 0xcf43ec80a5003b 0x3401587f30fd2 0x13e405c40698fe2) (w 0x377c09485351cca 0xc7c2e68069011f 0x2ee2034c6830fe2 0x1e8c47a87490ab6)) (q (w 0x2bc206810d07c6 0x3c6c5ed8af50446 0x13241818335083e 0x335430086b10d8a) (w 0x1fac2d58435076a 0x25443ec82d10a7a 0x1a43f280750fd2 0x100c3f880030fbe)))) (q (q (q (w 0x4c3f3802b0fe6 0x35a001c00d063e 0x2dec4c2803b067e 0xc541ab88f919de) (w 0x4c4dc80028077 0x343f3802b0fe6 0x4e0c1846a8007 0x8241688b950fd5)) (q (w 0x1a6001831f130a 0x1a43ef80fb0381 0x7dc3f387f10026 0x4e3f0826f0006) (w 0x11ac034c5ab0b79 0x4e001831f0026 0x6843c6870b0bb5 0x194c32b8baf1d8e))) (q (q (w 0x3240fc829904ea 0x25d43b58b130186 0x16b418881570e4a 0x27c643407583ee) (w 0x1d43ec80a50f96 0xc442e6808f0fd2 0xc1a087df0d06 0xac3f98013063e)) (q (w 0x3942009c7e7001a 0x1f9416887eb0306 0x4e18f80030026 0x1fc403ac23908d5) (w 0xac3f980030026 0x1342001c00d0fce 0xf7c26f82a50766 0xfac21240139d9e)))))) (q (q (q (q (q (w 0x1f7c472836f15b2 0xc003829b0026 0x4e3f0800d063e 0x2963ec8caf0369) (w 0x289472580890fd1 0x44407480a50642 0xa6c13b8ef906ee 0x3418f8003000e)) (q (w 0x187c54d40a584de 0xb1c33481a10dba 0x19f408880e7123a 0x2943ef88e506de) (w 0xc7c00180130fe6 0xa6c03a80138fc2 0x1d6001800d000e 0x102052c2771b39))) (q (q (w 0x39c05287df11ca 0x1d43f983770222 0xa6c3f0801303ee 0xc006831f000e) (w 0x6d4377807e8027 0x1645878d810722 0x2dec33580191b0a 0x1c13b8ef918fa)) (q (w 0x103200cc315001a 0x1b72020c47b1f7a 0x2ad430f81a11d0e 0x39c16887eb1c06) (w 0x26e43f9867d0222 0xa6c00c87df0102 0x3418f8003000e 0x33b44b440198026)))) (q (q (q (w 0x194479240598d1e 0x152c16888990fd6 0x1fcc05287df1472 0x4c00c81f71372) (w 0xc7c00180070536 0x1c0c1d54003801a 0xfd458f40138006 0x2efc29f852d0856)) (q (w 0x1ee414f83ad0182 0x1f7c2f287eb02fe 0xc01884b50026 0xc2c17f40198806) (w 0x1d63f087f10006 0x14fc2968b1f0855 0xbf4786407f896a 0x32c4585811d0446))) (q (q (w 0x14b4384807e814b 0xac3f980a50a7e 0xc400c85e50fd6 0xbfc201800d0006) (w 0x17943f580750fbe 0x1f8400f87e90062 0xf6a03ac7f10806 0x9ec00d82cd0342)) (q (w 0x1ee414f827504f2 0x17943f5817f1d7e 0x19fc00987df01f6 0xc343838705d2) (w 0x318c0fa4013801a 0x147c03c86a10256 0x10ac0cf8611093a 0x1f2c5f6814302c6))))) (q (q (q (q (w 0x17943f5817f0a46 0xc0c18987d9131a 0xc20180310026 0x14d459f8dde8027) (w 0x17943f58c5f0fca 0x4c3f4401b8006 0x1d63f880750036 0x7440ad805d0619)) (q (w 0x1d143a6872b0f6a 0x5fc7628a0d00f6 0x2d640ea899c80ff 0x1fc0d680a58d1e) (w 0x25243f5817f1d8a 0x1d4001802b0fe6 0x1d44dc800d0fda 0x3401587f30fda))) (q (q (w 0xacc17288be80ff 0x1a9c00185730d0e 0x2ed43fa40a9801a 0x2ce00182f3015f) (w 0x5fc05988e10fc9 0x1fb403a800304ae 0x1f8203fc07f0fd2 0x1fb403a807f1372)) (q (w 0x1d6006802b0fe6 0xd6c042832f0e99 0xacc73f807b05ca 0xc01587f30d0e) (w 0x1ee3f38075001a 0x1fe25a8461163d 0x216650869f014d 0x1a7c0608dc503f9)))) (q (q (q (w 0x1fc78b8ca1010a 0x232c681807b0fbe 0x1f9c20180310c1a 0xde413d829c80f7) (w 0x1ebc34a87d90dce 0x18043058b631a06 0x74c5ca83b10772 0x1fac0bf89930b56)) (q (w 0x1fa4018817d00f6 0xac3f98403003e 0x1f9c03a800d0006 0xdfc653407b8fe2) (w 0x150c06e8d07001e 0x2d4361407f942a 0x148c5ca87cb0c02 0x13c03f87eb02fe))) (q (q (w 0xcf43ec80fb0a86 0x1f7c2e684030062 0xac3f980751b8e 0x1af2027c003001a) (w 0x1f64306853d0352 0x1f9475489510fd6 0x173402787e9011e 0x1d46e387df0d06)) (q (w 0xc006802b0fe6 0x1fc403d87e105d2 0x1f9c00680030d0e 0x9cc4bd8e80809f) (w 0x255c18183a1048a 0xb0c37b81650002 0x39fc172834f06b6 0x1d420186870566)))))))) (q (q (q (q (q (q (q (w 0xc0278a0d0fb2 0x343f3802b0fe6 0x318416c889e8003 0x1fcc0b282930a96) (w 0x1f7c1b785cd0056 0x1f6400082350fc2 0x1d40018403141a 0x1f9c01587f3009e)) (q (w 0x130415c87e1001a 0xbda000c7e10fce 0x5cc05487df06de 0x1f9401886170fd2) (w 0xc20187e10002 0x1a9c3f380750b9a 0x1fcc02789b9009e 0x600687e70056))) (q (q (w 0x25ec0b7821905c9 0xc740f087d900ba 0x1f8400c830303f6 0x1a1c00d87e90026) (w 0x5e400687e70806 0x4e3f880030002 0x1b540d0854b14fd 0x1f8407d835f0f36)) (q (w 0x1bd43b687df0d06 0x30c13a86530cae 0x226c3b7829d0192 0x5e40e981e703d2) (w 0x12d401587f30002 0x100c00680030062 0x10ec0ec40198fce 0x643ec85431a06)))) (q (q (q (w 0x1f8400f87e90062 0x40bc87e70806 0x4c3f687f10006 0xd3c0d0832c8033) (w 0x1f7c1c881db0532 0x1fcc6e3824d0622 0x5e400687e70056 0x1fb400c80030002)) (q (w 0x2045d740138026 0x7fc3ef82750342 0x4009835108ae 0xc3f3802b0fe6) (w 0xc2c1d54001801a 0xacc17288bf0fb2 0x1f8400680030d0e 0x5fc05282da8027))) (q (q (w 0xa6c3f680130756 0xc000800d000e 0x180469e864c8027 0x4003829b0c0e) (w 0x266a00cc00d0006 0x1ba421581c50bfa 0x643f4859519fa 0x199433386690d46)) (q (w 0x1b8436e87eb0a96 0x18ac2f28377152e 0x1c3f286870cf2 0x392200cc00d0002) (w 0x7fc13d805700b6 0x1d040f382e306a2 0x643f9868f0026 0x4003829b0fc2))))) (q (q (q (q (w 0x4e3f6800d0006 0xc543f685e50139 0xc003829b0026 0x1d32009c001001a) (w 0x241a00cc75f046a 0xda4096805d0176 0x3b142db401b89be 0x1d7400c801b02fe)) (q (w 0x1c76782a509be 0xdf200cc3df001a 0x1c648870118b6 0x1d3c3bd83df001a) (w 0x19543ce86e08037 0xf7c54d85db0c3e 0x120476086dc8063 0x6ac3ef867d1d0e))) (q (q (w 0x44407380310342 0x4c001800106ee 0x16402e8368809f 0x137c00c806905c6) (w 0x340038ecf054a 0x8cc1c8401987be 0x18a40d94057848e 0x1d3c20e87bd0d5e)) (q (w 0x6e00c82350036 0x2ad475f83b91d41 0x2a3200dc01b1326 0x196413d8f750dda) (w 0xd4422b824d03a6 0x15c00d81790462 0x1fcc02787e1062a 0xa6c00983df0032)))) (q (q (q (w 0x340018001000e 0xe0a288768003 0x2eba009c06b0079 0x5941d240198b5a) (w 0x13e00282ea8037 0xc0038011006d 0x3bc436840038676 0x21d201bc623034e)) (q (w 0x5b40924057800a 0x22e425b8c3280b3 0x14dc28288ff1a9e 0x15c4103406982ce) (w 0x1d343018c3a80d7 0x8e43038ec508ca 0x1d6347817f014a 0x1ee64b86a51bb1))) (q (q (w 0x403fc5630fc5 0x56c23c89be810b 0x16242c28c610d32 0x1bcc394874d1872) (w 0x15ec04d83c4811f 0x14b478b83c918aa 0x12d427d8b4909ae 0x29e6f8829a813b)) (q (w 0x1f8c0428a890e65 0x22bc0f840a98002 0x1f8c27f802d010a 0x2a43f887330002) (w 0x43f180710fc2 0x3d5a054c7e9001a 0x384c05740b39bd6 0x2143cc8a890fc2)))))) (q (q (q (q (q (w 0x2a45e287e7014e 0x1fa400087e3001a 0x1d64dc80748153 0xac3f980a90566) (w 0x2be00680850fd6 0x25641f08c5d0855 0x23a05ac4fb096a 0x1f940638b8501fe)) (q (w 0x1f8433f8165016a 0xec3f680c10606 0x1f7c6f58903130a 0x1d343ec8727015e) (w 0x2947628239141a 0x5fc05480010fc6 0xac3f980850fd6 0x1f8a01dc00d0fce))) (q (q (w 0x1f7a047c00108da 0x1f8c04780a58166 0x1bca047c0850002 0x1ec461c8bb9006e) (w 0x2e541dd860b0f5e 0x10f42f687ed1326 0x11543f082e901f6 0x5fc00087e30d0e)) (q (w 0x23c3f2802b0fe6 0x3404280a90fe2 0x42c00d87e0815f 0x1f7c1728903018e) (w 0x12a43ee87d9015e 0xec3f8808f0fca 0x21434387eb02fe 0x343f3802b0fe6)))) (q (q (q (w 0x6e00087e30be6 0x29c04280750151 0x1fca01dc00d0036 0xacc040803b00f6) (w 0x1f6454487e10606 0x29c04287f50642 0x1f8c052800d0036 0x43cc80850002)) (q (w 0x2a94228840c8003 0x6e45380b6801b 0x27201dc53d0311 0x16c63740759a6e) (w 0x380c7678a5e80f7 0x23e2a588ba810b 0x2761ab81ab0afd 0x1baa052c7a51905))) (q (q (w 0x352c38c824d0696 0xf8c13e80b101de 0x3a9431189610582 0xd5c10586210356) (w 0x3d408982628153 0xe9a057c0fb0bca 0x429b8c7f04be 0x3f44aa81908167)) (q (w 0x5d205ac00105aa 0x2c2411b8b250142 0x1e04007806d039a 0x236c1498049009a) (w 0x1a0c25a83d101e6 0xa0c00c85ad01f6 0x8dc0dd40498002 0x15ec0768475039a))))) (q (q (q (q (w 0x1245df8f170b1a 0x1a0c25a84bf0032 0x407d860d0506 0x3c5c267809a8033) (w 0x406c80e1001e 0x233460c897a8093 0x31ac0bb819503ba 0x2414545871f0cca)) (q (w 0x6ac05487e11aba 0x4430685e50fda 0x401587f30806 0x357410183a2809b) (w 0x43ef836f1196 0xc9c18b81c88143 0x6465c80b78fb2 0x2843f0800b07e6))) (q (q (w 0x160c01587f30806 0x402687df0bca 0x661688f630fe2 0x1fc400c82910fd1) (w 0x465c80ae8033 0x6600c8d4c809b 0x1b02012c0010049 0x198c32e82af0092)) (q (w 0x38429040498002 0x6600c82be8143 0x2be0008333184d 0xf0a05cc0010231) (w 0x5dc15740c38002 0x68c4b081db04ea 0xc0c18480cd17f2 0x2b3474b895b0f0a)))) (q (q (q (w 0x31e00083570d1e 0x2fb41218143001d 0x1f643f687cb1612 0x1a3c61b80a91e02) (w 0x227c2a587e7096a 0xbea064c00106ae 0x1e6406487e90b22 0x43f380190b66)) (q (w 0xc6c5e780c6819b 0x6444f895b0ab2 0x1f8400080cd06ae 0x22c0fa40cd85a2) (w 0x66419c814d001e 0x83c157865d119a 0xf64073827509ee 0x2df416082bb0a96))) (q (q (w 0x32e400c84b5113e 0x6ac584816518fe 0xd743ac408b8002 0x33e00081150032) (w 0xe1c067808b1291 0x2c46af87488117 0xb0415d862307c6 0x2c60d58acd16fa)) (q (w 0x76c39a805b0315 0xd745b587491d02 0x33e00081ab0162 0x389c1b18b511292) (w 0x1a3c3f4808b0fb2 0x16cc3cc87e7070e 0x22e3f3820d0032 0x6ac5be8ee70bb5))))))) (q (q (q (q (q (q (w 0x2463f6809107be 0x39e408c875f0eb1 0x32e405940d38002 0x179404840b38002) (w 0x22c2d985f30f32 0x102045c2d1019a 0x1ed43de875b0c5e 0x15345be83550c52)) (q (w 0x3abc1ef8a9b0aa2 0x17043f640418356 0x3d72048c7e70bca 0x33616082bd0346) (w 0xac16880911ec5 0x22e04587ef0fe6 0x24600082dd0501 0x2fd2050c0010141))) (q (q (w 0x207412440d78862 0x1f7a06ec4f9143e 0xdd43f140b5816a 0xb1c0de895481d3) (w 0x1f7c16a81910102 0x16fa079c0010032 0x2b407387ed0606 0x643ef80f30bca)) (q (w 0x405a87e701d2 0x1f6402687ca815b 0x1f840be810508c6 0x80c3f687f30fd2) (w 0x3d8c01584030032 0x43ef85e50fce 0x2045ab8814809b 0xa0c341804d0436)))) (q (q (q (w 0x43f380190fbe 0x1a0c5ab80dc809b 0x13427c80a10fbe 0x1f7a026c08b0fce) (w 0x338c24240a18116 0x112c3b583f916f2 0x20843f0842b058a 0x16cc6058cb90796)) (q (w 0x2b43f683df0032 0x2d60008f630bca 0x86c3e187c90e39 0x4641018c810fe6) (w 0x2d43ec81050fc2 0x1fa47b184030a1a 0x22c050828309ba 0x2d60008019009a))) (q (q (w 0x3b3c26f8bc9120d 0x3761ef8b79054a 0x1fcc7c481a10061 0xa0c00583f901ba) (w 0x2a62018c0010102 0xc43f080e987d6 0x42f287ed0b06 0x103c0b8897a8063)) (q (w 0x32e429b84d9075a 0x3ce00083df0806 0x3a43ec8c370fc1 0x139c2a584a701e6) (w 0xc407388ad151a 0x160c7b187ed07be 0x6405085e5016a 0x4026808b015a))))) (q (q (q (q (w 0x70c07b8f888033 0x1fba018c0010506 0x249a00cc5f10032 0x12d45968b090552) (w 0x14dc596404d8002 0x143f7408b8002 0xd5c047889e8143 0xe62568038811f)) (q (w 0xfa407787210f0d 0x18842e7827f171a 0x2a475289610582 0x2b61ab81ab0416) (w 0x29205ac3271141 0xc9c3b58b1307e6 0x10bc45140a582ae 0x16342aa8c391a96))) (q (q (w 0x16244508317060e 0x3ac43ec839307e6 0x2744a440e786ae 0x143f985f30a1e) (w 0x643f787df0fce 0xe2074c2d10b06 0xebc23d8e1d0e0e 0x153c1348bf5104a)) (q (w 0xf9c48789b706c6 0x1fc434787e50fc6 0xe600080190b66 0x194c77886cb0575) (w 0x1b3c204858481e7 0x3bc18082c11156 0x16c38686eb0e32 0x6ac0e981dd15b6)))) (q (q (q (w 0x17940bb87ed121e 0x1f943f187e11046 0x143f985f30072 0x43ef82d10032) (w 0x2f201cc7ef01d2 0xe63f780390032 0x16242c6854f01ad 0x46c5405b978e)) (q (w 0x40b18502817b 0x3a600c87e481af 0x2cca01cc5f10071 0xcc4378409b8136) (w 0x40c940ef8002 0x3fe00082ac81eb 0xaaa085c001059d 0x416f410d8002))) (q (q (w 0x44e0008bac8223 0xaba08cc001066d 0x4158411d8002 0x4960008cb88243) (w 0xa8a06cc00101b1 0x407041298002 0x4ae000828681c3 0xc92068c00101a1)) (q (w 0x4141412d8002 0x56e0008284828b 0xd1a0b7c0011ab9 0x447641718002) (w 0x5d600088c482e7 0x27c20bcc0011265 0x44cb417f8002 0x616000895c8307)))))) (q (q (q (q (q (w 0x2bea0c4c00113b9 0x44f7418b8002 0x64e00089ea8323 0x2a9a0cac0011301) (w 0x455b41998002 0x69e0008b08833f 0xd320d4c001102d 0x459741ad8002)) (q (w 0x6d60008b3c8367 0x2f520e0c0011851 0x45a341c38002 0x7460008c168393) (w 0x308a0e9c00117d1 0x419441d58002 0x7860008c3483b3 0x2b120f3c0011889))) (q (q (w 0x454841e98002 0x7c6000897083db 0x2fa0fcc0011695 0x44e840bf8002) (w 0x7f6000891883f7 0x2ae20ffc0011191 0x468642078002 0x82e00089208413)) (q (w 0x39a2075c00101d5 0x4629420d8002 0x80e0008202841f 0x2d32081c0010205) (w 0x410f42198002 0x87e00085908437 0x75a111c0011a89 0x427141d78002)))) (q (q (q (w 0x8c60008912845b 0x2552119c0010f91 0x44a742358002 0x8e60008758846f) (w 0x2cb2120c00105a5 0x420b42438002 0x35600080d48493 0xb5a126c00117ad)) (q (w 0x462742578002 0x97e000880a84b7 0x36a131c00118fd 0x46b240db8002) (w 0x9ae0008d7284d3 0xb7213ac0010519 0x40c742778002 0x2e000800a831f))) (q (q (w 0xb5211fc001047d 0x40c642798002 0x9ee00084f4831b 0xd1213fc001092d) (w 0x429442818002 0x61e00081868507 0x9920f2c00103c9 0x407e42658002)) (q (w 0xa16000859681fb 0xb120e5c0010395 0x41cd42878002 0xa460008764851b) (w 0x3120a5c0010295 0x2a43f140018002 0x7c3f0809d09fe 0xe400c87e913ca))))) (q (q (q (q (w 0x31616880e91be2 0x1fa44f286710fe5 0x3143f880390032 0x196413e84e4818b) (w 0x25841ac8aa50f0a 0x1a3c0d58ea506ae 0x2ec5a8855c8527 0x1f644db8363152a)) (q (w 0x129453887cb12f6 0x1e2421587e308ea 0xfac537829514da 0x143f9868f0b66) (w 0x1fa42f887ef0032 0x9f41b180b08177 0x2c634781ab0576 0xe9c02e824503bd))) (q (q (w 0x256c1b18303019e 0x2c41a7835b07d6 0x1f8405d84ff0fc6 0x143f9868f0526) (w 0x16cc26e85f10fde 0x6ac07480c50032 0xe616880390fd2 0xe43f38007057d)) (q (w 0xc6422c403981d2 0x256c44f8acd0612 0xe601c894880bb 0x3a058c1370bed) (w 0x9dc06140bb81b6 0xe601c87de818b 0x2e8a067c2630219 0x8b43f040db8bba)))) (q (q (q (w 0x15c43841378fde 0x1fbc00287f280af 0xa5e04082b68527 0x28c202dc05b136d) (w 0x303c3e5828d0a96 0xe544b18f01048a 0xb4401c800b07e6 0x6842758396851b)) (q (w 0xd4c7728baf17fa 0x1d743ec828d069e 0x2c4c0be876b014a 0x17cc07d87e90fc6) (w 0xb4401c800b028a 0x2962f287ed0fe2 0x2940bec0190525 0x6ec33381d0814b))) (q (q (w 0x24c3268e110c6a 0x91412987cb094a 0x166468b40938ad6 0x2a2c17b8e110cce) (w 0xe54181834f120a 0x2c07d8093072e 0xe42f282d10d06 0x1fc42f980af0c1a)) (q (w 0x1a3c02d4093814a 0x2c1fc85b30fd2 0xbda02dc2d10072 0xc6c3ec85f302ce) (w 0xe42f280810d5e 0x5f402d868f05a2 0x16b202dc7ef0126 0xe400c8ac303f6))))))))) (q (q (q (q (q (q (q (q (w 0x60c11b8199039a 0xb442f280fb02fe 0xe402d82570d06 0x1d5c07440198fce) (w 0x662f8801900b7 0x1f82049ca5b0399 0xe402d87e7049a 0x326a00cc5f10032)) (q (w 0xf201cc1ff09f6 0x20c03181470212 0x50a02dc16301f2 0x58c02d800f0236) (w 0x152c23187cb04e2 0x1f640d38c2b17c2 0x1fc43478357186e 0x26c01c406385ce))) (q (q (w 0x13ec69b80d9046a 0x361c6b5403980ea 0x1f647588075864e 0x58c00e408386ae) (w 0x20c2a181710392 0x12d403180390fc6 0x20c3f140638032 0x132041c2490072)) (q (w 0x89a04dc1ff09f6 0x42c033807301de 0x58c02d800f031e 0x152c2aa84630f96) (w 0x26c3f1889f0192 0x1a3c61b87d9034e 0xd5c03180830fe2 0x55c03a405b8fbe)))) (q (q (q (w 0x16c3f2406386ae 0x72202dc7e10fce 0x19e00c81710a86 0x3a02dc05b0fd1) (w 0x60a03ac23103e2 0x1a0c13c80fd046a 0x2965ec87ca8107 0x70c03383ad02c6)) (q (w 0x2dc3f184b50a86 0x2c1f9846d0fc6 0xa2c12e87e280cf 0x4147928bc90fb2) (w 0xfcc03387f10d1e 0x3ec00587eb0106 0x3fa033c7e50032 0x16a041c0e1031e))) (q (q (w 0x1f843f487e700ce 0x7644b68be280b7 0x15545ed824a80cf 0xc1c649858d072a) (w 0x26942a28066815f 0xe4c4b1876b18da 0x18c1ab893b072a 0x18c0574067876a)) (q (w 0xd5c49d81571d7a 0xef405580d080c7 0x108c262822f0e2a 0x2f846a084f314be) (w 0x1aac5c38acd170a 0x24ec3f8868f1c66 0x643f5806306ae 0x27c100803c8157))))) (q (q (q (q (w 0x26342b187e300ce 0x1f640d380ab0d4e 0x6402d87eb00c6 0xd4106403d8fbe) (w 0x68c7ba82c103be 0x402e8be11a82 0x1a3c0828e330d56 0xf5a000c0ad06ae)) (q (w 0x9ac224800f0fae 0x10ac4c8849d00f2 0x5c44c6816317da 0x39c3e587ed034e) (w 0x267c05680010fe2 0x6401e805b0982 0x2f6c6328c828003 0x600087de807b))) (q (q (w 0x61c71a87170e61 0x238432c84ad040a 0xed426284cb132a 0x3b345c2894480c7) (w 0x600087e880cf 0x1f8203cc3030351 0xa5c3f840018002 0x9e434181450432)) (q (w 0xa042d640ab81fa 0x41407d87f10596 0x9e434181450156 0x35c40bd8afc8157) (w 0x3c04147834f03b2 0x1622056c14504a6 0xd4c05640af8016 0x2b600583f31e02)))) (q (q (q (w 0x1aba05bc0190fd5 0x2db2064c68f0c5e 0x2f6c21180c9015a 0x2bc2aa858d016e) (w 0x2c4c1f980fb022a 0x1632056c4030016 0x1fac3ec8317007a 0xfcc05683670aaa)) (q (w 0xf600c800b1626 0x1f8c27884a71315 0x2bc2a587eb0a1e 0xf407d86830982) (w 0x16b201ec0ab0032 0x69c165800f0216 0x9e4341814501f6 0xf402d40ab81fa))) (q (q (w 0x1fbc3f087e90002 0x23341d040018fce 0x7d412c826302ca 0x98c0c6810d02b6) (w 0xf613b81250122 0x16e0b7826f04fd 0x9402d818d1199 0x3c0c78120804b)) (q (w 0x1fc202dc231046a 0x4ac0874025804a 0x12d411a800f17ca 0x180c2a785b6815b) (w 0x14435589990fda 0x1f2c02d816904da 0x389c1818323061e 0x1a3c2b187e312b6)))))) (q (q (q (q (q (w 0x1fac01e87d9004a 0x400c82770fca 0xf609280ce804b 0x25b2012c0250fd1) (w 0x4b40f582ef0356 0x24ec36984230ece 0xd8c48781d70c06 0x26c3f1895b136e)) (q (w 0x1f6407587f10d1e 0x14600c83870fd6 0x6742bd804901d9 0x7940fe86131e2e) (w 0x64004816f096a 0x3c5c495842a8093 0x12432e869f0132 0x1f2a024c16f096a))) (q (q (w 0x23342c68c1908fe 0x16e0b781e50c26 0x147426c802f0339 0x18b46b4402f8032) (w 0x1ad42c684750c9a 0x474625802f1e2e 0x5bc02d86690d42 0x35a2017c0190fc6)) (q (w 0x6dc2c98f1717da 0x5bc25a802f02a2 0x12411a80190072 0x18e2017c051022a) (w 0x1fb460d85ab006e 0xcc479891b0a96 0x100c0ff84fb015a 0x11040514033896a)))) (q (q (q (w 0x6400483d5123e 0xe600c8d68806f 0x227c630835d17f1 0xaec7308d308093) (w 0x362406681a316b2 0x1242a78c39120e 0xe42e682b50e36 0x180c01987e3121e)) (q (w 0x1a3c3558b510c0a 0x14408a802f0fe2 0xbe00c80010fd6 0xbc019c24d0fbd) (w 0x1fa401280010fca 0x1fc40b781a8804b 0x1f8c017c3b5041e 0x9dc01287eb0ac6))) (q (q (w 0x2ea01cc0190002 0x154377405181aa 0x7744d28b6b1ec2 0x1864178837b03b6) (w 0x13141de85b90b6a 0x2e144db836309e6 0xe1c3f587f10d1e 0x12245ae40558032)) (q (w 0x10ac1a7868d0d6a 0x312c3a9823b03a2 0x5940b78de11c12 0x72c007405b817a) (w 0x8ec0e88127119a 0x5bc6f08e090ea6 0x99c4c681a702ca 0xed45ec87cb017a))))) (q (q (q (q (w 0x1fac4c6805b0fc6 0x396202dc01900aa 0x130421683bb185a 0x337404a8a5e8133) (w 0x6ac58186490b56 0x153c08b851a812b 0x3b5426380951626 0x19242d580f315da)) (q (w 0x2d8a04ac1ab1836 0x23844878c1102f6 0x17b43f183b51406 0x1a9c04c80950fda) (w 0x16c3ec805502de 0x1fa401980190fd6 0x1f9c01280390002 0x1fc417d87e08003))) (q (q (w 0xce03c89e0804b 0x3c201cc5130001 0x308202ac9350a92 0x6425a84fd024a) (w 0x1f8c05f800080b7 0x27c69087ca80f3 0x1f843ef8c2506ae 0xa1401080290072)) (q (w 0x90c02d880d155a 0x13f425a8125033e 0x6403c84030002 0x4a46fb83d48043) (w 0x1a1c4d08bb719d6 0xa600c84fd096a 0xa478b89c71a2d 0x1f843f683570356)))) (q (q (q (w 0x12d433a85eb030a 0x94345840309fa 0x13f433a80390042 0x248a010c0790002) (w 0x8600080210222 0x960d589c709e1 0xa63f185f90001 0x2e1c6158603023d)) (q (w 0xed43f88bc30f8e 0x6ac0cd86210c46 0x16e00c83570fd6 0x3c03988d718f5) (w 0x11cc1fb816300a2 0x12440d3857b010e 0x5c40e9820b0856 0x3c043e5819b0c3e))) (q (q (w 0x17ac3f683570356 0x2d2039c0010072 0x16c03987d91d62 0x1f7c3f287e10fda) (w 0xe400085eb04ae 0x16a03cc0290042 0x42f587ed00e6 0x1fc202dc0390fca)) (q (w 0x1f943f583b50066 0x3044dd40338032 0x16c3ef803302ea 0xa403c87e50fd6) (w 0xce3f080190042 0x60c0cc8ac30399 0x2d43ef80fb046e 0xcc3f08eb10fb2))))))) (q (q (q (q (q (q (w 0xe42f5802900f2 0xa601080010cea 0x1faa019c3b50149 0x4443f28019005e) (w 0x4010802917e6 0x1fc2000c7e70fd2 0x222c427836d1a6a 0xd5c00d40218032)) (q (w 0x42a984dd18e2 0x6e00087f103e6 0x8e2014cd350001 0x154c44f80b90422) (w 0x8400d80290002 0x22cc437401b8002 0x37c43f8801b03e6 0x6e0008c030002))) (q (q (w 0x4010c0a70fdd 0x2143cb80428053 0x18845788b7f1dca 0x16ac44f8c6106a6) (w 0x643f5868f0aa6 0x9e404082c8805f 0x1f7c0df8681028a 0x1fbc3f0802f0fda)) (q (w 0x6e00d80010052 0xbe13c81b91b4d 0x1f7a00dc5130035 0xfe402940399a6a) (w 0x154c3478b7f0ebe 0x10c00580388087 0xa400d87e10002 0x10e0c9819c8073)))) (q (q (q (w 0x3312029c40317e5 0x1f7c0a286770b8a 0x1fac3f68973030a 0x42a980530fc6) (w 0x6401c85eb0036 0xe1c069401b8fc2 0x14e3378c208073 0x6c01480390001)) (q (w 0xf40c780528053 0x6413b8091024a 0xf610b811c8073 0x1fac5d38df90a25) (w 0x19dc2f740538032 0x1fac02987df028a 0x645f98111174e 0x1fa4000801b0052))) (q (q (w 0x6e09280688003 0x79c50a8cbf005d 0x1f9a014c1450106 0x87c3f3402f8442) (w 0xbc3f88cef0fb2 0x18c3f1402f8002 0xbc05b87e50ac6 0x2a043e5405386ae)) (q (w 0x1fb421587d917da 0x2740d288af1282 0x16e000856b06ae 0x5ac5f68e1119f1) (w 0xec3ec8a810f96 0x13fc3f180a90fda 0xd5c029856b00b6 0x16e00087e70fe2))))) (q (q (q (q (w 0x3c0608a4b01bd 0x5e40f8810d02ee 0x18e0a287e5138a 0x18c0ca80fb0331) (w 0x9e407e86830002 0x1f8a031c0b70fbe 0x87419584a71316 0x1a63f284ef09e2)) (q (w 0x129457486011405 0x2a0418182450f96 0x1ce0008393072a 0x1e63e5897b1ce5) (w 0xd3c5d781a101ca 0x1a427f87e300e6 0x3ec2b5803b0fb2 0x1f940a2800b0d06))) (q (q (w 0x1f9c02d80630fbe 0xbc05b80010fe2 0x5401a8eaa8077 0x68c0ef81db12c2) (w 0x23c02e822f048e 0x5605b803b06ae 0x1f7a01ac0670fc5 0xec17d80530156)) (q (w 0x13fc01a40538fce 0x42c18357002a 0xbc3f287e70076 0x47200ac0b700a6) (w 0x624028800f01ea 0x41c11e804703ea 0x69c0a48baf029a 0x20407d856b02ce)))) (q (q (q (w 0xbec00a87df028a 0x56000803b0fce 0x15ac0d8816b00f1 0x17ac3f681ab0bf2) (w 0x140428982230fbe 0x400a87e70fde 0xbe30189b6802b 0x3b3400683631b11)) (q (w 0x1f943f183b500ce 0xbc1f58197052a 0x1a3c05b87e70b06 0x400a87e1003e) (w 0x1f9411a8282801b 0xb240d9804b041e 0x51403886830102 0x1a3c00687df0406))) (q (q (w 0x2dc00087e1003e 0x1f9c09b80150fce 0xf2006c001002a 0x4cc0e488cd0cde) (w 0x14dc09282630166 0xc7a00ac01902da 0x6c3f1801f8766 0x1c3f282790fbe)) (q (w 0x1e1417d80a70002 0x9e43ef8357159a 0x34053868f02e6 0x1f7c00f8f3c806b) (w 0x1a3c00d80290fc6 0x29c00080070fca 0x29c3478f2505f6 0x7e00680b7006a)))))) (q (q (q (q (q (w 0x400f80c50fc1 0xc3f8401f8fde 0x32001c4dd0b06 0x15640634029814e) (w 0x3a01ac00d1856 0x256c09a83030522 0x28543f180dd0fda 0x40b3801b0a6e)) (q (w 0x2c0a2868f1e4a 0xbec00680b70102 0x49401a87de8077 0x7c014803b05f6) (w 0xa600680070fca 0xa400680030001 0x77400b8c148007 0x1d343bd86f50302))) (q (q (w 0x2bc470d8b6f0e9e 0x3b5c10880970356 0x2dc00385ab1bf2 0x1f8200bc68f001a) (w 0x56000801b002a 0x6e17380590fc5 0x84c024807b0de9 0xd6006874d1c7e)) (q (w 0x71c5f1830f05f1 0x1a3c01a835b04fa 0x3a1201ac0b7005e 0x76c2ac85570302) (w 0x68c5ac84af0582 0x1a3c127803506ba 0x2dc006802f002e 0x6c06187e0802f)))) (q (q (q (w 0x5400b87d88037 0x43ef801b06c6 0xa4001868f003e 0x1f8410180c28007) (w 0x400180158566 0x3400387e50052 0x10c07f40038fde 0x144c00140178032)) (q (w 0x7e2fc80028037 0x1f8c3f68df90fbd 0x17ac00680b7003e 0x3200dc01b0006) (w 0x95c52087e51be2 0x6c00186770002 0xb2404980748003 0x95c0a285eb03d2))) (q (q (w 0x4043f340038cee 0x6e3f7800d8002 0x15dc081401f8042 0x6d46bb8f170856) (w 0x249c0fc4029925e 0xd657187f2805f 0x3bd201dc0010fe5 0x2e6c624858919ca)) (q (w 0xf62d58c090faa 0x4ec00987cb013e 0x10aa009c03b0b06 0x14dc47f8821006a) (w 0x7c00987e90a0a 0x2dc0038057024a 0xf2009c0010036 0x4c3f1403582b2))))) (q (q (q (q (w 0x1b8c17a8b268027 0x31cc01a805f08ee 0x1fca01ac0010b56 0x4c01a87e900d6) (w 0x6c0038057003e 0x78a009c001016e 0xe440fb815316a2 0x1b8401f88dd18b2)) (q (w 0x1fcc3ec85710636 0x2ad470081af0c3e 0x1fa42b187e307be 0x7c2d58013027a) (w 0x1f7c00080b70036 0x7e2a88c928027 0x1b8a009c0130fdd 0x324c00f854d18e6))) (q (q (w 0x13a00fc0010b56 0x1fc400684dd0022 0x6b450940358002 0x6f40f38235001e) (w 0x1fcc33e82c90372 0x51413c80830102 0x1c02b403d8002 0xe1c01a800d007a)) (q (w 0x6400985cd0b62 0x1f9a003c7ef0002 0x1c18f40138056 0xbe454802e800f) (w 0x30845f282651295 0x391c25a81310fee 0x1f9433985eb0fce 0x144c00340358032)))) (q (q (q (w 0x136c01b800e800f 0x3e00c81d504be 0x1f2a01bc0070fc1 0x1f640f68e2702d2) (w 0x9dc2868039007b 0x160c01d802b006e 0x46413f40398806 0xfe13783770196)) (q (w 0x15c03f80390fdd 0x3143f440398002 0x214a01bc039006e 0x13040028007007e) (w 0xdc2c580370076 0xa43f840058a26 0xbc43140078076 0x3bec3b8402f8056))) (q (q (w 0x1400081ab0582 0x1940958016806f 0x128c0b180d7166e 0x1f9c01187cb0412) (w 0x4943f082e70fc6 0x8e00287e5005e 0x2cac03784e1006d 0x502017c0050b56)) (q (w 0xec3f280070046 0x59411440238fd2 0x142a01bc263024a 0x5542c4854b005e) (w 0x6400683870fd6 0x17b40e788d2805f 0x9cc60c81230316 0xdc3ec802f0f96)))))))) (q (q (q (q (q (w 0x8c3f787e306ee 0x1fa401d87e5000e 0x1e5f987df000a 0xd9408e822b12dd) (w 0x3c0414782ed0606 0x8e000800504a6 0x1f2c251806501ad 0x1f640928a150046)) (q (w 0x1f8414383f9020a 0x1fbc3f180210482 0xacc3f287e90036 0x1401d8007028a) (w 0x19bc00b400797e6 0x49404582a105ce 0x6e00285051c26 0xbe002881b02bd))) (q (q (w 0x1f6401780590fc1 0xb43f380210036 0x29ca00dc5050bf2 0x6c0408cfd143a) (w 0x17e43f387ef0042 0x1f8c0168505093e 0x1e3f280070076 0x4bc13a80310511)) (q (w 0x4944108383124e 0x35840a7401b8032 0x4ec0b1820901ae 0x33cc013813e8043) (w 0x79c00b81830702 0x5143398207024a 0xa00bc00504ae 0xe10d80170706)))) (q (q (q (w 0x1f200bcc070009 0x641448c21008a 0x7600e87e8804f 0x18ac4938269004d) (w 0x14343f6800f0cf2 0x58c104802105ce 0xe1c2018125003a 0x1f64002802b0d0e)) (q (w 0x443f881050082 0x1c01d87e90026 0x3e3ef8001000a 0x72c004825511d1) (w 0xd4065804d0afa 0x49401487e71c82 0x17ac3f68df90fde 0x100c3f587df0fde))) (q (q (w 0x152004c019000a 0x7c3f340138afa 0x1fbc2f587ed0026 0x243f587e90fb2) (w 0x100c00780290fe2 0x2600c803b000e 0x9a43d480f700d9 0x1f2c0b180210036)) (q (w 0x143404083f90046 0xacc10a81250fe2 0x100c015800b028a 0x2e00286870fd2) (w 0x2c006813d0535 0xc3f7400b8fd2 0xec00380090016 0x1f82001c005070e))))) (q (q (q (q (w 0x199c5f24009806e 0x19e43128ac70252 0x1f2c1bb8b89007a 0x389c3f0850d0fda) (w 0x446fc80090fb2 0x1a1c01587e90fce 0x143f587df0806 0x98472340098032)) (q (w 0x1fa43f0825b04f6 0x1c00487ef174e 0x2600280030076 0x1f8401b81130079) (w 0xc004803b0fd2 0x2c2001c7e5000e 0x160411281970a66 0x2600687e71c82))) (q (q (w 0x1ac54981610fb1 0x1f7c6fc87ed0ae2 0x2400887f10fd6 0x1fb2005c019000a) (w 0x1f7c3f785eb1bf2 0x1f94004800b0fd6 0x1400180070076 0x25ec0ef40098032)) (q (w 0x7d42fe8245011a 0x152c37481a1038a 0x1b8421586650d4a 0x51431582510c4a) (w 0x1fb2005c00519fa 0x204006800b0112 0x8fc3f887eb0fde 0x2401d87e50c82)))) (q (q (q (w 0x6400180070806 0x3407187ee8013 0x2e3f0803b0fce 0x146fc80610fd9) (w 0x100c3ef87e10016 0x5400c803b0fd6 0xe00180070012 0x28401d40078982)) (q (w 0x3b344834009800e 0x2e1458e8c09002e 0x11a460a400b8006 0x1dc5f5842b0c2a) (w 0x142006c1630412 0x340a58e1701f2 0x7840b182091952 0x7dc0058eb10196))) (q (w 0xed43bc87cb0196 0x1fac3f687f10fbe 0x6400187e30fd2 0x15f42fc86750bd6) (w 0x51412b8c468017 0xec00481c10016 0x22c41a780248017 0x6c0050dc2)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,84),(2,40),(3,213),(4,248),(5,15034146881),(6,631423777755100336857505652791),(12,229),(25,5313117210122734084137),(29,254),(91,100),(109,67103352950386161659338790),(162,1499315),(174,1148554809278431447),(194,16711622710),(200,140200686051478),(216,1121520017173307552),(230,1035923583015108649),(257,12953526326),(278,136904298913985),(281,140200686051463),(299,16711622839),(329,16644735102),(538,486445391383535689),(648,1148519072331612183),(739,1148548761293275340),(802,140204242903217),(815,77077507502624395243356350),(1338,74356059178275094828277920),(1346,9408708773487305965734),(1376,463918596079820822),(1491,2039910),(1641,9408839377876499710124),(1680,292768063391268881),(1682,1148541614534819985),(1761,1148554809278390456),(1788,3800484190580187258921),(1892,1076416942568824873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755213 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1f42005c00b0fc1 0x1400c8d211a4a 0x15a4764800c801f 0x3c5d38185000a) (w 0x166c0a88dc30cea 0x197c1a7815d0362 0x14042b485eb0bf2 0x3e004803b0016)) (q (w 0x19d4006861f01b5 0x95c41981ab0ad2 0x3c428803b1b86 0x2400585010bd6) (w 0x17e4004400b800a 0x2e00587e6801b 0x1f8a007cdf90009 0x2c05b800f001a))) (q (q (w 0x4600485eb0fda 0x1fcc56081450a21 0x243f181850fbe 0xc0058011001a) (w 0x242f587ed0002 0x124432185c68013 0x3b24002400b893a 0x4e21a80028023)) (q (w 0x1804326800b0065 0x1f9c32280110026 0x1f8c3398ba7001e 0x1fac01d82930fd2) (w 0x140018009001a 0xe0008019000e 0x2e9c116800f0fcd 0x343f582930fc6)))) (q (w 0x1c00080090006 0x4e466940038032 0x2a140e681ef14ea 0x17ac0a281910466) (w 0x80c14987df0ce6 0xc00480050076 0x70002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h46 h58 h59 h64 h76 h79 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3951,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1081 21),(R Z1815 u97 97),Z2753⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4133,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1256 u17 17),(R Z2032 u56 56),(R u121 Z3040 121)⟩,⟨(R (R Z640 u5 5) u15 15),Z1496,Z2255,Z3353⟩,⟨Z899,Z1597,Z2429,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,(R u37 Z1879 37),Z2823⟩,⟨Z402,Z1325,Z2055,(R u121 Z3138 121)⟩,⟨(R (R Z695 u46 46) u142 142),Z1519,(R u101 Z2316 101),Z3430⟩,⟨Z936,Z1653,(R Z2484 u128 128),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),(R u101 Z1938 101),(R u120 (R u116 Z2886 116) 120)⟩,⟨Z459,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2117,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u79 Z766 79),Z1542,Z2373,Z3505⟩,⟨Z972,(R Z1735 u33 33),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4107,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u120 Z1218 120),(R u101 Z1985 101),(R u121 Z2937 121)⟩,⟨Z505,Z1438,Z2188,(R Z3261 u128 128)⟩,⟨(R (R Z802 u12 12) u15 15),Z1575,Z2409,Z3601⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1774,Z2639,(R (R Z3925 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),Z1825,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z336,Z4141,Z336,Z336⟩,(R u121 Z1274 121),(R u120 Z2043 120),(R u116 Z3087 116)⟩,⟨(R u79 Z648 79),Z1504,Z2263,Z3384⟩,⟨(R Z906 u17 17),Z1608,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),(R u101 Z1895 101),(R (R Z2830 u53 53) u56 56)⟩,⟨Z406,(R Z1336 u122 122),(R u57 Z2067 57),Z3167⟩,⟨Z709,Z1525,Z2358,Z3469⟩,⟨Z944,(R Z1657 u128 128),Z2488,Z3769⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4068,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1188,Z1957,(R u120 (R u116 Z2898 116) 120)⟩,⟨Z476,Z1389,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3225⟩,⟨(R u79 Z773 79),Z1546,Z2379,Z3521⟩,⟨Z982,Z1753,Z2586,Z3872⟩⟩,⟨⟨⟨Z180,Z4114,Z180,Z180⟩,(R u120 Z1223 120),(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨Z528,(R Z1446 u76 76),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3318⟩,⟨(R u79 Z811 79),(R u79 Z1582 79),Z2414,Z3608⟩,⟨(R u21 Z1046 21),(R Z1787 u33 33),(R u116 Z2677 116),(R (R Z3931 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4022,Z35,Z35⟩,(R u85 Z1105 85),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u120 Z2793 120)⟩,⟨⟨Z370,Z4151,Z370,Z370⟩,Z1288,(R u120 Z2047 120),(R u57 Z3111 57)⟩,⟨(R u79 Z660 79),Z1511,Z2276,Z3417⟩,⟨Z924,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2465,Z3670⟩⟩,⟨⟨⟨Z87,Z4049,Z87,Z87⟩,(R u21 Z1143 21),(R u37 Z1908 37),(R u120 Z2840 120)⟩,⟨(R u1 Z420 1),(R Z1340 u122 122),(R u57 Z2080 57),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z721,Z1532,Z2365,Z3488⟩,⟨Z956,Z1724,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3816⟩⟩,⟨⟨⟨Z139,Z4072,Z139,Z139⟩,Z1196,(R u37 Z1961 37),(R u57 Z2924 57)⟩,⟨(R Z480 u12 12),Z1393,Z2161,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z777,Z1554,Z2387,Z3545⟩,⟨Z989,Z1758,Z2607,Z3910⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4121,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u120 Z1227 120),(R u101 Z2000 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u79 Z550 79),(R u21 Z1456 21),Z2219,Z3322⟩,⟨Z818,Z1586,(R u79 Z2418 79),Z3613⟩,⟨(R u85 Z1062 85),Z1800,(R u120 (R u116 Z2684 116) 120),(R (R Z3938 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4027,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1109 85),Z1862,Z2797⟩,⟨(R Z378 u136 136),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2051 120),(R u57 Z3124 57)⟩,⟨Z674,Z1515,(R u37 Z2296 37),Z3424⟩,⟨Z929,Z1638,Z2474,Z3696⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1157 85),(R u101 Z1933 101),Z2850⟩,⟨(R u65 Z440 65),Z1358,(R u121 Z2100 121),Z3194⟩,⟨(R u79 Z757 79),Z1538,Z2369,Z3495⟩,⟨Z967,Z1728,Z2560,Z3823⟩⟩,⟨⟨⟨Z153,Z4103,Z153,Z153⟩,Z1213,(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨Z495,Z1425,(R Z2168 u122 122),(R (R Z3237 u59 59) u191 191)⟩,⟨Z797,Z1562,Z2399,Z3559⟩,⟨Z1001,Z1765,(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,Z4125,Z288,Z288⟩,(R u57 Z1242 57),Z2020,(R u121 Z3036 121)⟩,⟨(R u79 Z556 79),(R Z1470 u157 157),Z2250,Z3327⟩,⟨Z894,(R u79 Z1591 79),Z2425,Z3639⟩,⟨(R u21 Z1077 21),Z1810,(R u120 (R u116 Z2690 116) 120),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3952,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1082 21),Z1818,Z2770⟩,⟨⟨(R u79 Z331 79),Z4134,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1265 121),(R Z2034 u56 56),(R u121 Z3041 121)⟩,⟨(R (R Z644 u5 5) u15 15),Z1500,Z2257,Z3357⟩,⟨Z901,(R u79 Z1598 79),Z2435,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824⟩,⟨Z403,Z1326,(R u120 Z2056 120),(R u121 Z3143 121)⟩,⟨Z704,Z1520,(R u101 Z2317 101),Z3445⟩,⟨Z941,(R Z1654 u128 128),(R Z2485 u128 128),Z3757⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,(R u101 Z1939 101),(R u120 (R u116 Z2891 116) 120)⟩,⟨Z465,Z1373,Z2126,(R Z3209 u122 122)⟩,⟨(R u79 Z768 79),Z1543,Z2374,Z3506⟩,⟨Z979,(R Z1737 u33 33),(R u116 Z2579 116),Z3867⟩⟩,⟨⟨⟨Z173,Z4111,Z173,Z173⟩,Z1219,(R u101 Z1986 101),(R u121 Z2938 121)⟩,⟨(R Z506 u76 76),(R Z1441 u76 76),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3262 u128 128)⟩,⟨(R u79 Z805 79),(R Z1577 u15 15),Z2411,Z3602⟩,⟨(R u116 Z1030 116),Z1775,Z2646,(R (R Z3928 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4017,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1102 u150 150),Z1831,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u79 Z343 79),Z4145,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1277 121),Z2044,(R (R Z3101 u122 122) u128 128)⟩,⟨Z651,Z1506,(R Z2273 u76 76),Z3385⟩,⟨(R Z908 u17 17),Z1609,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2837 120)⟩,⟨(R u1 Z408 1),(R Z1337 u122 122),(R u57 Z2070 57),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z718,Z1527,Z2359,Z3470⟩,⟨Z945,(R Z1658 u128 128),(R u57 Z2490 57),Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,Z1958,(R u120 Z2901 120)⟩,⟨Z477,Z1390,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3226⟩,⟨(R u79 Z774 79),Z1547,Z2382,Z3522⟩,⟨(R Z983 u81 81),Z1755,(R Z2592 u122 122),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z186,Z4115,Z186,Z186⟩,(R u120 Z1224 120),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨Z532,Z1447,Z2205,Z3319⟩,⟨(R u79 Z812 79),Z1583,(R u79 Z2415 79),Z3610⟩,⟨(R u21 Z1050 21),(R Z1788 u33 33),(R u120 (R u116 Z2678 116) 120),(R (R Z3932 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4023,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u120 Z2794 120)⟩,⟨⟨(R Z375 u136 136),Z4152,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1294,Z2048,(R u57 Z3112 57)⟩,⟨(R Z669 u69 69),Z1512,(R u37 Z2287 37),Z3418⟩,⟨Z926,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2466,Z3689⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,(R u21 Z1144 21),(R u37 Z1911 37),(R u120 Z2841 120)⟩,⟨(R u1 Z421 1),Z1341,(R u57 Z2083 57),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z723,Z1533,Z2366,Z3489⟩,⟨(R Z957 u17 17),Z1725,Z2541,Z3817⟩⟩,⟨⟨⟨Z141,Z4076,Z141,Z141⟩,Z1199,(R u37 Z1969 37),(R u57 Z2925 57)⟩,⟨(R Z481 u12 12),Z1421,(R Z2164 u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z791,Z1557,Z2388,Z3546⟩,⟨Z990,(R Z1760 u97 97),Z2610,Z3911⟩⟩,⟨⟨⟨Z284,Z4122,Z284,Z284⟩,(R u120 Z1228 120),Z2009,(R u121 Z3026 121)⟩,⟨(R u79 Z551 79),(R u21 Z1461 21),Z2220,Z3323⟩,⟨Z819,(R u79 Z1587 79),Z2420,Z3632⟩,⟨(R u85 Z1066 85),Z1801,(R u120 (R u116 Z2685 116) 120),(R (R Z3939 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4031,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1110 85),Z1866,Z2798⟩,⟨Z385,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2052,(R Z3129 u53 53)⟩,⟨Z677,Z1516,(R (R Z2299 u46 46) u173 173),Z3425⟩,⟨(R Z930 u81 81),Z1643,Z2476,Z3752⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),(R u101 Z1934 101),Z2851⟩,⟨(R u65 Z441 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2102 121),Z3204⟩,⟨(R u79 Z761 79),Z1539,Z2370,Z3496⟩,⟨Z968,Z1729,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨Z157,Z4104,Z157,Z157⟩,Z1214,(R u37 Z1973 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z502,Z1427,(R Z2169 u122 122),(R Z3258 u128 128)⟩,⟨(R (R Z798 u12 12) u15 15),Z1566,(R Z2404 u15 15),Z3560⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1770,(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,Z4126,Z290,Z290⟩,(R u57 Z1245 57),Z2022,(R u121 Z3037 121)⟩,⟨(R u79 Z557 79),(R u85 Z1475 85),Z2251,Z3328⟩,⟨Z896,Z1592,(R u79 Z2426 79),Z3641⟩,⟨(R u21 Z1078 21),Z1811,(R u120 (R u116 Z2691 116) 120),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3953,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1083 21),Z1819,Z2771⟩,⟨⟨(R u79 Z334 79),Z4139,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1268 121),(R Z2035 u56 56),Z3050⟩,⟨(R u79 Z645 79),Z1501,Z2260,Z3372⟩,⟨Z903,(R u79 Z1599 79),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4038,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R u101 Z1889 101),(R (R Z2827 u53 53) u56 56)⟩,⟨Z404,Z1328,(R u120 Z2057 120),(R u121 Z3144 121)⟩,⟨Z705,Z1521,Z2325,Z3446⟩,⟨Z942,(R Z1655 u128 128),(R Z2486 u128 128),Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u101 Z1940 101),(R u120 (R u116 Z2892 116) 120)⟩,⟨Z466,Z1377,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u79 Z771 79),Z1544,Z2375,Z3517⟩,⟨Z980,Z1749,(R u116 Z2580 116),Z3868⟩⟩,⟨⟨⟨Z174,Z4112,Z174,Z174⟩,Z1220,(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨(R Z507 u76 76),(R Z1444 u76 76),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3263⟩,⟨(R u79 Z806 79),(R Z1579 u15 15),(R u79 Z2412 79),Z3603⟩,⟨Z1036,Z1782,(R u120 (R u116 Z2674 116) 120),(R (R Z3929 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 Z2790 120)⟩,⟨⟨(R u79 Z346 79),Z4146,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1280 121),(R u120 Z2045 120),Z3105⟩,⟨(R u79 Z656 79),Z1507,(R Z2274 u76 76),Z3412⟩,⟨Z920,Z1614,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4047,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1141 21),Z1905,(R u120 Z2838 120)⟩,⟨(R u1 Z414 1),(R Z1338 u122 122),(R u57 Z2074 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z719,Z1529,Z2361,Z3471⟩,⟨Z946,Z1712,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1193,(R u37 Z1959 37),(R (R u120 Z2909 120) u128 128)⟩,⟨Z478,Z1391,Z2154,Z3227⟩,⟨(R u79 Z775 79),Z1550,Z2383,Z3524⟩,⟨(R Z985 u81 81),Z1756,Z2594,Z3896⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4116,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1225,(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨(R (R Z533 u12 12) u15 15),(R u21 Z1449 21),Z2217,Z3320⟩,⟨(R u79 Z813 79),Z1584,Z2416,Z3611⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1796,(R u120 (R u116 Z2679 116) 120),(R (R Z3933 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4025,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),Z1846,(R u120 Z2795 120)⟩,⟨⟨(R Z376 u136 136),Z4153,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1296,(R u120 Z2049 120),(R u57 Z3117 57)⟩,⟨Z671,Z1513,(R u37 Z2290 37),Z3420⟩,⟨Z927,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2468,Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4053,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1154 u151 151),(R u37 Z1912 37),(R u120 Z2842 120)⟩,⟨(R u65 Z434 65),Z1352,(R u121 Z2093 121),Z3192⟩,⟨(R u79 Z755 79),Z1536,Z2367,Z3491⟩,⟨(R Z959 u17 17),Z1726,Z2547,Z3820⟩⟩,⟨⟨⟨Z147,Z4077,Z147,Z147⟩,(R Z1205 u56 56),(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨Z491,Z1422,(R Z2166 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z792,Z1558,Z2390,Z3547⟩,⟨Z992,(R Z1761 u97 97),Z2613,Z3916⟩⟩,⟨⟨⟨Z285,Z4123,Z285,Z285⟩,Z1235,Z2011,(R u121 Z3028 121)⟩,⟨Z554,(R u21 Z1462 21),Z2221,Z3325⟩,⟨(R Z829 u76 76),Z1588,(R u79 Z2421 79),Z3633⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1808,(R u120 (R u116 Z2686 116) 120),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),(R u37 Z1873 37),Z2799⟩,⟨Z400,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2053 120),(R u121 Z3132 121)⟩,⟨Z683,Z1517,(R u101 Z2304 101),Z3427⟩,⟨(R Z932 u81 81),Z1644,(R Z2482 u128 128),Z3754⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4057,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),(R u101 Z1936 101),Z2852⟩,⟨(R u65 Z443 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2106 121),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u79 Z762 79),Z1540,Z2371,Z3500⟩,⟨Z970,Z1732,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨Z160,Z4105,Z160,Z160⟩,Z1216,(R u37 Z1974 37),(R u121 Z2935 121)⟩,⟨Z503,Z1431,Z2170,(R Z3259 u128 128)⟩,⟨(R (R Z799 u12 12) u15 15),Z1571,(R Z2406 u15 15),Z3561⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1771,(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1248 57),Z2026,(R u121 Z3038 121)⟩,⟨Z558,(R u85 Z1481 85),Z2252,Z3351⟩,⟨Z897,(R u79 Z1595 79),(R u79 Z2427 79),Z3642⟩,⟨(R u21 Z1079 21),(R Z1813 u97 97),(R u120 (R u116 Z2692 116) 120),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3954,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1084 21),Z1822,Z2773⟩,⟨⟨(R u79 Z335 79),Z4140,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1271 121),Z2042,Z3052⟩,⟨(R u79 Z647 79),Z1503,Z2261,Z3375⟩,⟨(R Z904 u17 17),Z1606,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),(R u101 Z1891 101),(R (R Z2829 u53 53) u56 56)⟩,⟨Z405,Z1331,Z2064,Z3158⟩,⟨Z706,Z1524,Z2356,Z3447⟩,⟨Z943,(R Z1656 u128 128),(R Z2487 u128 128),Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4067,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,(R u101 Z1941 101),(R u120 (R u116 Z2897 116) 120)⟩,⟨Z469,Z1388,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3211⟩,⟨(R u79 Z772 79),Z1545,Z2377,Z3519⟩,⟨Z981,Z1752,(R u116 Z2583 116),Z3871⟩⟩,⟨⟨⟨Z179,Z4113,Z179,Z179⟩,Z1222,(R u101 Z1988 101),(R u121 Z2940 121)⟩,⟨Z512,(R Z1445 u76 76),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u79 Z807 79),Z1580,Z2413,Z3604⟩,⟨(R u21 Z1044 21),Z1785,(R u116 Z2676 116),(R (R Z3930 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4019,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1104 85),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u120 Z2792 120)⟩,⟨⟨(R Z349 u69 69),Z4147,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1282 u81 81),Z2046,(R u57 Z3106 57)⟩,⟨(R u79 Z657 79),Z1510,(R Z2275 u76 76),Z3415⟩,⟨Z923,Z1620,Z2462,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R u37 Z1906 37),(R u120 Z2839 120)⟩,⟨(R u1 Z415 1),(R Z1339 u122 122),(R u57 Z2076 57),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z720,Z1530,Z2362,Z3473⟩,⟨Z954,Z1723,(R u121 Z2516 121),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4071,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1194,(R u37 Z1960 37),(R u57 Z2923 57)⟩,⟨Z479,Z1392,Z2156,Z3231⟩,⟨(R u79 Z776 79),Z1553,Z2385,Z3525⟩,⟨(R Z986 u81 81),Z1757,Z2606,Z3908⟩⟩,⟨⟨⟨Z261,Z4117,Z261,Z261⟩,(R u120 Z1226 120),(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨(R (R Z534 u12 12) u15 15),(R u21 Z1452 21),Z2218,Z3321⟩,⟨Z817,(R u79 Z1585 79),(R u79 Z2417 79),Z3612⟩,⟨(R u85 Z1060 85),Z1799,(R u120 (R u116 Z2680 116) 120),(R (R Z3937 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4026,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),(R u116 Z1858 116),Z2796⟩,⟨⟨(R Z377 u136 136),Z4167,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1305,Z2050,(R u57 Z3118 57)⟩,⟨Z672,Z1514,(R u37 Z2291 37),Z3422⟩,⟨Z928,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2472,Z3694⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4054,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1156 85),(R u101 Z1932 101),Z2849⟩,⟨(R u65 Z437 65),Z1355,(R u121 Z2096 121),Z3193⟩,⟨(R u79 Z756 79),Z1537,Z2368,Z3493⟩,⟨(R Z962 u17 17),Z1727,Z2551,Z3821⟩⟩,⟨⟨⟨Z151,Z4078,Z151,Z151⟩,(R Z1206 u56 56),(R u37 Z1971 37),(R u57 Z2927 57)⟩,⟨Z492,Z1424,(R Z2167 u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z793,Z1560,Z2394,Z3557⟩,⟨Z995,(R Z1762 u97 97),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3917⟩⟩,⟨⟨⟨Z287,Z4124,Z287,Z287⟩,(R u57 Z1239 57),Z2016,(R u121 Z3029 121)⟩,⟨(R u79 Z555 79),(R u21 Z1467 21),Z2222,Z3326⟩,⟨Z883,(R u79 Z1589 79),(R u79 Z2424 79),Z3635⟩,⟨Z1076,Z1809,(R u116 Z2689 116),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4033,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1112 85),(R u37 Z1875 37),Z2806⟩,⟨Z401,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2054 120),(R u121 Z3137 121)⟩,⟨Z688,Z1518,(R u101 Z2310 101),Z3428⟩,⟨(R Z933 u81 81),Z1646,Z2483,Z3755⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R u101 Z1937 101),(R Z2858 u117 117)⟩,⟨Z455,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2109 121),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u79 Z763 79),Z1541,Z2372,Z3501⟩,⟨Z971,(R Z1734 u33 33),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4106,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u120 Z1217 120),(R Z1983 u167 167),(R u121 Z2936 121)⟩,⟨Z504,Z1433,Z2183,(R Z3260 u128 128)⟩,⟨(R (R Z800 u12 12) u15 15),(R Z1574 u15 15),(R Z2408 u15 15),Z3598⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1773,(R u116 Z2626 116),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4132,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1251 57),Z2029,(R u121 Z3039 121)⟩,⟨(R (R Z639 u5 5) u15 15),(R u85 Z1487 85),Z2254,Z3352⟩,⟨Z898,(R u79 Z1596 79),(R u79 Z2428 79),Z3644⟩,⟨(R u21 Z1080 21),(R Z1814 u97 97),(R u116 Z2697 116),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
