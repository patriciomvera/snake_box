import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2756114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (lf 100617059377319) (lf 5839118407) (lf 68726792429645)) (node (node (lf 112710479093893) (lf 10469531676) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 7449862223) (lf 8523849851)) (node (node (lf 30238650327059) (lf 136351522422836) (lf 30238650327059) (lf 30238650327059)) (lf 34638307581975) (lf 6241869851) (lf 3293463)) (node (node (lf 120958896808076) (lf 136354877866086) (lf 120958896808076) (lf 120958896808076)) (lf 35738356244535) (lf 1053968771944571074) (lf 3473729))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929636) (lf 1477237857751449668) (lf 13503516619794991923246)) (node (node (lf 783713206245908614) (lf 10603749406) (lf 783713206245908614) (lf 783713206245908614)) (lf 12819226767) (lf 1712335) (lf 14020088513050138345532)) (node (node (lf 118207768879239) (lf 13087801408) (lf 118207768879239) (lf 118207768879239)) (lf 8254873627) (lf 68725718556749) (lf 3195173)) (node (lf 18144022470681) (lf 96114251522628260181950494) (lf 57731273482279) (lf 3342667))) (node (node (node (lf 10134560903) (lf 9664225296) (lf 10134560903) (lf 10134560903)) (lf 1044931881915941000) (lf 1925325) (lf 130857723101360)) (node (node (lf 12013723795) (lf 14227767331) (lf 12013723795) (lf 12013723795)) (lf 11879686313) (lf 120960776315090) (lf 14093884496544365527102)) (node (node (lf 14496768150) (lf 15435874371) (lf 14496768150) (lf 14496768150)) (lf 35738221977645) (lf 16980353181) (lf 3260715)) (node (lf 29140078370853) (lf 11806208975238779502624) (lf 1908841) (lf 3359067))) (node (node (node (lf 1677860873) (lf 13087473688) (lf 1677860873) (lf 1677860873)) (lf 4094042157) (lf 15906513101) (lf 1728691)) (node (node (lf 5704687641) (lf 126455112319016) (lf 5704687641) (lf 5704687641)) (lf 12550840499) (lf 9076770979996205891734) (lf 3350935)) (node (node (lf 120409073901723) (lf 138552693194836) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021045) (lf 122610245099679) (lf 3506487)) (node (lf 125906229436549) (lf 1613893) (lf 136904835915945) (lf 3457381)))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 6912794631) (lf 16980484325)) (node (node (lf 918828892453707908) (lf 125354795368476) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154436111) (lf 16040730831) (lf 8523833403)) (node (node (lf 47830836371463) (lf 12214362166) (lf 47830836371463) (lf 47830836371463)) (lf 1396149973036613654) (lf 14967087323) (lf 3490073)) (node (node (lf 86441664369572614550798358) (lf 16644923512) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211743) (lf 13134550210374361710628) (lf 3342661))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331913224) (lf 1477237857751449608) (lf 16040714415)) (node (node (lf 26939175854089) (lf 125354929586206) (lf 26939175854089) (lf 26939175854089)) (lf 1450033) (lf 14027432081) (lf 139105000063196)) (node (node (lf 100615985488007) (lf 126456722931776) (lf 100615985488007) (lf 100615985488007)) (lf 16845873339) (lf 105181121517887267174711324) (lf 3326245)) (node (lf 35736342749209) (lf 106115691372703) (lf 13208364209916567371846) (lf 3342673))) (node (node (node (lf 13355835527) (lf 15771762704) (lf 13355835527) (lf 13355835527)) (lf 483375) (lf 1794243) (lf 1007667)) (node (node (lf 945853788618670227) (lf 1925155) (lf 945853788618670227) (lf 945853788618670227)) (lf 12953460905) (lf 1761367) (lf 8389599297)) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (lf 33538661785629) (lf 1826911) (lf 3178801)) (node (lf 55528088969221) (lf 12953567420) (lf 8121032807) (lf 3244383))) (node (node (node (lf 92919001325703) (lf 126454038577176) (lf 92919001325703) (lf 92919001325703)) (lf 7315234853) (lf 13758931085) (lf 16712130743)) (node (node (lf 5704687621) (lf 138549740404776) (lf 5704687621) (lf 5704687621)) (lf 837769598330101906) (lf 119311441764505) (lf 3547567)) (node (node (lf 981886983818403986) (lf 15772336214) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472885) (lf 14967054545) (lf 3178813)) (node (lf 1026919682631049348) (lf 5704818693) (lf 16712016041) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (lf 819750800968704134) (lf 127008023109831) (lf 16980484269)) (node (node (lf 9961593105864873598982) (lf 136349911810076) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449468943) (lf 13893165199) (lf 16980598971)) (node (node (lf 84023517438318590189256710) (lf 125356540198966) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1107989974220161174) (lf 14967070875) (lf 3326235)) (node (node (lf 122606218076311) (lf 1925246) (lf 122606218076311) (lf 122606218076311)) (lf 69823350956063) (lf 130307497435301) (lf 3457353))) (node (node (node (lf 1543577607) (lf 3178881) (lf 1543577607) (lf 1543577607)) (lf 97318121808009) (lf 876621) (lf 16040960209)) (node (node (lf 792713258540826760) (lf 136350046027806) (lf 792713258540826760) (lf 792713258540826760)) (lf 35737416572945) (lf 14295916691) (lf 139104060407996)) (node (node (lf 7896026205551422750854) (lf 138551351017536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16845856923) (lf 139103053766869) (lf 3326247)) (node (lf 35736342732817) (lf 864796144299327662) (lf 128108608413863) (lf 3490133))) (node (node (node (lf 7305658333200028598407) (lf 85772107743256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532077) (lf 5436448837) (lf 2023651)) (node (node (lf 3557007379) (lf 98967321215016) (lf 3557007379) (lf 3557007379)) (lf 1466419) (lf 188022327394326) (lf 3187075)) (node (node (lf 10404368998033204142098) (lf 1032259) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 95507501207548606221221916) (lf 52232641437727) (lf 3375413)) (node (lf 88255274414894044026257412) (lf 1597507) (lf 66527500738601) (lf 3514795))) (node (node (node (lf 684626317392527492) (lf 138548666662936) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906250925) (lf 8707854109071898083468) (lf 1117028512710705334)) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (lf 1387141674136125476) (lf 16711885013) (lf 3211535)) (node (node (lf 6241394717) (lf 126459138850916) (lf 6241394717) (lf 6241394717)) (lf 103915996946589) (lf 14899970264) (lf 3211583)) (node (lf 30239321546759) (lf 97926681115943859833552900) (lf 909419) (lf 3178861)))) (node (node (node (node (lf 73733) (lf 3539321) (lf 73733) (lf 73733)) (lf 1384489) (lf 1035941177349128326) (lf 1957999)) (node (node (lf 113810124972175) (lf 92369580261406) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 8781650092566125265038) (lf 8389615709)) (node (node (lf 87421443301511) (lf 136351656640566) (lf 87421443301511) (lf 87421443301511)) (lf 4228358203) (lf 1810525) (lf 3490079)) (node (lf 999903581552459926) (lf 69823216672815) (lf 1062975421309026468) (lf 3195211))) (node (node (node (lf 2617434119) (lf 92368640737296) (lf 2617434119) (lf 2617434119)) (lf 1044931881915957412) (lf 12175328519692063703106) (lf 15638077617)) (node (node (lf 188435) (lf 12080021539) (lf 188435) (lf 188435)) (lf 106114751783057) (lf 1744981) (lf 8523735103)) (node (node (lf 1261025489527685128) (lf 14362001475) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738222026781) (lf 16980353237) (lf 3457321)) (node (lf 319523) (lf 4362592317) (lf 8781695141208057757862) (lf 3424599))) (node (node (node (lf 2751537159) (lf 98966247473176) (lf 2751537159) (lf 2751537159)) (lf 1925307) (lf 7315497029) (lf 2056403)) (node (node (lf 3557007385) (lf 13087604776) (lf 3557007385) (lf 3557007385)) (lf 3959873587) (lf 122609976533143) (lf 3260675)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187765) (lf 14967070879) (lf 3522869)) (node (lf 125906229469349) (lf 1614019) (lf 136904835916005) (lf 3342691))) (node (node (node (lf 86321394720901) (lf 92369446043676) (lf 86321394720901) (lf 86321394720901)) (lf 12684992653) (lf 7449747535) (lf 16712122600)) (node (node (lf 47830836387863) (lf 125356405981236) (lf 47830836387863) (lf 47830836387863)) (lf 103366241173668) (lf 1117012018962530456) (lf 3277077)) (node (node (lf 120956816408716) (lf 138553766936676) (lf 120956816408716) (lf 120956816408716)) (lf 7084401006900703232156) (lf 1859683) (lf 3350935)) (node (lf 56628540137479) (lf 125908377182341) (lf 1958123) (lf 3162479))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 6912860231) (lf 68726792429613)) (node (node (lf 112711552966797) (lf 13087506460) (lf 112711552966797) (lf 112711552966797)) (lf 4228259887) (lf 6375989263) (lf 8389615707)) (node (node (lf 47830836371475) (lf 138550545711156) (lf 47830836371475) (lf 47830836371475)) (lf 1396149973036711974) (lf 8255168603) (lf 3375385)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 35738356244511) (lf 1876069) (lf 3506497))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (lf 89464347790445215167578120) (lf 1477224662940811272) (lf 13503584176538449985582)) (node (node (lf 927837190414786694) (lf 13087522846) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040583343) (lf 14027448465) (lf 139105067180221)) (node (node (lf 118209782161559) (lf 116561118134336) (lf 118209782161559) (lf 118209782161559)) (lf 94905178124558541550665754) (lf 51132995575837) (lf 3227941)) (node (lf 18144022470673) (lf 106115691405495) (lf 61029942616103) (lf 3178833))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 1695939) (lf 130857454665904)) (node (node (lf 14161207443) (lf 14362001443) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 118761551708356) (lf 8523849849)) (node (node (lf 118757524684936) (lf 15436636262) (lf 118757524684936) (lf 118757524684936)) (lf 35738221977629) (lf 139103053717661) (lf 3309867)) (node (lf 55528357437477) (lf 106115691421873) (lf 66527500755045) (lf 3277149))) (node (node (node (lf 2751602697) (lf 116558433779736) (lf 2751602697) (lf 2751602697)) (lf 7315267629) (lf 14027432077) (lf 1126035161941164210)) (node (node (lf 3557007365) (lf 11275165736) (lf 3557007365) (lf 3557007365)) (lf 12148170899) (lf 9076798002144061472918) (lf 3416479)) (node (node (lf 837756402579759250) (lf 14228111444) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 1004422578034032798) (lf 3522871)) (node (lf 810742502202318980) (lf 5704884293) (lf 16712016101) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 56630687948871) (lf 15906676941)) (node (node (lf 1171471) (lf 126454307012636) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 14027448463) (lf 8255135803)) (node (node (lf 47832447049751) (lf 13087719478) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579116744491030) (lf 16846135515) (lf 3522841)) (node (node (lf 86441664369572614550798350) (lf 16912449643) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 69823350956087) (lf 13134568226422339960868) (lf 3342663))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (lf 97318121824421) (lf 1477237857751433224) (lf 131407143362735)) (node (node (lf 82208726765350394861289480) (lf 126454441230366) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35737416622121) (lf 1712273) (lf 139105000063164)) (node (node (lf 118209782210711) (lf 12885778496) (lf 118209782210711) (lf 118209782210711)) (lf 12819325083) (lf 14832853205) (lf 3211559)) (node (lf 35736342749201) (lf 106115691307167) (lf 13208364209916567371814) (lf 3375445))) (node (node (node (lf 11208417415) (lf 136349106503696) (lf 11208417415) (lf 11208417415)) (lf 876603) (lf 1925339) (lf 811059)) (node (node (lf 1946361875) (lf 16643981347) (lf 1946361875) (lf 1946361875)) (lf 11879653521) (lf 52232641372183) (lf 211114689265784)) (node (node (lf 17044376608787) (lf 16644595832) (lf 17044376608787) (lf 17044376608787)) (lf 68723570810925) (lf 69825364451415) (lf 3244337)) (node (lf 55528894341157) (lf 106115624304816) (lf 66527500754985) (lf 3277151))) (node (node (node (lf 84122371432581) (lf 10201423896) (lf 84122371432581) (lf 84122371432581)) (lf 7315365933) (lf 15906611405) (lf 16577781975)) (node (node (lf 10182836931263069306884) (lf 11275321384) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 1482805) (lf 16711885015) (lf 3383707)) (node (node (lf 981886983952621714) (lf 136353804124246) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 14832836817) (lf 3244349)) (node (lf 1368103) (lf 6778560517) (lf 1117020816129425576) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 1035927981531660455) (lf 118211393151111) (lf 139104127590605)) (node (node (lf 87420906365063) (lf 138548935098396) (lf 87420906365063) (lf 87420906365063)) (lf 91277957943850287122137102) (lf 16040845519) (lf 16846119099)) (node (node (lf 87421443301523) (lf 126456051843126) (lf 87421443301523) (lf 87421443301523)) (lf 1107986125593821334) (lf 14698569883) (lf 3522845)) (node (node (lf 122608365592731) (lf 138555109113976) (lf 122608365592731) (lf 122608365592731)) (lf 34638576148511) (lf 1062977070778040516) (lf 3490121))) (node (node (node (lf 2617319431) (lf 3342721) (lf 2617319431) (lf 2617319431)) (lf 128104447385737) (lf 745551) (lf 16040960177)) (node (node (lf 936845489248256140) (lf 138549069316126) (lf 936845489248256140) (lf 936845489248256140)) (lf 11215908654132681342992) (lf 14698602707) (lf 8523833455)) (node (node (lf 1253401) (lf 12885934144) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 121510733455517) (lf 3375401)) (node (lf 35736342700049) (lf 864796144299262110) (lf 131407143297191) (lf 3539285))) (node (node (node (lf 1122313) (lf 86871619387416) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 6241787981) (lf 2023635)) (node (node (lf 5704491027) (lf 100066832859176) (lf 5704491027) (lf 5704491027)) (lf 3691421747) (lf 1540282755446259734) (lf 3195139)) (node (node (lf 10404369013426366930962) (lf 1597566) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 95509714830349899919622172) (lf 69825364418591) (lf 3391797)) (node (lf 99517413531813) (lf 565315) (lf 7047258153) (lf 3162467))) (node (node (node (lf 756683911430455428) (lf 10201579544) (lf 756683911430455428) (lf 756683911430455428)) (lf 12684992677) (lf 1695823) (lf 2039929)) (node (node (lf 30238247673875) (lf 13087703092) (lf 30238247673875) (lf 30238247673875)) (lf 103366241173668) (lf 14564368537) (lf 3522833)) (node (node (lf 85837127663781805736280076) (lf 15301697636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100905971885) (lf 14899970256) (lf 3244351)) (node (lf 56628540153895) (lf 125908377247941) (lf 876643) (lf 3244397)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 1035945575395639430) (lf 69826438291535)) (node (node (lf 113811198713999) (lf 98966650126366) (lf 113811198713999) (lf 113811198713999)) (lf 12819226791) (lf 1712209) (lf 8389615677)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 8254890043) (lf 68725718605909) (lf 3522847)) (node (lf 999903581552459918) (lf 69823216672799) (lf 1062977070777794724) (lf 3244363))) (node (node (node (lf 4764917767) (lf 98965710602256) (lf 4764917767) (lf 4764917767)) (lf 8560081976655523119240) (lf 1695949) (lf 130857723298000)) (node (node (lf 417811) (lf 12214255651) (lf 417811) (lf 417811)) (lf 12953460911) (lf 6241820741) (lf 8523604031)) (node (node (lf 119307280507017) (lf 14362894422) (lf 119307280507017) (lf 119307280507017)) (lf 33539064504349) (lf 14832803997) (lf 3522857)) (node (lf 417827) (lf 35738356162593) (lf 9076843046387410583718) (lf 3473751))) (node (node (node (lf 1677795333) (lf 100065759117336) (lf 1677795333) (lf 1677795333)) (lf 128655344124076) (lf 7315628109) (lf 2056371)) (node (node (lf 5704491033) (lf 116559507521576) (lf 5704491033) (lf 5704491033)) (lf 3691405331) (lf 9076798002144061571270) (lf 3293443)) (node (node (lf 120407194837147) (lf 14227955796) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187741) (lf 14967038159) (lf 3359031)) (node (lf 125905424130181) (lf 1630403) (lf 128108608659625) (lf 3375461))) (node (node (node (lf 112709673787525) (lf 98966515908636) (lf 112709673787525) (lf 112709673787525)) (lf 15906349229) (lf 6375989319) (lf 16712122584)) (node (node (lf 30238247673863) (lf 126455917625396) (lf 30238247673863) (lf 30238247673863)) (lf 12617949348) (lf 1794139) (lf 3293461)) (node (node (lf 120958896808090) (lf 15301853284) (lf 120958896808090) (lf 120958896808090)) (lf 9298023808194401632412) (lf 6913040483) (lf 3375425)) (node (lf 88858040197222780681601030) (lf 954875284410613892) (lf 1925347) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 6912925767) (lf 13429720636300764741676)) (node (node (lf 774704907479523460) (lf 116558702215196) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449485359) (lf 14027448519) (lf 8389615675)) (node (node (lf 47832446984211) (lf 12080627764) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036711958) (lf 8255135771) (lf 3408153)) (node (node (lf 52231030448159) (lf 15436071014) (lf 52231030448159) (lf 52231030448159)) (lf 69823350956091) (lf 13134568226422340206660) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (lf 10920940888539839889416) (lf 12101532530699875680264) (lf 16040911055)) (node (node (lf 927837191354310790) (lf 116558836432926) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452239) (lf 14027448465) (lf 139105067049149)) (node (node (lf 100615985488019) (lf 117660629778496) (lf 100615985488019) (lf 100615985488019)) (lf 12819341499) (lf 68725718556701) (lf 3260709)) (node (lf 35736342749213) (lf 106115691405471) (lf 61029808365607) (lf 3211601))) (node (node (node (lf 13355786375) (lf 116557896908816) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 1794255) (lf 129757943038128)) (node (node (lf 12013756563) (lf 15301640227) (lf 12013756563) (lf 12013756563)) (lf 12953460909) (lf 120960574963908) (lf 8523849793)) (node (node (lf 118757524684936) (lf 1925187) (lf 118757524684936) (lf 118757524684936)) (lf 68723839311925) (lf 139103053652125) (lf 3326251)) (node (lf 29139809902597) (lf 106115624304816) (lf 7047274597) (lf 3342685))) (node (node (node (lf 2751668233) (lf 117657945423896) (lf 2751668233) (lf 2751668233)) (lf 4094009381) (lf 14832738501) (lf 16712130791)) (node (node (lf 5704491013) (lf 15771959336) (lf 5704491013) (lf 5704491013)) (lf 12550856883) (lf 14564384981) (lf 3482023)) (node (node (lf 981871590655615122) (lf 125358687682646) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138605) (lf 14967087321) (lf 3359035)) (node (lf 1026919682631073957) (lf 6778626117) (lf 15638241449) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 127005338427527) (lf 56630687883271) (lf 15906676909)) (node (node (lf 17043571204103) (lf 10469859356) (lf 17043571204103) (lf 17043571204103)) (lf 4228243471) (lf 14966972615) (lf 114248139091603012690067514)) (node (node (lf 47832446984199) (lf 116560447045686) (lf 47832446984199) (lf 47832446984199)) (lf 855784546461073558) (lf 14832853147) (lf 3244315)) (node (node (lf 86441664369572614550765582) (lf 16913358972) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738356146207) (lf 125909316706469) (lf 3375433))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 647245) (lf 1076488969238724782)) (node (node (lf 82209907429028706310520840) (lf 10604077086) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 35737416605737) (lf 14430150867) (lf 139104999932092)) (node (node (lf 118209782145159) (lf 15772155968) (lf 118209782145159) (lf 118209782145159)) (lf 16845889723) (lf 16980353243) (lf 3227943)) (node (lf 18143888220177) (lf 105015911309471) (lf 13208337187768711561254) (lf 3391829))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 203417839222834)) (node (node (lf 3556974611) (lf 16912449571) (lf 3556974611) (lf 3556974611)) (lf 12953460881) (lf 188022797295686) (lf 211114689265728)) (node (node (lf 32437673631771) (lf 16912449603) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810909) (lf 52232909938719) (lf 3277107)) (node (lf 55528894275589) (lf 12953567408) (lf 7047274537) (lf 3318163))) (node (node (node (lf 92919001325701) (lf 15771828248) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 14832738445) (lf 16577781943)) (node (node (lf 10182981046451145162756) (lf 100067638165556) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 3557187621) (lf 14564384921) (lf 3178761)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 122060556402896) (lf 3309885)) (node (lf 30239724216359) (lf 55531042086981) (lf 1925227) (lf 3506535)))) (node (node (node (node (lf 106662426886276) (lf 3473785) (lf 106662426886276) (lf 106662426886276)) (lf 1035923583082487942) (lf 127008023044231) (lf 139104127590573)) (node (node (lf 96216999387271) (lf 10470015004) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 14966972559) (lf 1135045110511911098)) (node (node (lf 100615582834835) (lf 12214689846) (lf 100615582834835) (lf 100615582834835)) (lf 1107989974220062870) (lf 16846119067) (lf 3408159)) (node (node (lf 122608365592727) (lf 16644030584) (lf 122608365592727) (lf 122608365592727)) (lf 69823216705591) (lf 1062977070778040484) (lf 3539273))) (node (node (node (lf 4764803079) (lf 83572547584016) (lf 4764803079) (lf 4764803079)) (lf 128104984289417) (lf 876623) (lf 15906709713)) (node (node (lf 936845489248256136) (lf 10604232734) (lf 936845489248256136) (lf 936845489248256136)) (lf 106114751783081) (lf 14430134419) (lf 8523833439)) (node (node (lf 2214797335) (lf 14227767363) (lf 2214797335) (lf 2214797335)) (lf 1548349) (lf 139103053766813) (lf 3408169)) (node (lf 10625612834976808796176) (lf 860289795624386718) (lf 9076870068535266394310) (lf 3359063))) (node (node (node (lf 22541666164743) (lf 10200834072) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 7315529805) (lf 2023603)) (node (node (lf 5704687635) (lf 105564391079976) (lf 5704687635) (lf 5704687635)) (lf 3959857203) (lf 1540282755446259734) (lf 3227907)) (node (node (lf 10404369013426501148690) (lf 117661971955796) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 95509714816837451367415836) (lf 12913288357382577569822) (lf 3473717)) (node (lf 125905692598437) (lf 581699) (lf 8121032745) (lf 3228003))) (node (node (node (lf 756688309476966532) (lf 86871887822876) (lf 756688309476966532) (lf 756688309476966532)) (lf 11611185293) (lf 5436465223) (lf 25233924200)) (node (node (lf 47830433718291) (lf 116560312827956) (lf 47830433718291) (lf 47830433718291)) (lf 12617949362) (lf 136903762026649) (lf 3178773)) (node (node (lf 121508719730843) (lf 15772450916) (lf 121508719730843) (lf 121508719730843)) (lf 139100905971869) (lf 14899937488) (lf 3277119)) (node (lf 56627600613383) (lf 117111747289221) (lf 1007723) (lf 3309933)))) (node (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (lf 22542605918217) (lf 5436399685) (lf 69826438291503)) (node (node (lf 96217938911367) (lf 100066161770526) (lf 96217938911367) (lf 96217938911367)) (lf 11745419407) (lf 5436448785) (lf 8389501021)) (node (node (lf 118208171548823) (lf 12214845494) (lf 118208171548823) (lf 118208171548823)) (lf 8254906427) (lf 51133398294557) (lf 3211553)) (node (lf 999903581552427150) (lf 96114251527134608856891438) (lf 1892455) (lf 3260747))) (node (node (node (lf 4765048839) (lf 100065222246416) (lf 4765048839) (lf 4765048839)) (lf 1044928033423917192) (lf 1679555) (lf 130857723297968)) (node (node (lf 1812127763) (lf 12885426211) (lf 1812127763) (lf 1812127763)) (lf 11879702673) (lf 186923151433796) (lf 69827243532351)) (node (node (lf 10268885128) (lf 15301640259) (lf 10268885128) (lf 10268885128)) (lf 68723570860085) (lf 16980353229) (lf 3162411)) (node (lf 811043) (lf 4362575921) (lf 9076870068535266164902) (lf 3490135))) (node (node (node (lf 2751537157) (lf 105563317338136) (lf 2751537157) (lf 2751537157)) (lf 1417261) (lf 14027432133) (lf 1859795)) (node (node (lf 3556974597) (lf 117659019165736) (lf 3556974597) (lf 3556974597)) (lf 92484965266054652776169490) (lf 8191327264458147414166) (lf 3318163)) (node (node (lf 120407060603027) (lf 15772319828) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472891) (lf 14967038111) (lf 3408183)) (node (lf 99517413499013) (lf 1728707) (lf 16712016103) (lf 3391845))) (node (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 7449731143) (lf 16712007896)) (node (node (lf 47830433718279) (lf 12080472116) (lf 47830433718279) (lf 47830433718279)) (lf 1499191) (lf 6376104027) (lf 3211543)) (node (node (lf 990895282651873420) (lf 15435915366) (lf 990895282651873420) (lf 990895282651873420)) (lf 9298010295745849426076) (lf 106993846205060452603936802) (lf 3408193)) (node (lf 88859811084653856798556166) (lf 1026932878448541828) (lf 2056427) (lf 3244399))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391859) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 5839052807) (lf 13429788191944845393964)) (node (node (lf 918828891648401540) (lf 117658213859356) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 14966989007) (lf 8523833435)) (node (node (lf 30238650327047) (lf 105565330604086) (lf 30238650327047) (lf 30238650327047)) (lf 1396146124410372118) (lf 12765696389844770185242) (lf 3473689)) (node (node (lf 34636696870935) (lf 16643981419) (lf 34636696870935) (lf 34636696870935)) (lf 35738356211759) (lf 13134568226422340206628) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929608) (lf 1477237857080344584) (lf 16040911023)) (node (node (lf 1187857) (lf 117658348077086) (lf 1187857) (lf 1187857)) (lf 8781505959783715618958) (lf 1712333) (lf 139104127525053)) (node (node (lf 118209782145171) (lf 125357211287616) (lf 118209782145171) (lf 118209782145171)) (lf 12685107355) (lf 12839492372788972978204) (lf 3309861)) (node (lf 18144022437905) (lf 106115691372719) (lf 61029808136231) (lf 3293521))) (node (node (node (lf 11208351879) (lf 125353990062096) (lf 11208351879) (lf 11208351879)) (lf 876589) (lf 1925327) (lf 1007715)) (node (node (lf 14161240211) (lf 15435874339) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 120960776315076) (lf 8523817025)) (node (node (lf 14496768136) (lf 1925315) (lf 14496768136) (lf 14496768136)) (lf 35738221912093) (lf 9298154428528259072156) (lf 3522863)) (node (lf 55528894308389) (lf 106115624304816) (lf 57731273498665) (lf 3211615))) (node (node (node (lf 79790579942186610048679940) (lf 125354526933016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3020201997) (lf 15906480325) (lf 16712130775)) (node (node (lf 5704687645) (lf 136350717116456) (lf 5704687645) (lf 5704687645)) (lf 12282388627) (lf 136903762043093) (lf 3514795)) (node (node (lf 981886983952629915) (lf 126458199326806) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138589) (lf 14967087313) (lf 3391803)) (node (lf 1026915284316102788) (lf 6778691653) (lf 136904835899561) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 98531217821735768159698950) (lf 16980484301)) (node (node (lf 25840603766799) (lf 15771861020) (lf 25840603766799) (lf 25840603766799)) (lf 7449600047) (lf 16040714439) (lf 16980599003)) (node (node (lf 84022336846697872777953286) (lf 117659958689846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1107989974220161190) (lf 14967070931) (lf 3277083)) (node (node (lf 86441664369572064459407374) (lf 1032299) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 69823350956079) (lf 128108474179749) (lf 3408201))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 128104984289447) (lf 745549) (lf 16040960233)) (node (node (lf 114910844559497) (lf 15771877406) (lf 114910844559497) (lf 114910844559497)) (lf 26941055115281) (lf 14698586323) (lf 1139548160517701820)) (node (node (lf 7895918115861830975622) (lf 136352327729216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824091) (lf 14832853149) (lf 3309863)) (node (lf 35736342732825) (lf 105015642808479) (lf 13208364209916567142438) (lf 3473749))) (node (node (node (lf 13356032135) (lf 9664708624) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 1679437) (lf 2056439)) (node (node (lf 5704458259) (lf 1032227) (lf 5704458259) (lf 5704458259)) (lf 7084346957107568115856) (lf 188022797295638) (lf 3162371)) (node (node (lf 50029859676187) (lf 16913031292) (lf 50029859676187) (lf 50029859676187)) (lf 68723570745373) (lf 69825364418639) (lf 3309875)) (node (lf 88255274378863047984037892) (lf 12953551024) (lf 8121032805) (lf 3342687))) (node (node (node (lf 92919001391241) (lf 136349643374616) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 15906480269) (lf 16577650871)) (node (node (lf 10182981059645553131524) (lf 105565196386356) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 4094074917) (lf 136903762043033) (lf 3244301)) (node (node (lf 6241361947) (lf 14362329174) (lf 6241361947) (lf 6241361947)) (lf 139101174472861) (lf 122060556402896) (lf 3326269)) (node (lf 56628003282983) (lf 55531042021381) (lf 893035) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (lf 1035927981531652230) (lf 963883583311200390) (lf 9298226494919463764140)) (node (node (lf 96217938927759) (lf 10603487262) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 16040714383) (lf 2072701)) (node (node (lf 118207768879251) (lf 15772074038) (lf 118207768879251) (lf 118207768879251)) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 3440927)) (node (node (lf 999886538786652302) (lf 16912466044) (lf 999886538786652302) (lf 999886538786652302)) (lf 34638307647519) (lf 1044961022799544484) (lf 3162443))) (node (node (node (lf 2617368583) (lf 85771570872336) (lf 2617368583) (lf 2617368583)) (lf 792726454291169416) (lf 876635) (lf 15906513073)) (node (node (lf 936845489248239752) (lf 11274616867) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879702697) (lf 8043744303020015894674) (lf 8523735135)) (node (node (lf 1677910025) (lf 14228676692) (lf 1677910025) (lf 1677910025)) (lf 35738222026805) (lf 14832804045) (lf 3424553)) (node (lf 303139) (lf 1581121) (lf 9076870068535266394278) (lf 3408215))) (node (node (node (lf 1677795335) (lf 92369177608216) (lf 1677795335) (lf 1677795335)) (lf 1925295) (lf 6241755205) (lf 2056419)) (node (node (lf 1946361861) (lf 11274838056) (lf 1946361861) (lf 1946361861)) (lf 3557187603) (lf 122610110882003) (lf 3252619)) (node (node (lf 87421711769747) (lf 125358553464916) (lf 87421711769747) (lf 87421711769747)) (lf 95509714830349899516968988) (lf 14967070935) (lf 3506485)) (node (lf 99517145063557) (lf 811075) (lf 15638257893) (lf 3309923))) (node (node (node (lf 9887797121270329483268) (lf 10469269532) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218149) (lf 6376005711) (lf 136905708339416)) (node (node (lf 30238650343447) (lf 117659824472116) (lf 30238650343447) (lf 30238650343447)) (lf 12148162724) (lf 16711884953) (lf 3227925)) (node (node (lf 103364630364300) (lf 136354743648356) (lf 103364630364300) (lf 103364630364300)) (lf 139100905906333) (lf 14765719760) (lf 3326271)) (node (lf 56628540203047) (lf 125907840311429) (lf 1941739) (lf 3342701)))) (node (node (node (node (lf 565253) (lf 3342715) (lf 565253) (lf 565253)) (lf 26940786647049) (lf 4765294601) (lf 13503584176538450182222)) (node (node (lf 113811198828687) (lf 105563719991326) (lf 113811198828687) (lf 113811198828687)) (lf 16040452263) (lf 1513254010252525584) (lf 68726792364093)) (node (node (lf 100615582834823) (lf 12885450816) (lf 100615582834823) (lf 100615582834823)) (lf 3959840795) (lf 68725718605853) (lf 3178789)) (node (lf 8191210140077751713934) (lf 96114251527134608856825886) (lf 61029942616163) (lf 3293515))) (node (node (node (lf 9597689991) (lf 105562780467216) (lf 9597689991) (lf 9597689991)) (lf 1044931881915957384) (lf 1794253) (lf 1071986469257216176)) (node (node (lf 10403111059) (lf 1597475) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 990910679573217476) (lf 69826438225983)) (node (node (lf 118757524684936) (lf 15302418532) (lf 118757524684936) (lf 118757524684936)) (lf 68723570860061) (lf 14832738461) (lf 3244331)) (node (lf 1351717) (lf 4362477601) (lf 9076870067985174806694) (lf 3539287))) (node (node (node (lf 22541666230281) (lf 10201096216) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 14832771277) (lf 1859763)) (node (node (lf 5704458245) (lf 125355600674856) (lf 5704458245) (lf 5704458245)) (lf 12282405043) (lf 9076798002144061571222) (lf 3326211)) (node (node (lf 120407194820755) (lf 136353669906516) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665309) (lf 14966972575) (lf 3473719)) (node (lf 125906229502117) (lf 1859779) (lf 15638257833) (lf 3424613))) (node (node (node (lf 112711552868493) (lf 105563585773596) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 5302181903) (lf 2056315)) (node (node (lf 47832447000599) (lf 15772057652) (lf 47832447000599) (lf 47832447000599)) (lf 30239992635415) (lf 8255152219) (lf 3277079)) (node (node (lf 990895282651873420) (lf 15772467302) (lf 990895282651873420) (lf 990895282651873420)) (lf 1564735) (lf 15504023779) (lf 3440961)) (node (lf 88859811120685952352403462) (lf 1630279) (lf 1941613) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1332346c5f50d19 0x195418a4999880a 0xdc417d430d861a 0xb7c18841dd83ba) (w 0x266e0eb82fa862b 0x2676139827502ed 0x134a3eec8230fb9 0x4e438186eb0f6a)) (q (w 0x26861b382f4933f 0x1e344d1c8290f69 0x16b43258306934b 0x1b9437387eb0ec2) (w 0x7cc26987bb0f7a 0x1d6a372c4050b9a 0x269e38186e79052 0xc0a410c8231041))) (q (q (w 0x73c126839903da 0x1b4436b871f0e7e 0x26a600386cf0daa 0x26ae32a865f0b6d) (w 0x5aa4d6c4af0981 0x26be0bc8181064e 0x133c4d8c9a30e05 0x26d603081391367)) (q (w 0x26de2af85590899 0x26e635486590981 0x42c4ddc2d30609 0x209e4148826937b) (w 0x138a4dfc10b09a1 0x23e226ec4dd0ca6 0x255a271c9030c12 0x1aa24e0c9610c12)))) (q (q (q (w 0xeac12d49c38c9e 0x15ec2d449c5874a 0x1ed441487aa938f 0x1bac402864c9393) (w 0x272e40187ba900b 0x208c3d649cd8fd6 0x14141908154939f 0x7644ba825a82ab)) (q (w 0x1bf4087432183a6 0x1bf6373877a8a0b 0x96a4e8c65505e9 0xa2418149d3857e) (w 0xb241e74289851a 0x27563ad8302851b 0x1ac24ebc66712dd 0x1b7438049d98c12))) (q (q (w 0x1d0c3e6879e8dbb 0x19ea380c24d0872 0x19a433d49db8cce 0x277e17182f493bb) (w 0x1ab24f0c2c9078d 0x1b843a249e386d2 0x12b42604745849a 0x279e325858893cb)) (q (w 0x96a4f4c3750d59 0x9b412d49eb8d22 0x1d4e411875293db 0x1ac24a5c94b0029) (w 0x15162a289ef8c1e 0x27c63f088030f5d 0x27ce103866d0b79 0xc324fac37505e9))))) (q (q (q (q (w 0x1f443d849f78402 0x764164824093f3 0x27f62ff86b093f7 0x96a4ffc9cf1021) (w 0xeac1d28a0184e2 0x280e2ae84dc874b 0x1f6c502c8290fcd 0x2826304863a940f)) (q (w 0x282e32986610625 0x932506c53d0ad9 0xa6c1da47438e86 0x15044f44a0f864a) (w 0x284e16483cc9423 0x285630882c10c89 0x48408b88a30029 0x19bc18948a3823a))) (q (q (w 0x286616f89f4942f 0x247408f81150029 0xdbc1e74a1b92a6 0x20964098824943b) (w 0xf1250fc38b0605 0x1dfa510c29b052a 0x198a39bc7371026 0x199433b477f8d26)) (q (w 0x289614a86429447 0x1b52513c0631069 0x1c39f8a29901a 0xd841b9825a9457) (w 0x1c514879a945b 0xb4c1784a298872 0x28c616f82f6945f 0x16c4519c6650cf1)))) (q (q (q (w 0x1eb4411878e8b63 0x56c29a8516946b 0x28e619a82f4946f 0x96a51dc2d30605) (w 0x162251ec36306ee 0xcac1d84a3f838e 0x1b7a1d8c19d032e 0xb8c06446df8dc2)) (q (w 0x1b8c3d684bc8dc3 0xeb4139825a8dc7 0xb7c18a82f705ea 0x29063e887bc8f5b) (w 0x71c1104a438ec2 0x291e172825a948b 0x28f2524c38b1475 0x1a3c3314a4b8416))) (q (q (w 0x293e2ff863c949b 0x29460e385d30b11 0x249a529c3a30791 0x182c2c94a5587ce) (w 0x190c138863a94af 0x296e273867694b3 0x185a52eca4309a5 0xc1a52cc63b14b2)) (q (w 0x1f443c94a5f9486 0x1c2e374870a94c3 0xf3c1e6836b1389 0x27141ad83c894c7) (w 0x299653182bf04b6 0x21ea533c3e70979 0x1b540034a6981b6 0x1bac4ea46d58dae)))))) (q (q (q (q (q (w 0x1bae24d863a8daf 0x18f432184610c2d 0x29ae2e9842693ab 0x29aa3bfc4b30efd) (w 0xf9c47c4a6b80ca 0x82c523831094db 0x29be16f82f2948f 0x1d8a39dc6e90e75)) (q (w 0x80c12d47638dd2 0x1ba6374875894e3 0x29ba3acca2b0499 0x1cfc1264a2b83be) (w 0x29ce32583028e7f 0x10e253ac065084d 0xd6412d479b8f36 0xdc41af825a94ef))) (q (q (w 0x29e60ad851686e3 0x1e3a53dc6090b29 0x1f7439a4a7d8fba 0x2a06012807494ff) (w 0x1e42541c27305e9 0x2a1e3838a859006 0xba2534c0e114d1 0xb4417c4a89818a)) (q (w 0x19403088389517 0x2a3630a85949073 0x4e2547c0f70611 0x1b3c0034a91934e) (w 0xe6c54746cf8da2 0x1ce640187388da3 0x26c42684a938e0e 0x2a5652f84d09363)))) (q (q (q (w 0x4e254bc3e10979 0xe241844a9981f6 0x2a7607c889c9537 0x165a54fc2d3060d) (w 0x174c1124aa187f2 0x2a1c09c4aa3838e 0x2a96414878c950f 0x2a9e3e887e30b15)) (q (w 0x1d6c554c8290e65 0x2aae03780b48eb7 0xc2a556c15b02f5 0x14c2144aaf8ec6) (w 0x2ace25684de9563 0x2ad6198832f0cc5 0x28a55bc0530279 0x290c2684ab9853a))) (q (q (w 0xd9453b4a438616 0xdee139837a94ef 0x12da555c2cb1555 0x13dc33e4abb8186) (w 0x2afe1f084c6957b 0x130a560c73b0441 0x20a43ed4ac3895a 0x2b1e3258586958b)) (q (w 0x2b261cd810b1485 0x2b2e32184610c79 0x2b3607b8a91151d 0x1941134acf8716) (w 0x16a432386c095a3 0x251c55d866295a7 0x2aee2fe844b0bf6 0x2b56202855309a5))))) (q (q (q (q (w 0xf341e482b914ed 0x2b6606d887c95af 0x276a56dc5e30cf1 0x14642b94add89d6) (w 0x2b860ef89c495bf 0x2d2571c2bb0799 0x13c433d4ae5812e 0x2ba62ee867895cf)) (q (w 0x15fc2dd4aeb8cca 0x4ba576c6650bb2 0x10aa577c00b0012 0x20943ef4a35946a) (w 0x20962ad84da8fbf 0xbd2111c73b0445 0x13945614af185be 0x12cc2ab84da95e7))) (q (q (w 0x2bde093894a95eb 0x2be61b4898d14ed 0xd6e1ad836b04b5 0xf3a57dc2c504b5) (w 0x27342684afd858a 0x1e444e584d095ff 0x13402783128f23 0x2c0653e84269397)) (q (w 0x109a581c02d03cd 0x177433e47918f22 0x26964d28426960b 0x16da3c8ca550f21) (w 0x10c0a24b078afe 0x51c01282f69613 0x2c363dd84d49617 0x192c3e887ed0b59)))) (q (q (q (w 0xe9c1ad47bd8f7a 0x294a587c3cd079e 0xb1415d825b06b6 0xaec53b4a53961e) (w 0x13443de8a429623 0x2bf61b28afc8f7b 0x2c3608585531619 0x70c35087df0b0d)) (q (w 0x1f443f147df8c06 0x2c564f885849627 0x244258bc5ff0d55 0x26dc44d4b198bc6) (w 0x27124dbc8f311fe 0x2c6e1e483cf058a 0x15d23f5c8030fd5 0x15742ba4b1d8942))) (q (q (w 0x1f7e1a787de963f 0x2c86250855b0ae9 0x155c591c52f0ae1 0x2aa655487e6964b) (w 0xc4414a811f0429 0x23c3ac4b27861e 0x6340a6814b011a 0x12f2046c1a30312)) (q (w 0x22ca047c5251392 0x2ca64b689970aa6 0xc4a3d8caa70f61 0x162a553c1eb01e2) (w 0x200c3f04b2b8d3a 0xbd4192837a8fc3 0x13dc582437b85ee 0x2cb614a83cc9007))))))) (q (q (q (q (q (q (w 0x2cbe1b28a77138a 0xf241e782c31389 0x2cce04b82a69663 0x29dc59789c50572) (w 0xbd2597cb3106ca 0x2cde3568b358cb6 0x162a59cc4bd0a32 0xbd40df865b162e)) (q (w 0xe9c57d4b3b85f6 0x2bee1e483cf0746 0x2cf60f583ff0b75 0x96a59fc20b061d) (w 0x13945594b418746 0x2d1601282fa9687 0x1aaa5a3c15902f5 0x1b0c4b04b498c12))) (q (q (w 0x2b1656287b49697 0x10141f384d10b12 0xa5c4f64b4d8af6 0x2d3e02285ba93db) (w 0xbd417d82e113d9 0x1e4c2144b51879e 0x197c17947938fa2 0x2d5632f82f696a7)) (q (w 0x1a5abc4610aed 0xa8c32046df8dbe 0x16ea5acc2bb079a 0x2d6e2bf85d70cd6) (w 0xf225aec0630855 0x1b0c48e4b5f86fe 0xe9c596830e96c3 0xf341d38a7696c7)))) (q (q (q (w 0x10143de4b65879e 0x2da619283b296cf 0x6225b5c1e105ed 0x1eac38b84bd02de) (w 0x1ed43dc88291026 0xc3a38bc3e7099e 0xa6c18947b5853e 0x96c3dcc2df062a)) (q (w 0x16aa409c64f0d22 0x19b459f4b6d8af6 0x2dc6336831496df 0x2da618a87b916d1) (w 0x1e12541ca8305ed 0xa740ce47858f0e 0xc325b9c3af061a 0x12ac05b4b75852a))) (q (q (w 0x2de6014818096ef 0x2dee202857b0b59 0x2da25bec1a50e2d 0xb7c17a87b90f5a) (w 0x2dfe158884a96d3 0x109a5c0c4ab0165 0x2c4c3844b83880a 0x2e164e283cc9627)) (q (w 0x1f9e3f38aa5084d 0x2a964288b7d10cd 0x13025bec04b061d 0xe9c5714b878a72) (w 0x2e261b6835d04b6 0x96a5c5c5490ae1 0xdf25c6c36d06ba 0x16d25c7c24f04aa))))) (q (q (q (q (w 0x2dd41e64b918afe 0x9c2614b75874e 0x194c5cac1471727 0x2e661d4830c972f) (w 0x12f238dc7870e35 0x175433a47b18f62 0x182458182f69737 0x131c4dc86610c22)) (q (w 0x2c0e27985390982 0x2e76459810b1235 0x2c465b28b1115f5 0x2d9635486570b31) (w 0x2d4432d85f70d55 0x2d461b483c905ea 0x4c25cfc3e712f1 0x79a5d0c2df05c6))) (q (q (w 0x2ae25d1c02904ea 0x17f434a4ab9808e 0x18b62fc862c8d2b 0x160220cc3db0831) (w 0xf6c20b458187be 0x12de1ee84b6882f 0xff21fdc3d907f5 0xf6c20d43fd87b2)) (q (w 0x185e2fb86168837 0x296a5d2c6690629 0xcbc5444a5b8cce 0x2e9e33486789513) (w 0x181a561c4e91585 0x17bc30246078bde 0x7ee0dc81fa8c0b 0x7f20ffc1b903fd)))) (q (q (q (w 0x6ec16e41fd8372 0xfc61e983f085bb 0x188a207c3d5081d 0x17c430f46238be2) (w 0x18862f886208c3f 0x73a2bec5f30af9 0x6dc0e841cf836e 0x2dee2e28b7a83a3)) (q (w 0x2a6a56ac0f915a9 0x19b45234ba98216 0x2b3e0d48ace948f 0x26a23d6c7b90f59) (w 0x1b6c00349a9836e 0x1b4e36980068db7 0x932003c6d9000d 0x1d0412646d98e7a))) (q (q (w 0xa4e3a38292849b 0xb7239ec74d05b9 0x1d9419142dd8e9e 0xc8e3b383228e83) (w 0x10e23a3c7970871 0x1e7421c474d8f32 0x1d963cf84388e9f 0x141a21cc7a10871)) (q (w 0x1f542be45078f82 0x1e5e3ec857c8ecf 0x15f23ccc7d70af9 0x201c326457d8fa6) (w 0x1e7e405864c8f3b 0x1a32326c8090c99 0x20a43a0468d903e 0x141e41485068e83)))))) (q (q (q (q (q (w 0x1e72191c8230645 0x1f44384479d9046 0x1c663e887188e13 0x1bca389c7870e25) (w 0x1e1c14946f38f0e 0x1e1e40d87f88527 0x1d1a36cc81b0db1 0x206c2be47479036)) (q (w 0x1c8640e87208afb 0x1d32369c81d0da5 0x203437b474d903a 0x1c8e40687228def) (w 0x1d9a396c80d0e59 0x1ffc3924767901a 0x1e3ff80068e4b 0x1d3a126c7ff0499))) (q (q (w 0x1f3437d474f8ffe 0x1e863e687a68df7 0x1d9236dc7cd0db5 0x1de43bb47658f9a) (w 0x1ca63bc87288eef 0x1cc2388c7790e21 0x1de43b747318ef2 0x1de64a380148edf)) (q (w 0x52221c4430029 0xf6400a43dd87ba 0x1e9e45f801487b3 0x521e8c3d10029) (w 0xf7c00a43db87b6 0x10f621e801487bf 0x52224c4490029 0x24fc00a47c191b2)))) (q (q (q (w 0x1f4649b80148f9b 0x523e9c9210029 0x254c00a47d5929e 0x1f6649d80148faf) (w 0x523fcc90b0029 0x218400a47ff9286 0x20264798014900f 0x52405c8430029)) (q (w 0x4c22640159106 0x36006844c8027 0x1e5a008c0110899 0x6f43cc444d837a) (w 0x15f60de857c8f2f 0xc323b3c1bd0ecd 0x17145a64799948e 0x47c08a87d2901b))) (q (q (w 0x20760e3858a9037 0x207e0e389e705e1 0xbdc541802503cd 0x1d4c3ee881e9047) (w 0x44009894a903f 0x252a414c989001a 0xc12421c11f022a 0x16ea430c3890216)) (q (w 0x22fe10388838cda 0xde246cc7630609 0x1aa432286910582 0x23ce2f286090d62) (w 0xbda485c39b1379 0x1c02490c1d905c6 0x16242f7826308b2 0x101447d49378b0e))))) (q (q (q (q (w 0x15442a687649277 0x250e1f3897a927f 0xb7c4a3c1d705ed 0x254e2e7897a929f) (w 0x279e36486c7132d 0xf62523c4a10ad9 0x131c2608b4d8962 0x2eb62e788f89757)) (q (w 0x161a5d7c5cf12f1 0x2d025d8c7550fc2 0xf3c1e482b90586 0x2ece1d383cc9683) (w 0x2ed65a08b8d0572 0xc125dbc3e10989 0xa840584bb985a2 0x2e8c0c04bbb852e))) (q (q (w 0xc125dfc2fb177b 0x9c44f54ac7958e 0x19ea4f5c6b10d5a 0x1d625e0c66709ce) (w 0xbd25e1c1ef03ea 0xae412d4bc585c2 0x3cc36a42c38586 0x2f605e8150978f)) (q (w 0x2db20a8c65909c1 0x6dc1104bc983e6 0x12cc51b4bcb8372 0xb0a51bc68f0ac2) (w 0xbe25e6c83d122e 0xc125dcc1351772 0x1ce440a4bcf85b6 0x2f4e28c89fc97a3)))) (q (q (q (w 0x2f5648e83a91169 0x2f5e0df80530451 0x1be25ecc6910d59 0x11a40444bdb800e) (w 0x2f7e07b813897bb 0x15ec5f0c1f30b59 0x2f9606586da97c7 0x3400880130fa5)) (q (w 0x1941f3842a97cf 0x2fae0f8830697d3 0x264400680110fad 0x2fbe1d483c497db) (w 0x6dc0de85871189 0x2f1e07d8bc697e3 0x1dd25f9c0f70609 0x1dd618c839f049a))) (q (q (w 0x11a45fac02b07f9 0x1c9a5fbc181098a 0x2bda5fcc1d10db6 0xf4c25e4af7825a) (w 0x1d1c3f8860697f7 0x17bc131845517fb 0x30064a184bc97ff 0xf2a5fec5ef17f9)) (q (w 0x1b643a44c03938a 0x7c2c547498566 0x301e3a387a2980b 0x2cca604c2630c0d) (w 0x6fc5454b33875e 0xace13f82b29517 0x16b2605c5f30b0d 0x49c3ea4c0d8c96)))))))) (q (q (q (q (q (q (q (w 0xd9c1e24c0f825a 0xa0c1814c1197aa 0x6e40db82249827 0x305e1f686e2982b) (w 0x16b2077cbdb01dd 0xa045b64bdb8076 0x1f8440a4c19850a 0x15ec33a85871837)) (q (w 0x307e24085a8983b 0x30861b483671125 0x2f6a611c36915e1 0x1c2c40c4bdb8072) (w 0x309e33a8139184b 0x3022614c64b0609 0x300c45a4c2b88aa 0x15ec2c24c2d9322))) (q (q (w 0x30c60328224985f 0x29ba602c1c91809 0x116c2c54c3386d2 0x32c2944c3588ae) (w 0x1d3c36a87c3019e 0x196c35645298f36 0x1d143fb4c3785f2 0xbea61cc5ef1812)) (q (w 0x116c2c24c3b9842 0x30fe25684c4987b 0x10a2620c5ff0d51 0x180c2c54c4380ca) (w 0x302e2f78c0a988b 0x2a62623c02d07b1 0x741124a9980aa 0x4c00887cc9893)))) (q (q (q (w 0x298440b4c4b801a 0x313e15d825a989b 0x162a5f3c92d17cd 0x11443714c51837e) (w 0x1b8e40a867488a3 0x1612629c2cd109d 0xc1a62ac5ef0be6 0x1fac40a4c5781ee)) (q (w 0x129405948158cea 0xab43a140998132 0x82c2db44a58556 0x443ec4c598c4e) (w 0x316e4b48013001a 0x89a62ec3a7078d 0x2a142154c5f9552 0x29fc1124c618e0e))) (q (q (w 0x318e2bd81f30b12 0x892632c36715e1 0x2a441844c6783e6 0x31a634788289523) (w 0x16b2635c2cd0789 0x15ec2e38bc908fa 0xffc26e4c6d83e6 0x4e44d386d098df)) (q (w 0x16d414f825a934f 0x184432b86910b76 0x269a638c6b10d5a 0x11941fe49a781ee) (w 0x2c639c4c10986 0x31de34886aa98eb 0x1aaa63cc6270b79 0x31ee12d8a2d0c22))))) (q (q (q (q (w 0x119463ec00d07f9 0x1fba63fc4c10986 0x1b5c3994c818ec6 0x1cde39b83c08daf) (w 0x1622641c375186d 0x6dc0de8c1514fe 0x26440098bec990b 0x321e3ee8c5497db)) (q (w 0x16b2566c3891599 0x171c2bd81f318be 0x3226549813898bf 0x2cbc56b82a314ed) (w 0xb146274b2f9662 0x2cc61b38894858b 0x2122627c7dd0b09 0xa7c1084c8b859a))) (q (q (w 0x1602646c5bb0b6a 0x3c418445818bf6 0x2c5a648c4dd191f 0x142c34a4b17866a) (w 0x1a5625a83dc8a17 0x324e15e80970165 0xbe259fc3af167d 0x229a64acba30cc2)) (q (w 0x2fec49a4c9781ee 0x3dc1c483049933 0x32761ff84da9937 0x12f264fc46707f9) (w 0xc0a650c7e313f2 0xc1a651c38703ee 0x1cfc36d8bc703f2 0x11d42d44bc78e86)))) (q (q (q (w 0x6fc17b447988f2 0xf541e98420994b 0x2a6e07b8a9a994f 0x105a2d8c5b10b6d) (w 0x1366026848d09b2 0x32a633384ef0cf5 0x222655c5e311bd 0x32b605980b50046)) (q (w 0x6640cb82a10145 0x1c5a051c4450ab2 0x12dc3314caf8aa6 0x32c627b89dc896f) (w 0x1aa2659c539098d 0x32de3478cb58c12 0x1aa25c4cb8915f5 0x208c0a34cb98c6a))) (q (q (w 0x32f627b867a9977 0x105a65fc1230281 0x18043504cc1890a 0x10141f384268c03) (w 0x4400680729987 0x2d3a662c4ab094e 0x343e04b4f8086 0x33262ff8584998f)) (q (w 0x51a665c12309bd 0x282c270406b80d6 0xe943554a0b8246 0xe96531836f0792) (w 0x19f2666c48d0831 0x446634ccf8bc6 0x42c2674cc78026 0x334e2e488e099a3)))))) (q (q (q (q (q (w 0x3356016858f03cd 0x335e0a08041028d 0x79a66ccb550b2d 0x131266dc2f71506) (w 0x77c2ca4cdd895e 0x268c2674cdf8c1a 0x338e55b842a99c3 0x16d23d8c3e70f61)) (q (w 0x15fc2ca45b18b62 0x1ed615187b499cb 0xb7c3348b7d1749 0x19942ec867896fb) (w 0x33a61348bfc99cf 0x33ae26989cd0b51 0x33b630489c315b5 0x3352677c9cd0b59))) (q (q (w 0x13944f24cf19506 0x33d64d184d099e7 0x277267bc5e303cd 0x14e43584cf989e2) (w 0x33f60c8817899f7 0x33fe0dc81bb0605 0x2102680c0ff09a1 0x126c255842300c2)) (q (w 0x27b2681c3d307aa 0x34161e783c90656 0x198a683c6e7101d 0xb8c6234d098afe) (w 0xff2685c2fb05ea 0x2542686c00b1242 0x342c2624d0f8d02 0x1302689c3671a23)))) (q (q (q (w 0x126c2114d1589e2 0x126c2b94d178ae6 0xb4464d891e9a33 0x75c4cd82f706ce) (w 0x56c0ae88a107a2 0x19446b80db1102 0x144c2868d15126a 0x326e2e086789337)) (q (w 0x266c1e983d5084e 0x1eec54287bf0ec6 0x24d24cdc3d51a02 0x266c47880e11a2a) (w 0x266e49c850d0a26 0x143428984f50981 0x266c27b885e9a37 0x266e33d890915ba))) (q (q (w 0x15c268ec3d51a01 0x348642f8d1f89ee 0x347c691c0db10bd 0x1434288815b1102) (w 0x6240d48d209a4b 0x154c26a87bf0e36 0xf5469288a10216 0xe2c28685110292)) (q (w 0xbdc6868c468293 0x7cc47888d7098a 0x1d8c182830905a6 0x217c07f8d010f7e) (w 0xe2c0a489351a36 0x1434289843f07aa 0x14342898d148293 0x26f44d088f09a1b))))) (q (q (q (q (w 0x22040ad88a10736 0x34743df876301b6 0x14945fd4d1b923e 0x24d468d8d209a4b) (w 0x25444a081491a1a 0x24e44cd86550cca 0x1434288890915ba 0x133435a89508293)) (q (w 0xf544d188051337 0x4c409e4d0d87ae 0x39c440815b02ba 0x34343c6842300a6) (w 0x24e449a85730936 0xb4c2b884ed09e6 0x144428683d307aa 0x27ec49e415d9212))) (q (q (w 0x17542e7805311ae 0xf5421084230b82 0x349444049fb87a6 0x22845a8815b129a) (w 0x1e344e789a3137e 0x24e449a89fb0f1e 0x15c424d84ed09e6 0x143428883d50ae6)) (q (w 0x343627984c093f7 0x25240ae89fb11e1 0x25420aec9090292 0x346e4a689fb8d86) (w 0x14544fd89e31299 0x203c33a4d218a1a 0x2522694c9a31a4f 0x24e2695c14913f6)))) (q (q (q (w 0x3644404d2d9a02 0x2534356836f1a5f 0x23c428685151a56 0x25240ae885f1a42) (w 0x173c2c2415d8292 0xf4c2ff8609127a 0x1b1c4a84d2187ae 0x34c625585729a57)) (q (w 0x2522699cd2b123d 0x247c0a48d359a56 0xf544df414982ba 0x34de04f819c82bb) (w 0x31f269cc1d905f5 0xac4d74d3b87f2 0x26ba69ec3d102ca 0xf440b2800d0102))) (q (q (w 0x175446b4081928a 0xf54029806d084e 0x27245fd4d3f87a6 0x341e8415d82ba) (w 0x350e2508d418026 0xf226a2c94508be 0x5a41938d478656 0x341668282fa9a93)) (q (w 0x343c4024d4b82ea 0x23c41698bfb0f56 0x35242a0894d1a96 0x343e28c83d7128a) (w 0x504276899b1271 0x268c40280bf07aa 0x12f416983d70f56 0x266e49a851907a6))))))) (q (q (q (q (q (q (w 0x173c03989211279 0x2a144508427165e 0x2fec49c87af02ba 0x4f40a0805309da) (w 0x2c05f899b11e2 0xf4c4a283d51a1e 0x16220aec9350a32 0x235c2e886751836)) (q (w 0x343e27981409337 0x13cc0ae4d4b817e 0x353648481491a66 0x1eec0a38a851a7d) (w 0xf441ea80f109a2 0x5746a58d0f1a9a 0x343e0a48d331212 0x24e425684e91729))) (q (q (w 0x5746a583d11a1e 0x57648481491a66 0xf4c1ea85d5084d 0x352e1b786b09a1f) (w 0x152409e80531a2d 0x24e426884cd01e2 0x203c4d183d307aa 0x287268bc81714c2)) (q (w 0x13b468b4d4d8592 0x353e07881409a2f 0x51c05f8d3f07a1 0xf545f04d3f8282) (w 0xdbc3564d5187ae 0x205c5308d3e9aa7 0x2026aac15d1a2e 0x5042ad855d017e)))) (q (q (q (w 0x5740a484ed0ae2 0x279627489e48103 0x13343dd8a851a7d 0x34fe1ea85710a92) (w 0x5ac30584930025 0x15a40c986450c86 0x129c6a141938656 0xf340c985731a87)) (q (w 0x173c46b893d0592 0x34fc2e089450baa 0x355404089390cea 0x2060ae8d330292) (w 0x29dc0b382b51709 0x3414193836706ca 0x34a4680415d928a 0x34fe1b482fa8327))) (q (q (w 0xf4c1e881d71335 0xbd24cdc1bf07ae 0xda449e899b018a 0x27142af8d369337) (w 0x1a440b3801304b6 0x1ac435585410a7a 0x323269bc0bf128a 0x182469b4d558822)) (q (w 0x266c0f081df07a2 0x346c0a483691a7e 0x1abe2a186ae9337 0x348269bc36f1a35) (w 0x1ac433f88050fb6 0x27ec4a685430d5a 0x217c69783d71a6e 0x23c448482d30102))))) (q (q (q (q (w 0x38449a4d2f9336 0x20442f8d2f1a6f 0x1efa040c99b11e2 0x20469948d991b2) (w 0x157c2308d3a8103 0x5ac2b885771966 0x196435686a9064e 0x251427885390982)) (q (w 0xf4c51f499b87a2 0x178c49e4d2f87ae 0x12f43d787e11a5e 0x4fa697c5c107a6) (w 0x32011c1810046 0x34ee2bb855f08c2 0x3269fc4f71a3e 0x347c2bb855f094e))) (q (q (w 0x23c4070885f09ee 0x5ac0b4854106ea 0x15c26abc945064e 0x2de417c4d3b9a76) (w 0x1d8c18282d311e2 0x24e407f8d1d0f7e 0x34fc42f8d3b09d6 0x2544348838b02d6)) (q (w 0x25142a086b10d5a 0x13dc6914d3b9aae 0x34fe6a285749a47 0x14f40068d230abe) (w 0x5a40b283310d5a 0x24d46ab8d3b1102 0x52448489451336 0x247c1e880811292)))) (q (q (q (w 0x266e32d8a108663 0xcc4544832f02d2 0x341454443318292 0x34bc33c4a8986de) (w 0x29941d288d70c9e 0xf24195829702d6 0x14642a18935079e 0x27aa1d2c36f128a)) (q (w 0x5ac53183c9052e 0x25141d286ad0d22 0x2a2417a88f106de 0xcc40a4894506de) (w 0x15d21d2c0811292 0x194c2614a658946 0xcc41d28d489513 0x13dc0a043318292))) (q (q (w 0xf3c14b8a00874b 0x1342500c9450792 0x351c5004d2387aa 0x217c06d89349403) (w 0x15da697c4f709e2 0x13c469b4d3b89ee 0x35145c38d369a8b 0xbd447883a510be)) (q (w 0x31606280bf018e 0x26f269bc2d317e5 0x2fc1d24d478ec6 0xdd406d88809a93) (w 0x2e1a6abc0e111e2 0x355c49a88811a5e 0x34bc0ba8d149a5f 0x217c0638d57126a)))))) (q (q (q (q (q (w 0x252419880c51a92 0x119426140c58102 0xb2c11f41758982 0x345627a867a8663) (w 0x17346a84d2f8ca6 0x350e4a28d429aaf 0xc1428c80f10045 0x1e743d5875d097a)) (q (w 0xbd447882d3100a 0xf440b5832f064e 0x13dc1eb83d31a92 0x8e450839b0d02) (w 0x130426380c71a79 0x13dc01189350a76 0x8c6a481648047 0x8c0c883a48047))) (q (q (w 0x13dc69f8d1e8047 0x8e4a689510046 0x24220c8c37f0799 0x2044a481490046) (w 0x29845354023818a 0x24f46a8832f8fda 0xf542f485e311ae 0xb4c3ce43d187a6)) (q (w 0x235c0ae891e9a3f 0xb4c6a886c511e2 0x1edc3dd879d0fd6 0x19f42758939099a) (w 0x1a041eb83d507a2 0x2bac4a043d18a92 0x32621e8c3d11a7b 0x1edc4e78d3f95be)))) (q (q (q (w 0x13ac27889391a02 0x1943f34d4987aa 0x17a44a088d71aa2 0xf546a4867d160a) (w 0xf466a183d107a6 0x34b23f3c0ff09a9 0x5241e84d2d89d6 0x8c42f80811292)) (q (w 0xf46062894d1212 0x1f9a696c3d51a59 0xe6c69b47e787aa 0x24e42ae88a11a93) (w 0x1e7c52087630fce 0x1a041eb82d30c9a 0x57446b464d8a92 0x247c57589410b9a))) (q (q (w 0x57632688f10d8a 0x19f42788d431a7d 0x5743db89cf0b82 0x193629b84c682bb) (w 0x57469685c10cf9 0x524062894d07a2 0x2044a4802310be 0x137a011c9511212)) (q (w 0x1372040c4db009a 0x29d442f40c58826 0x1fb453089db09de 0xf4c1ea88d71aa2) (w 0x17744a085e90b82 0x199c33c41499212 0x12b4273808082bb 0x5240ae43d18cce))))) (q (q (q (q (w 0x104e25385768293 0x1f9e27b8d4510bd 0x2a0c2f085d903cd 0x1e74168867905ee) (w 0x13dc42f8d1d0f6e 0x23c4340866507ae 0x2ce23f3c9390fce 0x23c406d888106ea)) (q (w 0x273c4a683d31a8a 0x13dc42f8d1d0f6e 0x13c449c89350fce 0x146464c47e78012) (w 0x2c143f3895093b7 0x1f9e48481490046 0x6fc0ec880d1279 0x17a433c865505ee))) (q (q (w 0x1fac6ab88d701fe 0x347407088f10f76 0x13dc42f84f1126a 0x34b631a857694eb) (w 0x144424384a70021 0x51269fc5710aee 0x217c07888d700d2 0x281468e8d231aae)) (q (w 0x12e464c87ab1346 0x18409c4d2394ea 0x35662af8b1c9a8b 0x14dc29d801102ca) (w 0x14642868d23126a 0x34fc53a800f128a 0x24e44a08a75128a 0x242401181490fce)))) (q (q (q (w 0x596034823e8293 0x1456348851502d1 0x276a3f3c6590d59 0x52469a49db939e) (w 0x46406c885e9a47 0xeac04e8511033a 0xc9c5c6816902c6 0x247c4f186ad11e2)) (q (w 0x22044a285391a46 0x8e011800f0a2a 0x39c47883691a09 0x24d46998881128a) (w 0x8e0a489490046 0x247c1b78a010d61 0x8e01185411a46 0x343a04ecb570d61))) (q (q (w 0x14562ea8675189a 0x5244a480231a35 0x5261b3817a8047 0x146406d88f11102) (w 0x280649a8c9901c2 0x235c69082c90c89 0x340c33a85c10baa 0x2a143f0881116af)) (q (w 0x2d5a626c7af139e 0x268c3ee8a85101e 0x24e468087b70f76 0xf546268a0109ca) (w 0x34ac48f89090046 0x276c68b4a019a36 0xda414649db9022 0xf341518b8c96af))))))))) (q (q (q (q (q (q (q (q (w 0x1824164863d079e 0x173c2ea893d11ae 0x276c4a286750b82 0x217c6998d1b09e6) (w 0x18c28a49db9402 0x28060088d428a2b 0x253430486a90d1e 0x15dc25384a113f6)) (q (w 0x15da4fdc9db128a 0x31365308ca70936 0x45c17184b50191 0x12d640a8d508193) (w 0x205a653c5d10ce9 0x24f42e78675189a 0x25324fdc9db13f6 0x340e3488c4d8d86))) (q (q (w 0x29dc6818b491899 0x25444a282c50576 0x340e0088d40989b 0x1914321846b0926) (w 0x235a284c509128a 0x175c2f28941096a 0x313428444b58b82 0x24244fd84b50ace)) (q (w 0x8e414d83cc8a13 0xa3453b8c4d856e 0x210428a88d703b2 0x251428485750956) (w 0x12d648484b513b6 0x2802284c60918ed 0x117c28ac4a1128a 0x12d625a8d329083)))) (q (q (q (w 0x280614683691a35 0x133449c8b211a05 0x14dc42085750a92 0x273c4d18c990a56) (w 0x235c6538811101e 0x24f4695891f1402 0x276c4a283d5096a 0x135225ac9fb0a32)) (q (w 0x157c49c88a10216 0x24f62a483d51642 0x15d24edc9451a05 0x210642089db127a) (w 0x156c062c1210189 0x28062bf8596927b 0x4fa4ffc9ff0ce9 0x5ea63bc0f100a6))) (q (q (w 0x8c07388810a82 0x326625a893511e2 0x39c440836f1a65 0x24d425a88f11932) (w 0x156c4ed44b59a36 0x14e468d4c998aae 0x1aa225ac4b513f6 0x11844fdc4bf0cb2)) (q (w 0x17a433e4d0388ba 0x13344e48d249a1f 0x25344408add1272 0x14dc29e853f126a) (w 0x15dc2ba854907aa 0x17746ab89409a2f 0x12d468b89489a43 0x348e1c583049a2f))))) (q (q (q (q (w 0x2102695c6811009 0x22842ba85770ab2 0x2b7449c8951161a 0x355c3f687eb1482) (w 0x250433e85e911ae 0x252448483d5160a 0x2522420cd17096a 0x349268bc4b50cf6)) (q (w 0x22046ab87e9139e 0x2504295852f126a 0x193c32986650a2e 0x12d44a480231212) (w 0x345e42085151a2e 0x32e2692c52d0a29 0x19dc69285150d1e 0x252468b894d1082))) (q (q (w 0x145c28a4cb9896a 0x193c3298d250046 0x210468b894d1972 0x199469086768047) (w 0x1fac18481f31282 0x13543df87bb0ec6 0x2544450810b0736 0x121c49c89db0ab2)) (q (w 0xf5401185491932 0x210425a89491212 0x12d468789488047 0x2104253802311ae) (w 0x24e453a8d3c8047 0x2524011890909d6 0xdfc0cc4023896a 0x13562f48678896b)))) (q (q (q (w 0x135228ac37513b1 0x18a431e48418cce 0x242610c85ea9143 0x89a49cc41909b5) (w 0x12cc26f494183d6 0x25145c48d1a93b7 0x134253acd330046 0x2b6a64cc3d51a52)) (q (w 0x18342cd4cb98cd2 0x346e2a48d189a2f 0x31062c285191881 0x8a690c2ed0f39) (w 0x29d44a44d259962 0x14e425f4a759a4a 0x34d610383129a4b 0x19bc02180451415))) (q (q (w 0x34f632f83129417 0x3452559c66f1565 0x178c33b4d3f8cd2 0x350e13a81e29a83) (w 0x22026a8c1d91461 0x36c17a8d5786ce 0x8c16f8a7510be 0x3400987d09ab7)) (q (w 0x1a526aec95d0022 0x19ac26e84df082a 0xe0405c875889bf 0x1a561818ca3060e) (w 0x357e0ec82e105e5 0x18f24e9c2b513a5 0x1ac451e8627056e 0x80c15b823e9ac3)))))) (q (q (q (q (q (w 0x3596336830e9ac7 0x16dc2dc866b082d 0x35a610e84269acf 0x10e26b5cb7b080a) (w 0x1c0222dc45b09fa 0x19da6b6c3950732 0x27a44774d6f89e2 0x35c606d80e110fe)) (q (w 0x9cc6b9c02d03c5 0x35de2ca8d758b26 0x22fa6bcc37510fd 0x3a436f4d7b8afe) (w 0x4c4034d7d81aa 0x35fe436800d0022 0x133a370c4b10dc1 0x360e4d18d8181fe))) (q (q (w 0x9ec6c2c32504b5 0x35ea6c3c6ad0d52 0xdbc3554d7b8bb6 0x2fac0e74d898cae) (w 0x1cfc36d8723021a 0xf426841cf8e86 0x203c3b189a3060e 0x34026c5c10d1032)) (q (w 0x1d8442a8d8d9482 0x231c50f840509ee 0x6ec0dc8665119e 0x1d8452084ce9b1f) (w 0x364e4de810b1b23 0x365633488c916d1 0x230a612cc250ce9 0x27342694d9795ba)))) (q (q (q (w 0x36526ccc40516f6 0xbd26cac13901e2 0x23241878201145a 0x230a6cdc66905be) (w 0x13c456e88c1195e 0x286443b81a50cf6 0x225c4678cb9118a 0x1ee41d788bd01e2)) (q (w 0x32be1bf8669074e 0x23246578a2d15e1 0x30545498d94995f 0x32bc6cd88b700ca) (w 0x21540d78ba70b82 0x286445e88771962 0xf9c6424a939846 0x176445b88c500ca))) (q (q (w 0x16b2642c5c10bc2 0x231c2028aff95fe 0x170446188c1190a 0x6e45d38add15ce) (w 0x32160788669037a 0xdea657c66909a9 0x2a4c4648a7706e2 0x2e9433482df0f72)) (q (w 0xdee16f82f5190a 0xdee1bd8cb110a9 0x6f40dc84050b59 0x6dc0dc8c309527) (w 0x30c636188ca974b 0xf9c2c44c8586f6 0x366e0de81b71b2b 0x2e22642cc85119d))))) (q (q (q (q (w 0x1ce43714d9d9192 0x32146ce88cc8dc7 0x367e36388ce990b 0x321445e837b1196) (w 0x321636188ce86f7 0x1b1c4654da1919a 0x2c1e1058b069b47 0x22f26d2c5ff0b0d)) (q (w 0x367646786c71b3a 0x5126d3cc851195 0x32a44654a0b9416 0x2d4445e88cf0d8e) (w 0x7643048ce49b53 0x173c2e488c5118e 0x287c4674dab8b82 0x349a6d6c1bb0372))) (q (q (w 0x36be6d68d278dce 0x23026d8c5c11525 0x178c58188c51b36 0x1fa43ee85c10bd2) (w 0x19f433288c71b62 0x2c0e6d488c30cf6 0xc1a6d4c66105ed 0x6e46d9c6751a0e)) (q (w 0xdec45d8db58376 0x36de6a78b031196 0x232a6dccb571179 0x36ee6db8b031b56) (w 0x36ec6dec5d5116d 0x2c0e58188cb1b6e 0x3400880130f4d 0x1cec55b8c148f4f)))) (q (q (q (w 0x36d433a80f11032 0x36d61bd88bb0baa 0x22dc6d58daf1b71 0x232c1bd88bb1b6a) (w 0x36f2581cb0309ee 0x2d7c67f4dab9b56 0x22ec33a88190ec6 0x367c45e836906f6)) (q (w 0x10145214b5f9b56 0x231c07f83c906fe 0x19e433386651186 0x22ec0dd81b906d2) (w 0x232c581885506f6 0x363c4614dab96be 0x363e56e867d0cf2 0x17046d5cdab117a))) (q (q (w 0x2d7c465837b1176 0xdec6d588ba9b5f 0xc1a6d5cb5f1196 0x2b744618db581fe) (w 0x19411287330dce 0x22ec0db81bb0372 0x232c581885506f6 0x1fb26d7cdaf16be)) (q (w 0x36365bd84051b1a 0x2b7446288c71186 0x36bc45b85e70bc2 0x21545af88cb1b56) (w 0xdec45d81b91606 0x297e52f84ce9607 0x5725afc1df1519 0x119c1fd4dab8bba))))))) (q (q (q (q (q (q (w 0x1e743db8d009b5f 0x2af442a88cf0d02 0xdec45d81bd0376 0x231c2028b03119a) (w 0x36de56e88c315d6 0xdfc6dcc2a90799 0x1d8c39d8cff1796 0x17a454988b70fde)) (q (w 0x2bac4638db70b82 0x2b74461837b1176 0xdec6d688ba99ff 0x231a6d6ccff117a) (w 0x1fac6c785dd1b62 0x33fc45e8dad0ebe 0x2b74461837b1176 0x6ec0dc8db486f7))) (q (q (w 0x232c5818da099ff 0x80c63c437b86f6 0x16e42428d669607 0x359e1ac8d5e98f3) (w 0x105a6c7c5e31189 0x4f26d0c5b7091e 0x22fa6d6c11f00d2 0x13c433e4da19b42)) (q (w 0x36d629d85769b63 0x36de0de81bb0f39 0x6dc0dd869b05e1 0x1d4c6db837b1172) (w 0x2a4c57588c68d37 0x3214465869b0fd2 0x33fc5d388ba9527 0x3214465869b0eba)))) (q (q (q (w 0x19f234dca930b82 0x1a6c42a8db789ea 0x32144658a930b82 0x281c6cd469b9182) (w 0x177446288c716f6 0x2af42e081b90bc6 0x32166d3869b1527 0x366e1bd80e11171)) (q (w 0x1a6c64280e110a9 0x233234dc37b1172 0x2a5a642c69b1b3a 0x15fc35485930a32) (w 0x172c46288c70c12 0x21da54bc5c10ba2 0xef407388bd143a 0x1ba45e582f10552))) (q (q (w 0x2a5c33a88190e76 0x19fc34d88cd036e 0x22e40de81bb100a 0x27f45f84a9786f6) (w 0x39c43b8b490a82 0x1ba43ee82f1066a 0x6ec33a88191022 0x22e434d88cd036e)) (q (w 0x18246b04bcb86f6 0x17242e788c7118a 0x170407388770a82 0x232454b88b71796) (w 0x201433f869b119a 0xdec45c81bd0376 0x15040738876952f 0x232a5e5c37b1172))))) (q (q (q (q (w 0xcac4e94a97952e 0x175445b8a1d0792 0x22f44648bcb02f6 0x39c19a88771b3e) (w 0x1d4440782f10cea 0x23340db81bb152e 0x232c1bd88b90d36 0x2d242e788c4952f)) (q (w 0x6ec1788675066a 0x19fc1bd88b9036e 0x273c37488051022 0x232c54b87b30f56) (w 0x1a6c46681bd0376 0x2f2e4f88a66952f 0x2a5a6cec5410d59 0x2a4e6cd88551526))) (q (q (w 0x35bc54bc6530981 0x2a4c46084f10a72 0x21da6cdc69b119a 0x19642624d9f8a86) (w 0x21dc2a186af1b4f 0x2a4c68a88c08d5f 0x178c6cd4dbb8cd2 0x2e945548b7a9b7b)) (q (w 0x36f446285dd118e 0x21546cd85c10372 0xf843574ba59b76 0x162406c83350bfe) (w 0x1ba43ee82f117e2 0x231c5bd87ef0fd2 0x6e42f385e1118a 0x22e40de81b70376)))) (q (q (q (w 0x233454988c106f6 0x1abe6cd85c10d36 0x36419a8d9f0d61 0x2fc62c382f10bfe) (w 0x21543578ba5116d 0x2a2468a4ba59b76 0x1f742c483e11513 0x21545bd84f50fd2)) (q (w 0x178435788c5118e 0x6f40db81b90bce 0x2a4c4608d9b0b82 0xc1c63b8c148d5f) (w 0x6ec0dc87630e76 0x366c5d288bb0b82 0x230427a86af116e 0x34bc46046af9526))) (q (q (w 0x16241f084c31526 0x6dc27a86af0fca 0x170454988c1037a 0x1f745f846af9b36) (w 0x215467f875d0ea6 0x6f40db81bb0d5e 0x2a4c460837b1172 0x1a6c4668ba51176)) (q (w 0x366c6c78d9b0b82 0x157c2ac87a6837b 0x14e42bb85711a06 0x42c44b88c909e6) (w 0x23040dd81b9060e 0x215434d88cd1526 0x14e43f38b868373 0x1d4c178833509e6)))))) (q (q (q (q (q (w 0x6dc0dd81b90eba 0x1a6c4668a931182 0x6e642a837b1172 0x121e2b884870aed) (w 0x22ec0de8c851195 0x1a1c3ce41b98372 0x6f60de8da28d5f 0x25604a83af0339)) (q (w 0x1b9c67f8b891175 0x1a6c46688c90ea2 0x2fd426247e78372 0x27642a281810cb2) (w 0x36419a88770d5a 0x6dc0dd87e705e2 0x14e40dc837b1172 0x1a6c4668a931182))) (q (q (w 0x2c1a0dbc1bd117a 0x6dc46741b98cda 0x51a0ddcd97036f 0x23243d341bd80da) (w 0x1e9e19a8bd28d37 0x18f432284890c59 0x1f9e01683fa8913 0x21de30784a70c89)) (q (w 0x27244bc2a91439 0x31bc2d6409d8a7a 0x22ee2558574916f 0x2c8429e852d0d35) (w 0x6dc46184ed0ae2 0x12b42728b86917b 0x230c07088c1118b 0xdee1bd88b9036e)))) (q (q (q (w 0x151245cc8bd10aa 0x14f420948bd86de 0x156c2ab869b1183 0x22e41bd885509da) (w 0x6de0db88c3119a 0x233c0db81bb1861 0x6ee19a83ce836f 0x1e5a1bdca7510bd)) (q (w 0xf5c3b3469b87ae 0x11361eb844c8ecf 0xdea2bec3d70af9 0x19942d847979a3a) (w 0x21563368b3e8b63 0x116a42fc5df1ac5 0x177c581445b8bde 0x14c629889ac9173))) (q (q (w 0x2fa22e1c5c31839 0x128466248c38ba6 0x23262e38c62918f 0x16f2465c5df1ac1) (w 0x2f222dcc5b90ca2 0x12c463a45bd8b8e 0x233e2908c16919b 0x5f2228c45308a1)) (q (w 0x28fa0bec46508d2 0x35c5f244698af6 0x150428a49ad836e 0xdd459a89e88a2b) (w 0x334a53ac543147f 0x1945134a938baa 0x299c3d3881c944f 0x273c3ee87a7903e))))) (q (q (q (q (w 0x173c33a88111607 0x2e45ed8758960f 0x88417882830632 0x1cec3748a3b060e) (w 0x6dc0f982d30ec6 0x88413082f08eb3 0xb4c39d86e90eb2 0x1b5c110475983e6)) (q (w 0x7cc2e38c19051e 0x2e436d46d78b7a 0x1624183801f17b6 0x1cd439987dd0dce) (w 0x15ec17e802305a6 0x6dc0f985c7038e 0x8c00c8758966b 0x1a0c3cf475985fa))) (q (q (w 0x161c49b84591812 0x8843ac87e50b12 0x1b643f88b35044a 0x31b417e80230e86) (w 0x1b5c2bd81f30b8e 0x16f42f881c705a6 0x1a2c3cf46d7836e 0x2ff4342879e8db3)) (q (w 0x98c36b86d908b2 0x1d643f285890b0e 0x17c463682fd0046 0x171c11282210b7a) (w 0x201222cc57b03e6 0x28d425e46d9889a 0x196c4fa475987ce 0x1e7e06d8d7110fe)))) (q (q (q (w 0x178c3f8c6551975 0x13dc33e867b0bd2 0x28d62a0887e93eb 0x21743cfc0db0f3e) (w 0x14d44f449f593ea 0x195c2ca45358d1e 0x150451f49e99692 0x27d64fa8922947f)) (q (w 0x2a143f08d6b0b11 0x299c3d587af140a 0x14f45f34b358af6 0x2e9606d885c967f) (w 0x24925e4c4670d61 0x126c2144bd39782 0x1fb42a48a610ada 0x7cc07f8b7b0dca))) (q (q (w 0x241a372c065080a 0x13c429c86e513ba 0x27d45e989270b82 0x23542ee89290bc6) (w 0xbda372c85d0bd2 0x194c32a84c319e2 0x1b945e9c4f50cf6 0x36c4372c5e913ea)) (q (w 0x27d406d892293eb 0x27d642e8a3f10fe 0x16545f2c4650fcd 0x2fa63048ced0b26) (w 0x1b963728abd13e9 0x27d620280f509a1 0x16aa5f8c4f90ae1 0xa141418a7394e6)))))))) (q (q (q (q (q (q (q (w 0xb42c783fc850b 0x16a620285a897fb 0x25d46254c158af6 0x18441b986b0982f) (w 0x307607a84ce9833 0x28a2618c5d111d5 0x133c26680f50816 0x1f1c2aa4a29836e)) (q (w 0x25444c78c4b8e9a 0x31b620284d098c7 0x31be5bd8c81060d 0xc1a63ac51b0979) (w 0x3aa642c10505b6 0x33160db86cf0dea 0x100426684770851 0x33c612f81d099a7))) (q (q (w 0x2fe267fc2af093d 0x97c06f80e1019e 0x6dc0328227044a 0x340e08b814097f3) (w 0x3fc6538ce1101d 0x34be69484ce9a3b 0x13126b0c4f3028d 0x4c4054d6387fa)) (q (w 0x202e4248011001a 0x3fc082810d1989 0x129c29f85729ad7 0x363e2728d249ae3) (w 0x5ec15082791b09 0x36160cc819702f2 0xc22466c9211199 0x133a6cbc39b0216)))) (q (q (q (w 0x1c026cdc0f90a9a 0x367e0db854b0a9e 0x368e25484a30019 0x4e26ddc65d0989) (w 0x2326dec0f90352 0x6dc5e1408d836e 0x24de0db89369787 0x1a367c1b70d9d)) (q (w 0x6dc3694007836e 0x1b7e0db86de8da7 0x1b6a36ac1b70da9 0x6dc3a146db836e) (w 0x1d160db87448e87 0x93239fc1b70e7d 0x6dc380424d836e 0x12960db84a48e03))) (q (q (w 0x14a23a4c1b70e91 0x6dc0774529836e 0x30e60db8c3881df 0x2f1a3bac1b70ee9) (w 0x6dc34a4bc7836e 0x35b60db8d6c8d2b 0x73a6bec1b71af9 0x126c32241b7836e)) (q (w 0x216a6dfc2a9039f 0x1cbc0fe4dc1995e 0x177c4f94dc38db6 0x1b6c39781fa93e7) (w 0x37165d3885a83f7 0x23726e3c109099d 0x18fa6e4c965038e 0x80412d4dcb8c5a))))) (q (q (q (q (w 0x193c32d86910626 0xa40b5817e9b9b 0x2e9c48e417f8016 0x374633289849b9f) (w 0xf3a6e9c6df0871 0x192c2d54dd586b6 0x203c3b18a05060e 0x11945e445ab9032)) (q (w 0x8fc01282389793 0x376632d86a89baf 0x376e07080d91109 0x6026eec4ed0aed) (w 0x16e26efc27d04f6 0x2c042c24de194e2 0x31c28981689603 0x144e0918ab2818f))) (q (q (w 0x137626f841909b9 0x137e2a784010999 0x10142038d7d0899 0x141636985049567) (w 0x378e127825506f1 0x374a6f2c0b91989 0x3940698de787c6 0x37a62038401097a)) (q (w 0xc1269ac66d1a69 0x133a6f5c2d301fe 0x16c26f6c55301f2 0x17ec2fc85b18bba) (w 0x37c616488e49bdf 0x26446f9c6c31319 0x37d62fb85fd0d56 0xf0c5758df79312)))) (q (q (q (w 0x17dc2fe86aa9bf3 0x164c3f385949bf7 0x37f62fd85f70882 0x37c26ffc1eb0b6d) (w 0x11420b4e018baa 0x37de1e18df69c07 0x130a702c1c70451 0x335c17a8d0b0cc2)) (q (w 0x16dc02785b49c0f 0x382e2fd85f91c13 0x2062706cd270605 0x2572560cca71582) (w 0x7cc6374e0f901a 0xbd457882d1122e 0x78460b81d711ca 0xbec22384410896))) (q (q (w 0x47409183b49c23 0x4f40788e1118b6 0x110412c8257168a 0xc4a708c44b088e) (w 0xf0c6fa4e138246 0x37de27b8df69beb 0x50417a80c10ef1 0xf0c6fb8e1119ae)) (q (w 0x89a060cdf912fe 0x38323bcc67517a2 0x89a5e8c2d303e6 0x23940f98a3b0eb6) (w 0x17041548053046a 0x37e44bf837f028e 0x262433e80c111fe 0x277448b40c19bea)))))) (q (q (q (q (q (w 0x3066fa89890182 0x37c2706c1f31475 0x37dc0604e118b96 0x2a3e0f98a8e8183) (w 0x23fa645c05f1915 0xc0c70682d105ea 0x7cc11387330dce 0x2f044ae4df791ca)) (q (w 0x11a456a83e718b6 0x1cd439987dd1346 0x22bc47f81c70452 0x37dc48b83a915e2) (w 0x112c22384411322 0x202c472805f06fe 0x35fc15482cd0592 0x1104223844b0182))) (q (q (w 0x37d44c48df912fe 0x171c6f840c18786 0x3066fc897f0182 0x178c33e84f11bf9) (w 0x262406089750787 0x69c09c40c19bea 0x48c4578d7f1be3 0x3c42028c5b0256)) (q (w 0x245c1f0830d084e 0x6fc0f581f30b32 0x1cec5308229044e 0x19d440c88170e16) (w 0x17dc22584470882 0x30415480630bf6 0x111c166880b11ca 0x262470884410896)))) (q (q (q (w 0xc3c48b412b8786 0x24e21e1c1eb03e6 0xf4633383d1095a 0x16a2095c12b12e9) (w 0x85418749398c96 0x37de0f982269beb 0xf0a6fccc8b0451 0x245a1e1c66f05be)) (q (w 0x71c47f83c31bee 0xf0e2e38229044e 0x51a645cc8b11c9 0x14c645886d09da) (w 0x37f437183c29bfb 0x23942e380c10552 0x1104223844b18b6 0x9ac36b43c38256))) (q (q (w 0xb4c70682f1072a 0x1ccc50286e70ea6 0x71c39a87dd0b0e 0x316a36bc5c70af6) (w 0x1104223844b15ba 0xf0e1e189891bfb 0x19a45be82df1be9 0x37d61f38b3496fb)) (q (w 0xda42a386390aed 0x11045e989a10792 0x19ec32a867d0896 0x2be46fd45478182) (w 0x317a708c257131a 0x151c6bf840500ca 0xf0c22584470882 0x3042ce8b7d122e))))) (q (q (q (q (w 0x4ac15488e504ae 0xc2435f8b6c8a8f 0x1ccc3738a0519c2 0x171c07f805f044e) (w 0x13dc4364e1583e6 0xb3440585471c2a 0x95c1548b7d122e 0x30422584470882)) (q (w 0x264409588e50b3a 0xb643ce45478786 0x103436a873f0d12 0x32145b685ad0c3a) (w 0x7240e18763140a 0x2b0440c8811101e 0x25142f681f3194e 0x2be22f6c5c70af6))) (q (q (w 0xb7c59389d10d86 0x95c15485ed122e 0x2394095859d0182 0x151c4c483c31322) (w 0x1cec1548df88bdb 0x4ac2e386751032 0x30cc4c6494591ca 0x35fc4a281bf0d86)) (q (w 0x1104223844b0bda 0x25162a389891322 0x16f4560c6bf0611 0x245c0f98d1d01fe) (w 0x203c3b18a05128a 0x17b46bf86751032 0x171c22584470882 0x26241e1899111ca)))) (q (q (q (w 0x133a2a3c12b0a8e 0x21b408d88af0aa6 0x7ac18680f11916 0x1cec4d182210452) (w 0xaa433a8819101e 0xf0c4c885c70182 0x23fc472812b038e 0x2b9c70745bd8a8e)) (q (w 0x17b60788669038e 0x202c3f780630445 0x110415482cd16f6 0x4ac2e3844b088e) (w 0xc340f583c311ca 0x3042de89890bda 0x151c47f81c70786 0x882060c12b11ca))) (q (q (w 0x245c0f982238dae 0x151c47f81c70182 0x239409585c70552 0x16e2060c2c91322) (w 0xf0e0f5812b87fe 0x151e2fb85fd0d51 0x26222dece010ce9 0x17ec2fc85bd0b62)) (q (w 0x38122d8c0c112fe 0x17042eb8c1700c6 0x16f622584470882 0x18c11383c30851) (w 0x16f431d849b1c02 0x202c4728e1111fe 0x262436182cd0592 0x17e415489911bde))))))) (q (q (q (q (q (q (w 0x17dc22584470882 0x206439d80c112fe 0x3062d8881714c2 0xf0e2ca8d730b25) (w 0x18ea220c04b1611 0x1241d845b18956 0x17e42d845bd809a 0x95c12982cf0bee)) (q (w 0x1b1c4c842538182 0x16c606082cf925a 0x94c2ee82cf1311 0x148c3cd42cf8182) (w 0x17b636a8cc50a3a 0x165236bc53b0ae5 0x96412b89750642 0x340212cc5fb0bee))) (q (q (w 0x105a190c80f1346 0x382c2da8b0509d6 0x16c44c486650bc2 0xb3c2fd84470bf2) (w 0x111e2568d8e859f 0xc32457c6c71311 0x2aec18949458236 0x262255dc66905be)) (q (w 0x1082584c5b1174e 0x9642e283e70dd6 0x1d8c5428deb11fe 0xe2c68087bf0f76) (w 0x25a42028b09122e 0x13dc275895d10da 0x24b42fb85f909e2 0x26442d889890182)))) (q (q (q (w 0x262433e82cf12fe 0x71c11142598b62 0x2f0a111c5c703e6 0x94a584c2d505ae) (w 0xecc18b425384b2 0x2c9e1f384688767 0x2db6206810d09a1 0x28145becc0d0605)) (q (w 0x2b145934bc38ec6 0x257455d88ff099a 0x2b164b4840515ce 0x30360d480f9133d) (w 0x25741f38adf1669 0x19a45628ae70a92 0x323c0a24ac58992 0x1fbc436876309ee))) (q (q (w 0x317c5bd805300ca 0x2b1448b81f30716 0x26442e0892d0552 0x178c4ba863911ca) (w 0x25fc12980c1080a 0x94c2f48dfd059e 0x94e0328228828b 0x3044968145115d)) (q (w 0x1d1440040c19322 0x1b1c49641458c46 0x30411782588c73 0x2c9c53f8a44845f) (w 0xaa42e085e312ea 0x3040f582cf12fe 0x8bc47285b11312 0x22be2e68b3484b3))))) (q (q (q (q (w 0x23fc16f8ca9096d 0x17f468a895d04b2 0x85400785fb0896 0x95c11782130cd2) (w 0x16c44c482cf0182 0x28145bd8dfc84b3 0x9644368ad10e66 0xaa42e085e312ea)) (q (w 0x16c44c481eb12fe 0x8bc16780c111ca 0x8bc10986690cf2 0xb3c06085b11312) (w 0x17e431e40c184ae 0x31b2109c0c10bee 0x39c4ae422f9346 0x1aa41b7888f0a72))) (q (q (w 0xda447f85fd0bee 0xd9c47f42579bf6 0x1e3c19a888f103e 0x2cd453583cf0a4a) (w 0x170406085e911ca 0xf9c27b886d0426 0x25fc2028ae712ba 0x25a412b898d1bde)) (q (w 0x1fb212bc67b15ba 0x21242d680630f26 0x239424d84ab03e6 0x17e42f48641080a) (w 0x84c2e080c10bee 0x25fc48b89690af6 0x95c33286690cce 0x95c2f1897484af)))) (q (q (q (w 0x29f421042578426 0x17a447242598b0a 0x2aec47f42cf8426 0x1f741138b2703d6) (w 0x10843ca878f0e76 0x19a4573895d07ce 0x18c1588c5f122e 0x25a420284ab1092)) (q (w 0xb3c12b892d0b82 0x178c4ba85dd12fe 0x17e4320849b0426 0x84e56e80c10bee) (w 0xbc212bc11d0281 0x12420c42cf838e 0x12de1f38c748897 0x16c60e182ad0451))) (q (q (w 0x16222fbcc07093d 0xf021f7c1c907de 0x19421545f98f0a 0x1cfc0f886d48bf7) (w 0x3d407e86de8bfb 0x151e29c85468f27 0x1d0a424c0351a01 0xf321c2c38f070a)) (q (w 0x384431c438f8752 0xbea436c2131312 0x1b0c43648e5866a 0x131a436c2131312) (w 0x18e44c44917804e 0x13b465f46398426 0x2874073888e925b 0x257443688ff0182)))))) (q (q (q (q (q (w 0x15046a540c18a8e 0x18e40608df28a8f 0x1902060c2131312 0x3044c842138956) (w 0x18e6411813c8183 0x4f2436c0630851 0x43436a488f80da 0x257601383fa91ff)) (q (w 0x25a60f581bf046d 0x161436a87f30c0d 0x25fe2f281e892eb 0x1d0a4c4c1e90475) (w 0xf4113498d8386 0x133401d8de49323 0x19d440789a31a5e 0x11ec2684a7d86f6))) (q (q (w 0x1b7c20684d094ff 0xa7410a4abb8f26 0xc7c2834047808e 0xfb461e84bc863f) (w 0x92c39e88048a0f 0x15046414ac58bea 0x28a42058c1e95bf 0x15142af8cc69453)) (q (w 0x3041ba853517e2 0x307e36388ea980f 0x1b545628a290f35 0x28a650289a3000e) (w 0x1d3e3a787c30a4d 0x12e43e1c67317e1 0x30f62a48c338992 0x1f0a62fc4330a4d)))) (q (q (q (w 0x12ac2bb47c38a92 0x320e56f89e698eb 0x205c53080651985 0x1544c84c8b8cea) (w 0x26463c986df09a2 0x92414383550781 0x4dc2d8822703fe 0x6fc6414355826a)) (q (w 0xf4c1eb88810b12 0x36c33a88110fba 0x13f41aa84ce9103 0x10e43b5872b0a36) (w 0x101c20086d50da6 0x299c2288c5514d6 0x22044c888c307ce 0x206439d878505d6))) (q (q (w 0x268c40887dd139e 0x19d440b8a61101e 0xd5606780df01b6 0x127a440c5f31589) (w 0x101c20086df0f52 0x230c1f3845114d6 0x19d440b8a611022 0xd5415880cf01be)) (q (w 0x133428c87c286ab 0x12e41aa83d517f6 0x20444e781330992 0xd5633a880f1346) (w 0x114462a84fd0a51 0x230c1f38a67080e 0x298440887dd139e 0x14a623d80df102e))))) (q (q (q (q (w 0x10e21aacc8b06a9 0x2b1636f87c3896e 0x12f21aac355183d 0x31545624bfb87da) (w 0x230c1f3852908a2 0x298440887dd139e 0x33c06f847b102e 0xc241dd822688a3)) (q (w 0x114454c81f100aa 0x206439d870b0ec6 0x3fc2678d010f2e 0x307c33a880f1346) (w 0xaa44a0435586aa 0x30845f783a9061a 0xeee48d89311166 0x35e2294c55f17cd))) (q (q (w 0x2a2c402479786d2 0x203c25d84ff0b12 0xb72545c8110fba 0x247218fc649063e) (w 0x201434389331846 0xbac3cb8a8b063e 0x2012545c675101e 0xeec28d8683063e)) (q (w 0x28a406d81371516 0x15ec1f785070db6 0x1cec407835505d6 0x20443ee89cf1032) (w 0x3f407a80f10cea 0x247218fcd2f01f2 0x28a65ea898516e2 0xc52545c369166d)))) (q (q (q (w 0x24ca54cc66d0752 0x22ca562c9310d86 0x260c48d89311532 0x1b0c5148ac49533) (w 0xa040ff4a299532 0xbea140c2250452 0x36c1aa8bef8f2e 0x1b4c3958281037e)) (q (w 0xc7c09b80f501be 0x206439d8d2f01fa 0x14fc5f34c1f8cea 0x307c5144c838a5e) (w 0x34bc07880f9063e 0x34c441f431f86aa 0x307e578891c9453 0x11ec3a34c8f8f2e))) (q (q (w 0x323e2a58c8e9987 0x1344663c03d0449 0xa0202ac0fd00aa 0x1b4c268872b026e) (w 0x206439d805508a2 0x33c06f880f1346 0x36c5f78ac49a3b 0x322c1aa8d1d037e)) (q (w 0xbe26a5c675063e 0x308c3cb887d1336 0x35e636185269337 0x1b0c0df8b3105f5) (w 0x36c68e81bf1876 0xc7c6458d4b0cea 0x6fc6ab82fa863f 0xf5c48f858901b6)))))))))) (q (q (q (w 0x11421ebc7dd07a6 0x3fc2678d01080e 0x114633a880f1346 0xc7a598c3e718a9) (w 0x19d440883d708a2 0x34140bb431f86aa 0x160c1b382fb1746 0x36c43c83d78182)) (q (w 0xc7e18f835511aa 0x23aa1aac54117e1 0x1b0c49844518d86 0x322e28a897a9877) (w 0x6fc68ec4050501 0x1cac40c873b17de 0x268c26683d50da6 0x7fa6a5c675101e))) (q (q (w 0x33c40e882270486 0x352c5624d578502 0x9941d083c0958b 0x33c40e882450486) (w 0x352e64588948743 0x363e6a586c9132d 0x37c09b8ac50d8e 0x3d407f831f01b6)) (q (w 0xf3a562cd2f01fa 0x8a41548def86d2 0x37e64d189989be7 0x304444a4dfb901e) (w 0x1823 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,1491011),(35,126455112851599),(42,846840451219166193631501688839),(53,118757524643973),(64,9076798002144061571207),(70,389300641935207681905832873525591345864708),(71,1544803397369626653),(74,67102135285160252923846791),(76,932341890560434316),(78,139102718107836),(81,8080390061297998364806),(94,10404368998033204142103),(96,235),(98,8191327264457945718919),(99,116010960257179),(100,968373436022988947),(119,25389877416327517323706372),(149,1071984270166507591),(162,38085258972469627871150124),(164,990898033041580186),(168,9261373529272213880982),(170,1270082716897075218),(174,16712007895),(178,8560081976655523029127),(186,118761551708365),(190,923346238124040346),(191,544759510679549850211432243333),(200,12953452607),(201,4464580488032411901977),(219,28317776298909169624835092882556359134184931999748),(220,8781695141208258961583),(221,12953452605),(222,118758598451333),(231,129757942775889),(232,10773348927599370608644),(238,99517413433477),(253,163424407381515613988601249796),(254,10847144907794660253702),(255,10847144912193109417990),(265,130857722839185),(273,38387195256937462955900969),(279,227056064061462),(294,1806001728584532012),(297,10920940892388331913241),(299,118761685508249),(300,32644834507279763107266628),(320,6004321182859828938078344638955526),(322,886458763716739078921877053478),(324,1396146124410445839),(326,12953551017),(329,130870278536229392593764366),(345,11216408561937858002960),(353,1053948428160475281),(354,128655813984433),(359,11363649245956354228265),(366,14905230450026009223186),(390,104465886920854),(394,1107989974220185750),(399,448185073570311969668955021337),(400,1697904892972556313),(401,126035017979635242799349786),(407,13245217146973293191193),(408,1044928033423761544),(426,76473708675602634486554776),(429,1053948428361777309),(440,1053946228801650845),(445,548888),(450,14905541226988472623148),(455,106115154444447),(464,3568552119455000813738384701714126292297957380),(466,16711360662),(472,67102467358087024028598414),(473,4989948187695199432464221724721302),(477,3300853324085214604033290936479222442005594120),(481,71335183677961894102401192),(488,75264118773202451481403598),(491,869294245160394853),(492,108311694327940),(493,109411205955716),(494,116008275722372),(495,124804368744580),(503,107598235323386772274356229),(504,11953940565911115702276),(509,116561924366468),(510,125358017388676),(519,12027736550504854511622),(521,14765719757),(523,117661570228358),(524,126457663250566),(525,126458200121478),(540,15053020595190753755202),(542,112709740839044),(544,118758464233607),(545,113809252466820),(547,139102651064516),(548,120406322233476),(549,126457663250575),(550,224307217989731),(552,92367366332456),(556,7261835529744121302002566739337252),(557,15053034108739421585474),(564,107598235332395619655786537),(572,13208337187768711651407),(579,14765719759),(580,1062977070844739758),(594,14905446628855839596585),(602,999886538786652223),(603,1531292599561445461),(618,16712122537),(620,14966907031),(622,67103352950438941372235908),(623,188025011888207),(625,1067452076055625780),(642,163424406791147737239764647940),(643,107606942200102012205047885),(644,139103590383803),(645,138555311235258),(649,8191327264458348617881),(650,139103590326429),(660,8228229753756299026496),(664,139102919524565),(666,139102919237789),(674,139101979771037),(675,139104060186781),(702,213861857525859),(704,15436906723),(724,13208364209916567371863),(725,113945317250806005604073494),(728,89464348029149190027550728),(732,1071984270166769830),(734,67102725657544451289243783),(737,544994935452770340),(758,17614157418716658088526420750473674756),(763,32039854998555396720312336),(764,15975173135897138167840),(765,12101532530699741241369),(766,17613609726801645310645872814238875652),(768,114852565098902885036040252),(770,1639370194458083372),(771,1639378441399271468),(779,1135037413527748780),(783,1648386740300070990),(784,1648378493358686254),(785,1648386740299874350),(790,131407076245678),(796,8412530547011920011414),(806,118761551667396),(838,15053110685878018850874),(842,421967749342159461738282148311800177803268),(845,222108194734179),(855,1878070870179274802),(871,1751936540138848260),(872,11437553313091718209561),(873,1769950938648330244),(874,1787965337157812228),(875,122060086575261),(876,15238848140609112014898),(877,1823994134176776196),(878,3318039),(879,1842008532686258180),(880,959366236768223379),(881,19932323944),(882,1139547607808778304),(883,3383607),(884,3547445),(885,130857723297873),(889,3547409),(891,3252501),(893,3318037),(894,2629943),(896,262470492037476332793191841836),(900,3514649),(901,3547417),(904,3350811),(905,3547421),(907,2048756128993477166661839752503318),(908,3514655),(909,3547423),(912,3219749),(913,3252517),(914,3285285),(916,3350821),(918,3252519),(920,3350823),(923,10957658747848140128288),(924,3481897),(925,3547433),(926,14757656497436332810258),(927,1783483730447679532),(928,124826092160020613624643610),(929,1819512527466643500),(930,1842030525603495980),(931,14352044320389790793794),(932,32038895664264827462058000),(934,14499618272979467206722),(935,307041169708493860410606764060),(937,3416373),(940,3837377681477190942728),(941,2548009),(945,3547447),(946,14942340130748496445506),(947,218259904036963),(951,3350845),(954,311992928795602618697247981598),(955,3350847),(956,4464580466589988864008),(959,9076816018191838306482),(962,3547457),(963,3187055),(968,4624864790042947868979174089867272),(969,15089828501747556081668),(971,1139514621720789020),(972,8634116662475879710870),(973,14610298737421724516418),(974,229256362475570),(975,9334917291936995344409),(976,3318097),(979,69293230659983334979308758093034594345),(982,9076852027195366039702),(984,3984965149814021595172),(986,1108016912255041711),(988,1107986125795221654),(990,257522661221262928768196198422),(992,756685010740740136),(993,8276064955299438619168494907392066),(998,1026900988382969956),(1000,954843394345042004),(1001,864771401797632064),(1002,1134987379439861884),(1003,80273342496894),(1004,963850593599782998),(1006,3416421),(1007,2535603289261842429467073706270749),(1008,3481957),(1011,116561924366501),(1013,3481959),(1016,9113718511886962851993),(1020,819735405523927094),(1023,1035908187637710950),(1025,16711999641),(1026,227057339220018),(1027,684627416702812184),(1028,810728206269186100),(1029,981897982155816976),(1030,3800484190580992409622),(1033,76473819410093227761827990),(1034,24093073512),(1037,7084373967159050666048),(1038,107598382910851808959569961),(1039,126034354072493372836585513),(1040,3416445),(1041,1026920232789541001),(1042,9076770979996205965510),(1043,3383679),(1044,1117012568181407864),(1052,92368640614409),(1056,16711868585),(1057,9150409303414520447096),(1060,12617964789823162097671),(1066,1040432131183337631),(1071,127005338443912),(1072,11437373174605322534943),(1078,12101532530699875459089),(1083,139103791849648),(1088,15238812103562534223890),(1089,8560329705973257527462),(1095,92919001432197),(1099,139101174210609),(1104,1062977069301235887),(1105,968358042658701342),(1111,31133566511758590756814889),(1115,7261652348774667755353967336112166),(1116,1108012515215138985),(1117,14899937425),(1118,139101979811997),(1119,8560329705973257527465),(1120,16980312269),(1121,12101519022650443505689),(1122,16980304085),(1123,1053962173599252617),(1124,31133566403654604560826376),(1125,76473266007797407371567261),(1126,972894629648474259),(1127,1878069770868924493),(1132,1544768760739938326),(1138,12148047933),(1145,626466878999079603339101806748),(1151,119989097627488584571437060),(1156,1117020816129425449),(1157,11437553330685045284895),(1163,990910679572619397),(1168,125906229469331),(1174,14429905049),(1179,484579372508127609298420768501293839138852),(1180,13208364209916567281715),(1181,1035926876180766772),(1182,972895730904801415),(1183,122407650373614628820762655),(1184,10921224649951651635208),(1185,125352781979717),(1186,855784545655709849),(1187,99517749076101),(1189,1116972980930379896),(1191,100617462030469),(1193,125352782274665),(1198,116561924366473),(1204,792726452276879397),(1210,3969701442674456415904330652360672586038820868),(1215,8596993480850920480900),(1220,4706083583113257583045430704406660),(1222,122105418945716624359235621),(1224,556758782783325891885285063127003167866884),(1228,188023401332823),(1229,76471679349079443990036508),(1230,95118830051482),(1231,28412966809682178847457288),(1232,106115020243101),(1233,3383639),(1234,1544791851490902024),(1235,38385424085766964454301704),(1236,28318010464902690997973752619012672195767316824068),(1237,1071984270166614182),(1238,1823994134915129350),(1239,8117549264022925361292),(1240,154487222747158),(1241,154487692648470),(1242,3468379716618840883217),(1243,1004414879169675294),(1244,1139540462862532821),(1245,1396149973036736534),(1246,11437373172956055117855),(1247,1540278906014588959),(1248,1067469668241670228),(1249,139104798736604),(1250,1053948428495978655),(1251,13208364209916567396422),(1252,2810197),(1253,1107994922022486151),(1254,2941271),(1255,3416405),(1256,16577429685),(1257,1053948428160475305),(1258,76171108339870595208839340),(1259,136905774579798),(1260,139103590645948),(1261,9076798003793396162710),(1262,16711876791),(1263,12617949331),(1264,106115624304809),(1265,1139548159443738805),(1266,120960709206169),(1267,16912425025),(1268,9335115478367810846884),(1269,9335106464568734785710),(1270,1053947328648847525),(1271,139102986543292),(1272,2924885),(1273,1071983718196240553),(1274,1540287703248216083),(1275,855784546259771542),(1276,3514709),(1277,9335115471769868869828),(1278,139102986403949),(1279,22885113960),(1280,1044962122512498852),(1281,972895730300870806),(1282,3383655),(1283,2941285),(1284,1139541563179573456),(1285,7969961814377993781383),(1286,1139532766012637389),(1287,860291444891771038),(1288,139104999612573),(1289,12953567401),(1290,1139538263033618601),(1291,968374537145335958),(1292,139100503318685),(1293,689133764974985270),(1294,139101174366365),(1295,11437553318590417354790),(1296,106115489980583),(1297,136904768807128),(1298,1071984268623077543),(1299,83572547723273),(1300,999920076440731664),(1301,1031427681043259565),(1302,1139539361270243502),(1303,1387141674270367780),(1304,12282405028),(1305,16712007911),(1306,1139532214645030940),(1307,1139531116677685405),(1308,12148162621),(1309,1396149973036736550),(1310,1139539361270186141),(1311,16980025501),(1312,3514711),(1313,26296719400041920709574678),(1314,89464348029142593159110694),(1315,122060556402895),(1316,11437553318590417379366),(1317,76473192207287221424021661),(1318,9335160511064878760114),(1319,130857454403693),(1320,13134536697924198768681),(1321,128655813959837),(1322,1026926273861558336),(1323,1044961022799618244),(1324,76171108339870595209101516),(1325,136904768676053),(1326,1400671166997774358),(1327,3468379729264902455318),(1328,3514697),(1329,1053948427489239197),(1330,122060287893649),(1331,186923755470933),(1332,98966516178969),(1333,12101519014403300991001),(1334,1026919676791791668),(1335,103366375415972),(1336,8634116660276118233255),(1337,886458763938104537795170590758),(1338,139102516584605),(1339,1053948428361834670),(1340,75566055071195379098968221),(1341,1139538264443338916),(1342,299612925046751734498288926724),(1343,1540283305202147350),(1344,756695457309204614),(1345,12148162733),(1346,3481929),(1347,1481701871268839432),(1348,1121515068766847129),(1349,139102986444981),(1350,9335097462319832473764),(1351,93695551328666361425813529),(1352,18740379517029239962648584),(1353,126455112474729),(1354,3210048751039303434262),(1355,135804451750101),(1356,623976489227750945065361915934),(1357,11437274089914821238809),(1358,6715326459403781218327),(1359,1396146124611698710),(1360,8560320698775009263749),(1361,10920927384338228887560),(1362,310363441660972703317831638025889200144406),(1363,1107986125592780823),(1364,2941225),(1365,936841641494454414),(1366,990912327162519709),(1367,15975159621249294188566),(1368,1477256001304002630),(1369,30226798337552225449558069),(1370,1108009767241474203),(1371,10268885001),(1372,113260906021007),(1373,1012738319093439244299231444996),(1374,16712007833),(1375,120960776314949),(1376,93696436993080272397582358),(1377,118211795779737),(1378,31905143430960668945315372328871600153),(1379,7221305374369186113955629134807062),(1380,38386604821515515600355359),(1381,130857454641328),(1382,19647073881740212246355976),(1383,38385793097212930845515784),(1384,10920940892388331929625),(1385,7748766872050519959116362566647870),(1386,12618144960200696913945),(1387,1053948428428943505),(1388,819740899793092633),(1389,16712122597),(1390,2040023),(1391,139100368961693),(1392,70730609925541309285965983),(1393,12953567407),(1394,7674638264415529607304),(1395,16712122581),(1396,16712122599),(1397,2040039),(1398,1121523316177813670),(1399,963857191877664901),(1400,12617965749),(1401,14430150852),(1402,1108005919353659590),(1403,9150553435095270719608),(1404,869298644079460476),(1405,128655814000823),(1406,12953493677),(1407,31435871780660139646042134),(1408,32644834507279762436161544),(1409,1032518461159475452188928942121),(1410,16711999704),(1411,76469022657601429184094249),(1412,2150190453584401461496005454520324),(1413,972877037260972165),(1414,15643410979491829702687),(1415,1053948427959140509),(1416,128655813959861),(1417,2924825),(1418,12581165904211053658180),(1419,139104999022653),(1420,1121524412534521910),(1421,128655814000799),(1422,14899937487),(1423,118761685909663),(1424,14497276111),(1425,122060489293981),(1426,120411020517533),(1427,107598235332395620796637225),(1428,1135024764445753439),(1429,107599010100150316762169380),(1430,106115624198311),(1431,1053948427824783505),(1432,1603340298196131925),(1433,71937838568131166416920721),(1434,257522661737870855769774653481),(1435,139102986404021),(1436,12544925484194460246084),(1437,107603732844979536310083652),(1438,9076843046387409543207),(1439,9335047916675275423808),(1440,1053948428294742161),(1441,1108007568553975958),(1442,103366240837765),(1443,990895284665180317),(1444,139105000005820),(1445,1135023662853726292),(1446,959382732328190084),(1447,9076843046387410083975),(1448,16980123829),(1449,124807187701924),(1450,15235195044),(1451,139101174407337),(1452,129756332302511),(1453,1040457422433992870),(1454,12101532530699741241361),(1455,9335097462319832539309),(1456,100063947726902),(1457,1107991623487602863),(1458,9335115476717939490980),(1459,31435871731106798842986518),(1460,9076852032143302762646),(1461,125906229543045),(1462,1540287703248461831),(1463,1040435979809603759),(1464,1040435979809628310),(1465,999899734335545494),(1466,106115154436246),(1467,96766755176584),(1468,990895283188768901),(1469,1612345298226176038),(1470,886458763716739087169086742566),(1471,9150233644881339097129),(1472,96766755192972),(1473,12101532543345400250376),(1474,1053948427489345695),(1475,139102718173394),(1476,139103925969079),(1477,14765719647),(1478,1139539361538744494),(1479,1135011022027219100),(1480,9076870068535266418886),(1481,972894631594369157),(1482,972894631594500229),(1483,1112507869511753861),(1484,869295344537821334),(1485,25233924137),(1486,9297978755151536250903),(1487,1135032458745126981),(1488,7896021713497137275014),(1489,125355601207437),(1490,864774697043623965),(1491,16712007863),(1492,11437373174605322436639),(1493,990910679572594820),(1494,1026919679208005684),(1495,1135032458745421929),(1496,11400574283493642354724),(1497,106115154444463),(1498,1139539361538695313),(1499,120960574963781),(1500,767579650548917637118966374425),(1501,860283745827127432),(1502,8412706192894945697949),(1503,8412706192895818137757),(1504,16711868629),(1505,1072180899449401205105204060198),(1506,12617998517),(1507,3456759802610970293228846808983953707041439748),(1508,139101979844796),(1509,196269604307029),(1510,7121280982050014674960),(1511,1396149973036482579),(1512,36573843430014714292641833),(1513,9187528004530670469273),(1514,869299739899117598),(1515,10921215660898096906281),(1516,139102986404027),(1517,13208337187768711176199),(1518,887303695062114436),(1519,10330424396851120906248),(1520,108202698242201285109932073),(1521,108202698242202934377373737),(1522,121510263562405),(1523,981897982156210240),(1524,9335174025162966974676),(1525,11437229051169969717255),(1526,119860593524862),(1527,1139510222533427228),(1528,9150584980637855940760),(1529,11437260579116744433689),(1530,125358017388685),(1531,8412706206641659805853),(1532,6003850764435347538703943335092230),(1533,1531279404817883213),(1534,128106796458149),(1535,37480722203630075017445425),(1536,1531349226088005717),(1537,8633945524590058242207),(1538,13134568226422339739653),(1539,344406965854519072636923674388058455867432),(1540,1639378441399271473),(1541,1603340298196131876),(1542,28412966809700321191993352),(1543,9298127387684947132540),(1544,58337349310463347811139612),(1545,11437229051170506792998),(1546,13208364209916567396439),(1547,1026940575633997924),(1548,139102986346669),(1549,3088741),(1550,1540282755445891091),(1551,103366240747574),(1552,869298644079050780),(1553,139101174423733),(1554,18858582120),(1555,4464580457792821968904),(1556,1396170314471628822),(1557,1639378441399312433),(1558,7121289985950399578142),(1559,13134568226422474448964),(1560,756674014751826021),(1561,8191345244216067022933),(1562,13134550210374026240036),(1563,1139531664621740196),(1564,37480722140567033904218156),(1565,1135012667737448512),(1566,8117252006102392561749),(1567,120960709206212),(1568,881489781753121847771413585988),(1569,12101532530699875459097),(1570,107599010100150315084259364),(1571,108312969494662),(1572,10920940888539839660037),(1573,311992929939422357805041467422),(1574,1044941228167471268),(1575,15385071003414905503812),(1576,13134824933800324931652),(1577,106114751381520),(1578,1603340298196131908),(1579,11437229051169768464409),(1580,9076843046387410460847),(1581,981902380337037398),(1582,869298094457880751),(1583,12839492372788234780700),(1584,1265568675265019912),(1585,4649007398022665568286),(1586,106115154485405),(1587,89464348038150891455676424),(1588,9335183041156771053688),(1589,106115624304785),(1590,188023401275414),(1591,31133566489222998084861974),(1592,626472017450429907411179978940),(1593,1026939476592181380),(1594,14765719697),(1595,118757523644425),(1596,71939646596776409890603142),(1597,9335178529859219923118),(1598,8634103167071704154309),(1599,70730573144656898594324686),(1600,2941239),(1601,995408780232728640),(1602,1396163716931960851),(1603,1878059875465732164),(1604,1337586683192983560),(1605,1139510222064173156),(1606,609136625549358428175966994566),(1607,626452367277031230473069051932),(1608,767589927709886204974876516390),(1609,936844940431990924),(1610,8412665660499171803277),(1611,7895918079571503816727),(1612,544992735355494422),(1613,16712122473),(1614,9076798002144061571143),(1615,130307430326404),(1616,196269000269892),(1617,11437445232199360462895),(1618,12148162597),(1619,206716307021865),(1620,16711868569),(1621,1121524411594997800),(1622,62871669684270893469147278),(1623,16711606441),(1624,16711606425),(1625,139102718173380),(1626,139105000005852),(1627,139103590645979),(1628,16711983287),(1629,8412688174648816631961),(1630,16712122521),(1631,118761685704857),(1632,117661771554950),(1633,117571947095157761389420610),(1634,19949194611139032089935876),(1635,89464347894028006462652423),(1636,13135149190774271000644),(1637,74357129233564152391721113),(1638,126458804101254),(1639,16711983320),(1640,1540282755446136863),(1641,12619050184275554590728),(1642,1049447026616762533),(1643,14496768135),(1644,1044961020786155684),(1645,1026920232789540996),(1646,120960977641668),(1647,1044961022799421613),(1648,227055460081686),(1649,12101753245566805606468),(1650,1062977070912282788),(1651,16711999717),(1652,37480722203628425615786021),(1653,272378244514564324466885181462),(1654,139104932896988),(1655,12654934865557425012774),(1656,10773348927599706152964),(1657,14765711573),(1658,227054990180374),(1659,9187527981989809660036),(1660,16711852215),(1661,139104060350652),(1662,8228238736214193266828),(1663,101552757571491347288137769),(1664,1540278906014588953),(1665,118761685459091),(1666,1053948428294725787),(1667,3088695),(1668,9224480049372071608498),(1669,108314513285254),(1670,120960574963865),(1671,16711876777),(1672,8117526774614171492486),(1673,66498779337642041645703302),(1674,136905708183705),(1675,1044961020786090148),(1676,14899970129),(1677,14764728401),(1678,49187399129983185816162092474857226246),(1679,1878068121399910453),(1680,1878068121399894053),(1681,11437553318590417354774),(1682,1139529467276443844),(1683,20871848040),(1684,23019331688),(1685,1860056473481789490),(1686,130307766059224),(1687,544992735825420310),(1688,14899970193),(1689,12885893187),(1690,1040432131183288470),(1691,11437260579116945760281),(1692,125906699329705),(1693,136903963312281),(1694,1108010315185176726),(1695,136903493345433),(1696,136905708314840),(1697,810740302977540228),(1698,1261025489527685137),(1699,15975272215088604815391),(1700,11437553313092724842521),(1701,1139510219983585308),(1702,139101174309021),(1703,14496768023),(1704,125906363785385),(1705,1139548159443738781),(1706,4990047236500344320192460119933062),(1707,3300910509964962717898521519793856967237222404),(1708,14497210527),(1709,106115019481155),(1710,981901280825409620),(1711,1031427681311695017),(1712,14295441544),(1713,8412706206641659936900),(1714,1040435979809603750),(1715,1031430430090764457),(1716,99135754446456283975704613),(1717,26296571794562482897608708),(1718,2576128490155799620174094440783916),(1719,136905708339413),(1720,14899847325),(1721,887308094182588581),(1722,584377824689863841435209760933),(1723,71335183677961894706446504),(1724,105181232324454148668489756),(1725,1040457421293019305),(1726,1842018981268332550),(1727,981897982155882520),(1728,1540282755446136857),(1729,1860038328989442073),(1730,70730351792703873494499478),(1731,9335178529861501706414),(1732,1139540463332106397),(1733,1697904891965882375),(1734,3800484190578979160089),(1735,6678288874763071266844),(1736,170980367065110),(1737,3468379733113528819743),(1738,13134550210374361849892),(1739,11437553330685045162015),(1740,3800484194429417340950),(1741,1540281106178498585),(1742,139104999669917),(1743,2576128491667288936085707345477676),(1744,4990047236500344315675665480597638),(1745,1053962173599064197),(1746,13135149190774271000612),(1747,138003474981060),(1748,14161453220),(1749,16711999703),(1750,100616656593031),(1751,130306356584580),(1752,16712007893),(1753,4464580470438883541014),(1754,118761551691933),(1755,136904768659609),(1756,12953567281),(1757,124809335447748),(1758,10330568530181138620424),(1759,129757941997617),(1760,1121489226148790296),(1761,252559716987521837668862312452),(1762,1121523860765065240),(1763,1540282755445940231),(1764,8412679160296561352741),(1765,71335183682455599869984942),(1766,76473819410093227157823638),(1767,136904767946806),(1768,136905774579814),(1769,262470492037476332790507159556),(1770,1053948427489362077),(1771,1044931881915957381),(1772,139104060407987),(1773,116558701961241),(1774,120960709165209),(1775,130306893258909),(1776,589330189420618157237992784041),(1777,864795044384989340),(1778,19949194611139032425480196),(1779,2150158272886700103058918511525892),(1780,6896281736338511101689984379797533),(1781,11437373172956055117849),(1782,1540300897387798553),(1783,139101174407344),(1784,10330316306611169271816),(1785,732936974936294169197379092488),(1786,31435871794173688448458793),(1787,89464348038150891925479432),(1788,227056064118871),(1789,207264854818903),(1791,9076870068535266394151),(1793,117661570228361),(1794,89464348029142593159110664),(1795,972894630118334617),(1796,9076870068535266394247),(1798,11437445230550093045801),(1801,9076766458802244731033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756114,get4 s2756114 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756114 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37f648d8b991165 0x27140558bcd0795 0x97412182e10122 0x33c40e8826705f2) (w 0x206437982eb037e 0x304611889d06d2 0x355c20586f11be6 0x1b4c39586db0e4e)) (q (w 0xbac40c873b07aa 0x19d440789a3099a 0x2f360df82fa8157 0x8a46f9c2a90795) (w 0x22545ea8367179a 0x2ac1dd86c3179b 0x36c06f8135026e 0x3f407c8ac5076e))) (q (q (w 0x34bc07880ff01ea 0x19d440c873b063e 0x310c23b84388157 0xf4c3c980071102) (w 0x3d626580f501fe 0x28a205ec0bd0e81 0x1b244994793835a 0x298425d84269453)) (q (w 0x132c09b8675102e 0x96c04a8086958b 0x9d40ab81590fa6 0x6045f7817b0052) (w 0x227c43f893106ea 0x2aa04ac0c1120e 0xac424f4ac5958a 0x310c49983a10452)))) (q (q (q (w 0x3e407a84330a96 0x1c9c3d287710996 0x3fc07e86d30db6 0x150449843a185d6) (w 0x1b0c363887f012a 0x3e407885490aaa 0x3fc07e86d30f8e 0xe84216842f089e)) (q (w 0x203c18f8ac5097a 0x273c40c873b0f0a 0x19d440b8a611022 0x33c06f80db0156) (w 0x2f3204ac137026a 0x4d627e84390a9e 0x74413482650d41 0xeec60882a90452))) (q (q (w 0x3d4281854b191e 0x3c41758135097a 0xedc07c80fd01fe 0x8a44e28df281eb) (w 0x244444e81bf03be 0x30841dd8c231336 0x155436180c1076e 0x10b433a88190e76)) (q (w 0x220404a80f5085e 0x1c36f87c70e4e 0xc7c17586d30db6 0x273c40c873b101e) (w 0x205c53088111042 0x37c06d80ab0cea 0x3f407f80f1019e 0x34ca04ac13701f2))))) (q (q (q (q (w 0x15204ac0951ab6 0x1ca44c886df19e2 0x14640998c3280ab 0x355a07ac0ab0a92) (w 0x1b4c36d872b0e4e 0x1942028407026b 0xeee1f184388743 0x11ec499892b0a96)) (q (w 0x326402a80ab09a2 0x268c06f80cf012a 0xc7c40c873b101e 0x273c07a84bd05d6) (w 0x134207ac6751022 0x37c0678c990742 0x206439d880f1346 0x329411443a18cea))) (q (q (w 0x201416882d9094a 0x1014203844d0db6 0x155421b850300ca 0x11ec07a83a10d8e) (w 0x1543e780ab09a2 0x37c06780951932 0x206439d880f1346 0x3d633a82eb063e)) (q (w 0x363a1d0cd4b132d 0x3d42a9893301b6 0x35e207ac0ab063e 0x15542fd84530f8a) (w 0x205c53084bb09fa 0x1f3c268847b01b6 0x37c0678c9900aa 0x206439d880f1346)))) (q (q (q (w 0x262a3b8c2eb0cea 0x25cc44686c30a2a 0x2b24c8c54b0872 0x1d0c157822904ce) (w 0x10dc281880505b2 0x7b404889910aaa 0x1cac39381b51aae 0x1b6c5fc86f10e3a)) (q (w 0x101c09c844d0da6 0x19420283e3083a 0x1bcc3858771097a 0x11ec06d8811139e) (w 0x326402a87cf09a2 0x203c4d180df019e 0xbac33a88190e76 0x126c2b74091876e))) (q (q (w 0x146425d85fb09f2 0x4cc26484b90ce6 0x2b633a881714c2 0x6d61128cf1044d) (w 0xabe44a8367183d 0x1a842b885411315 0x91c446876d06a2 0x1b6c2f785f50496)) (q (w 0xf8c20384f90872 0x2446cd80ad097a 0x4cc26484b90ce6 0x15244088821139e) (w 0x154268847b01b6 0x268c06f80cf1932 0x19d440c873b101e 0x25407a83b705d6)))))) (q (q (q (q (q (w 0x301a02ac31f0156 0x23ac36188e90a82 0x21e426484b90ce6 0x36c09980f91132) (w 0x2644475409180aa 0x37c46b84070dbe 0x133c268847b019e 0x19d440789a30122)) (q (w 0x15602a80db063e 0x15204ac6c311d1 0x14645f8405587c6 0x12e43398055097a) (w 0x20444e781330992 0x268c04884cf0a92 0x241202ac675101e 0x18245b240918d86))) (q (q (w 0x2b636389048157 0x15407080f591de 0x9ae1358606863f 0xf2c0bd81590589) (w 0xea4481854106de 0x244060889b11da 0x3e407f80e114d2 0x10dc29343519a5e)) (q (w 0x1541a8831e883b 0xb7636d82dc863f 0xd54048c0911205 0x4cc26484b90ce6) (w 0xd460708a690a92 0xc7a2b7cd311075 0x217202ac05506a2 0x1b1c477431f8d8e)))) (q (q (q (w 0x1ee45168b3686a3 0x30448e89850cda 0x1bce1b38bbe8de3 0x1b0c438471d912a) (w 0x1c7c3988d568edb 0x374a398c57d089a 0x278a3b8c3e90802 0xb7c18989970c9e)) (q (w 0x265a4c8c905123a 0x34124cdc9051bde 0x30444a814906ce 0x1b1c4c74ac5920a) (w 0x21fc50c8906977f 0x286448e4bcd9262 0x3044094bef912a 0x2fe610785ba9027))) (q (q (w 0xc441d183a704b5 0x17fc62843118182 0x374a603c6b1186e 0x3046072851d0a46) (w 0x646244c1f8802 0x6400e82289867 0x2ce460f87969887 0x273c05c84bb06f6)) (q (w 0x268c266803b1022 0x24ac6978675101e 0x31263638c3b00aa 0x31462b9849b0855) (w 0x17de20085f70855 0x22546458375180d 0x148428d85f69917 0x20122fbc98f132e))))) (q (q (q (q (w 0x17da647c5f50be6 0x6462182b11916 0x12ec28c837b14fa 0x20443ee88190e76) (w 0x268c266881714c2 0x307a2fbc675101e 0x133401d80b9131e 0x34bc33a880f1346)) (q (w 0x312449985f706f6 0xda459c45f780aa 0x326639582809893 0x1b0c6108af11235) (w 0x1bcc57083c49a67 0x30844498b9d05f6 0x312469982fd0d86 0x15453e8c430552))) (q (q (w 0x17dc69784bb0a32 0x273c40c873b05d6 0x2b8606086751022 0x307a624c4bb1891) (w 0x2b842928c491316 0x273c4d184cd0076 0x17dc408880f0172 0x1541bd86751a5e)) (q (w 0x10144944ae185d6 0x3044838b690cda 0x268c26680f10d8e 0x273c20f84bc9893) (w 0x203c4d184cd1022 0x201434387709a67 0x7cc17f844d07c6 0x1cec1f38cf1044a)))) (q (q (q (w 0x20444e784bd1032 0xec36d87270dbe 0x34cc4958d2f099a 0x352e33a880f1346) (w 0x10cc34386210d81 0x12f405c87709ab7 0xdec5708811139e 0x203c4d184cd0076)) (q (w 0x24ac02a8d2f0cea 0x7b41808d5b07c6 0x34cc6a582271bee 0x209c62486df1002) (w 0x7c1bd84cd0076 0x2b8440889cf097a 0x34bc05c88190e76 0x203c4d1805505d6))) (q (q (w 0x30ea624c6c70cea 0x5a425a4c3b8d8e 0xb4417082e30606 0x5a611081bf05f2) (w 0x347225acb511891 0x1b0c5cf4c498436 0x14c62481b50b06 0x206439d80f1027a)) (q (w 0xec40889cf097a 0x19d440789a3099a 0x28c45ce4c499a5e 0x14c11481bf0d86) (w 0x206439d80f1027a 0x14140c18c490cea 0x1c9c369872b05d6 0x133401d876d0db6))))))) (q (q (q (q (q (q (w 0x203c1bd8d2f1346 0xc046ad4c498cea 0x10140da877103da 0x206439d83e707c6) (w 0x1c9c36f8801104e 0x268c266803b0db6 0x34ce6978675101e 0x34ca6a5c6c31315)) (q (w 0x34bc078813d00a6 0x20446a589cf097a 0x12d43b68c490cea 0x2e44e784bd003e) (w 0xdec33a8d2f1022 0x12d657082eb00aa 0xd4218fc055063d 0x98c1144351896a))) (q (q (w 0x2b86363892a8edb 0x175c4ec8a4b0b75 0x24a4493866d0afe 0x15041ff8405160e) (w 0x268c26684bb0182 0x21fc4838675101e 0x189c2df4a4b81ce 0x193c32b89290416)) (q (w 0x276465a8405147a 0x3042a083ff14aa 0x241c43f8a4b097a 0x268c2668811139e) (w 0x1b1c0738675101e 0x2acc34388049497 0x3541f383e30ee2 0x162c61582289893)))) (q (q (q (w 0x13fc4028ab3038e 0x12f421584530a4e 0x39c09e80531892 0xb4c6be87f70f8a) (w 0x1cec078805506f6 0x20443ee89cf1032 0x133401d881714c2 0x203c5708d2f1346)) (q (w 0x292c570c3510cea 0xc7e34b831f06a2 0x4d600f83e70269 0x29f443d88971885) (w 0x101409a84bd1822 0xdec09e80530802 0x273c40c873b01e2 0x268c266803b1022))) (q (q (w 0x23f442c8675101e 0x18821a8cd2f0172 0xc0c36081f308fa 0x9241ca82d90d12) (w 0x133420f8d3288fb 0x7c33a880f1346 0x34bc05c88fd06f6 0x15425a831f06a2)) (q (w 0xdec60f8de4912f 0x203c4d184cd0076 0x34bc05c88fd0cea 0xf2c6ef89c49497) (w 0x21ec154854706de 0x146452580e51886 0x334444d8897097a 0x1cec25a805506a2))))) (q (q (q (q (w 0x268c40889cf1032 0x30418f8675101e 0x162c25d8a66912f 0xdbc4ec8867038e) (w 0x21442a385ff0a82 0x1f744e7805501ce 0x2452525c6751022 0x244260fc0c11712)) (q (w 0x30ae4ec80c115f6 0xa041148c090b85 0x1cec1f6813d00a6 0x1e9c3fb86751032) (w 0x20443ee89cf038e 0x24421f6c6970cea 0xc422e1c0c11712 0x182465a8dd90c9e))) (q (q (w 0x30ac1b7836d10fa 0x12f428c87a78b86 0x273c1768c491813 0x307c1f680e71022) (w 0x35407486d30e56 0x268c266803b1afa 0x34bc0788675101e 0x30ae20f8d1c983f)) (q (w 0x1b4c39588190e76 0xec06a80e91a67 0x19d440789a3099a 0xfb460f8c091a5e) (w 0x39c40889cf01e2 0x3a4369872b1afa 0x203c4d184cd0076 0xdec06a8d2f0cea)))) (q (q (q (w 0x2c1e1f38b0687db 0xb4c647837b1891 0xb4c0e089a89813 0x201433f86ac9353) (w 0x98411081f3089a 0x26a4178833506a6 0x302425e851908fa 0xfb41698c8f160e)) (q (w 0x35f436a88010ed6 0x292c07380e901aa 0x1cec3b1805506f6 0x20444e788190dd2) (w 0x268c266803b104e 0x1a5c6978675101e 0xc7e44b831f076e 0x240a1f6c1c71351))) (q (q (w 0xc7c25a88978d86 0x114c343879a896b 0x2acc25e842b100a 0x4f402984011892) (w 0x3a406a86d510e2 0x71c17686c306f6 0x205c53089cf01e2 0x268c266803b1a96)) (q (w 0x34bc33a8811101e 0x4f40298d1c9353 0x26a43618a4b90e2 0x3a406a86d30e56) (w 0x206439d80f106f6 0x34bc4d184cd0076 0x21c24d4c675101e 0x12d418f89a915c2)))))) (q (q (q (q (q (w 0x24c0284ae180aa 0x6040ab80790faa 0x12f4426851902f6 0x14c0f5841f00c6) (w 0xd4c13082290442 0x22cc4498ae1076e 0xfb417883350d86 0x1b54400876b08fa)) (q (w 0x41407380e91afa 0x352c4d48cd105a6 0xffc01d831f096a 0x273c4d18827099a) (w 0x3c43b1873b0dd2 0x34bc40c8811101e 0x14602a837b0cea 0x88218fcbcd11dd))) (q (q (w 0xe2c180835304c2 0xf84055897a88fb 0x10143b2869a8157 0x32d44bd44b58802) (w 0x201433f89a9932e 0x71c17686c91566 0x14641bd8675101e 0x1a441d9891c95c3)) (q (w 0xedc4bd8cb50c9e 0x7ac0ff827f132e 0xb4416a84a50442 0x13fc34643b38d92) (w 0xecc1788805066e 0x1cec40784051566 0x35f433a88190dd2 0x3a4369872b0db6)))) (q (q (q (w 0xdec364851901aa 0x9ac40f43b38306 0x2b841d98c350b16 0x19d440887dd01e2) (w 0x1fdc06a80e90a0a 0x12ec1bd803b1afa 0x10c420e426b8d92 0x39c364826b0767)) (q (w 0xdec01d8d7d0f8a 0x21f41b7890684d7 0x148428d879a883b 0x1004570c6cd0863) (w 0x3a46be88330daa 0x9ac4c7837b01aa 0x1504444426b8076 0x15fc51e888a960f))) (q (q (w 0x3043048b490b32 0x265c1f080ab160e 0x19fc345873f04fe 0x2acc1f1879b100a) (w 0x203c0738401080a 0x7040df86c90cea 0x3a406a86d505da 0x9ac25e837b0076)) (q (w 0x30ac33a8811139e 0x1b4c39588190e76 0xdec06a80e90076 0x20444e7826b097a) (w 0x12f41f3898f0cea 0x203c4d184cd04d6 0x19d440889cf1a5e 0x201434186cc8157))))) (q (q (q (q (w 0x100455983e30f36 0x35436a8c0985da 0xec6be883301d2 0x133413584bd06f6) (w 0x273c697880f1346 0x2ac4c786751022 0x133401d8d328157 0x12f4697880f1346)) (q (w 0xdec33a8811139e 0x9ac06a80e90156 0x34bc40789a3099a 0x9ac25e83e70cea) (w 0x268c2668811139e 0x1546978675101e 0x17dc48240ab80a2 0x61c0b9426b80a2))) (q (q (w 0x33c41a382670782 0x1c9c61581a503a2 0x141436986db0e56 0x9ac25e801f1bca) (w 0xedc055805506f6 0x1c4c39d87850172 0xec40889cf1032 0x19d440789a3099a)) (q (w 0xe3439f41879a5e 0x9ac53342678706 0x20444e783b70156 0x62a0c3c1870cea) (w 0x5c40b78c1108fe 0x62e3418de882df 0x1b7c41986cd0d42 0x107c09a438386f6)))) (q (q (q (w 0x5bc1c14135880a 0x90c1328269073a 0x1c9c44081d1048a 0x1b5436d80070ee6) (w 0xdec00e8de50a0a 0x273c40c871b0172 0x133401d88111042 0x34bc33a880f1346)) (q (w 0x90e4c8831e82df 0x99649985191589 0x1cac5258b5106a1 0x99407285250da6) (w 0x2e4078837b1266 0x133401d88190e76 0x34bc33a880f1346 0x20cc366416f82de))) (q (q (w 0x1a1419f86a084cb 0x5bc09a84bc867f 0x206439d80b906f6 0x133401d8811139e) (w 0x34bc33a880f1346 0x1b7c292826482df 0xec05c837b1bca 0x34bc40789a3099a)) (q (w 0x7ac12142658cea 0x7460282250d3a 0x146413280e50032 0x206439d8d2f01e2) (w 0x5bc33a88110fba 0x20444e7816f14ce 0x2ac02880550cea 0x10b462f40ab830e)))))))) (q (q (q (q (q (q (q (w 0x28ec10e842a82df 0x149c1c08453030f 0x2acc40284ff0d1a 0x12ec3e282d3038e) (w 0x8840f6873e8487 0xef41a0833704cb 0xa4a1a8c2d305e2 0x12941c381ed0512)) (q (w 0xf8c3b8868b036e 0x90c55984bd100a 0x1d8c20084050c3e 0x205c5308811139e) (w 0x200436d880f191e 0x19d440c80e70dbe 0x90e0e081c705a6 0xd42144c1f30d29))) (q (q (w 0x1ba439d86c90486 0x203c1698c8f1032 0x1a32121c6d50cea 0xe0e27f83518636) (w 0x323c02a837b15c1 0x20cc33a880f05a6 0xc6c39f438d8802 0xbc440281ed04c2)) (q (w 0x302434d82250452 0xe3425e8a67083e 0x2064374873b080a 0xb4c6478811139e) (w 0x1b6c36a8675101e 0xdec12186df1066 0x1a9c2cc424380aa 0x4340828242871b)))) (q (q (q (w 0xcdc25282648487 0x99616982f10682 0x61a1cec21d1475 0x149c3468453063a) (w 0x39c3e284bb09fe 0x28ec1418226830f 0x10e434581b703da 0x61c25e841f07c6)) (q (w 0x61e20082d30382 0x12f4130841f0451 0xbc418d838306a6 0x61e07382d3030e) (w 0x1a0c130c3bb0979 0x2acc40281870862 0x10043b582d3191e 0x90e0748242830f))) (q (q (w 0x26145a4857f0719 0x19fc4d4897b132e 0x107c11382ff100a 0x91c60884bd07c2) (w 0x203c0df81d119e2 0x20444e788190e76 0x1a6c20087270cea 0x101408681050db6)) (q (w 0x12f46478c1083a3 0x8a4110841f05fe 0x5cc0aa8804848f 0xf8c112807705fe) (w 0xefc13584bd083e 0x42c1db83bd0562 0x1b5438686ef0e26 0x91c20286db0d36))))) (q (q (q (q (w 0x90c53e840103a2 0x273c4d184cd00a2 0x43440c873b1022 0x34bc33a880f020a) (w 0x1b3402a837b0156 0x43402886df1066 0xdec0558d2f020a 0xab4366407780aa)) (q (w 0x1cec0e8824700ee 0x29f440889cf1032 0x1b7c41980510486 0x41402a837b021a) (w 0x268c26684011a5e 0x1de0558675101e 0xbfc647818b1009 0x149425e841f036a))) (q (q (w 0x206439d869b00ee 0x90c53e8811139e 0x41436d872700a2 0x34bc086805506f6) (w 0x203c4d184cd080a 0x304203bc0ab0cea 0x5561f38a6718aa 0x4141bd840100ee)) (q (w 0x20443ee89cf021a 0x1334121805514fa 0x34bc33a880f1346 0x9aa03bc0ab00a2) (w 0x266c4994173876e 0x55620081548317 0x1dc00f81730979 0x203c4d184cd0486)))) (q (q (q (w 0x20444e780511a5e 0xaa40c580ab0cea 0x1dc40c873b1886 0x203c4d184cd0486) (w 0x2ac33a80511a5e 0x1a1467f874482e7 0x10e43a688050f4a 0x5cc218851b0ece)) (q (w 0xdec200842b08a6 0x310c40b8a6100aa 0x20444e7801f097a 0xbfc64781f303da) (w 0x206439d8019044a 0x268c2668077003a 0x2ac33a880f1a5e 0x127c158835682e7))) (q (q (w 0x14043b787a10e82 0x30e45ff87f70fea 0x2f20c5c2630c0e 0x1f0c34f87010e22) (w 0x1004215818b096e 0x30d43238263097a 0x323c0b983ef180a 0x12f40f6830105fe)) (q (w 0x7462180e5044a 0x90c03b8019003e 0x1f744d18a61099a 0x205c085873b139e) (w 0x34bc40c8811101e 0x1541bd80ab0cea 0x170c493405180a2 0x2ae1b48b4880ef)))))) (q (q (q (q (q (w 0x30444a8a531239 0x21a0b9c933017b 0x126c436418b8012 0x7466988573109a) (w 0x1dc2121c5411119 0x35f2123c3e3080e 0x91c21c84d10212 0x15442a680d507c6)) (q (w 0x9ae3478bec84c7 0x35c42b986a90942 0x225418dc6090a82 0x1524073899712f6) (w 0xd4663435380a2 0xe0e018822486af 0xe362c189431605 0xd5c26880390705))) (q (q (w 0xd4c1c6899686af 0x202a1a9c6751022 0x211c2508cb50d1e 0xd4a1c1cd310ae6) (w 0x30d45fd43538d8e 0x39c0b9438d8872 0x21d41b789d8877b 0x1e9a1dfc89f1152)) (q (w 0x1a3c20e8be70236 0x32d44ec84a70942 0x21421f7c0770ae6 0xefe1df83ef06aa) (w 0x15fc6c48bdb1115 0xd5c0df85990af2 0x10e41238d7d09a2 0x2c1c51a82430c12)))) (q (q (q (w 0xdec26484b9077e 0xf8c1f080d501ce 0x12e41df8519097a 0x224a1dfc0e70992) (w 0xefc498891b14a6 0x154c2a5854f01ce 0x28144d18549077a 0xd4c1de43bf8182)) (q (w 0x152c2a7838c87df 0x302c1ab8d7d07de 0x19cc1a983bf038e 0x1cec028805506f6) (w 0x20443ee89cf1032 0xd4e33a880f1346 0x10a21c6c0291a85 0x11ec23b8381073a))) (q (q (w 0x140c3e785550d1a 0xa2422688050d8e 0x1d8c43082650382 0x323c40b8a610e76) (w 0x1b5436d8d7d101e 0xdec1698d8b01aa 0x19d440c86e901d2 0x16bc147862284cb)) (q (w 0x2acc34d81f31c1a 0x28142198503100a 0x21721cec80105a6 0xc7434643bf827a) (w 0x28ec2d7844d100a 0x201218ec2d3140a 0x87422682f106a2 0x1204214831d03e6))))) (q (q (q (q (w 0xb4c2aa847b08ee 0x35f41ce831d8f9e 0x323c13180d50db6 0x16ba1a8c9a305a6) (w 0xfbe0f98e0d0d7e 0xd442a5854f0775 0xdec6be82d3191e 0x42c0c384d086a3)) (q (w 0x1b546be89a3063a 0x1af436c418781aa 0xc76183830503e6 0x61c18e84cb0841) (w 0x12f427e852708a6 0x1cec3b1826506a2 0x205c5308811139e 0x35f43e280e7101e))) (q (q (w 0x206437480e900a2 0xd4c33a82d31b16 0x222a0c3c05506f6 0x149a132c6ad0a82) (w 0x299c18ecc3509fa 0x35f43e280e7038e 0xb4c6c5818706f6 0x273c028805506a6)) (q (w 0x61e33a88110fba 0x39c36186c902e5 0x43c2684351830e 0x1bfc23d8551021f) (w 0xdec6be80070872 0x109a1a9c0d501d2 0x16ba219c40700b2 0x11dc210447f83e6)))) (q (q (q (w 0x10c4293c47b09ff 0x323c40b8a610976 0x362c06a86d5101e 0x19d4074837b05a6) (w 0x1b6c3b1839c8b87 0x1b0c40c80e901aa 0x203c1698d8b1afa 0x1f3c2aa439d8cea)) (q (w 0x314c1ad83ca8bef 0x9fc1bf80c1112a 0x87c10e81b70526 0x1d8c1bd82f10382) (w 0x120424182d30dd2 0x28ec1418220836f 0xbbc1a5874303da 0xefc4028685036e))) (q (q (w 0x3c40298063089a 0x1204268842908fe 0xe742fb847b08ee 0x170c25e86c904c6) (w 0x3546be86db0d86 0x1d8c028805506f6 0x298450289a30e76 0x273c0c380e7102e)) (q (w 0x323c40c80e91022 0x19d41698d8b101e 0xa0c51d41b786a2 0x1b6c3a181ed148a) (w 0xbc406a833d0696 0x323c6c581b7038e 0x61c1a882d301d2 0x203c3b1873b0dd2))))))) (q (q (q (q (q (q (w 0x1541bd86751032 0x31b420f8d56830f 0x46c45641b789a2 0xdcc35485531026) (w 0x87e4ec8609131e 0x306465a88131239 0x1344018842884c7 0x1342141c47b08ee)) (q (w 0xa4e02c81b50072 0xa0c3b28727080e 0x10cc60843518002 0xe7625d874f01a6) (w 0x21ac4b9821f1229 0xdec1d08523073a 0x29842a884fd0a32 0x87e33a8905102e))) (q (q (w 0x247445a811b04c5 0x241410f897b10e6 0xd446e9421f8a32 0xf8c131c54d0aa2) (w 0x7c1bd83a101a6 0x1cbc0db439d931e 0xd440dbc0b90e4e 0x153400f8263127e)) (q (w 0xe7448243bf87c6 0x203c4d188190e76 0x87c25e881714c2 0x19d440889cf132e) (w 0x141409a84d0873b 0xd5c09ac01f06f6 0x34c48e8a31037e 0x4f2241c9050742)))) (q (q (q (w 0x22d408d8a3117ae 0x120a2e1c873123a 0x1cec10f84bd073a 0x268c40889cf1032) (w 0x87e4cb8675101e 0xd443b281b70269 0x6de1bd801f07c6 0xe7651881bf06ad)) (q (w 0x92c64780bb05ba 0x164a125c9a306f6 0x34c60842dd8cae 0x17de363821e8907) (w 0x6da30fc8fd036d 0x187e30f8b511256 0xf34057848b1571 0x4f42b9830d033a))) (q (q (w 0x226c47783a90236 0xd5a057c85911da 0xe74241448b994a 0x2d4418f89071256) (w 0x187c25e8519015e 0x1cec2a4837b0bee 0x268c40889cf1032 0x19d440b8a61101e)) (q (w 0x87c2a7854b0aa6 0x6dc5c18982815f 0x4f402987ad0cda 0x21c448d88b30236) (w 0x153c057898b1206 0x298410f85530a96 0x203c40b873b1346 0x15406086751032))))) (q (q (q (q (w 0x2012057c18700a2 0x175c2c9421f8d7a 0x26142bf8609063f 0x120423f839d92f6) (w 0x129c2b945f788f6 0x2f3a1c1c3830c3f 0xb6c10f868b820a 0x8400d8224843f)) (q (w 0x74200dcc850dbe 0x29842a48c4b08f6 0x10aa010c98b102e 0x120c1d041d18032) (w 0x24144c78247097a 0xe245d4868b03e2 0x273c40c876306f6 0x268c08584d11022))) (q (q (w 0x24ca346c675101e 0x1a3434fc90516a2 0x2ca42a685510aa6 0x6d2346c4c90306) (w 0x4340f884d1006a 0x2b235ec7210da6 0x31b41ce46bf830e 0x19d440789a30996)) (q (w 0x25c51646d987c2 0xdfc156819d02d2 0x18c1818289109e 0x7cc2d681b50c96) (w 0x1c7c45a839d0182 0x4346b586cf02da 0x1b6426880f10172 0x1541bd843709f6)))) (q (q (q (w 0x1d8c0c380510a92 0x28144d188190e76 0x7c1f08675101e 0x323c1f18c4a82d3) (w 0x15543e386bd0176 0x14402a837b02d2 0x268c40c873b030e 0x17dc00f8675101e)) (q (w 0x19d44078a0507c2 0x1440c380af0d1a 0xe820b4c6bf00aa 0x13f423d8c630a46) (w 0x1af40728c8a8513 0x206439d85550f8e 0x2e427e85190fba 0x273c25e828909a2))) (q (q (w 0x268c1bd868d1022 0xa2427f8675101e 0x20444e78169097a 0x1a3433a881714c2) (w 0x1540288187015e 0x5a636389970d7e 0x138c144c57f063d 0x96a18fc8f911f6)) (q (w 0x3044e2425b8182 0xe860608798873b 0x298a27fc0c10f59 0x3044ea45f78182) (w 0x1b660608a3c8d7f 0x29da1b8c0c106e1 0x3041ad46ef8182 0x1c460608a5886b7)))))) (q (q (q (q (q (w 0x2c6a389c0c1161d 0x30458847218182 0x1d1606089ec8e83 0x2e123b5c0c115f5) (w 0x3045c6476f8182 0x1dce0608a2c8ee3 0x2b5a3ccc0c116d1 0x30400647a18182)) (q (w 0x1e960608b40801b 0xb0a3d3c0c113d5 0x30400842c38182 0x4e06080128023) (w 0x31ea3d6c0c118e1 0x30463f47c38182 0x1fd60608c7c8f8f 0x2cba423c0c1118d))) (q (q (w 0x304162486d8182 0x22060608b88858b 0x3412463c0c114a5 0x3045da49918182) (w 0x26a60608d869337 0x232a4e2c0c113a5 0x3046d148cb8182 0x27560608d8493a7)) (q (w 0x37524f5c0c11805 0x3046f049ed8182 0x28f60608a70945b 0x24aa060c0c11b99) (w 0xf8c3b24a4b96a2 0x292c123821f0d36 0x1d8c407837b063e 0x153c2a583e11032)))) (q (q (q (w 0x1a7a34dc6750d3e 0x8640c3869702d2 0x74622981d08ecb 0x3312529c2d91009) (w 0x10cc241874f03a2 0x2d741c141d186f6 0x12f428c85730936 0x298440889cf0a92)) (q (w 0x8640288675102e 0x296652583ba8707 0xdec00f80b90dbe 0x1a6c268810d063e) (w 0x203c4d1838307c2 0x1540c380af0cea 0x153c2a5869702d2 0xc7e10c80510eca))) (q (q (w 0x153c2a5816914b1 0x268c5b6801b0eca 0x7cc3b1837b101e 0x1cec02a8051063e) (w 0x1a5c05786751032 0x23f41dd43838432 0x1cec1bd801b0706 0x153c2a58055030e)) (q (w 0x20643b180510eca 0x268c18f81f316da 0x1a5c0578675101e 0x292c47e401b8432) (w 0x12f46198cc50906 0x7cc6428b6d0036 0x5a43b2854f063e 0x1541bd818700a2))))) (q (q (q (q (w 0x273c40c873b0ec6 0x19d440789a31022 0x6e10c8697015e 0x188c325828f0605) (w 0xa3e0f9847f0b5a 0xc7e6428c3301d5 0x3ac302833f0e79 0x15f437d87f7100a)) (q (w 0x1c9c394872504be 0xe40da82270e3e 0x14203805909a2 0xcfe00f89a306ae) (w 0xcfc2fa8503036d 0x61c02880550506 0x206439d8219015e 0x203c4d188111042))) (q (q (w 0x12ec33a881714c2 0x201420f87308507 0x4d405c80bb09a2 0x1cec10c818700aa) (w 0x19d440789a31032 0x1440db8503003e 0x1cec10c8055030e 0x298440789a31032)) (q (w 0x4d61418675102e 0x2e61bd80b90a09 0x6de47e824b1229 0xa0c09a80b914fd) (w 0x7c0db89a300a2 0x19d440788190e76 0xf8c10c8055030e 0xdec00f81b7077e)))) (q (q (q (w 0x268c40c873b00a2 0x19d440b8a61101e 0x4d610c8055030e 0x1d1c392847b0525) (w 0x3ac0db86f50df2 0x268c1bd80050002 0x12d46958c4a800b 0x331426880bb08f6)) (q (w 0x6de4d1837b0172 0x1d3436e847b021d 0x74140872b0e5e 0xdec0db80030032) (w 0x13fa001c0051346 0x22b44be811b0cda 0xc43588fd122a 0x43e15789328007))) (q (q (w 0x14646ab80630ade 0x6400e8280836f 0x10c4391872d036e 0xc2a98551131e) (w 0x149427e8521000a 0x1cec4e78135097a 0x19d440c8811101e 0x1541bd8187015e)) (q (w 0xe10c80510a92 0x434002c40709a1 0x19d440789a3026b 0x20d427c88ba836f) (w 0x12e4264824b827a 0x6d402980630ce6 0x61c02a80f105fe 0x19d440c873b0a92))))))))) (q (q (q (q (q (q (q (q (w 0x1db2141c21900a2 0x1d0c1a786a104d2 0x134420f81b503da 0x140c40282d90506) (w 0x1b6c22684390e3e 0x1440db86df0d9e 0x203c4d188111042 0x61c33a88190e76)) (q (w 0xa0e10c805506f6 0x334c02980630495 0xa0c23d84d101e2 0x19cc26484b901a6) (w 0x864028854900aa 0x205c530880f1346 0x7c25d80030cea 0xc6430286a08497))) (q (q (w 0x1ddc3f9839f048a 0x140c402844d0ece 0x1a2c0f686c31896 0x6dc66280bb190a) (w 0x92c6b584d108f6 0x1541bd818700a2 0x208440c87630432 0x19d440789a31022)) (q (w 0x2ee00f84bb0006 0x10d421b8d4b18c5 0x6c10c80510176 0x1b7c3b3821e8177) (w 0x153c1a884390f36 0x2ec4c589970a96 0x14402a837b030e 0x1cec3b1801b0432)))) (q (q (q (w 0x298440789a31032 0x7c0018675102e 0x6de08987d48177 0xf2205dc3e30175) (w 0x241444a821f86ce 0x916345837f1266 0x1d8c1bd826301a6 0x205c53088190e76)) (q (w 0x1440c38553003e 0x268c05d821900aa 0x7e0018675101e 0x323c35082d11471) (w 0x203c2f785f511fa 0x7a125c8111042 0x144346824b07c6 0xc33a80bb0976))) (q (q (w 0x7e10c8055030e 0xdec6258521132d 0x34c0e840bb89fa 0x1541bd81870e9e) (w 0x12f427e881714c2 0x14433a8811139e 0xb0c4f542638432 0x5640148275010e)) (q (w 0x30840a4818105f6 0x113c29188931206 0x1b0c49888b304c6 0x61c02880550176) (w 0x12f428c801b0432 0x19d440889cf003e 0x11dc00f84208177 0x2ec23d881714c2))))) (q (q (q (q (w 0x2ee33a821900a2 0x10aa131c68514a5 0xa0e00c8c4319fe 0x1d0c141824501d5) (w 0x1e8c18f81ed04c6 0x24fc3a386f70ece 0x1a3429285210862 0x61c05d85530aa2)) (q (w 0x1cec3b1805506f6 0x205c530880f1032 0x273c00f84bd09fa 0x14400186751022) (w 0x268444640038432 0x24ac05dc2d10a4a 0xc47e8c8f1316 0x203c4e7801f097a))) (q (q (w 0x8640c386751022 0xaa42e140038036 0x19d440c873b079a 0x24cc5ea821900aa) (w 0xefc10c8187120a 0x14402a837b030e 0x268c40c873b0432 0x12f440b8a61101e)) (q (w 0x19d440889cf0a4a 0x43c482401f8d86 0x8640c3801f0d86 0x11fc240828e803f) (w 0x1b0c35e87fb080a 0xdec39d8c3300a2 0x281410c818700aa 0x7cc642880f1346)))) (q (q (q (w 0x7c40c87630006 0x2ec125401f8cea 0x7c47e8c8f1256 0x8640c38675101e) (w 0x4f40788c6c803f 0x1b3c38f81b500a6 0x268c6428c3316da 0x206440787630e76)) (q (w 0x2bc43881f30cea 0xdec0c38003003e 0xe00d821900aa 0xc3200dc00d1011) (w 0xe1c3a1401f8252 0x5a43648002815f 0x299a001c0030432 0x43e40880bb939e))) (q (q (w 0x6d600181698cea 0x6d429286c302e5 0x2e8c4c88176848b 0x1b24122424b85f6) (w 0x1c041c98c4a848b 0x70c62242639ada 0x7b423d83e704c6 0x414642868b09a2)) (q (w 0x20643b1805506f6 0x268c40888cf0fba 0xc1228ca7101e 0x98e10c805109fa) (w 0x2caa141c3e70005 0x204414181b50fba 0x1bd2141c003194e 0x35ac07584d11986)))))) (q (q (q (q (q (w 0x13f41318283003a 0xdec0c38051036a 0x2044467821900aa 0x914653880f1346) (w 0x1494533401d8006 0x329c40889cf003a 0x2394350401d8006 0x6fc1eb888d0a4a)) (q (w 0x17d447e892b1816 0x8640c3801d0bde 0x329c40888210fba 0x265a00ec6c90006) (w 0xe646cf40eb8d3e 0xd5c16c83090386 0x9160868d8b03e2 0x8640c3801d01d5))) (q (q (w 0x6742ce804681d7 0x46c1d48a991bfa 0x2a2c438891b1166 0x98e3b883c8808f) (w 0x226c08d83a916ea 0x11c42c890311da 0xb7c08d8638808f 0x2174483889f0507)) (q (w 0x3ac2a9804711de 0x1442a4818700aa 0x7400185830432 0x120a023c1b50a32) (w 0x42c2a884d1080e 0x1c742918a8b0042 0x14427e858306f6 0x11c653880f1346)))) (q (q (q (w 0x6d428c80550006 0x15ba010c219003a 0x15cc24d8a6d16ba 0x160c02885490042) (w 0xc653881714c2 0x8640c381b50a32 0x91424140219266 0x1bcc449852301d7)) (q (w 0x146400e858306f6 0x206439d8763036a 0x11c653880f1346 0x144010854f0006) (w 0x1464545821900aa 0x87461a4245836a 0x7442418c850e9e 0x126c53684330856))) (q (q (w 0xdec0c382450ae6 0x742c1854900aa 0x1d8c0da84fd0a32 0x298440887dd1032) (w 0xc0238ca7102e 0x86402880210a9e 0xdec075874e83a3 0x6d427e801d00aa)) (q (w 0x268c40c873b0ec6 0x144010854f101e 0xc0238ca70432 0x21fc0df8ade8043) (w 0x24c40108523186a 0x20443ee81d111de 0x8640c381b5194e 0x265a010c01d0006))))) (q (q (q (q (w 0x4c3fc4047803a 0x3c437840eb801a 0x11ec24084d1138e 0xdec245848283a3) (w 0x268c40c873b00aa 0x2fbc10c8675101e 0x11c48e82df03a2 0x203c50289a30006)) (q (w 0x1440da85190cea 0x8640c389050432 0x1f520e8c0210d8e 0x9343e542458026) (w 0xc142aa83870702 0x70c3258d6b10c2 0x1d3c61a85070392 0xc02a837b030e))) (q (q (w 0x273c40c8763003a 0x8433a88110fba 0x86402884fd03a2 0x4c00887fe803b) (w 0x7c4608424d801a 0xe245d4801d0d16 0x1d8c02a837b0aa2 0x74401086751032)) (q (w 0x7610c8051036a 0x20443ee89431915 0x11c0da85190cea 0x1082023c0030b06) (w 0x312c23d84771286 0x29841bd80470a46 0x13f400e8583102e 0x1440018675036a)))) (q (q (q (w 0x61c482821900aa 0x7601086c70432 0x19d440887dd1661 0x215a001c003003a) (w 0xe3a00ec00300aa 0xd9c14640218592 0x14615a835a808f 0x35f40c3c2d31b15)) (q (w 0xb2457e876e836b 0xa3e4e48c6c83a3 0x31b435f85df1309 0x1eac08582a31346) (w 0x299c1e6891d0dde 0xb243a0828d15fa 0xa4e00188eb0b06 0xabe0ec85e519b1))) (q (q (w 0x6e00980110035 0xaba17fc00311d5 0x75468b431987c2 0x3134377431f8bca) (w 0x351c40c433f83b2 0x5cc2fb8675116a 0xcfc48280e7112a 0x17941e683cf06fe)) (q (w 0xbfc0b4897b0592 0x1b412041739266 0x10bc2aa42ff87f6 0xd54534434f885a) (w 0x27141e243518972 0xd744e24383873a 0x3400987c0870f 0x39c6a688948713))))))) (q (q (q (q (q (q (w 0xe8c4e2439f8d3e 0x2eca1ddc3cf0792 0xeec1ae8771138a 0xf8e2bd8586877f) (w 0x23b420fc0e110b5 0x10be2ed8a00885b 0x91600680110489 0x1d0a0b9c9e702e5)) (q (w 0x166a21ac3370682 0x225221bc5e50c12 0x250a245c0db1432 0x15ec2c444b58b06) (w 0x14164ff84bc8a07 0x126c55844b5896a 0x23ac157897a8adf 0x20444e784bd07c2))) (q (q (w 0x12d600184b50cea 0x29a442880e710b1 0x23e407088668afb 0x2ec18d897a8b87) (w 0x204448280e7112a 0x12d40b985490cea 0x5241b3899082e7 0x4400687c08637)) (q (w 0x10be0ec842e896b 0x120a058c0970161 0xb0412d45ef826a 0x35f43e74605856e) (w 0x1f122aac4fd0aaa 0x61c2aa816f036a 0x108401a85548c73 0x205c53085270856)))) (q (q (q (w 0x1608480048aab 0x12ec2aa468586a6 0x312c23b86750d1b 0x148427e82fd0046) (w 0x15440da84388d37 0x19d417e802309fa 0x764537469f8a42 0xebc1d6825a8d7b)) (q (w 0x5cc29280bc8dbb 0x1a7c34d46f19452 0x1464499831b120a 0x1bc40b98525112a) (w 0xdbc1dd431b8d92 0xe1e1c3838e8d37 0xe3e18d8a19132d 0xe3c34fc0db1129))) (q (q (w 0x24121c7c873123a 0x21cc1c786f181c2 0x24741df8932871f 0x25440028482877f) (w 0x148c4a884fd1896 0xc6c4cb817317de 0x25141d787728de7 0x16bc4bd81eb0d7a)) (q (w 0x154445a8815138e 0x34d44c2847b0902 0x23ac16f894f1436 0x1bca23dc91d0006) (w 0x265c1c7847b1a52 0xaa41e0447b8636 0xbbc13381ab046e 0x30d40e58067037e))))) (q (q (q (q (w 0x1b54367897b0dda 0x261406a82071af6 0x115c63680050856 0x254427e874f08a6) (w 0x1f7440c87850266 0x5c40b8a611022 0x46c45a8a1b00da 0x3c426883ff123a)) (q (w 0x241433a880f1346 0x265c1c783bf08f6 0x5cc00188eb0636 0x99e2918684800b) (w 0x13f408d88b5000a 0x203c4d18133123a 0xe3c23d89050cea 0x115c2aa400582e6))) (q (q (w 0x254427e8c6308a6 0x114c22b8ce285df 0xbbc13389510e9e 0x268c09984fd000a) (w 0x19d440b8a61101e 0xc6c1c7847b120a 0x2544346400582e6 0x19d4002855108ee)) (q (w 0x160b9847b120a 0x17ba133cb571265 0x5cc51f889512a2 0x265c33a880f1346) (w 0x10da177c0050636 0xf844a1838f83b2 0x205c53082ef0a4e 0x265c00188eb0cea)))) (q (q (q (w 0xe7c49942ef8636 0x1c821dfc2d310c2 0x39c31c4457866a 0x19d440c8763077e) (w 0x265c00282ef120a 0x5cc47589510636 0x3a405c40058006 0x5ce07f8d2e8173)) (q (w 0x52177c6d902f5 0xc6e00680130022 0x216a1dfc2730d61 0x299c493447795b2) (w 0xabe25e83e1055e 0x21fc23dc15713a9 0x1f744d184cd02aa 0x31443c7878d139e))) (q (q (w 0x1f4c490892714aa 0x4f4029806d00d2 0x120a0aac13306f6 0x72c17845558802) (w 0x1e721a0c3410bdf 0x34d231ccab30d06 0x1f4c494868385ce 0x91c21884bc8d0b)) (q (w 0x114c24f42478802 0x1d0c1c08a3a8d1b 0x441c446f383fa 0x3ae00880ea8713) (w 0x31741d1c3a304b5 0x25ea37bc2c9078e 0x149414984bd0632 0x7444e78895116a)))))) (q (q (q (q (q (w 0x23ac26787b7008e 0x22d2149c9970006 0x1d0448e810b03a2 0x1448282670526) (w 0x99e499800311d6 0x34d432f85df117d 0x91c0b486388527 0x254407486d50862)) (q (w 0x273c082818705a6 0x268c26684011022 0x34bc1de8675101e 0x1dc20b4c00504ce) (w 0x265a123c3bb16ea 0x23ac4998169073e 0x99e36481698006 0x2414133848b132d))) (q (q (w 0x3840028173123a 0xb7c69a431990e6 0xf842178942873f 0x261440889cf097a) (w 0x133400188eb080a 0x1433a880f1346 0x120c51f8894877b 0x268c2668401077a)) (q (w 0x19d4697880f021a 0x99c4cb8951000a 0x122e6fc87da84cf 0x15ec1de84bb0b12) (w 0x286c0df839f130a 0x35444a782f712f6 0x14133891d05be 0x99e00188eb0632)))) (q (q (q (w 0xef636c8b4704b5 0x25ec1a086f304fe 0x23ac46586110c12 0x265c2a0898505a6) (w 0x42c45a84050d92 0x206437487630006 0x1cac36d80e7112a 0x133401d80e90da6)) (q (w 0x34bc33a880f1346 0x3544a8800502d2 0x1f5a0b4c267120a 0x101403689850d06) (w 0x5a448e8dad027a 0x3c418c800311d6 0x203c4d184cd1a5e 0x252002c0050cea))) (q (q (w 0x2344002800316a2 0x359204ac00311aa 0x5641c14169840e 0x28b218cc17b04cf) (w 0x1b0c00243418c4e 0x11b416380868707 0xe7418c8177078a 0xd54594426784ce)) (q (w 0x224a133c54904ce 0x74c0eb826716a2 0x21c2133cc2105f6 0x12e413380db16a2) (w 0x21743cf893084cf 0x2d5c438426784ce 0x1d045ab891a8633 0x1f4a1aac0950706))))) (q (q (q (q (w 0xebc1868129024a 0x253c57887730402 0x7e102801e88db 0x25433984c904cd) (w 0xd4442c42678706 0xe1e1c383ba86a3 0x132413383511205 0x99e1c185490ce6)) (q (w 0xe0c1aa81730631 0x2f3218cc267012a 0xd460b980db0d86 0xdcc3b986dd13ed) (w 0xc641a8885c86ab 0x240a18cc267000a 0x23bc2be86c30d36 0xc6442c817311da))) (q (q (w 0x99e04a800504ce 0xc665ab81d11651 0x98624186df04c1 0xe0c18cc4c90631) (w 0x46409e4351812a 0x44c23d463980d2 0x75c17187d288f7 0x982341c2fb05ea)) (q (w 0x162a130c0e501a6 0x126c3f086450bfe 0xabe15787590f5e 0x120c08684070f21) (w 0x14c11981bf055e 0x4f44938a5505ee 0xdec089892105c6 0x241c3cb82b70266)))) (q (q (q (w 0x1a0c3b9854f08da 0x142a9889f0c72 0x2d9a364c3831262 0x8dc078892903d6) (w 0x1b40eb813d10be 0x1b243e946f3856e 0x1a0c3b986bb0de6 0x227c31c846d120e)) (q (w 0xe0c49880050aa6 0xf841c78a5488db 0x2541a8846c871f 0xafc1ce435184ce) (w 0x1dba15fc3c9079e 0xdb41ae846d938a 0x226c44b86c9857e 0x142a9835111de))) (q (q (w 0xe9c1d14351812a 0x260c40689788747 0x8dc42f81bf03b2 0x1be649087d48de7) (w 0x68c38b897900da 0x1bcc0378069109a 0xdfc14d88b3173a 0x27143a083cd0ede)) (q (w 0x30841b2835915f2 0xd441c1828d06d2 0x2ce2037c09504ce 0x227c66887b7139e) (w 0x2bc452a8639120e 0x2c020d1cd390d06 0x18f4202857b0bfe 0xa8c02982331252)))))))) (q (q (q (q (w 0x249c186813d073e 0x354410082f71036 0x14a2341c2df129e 0x21dc28c81550ab2) (w 0xbdc0df8233055e 0x1f4c49082e3124e 0x227c029806d00d2 0x42c0868105027a)) (q (w 0x1a0c4838d2f01e2 0xd843b9838f0c0a 0x1bc1c189310346 0x1be04a826706a2) (w 0x55611b897f047d 0x23e427185e50c79 0x299c0b887168347 0x33443db89cf0346))) (q (q (w 0x1dc41bf82a30216 0xf3c1e688ed10f6 0xb24440889b143a 0x23bc36189030d92) (w 0x1404a835100de 0x25614581fc80df 0x5c61f48019084d 0x1b7a0d1c3e91bcd)) (q (w 0x109a0fec0cf01be 0x268c20384d10062 0xc640b8a61101e 0x2512133c77315e1) (w 0x29840b842af8dba 0x15ec2834171902e 0x6a1a8c7dd139e 0x1ba1c7c5590abe)))) (q (q (q (w 0x227a037c0050d8e 0x25e21f4c8b31102 0xe1c4c1407780ee 0x26a461d45079252) (w 0x34d45cc89450cb6 0x1b1c5b98507040e 0x2e2294c11b0d86 0x281467a85af0072)) (q (w 0x101424d84210f1a 0x1adc1f485290ae6 0x1bc09986c70d86 0x146400285530a92) (w 0x1a0e25c8bf08073 0x16e2379c5191879 0x1b2448346fb8c62 0x241c364891a8e3b))) (q (q (w 0xe444e86c70d86 0xe600285530de6 0xffc20282930a0d 0xe601c85048de7) (w 0x1c7e438838710b9 0x12d4392c4a10ae5 0x56c0188353089e 0x146443c847b13aa)) (q (w 0x273c4d184bd01ce 0x19d408d8811101e 0x15400e88d31132 0x152403780030072) (w 0xc6002854b0aa6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,544992735355641897),(2,4649124500410815144021),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(13,981897982156111924),(14,6198790622437203173461),(15,855784545857036423),(16,106115154387103),(17,1491011),(24,299613529878632471329365327926),(35,106115020169373),(40,869298643810984093),(53,118757524643973),(55,4464589504578656575540),(59,1026888891472805942),(64,9076798002144061571207),(70,389300641935207681905832873525591345864708),(71,1544803397369626653),(72,138550545686580),(74,10847185470977632165894),(76,932341890560434316),(78,139102718107836),(81,8080390061297998364806),(85,1139548160047718581),(86,98964167204916),(87,122105418783589787358388268),(88,6494042131301458346120),(92,25691666153878105129934854),(93,229254953140309),(94,106111328239644),(96,9335183005420361162902),(98,8191327264457945718919),(99,116010960257179),(100,968373436022988947),(117,981897982156128310),(119,25389877416327517323706372),(122,105565196853300),(135,207264720584789),(149,1071984270166507591),(154,188022327271431),(162,38085258972469627871150124),(164,990898033041580186),(168,9261373529272213880982),(170,54408155911284314405404804),(174,16712007895),(178,8560081976655523029127),(180,1040435979809603753),(183,1567320846287626268),(184,1697914239828148229),(185,4464580491881843449881),(186,118761551708365),(190,923346238124040346),(191,544759510679549850211432243333),(195,1697904891965906951),(197,918828891648401543),(200,12953452607),(201,4464580488032411901977),(209,262470492295739758674184388614),(218,123626574292487311370674229),(219,76168193389470842753155196),(220,8781695141208258961583),(221,12953452605),(222,118758598451333),(231,129757942775889),(232,106115020169375),(238,99517413433477),(253,163424407381515613988601249796),(254,1842018981268103174),(255,10847144912193109417990),(265,130857722839185),(271,106115624247453),(273,38387195256937462955900969),(279,227056064061462),(289,139103052849180),(290,1135026966690889852),(291,1139516820879122582),(293,8412584595705879134365),(294,1035947774888738918),(297,10920940892388331913241),(299,118761685508249),(300,32644834507279763107266628),(301,12483674284),(304,841831266569075156725962874886),(305,139101174481070),(306,9335178527660330237980),(307,139100503318702),(309,1139548708260118654),(320,6004321182859828938078344638955526),(321,8412539555860442243225),(322,886458763716739078921877053478),(324,129757876101316),(326,12953551017),(327,187473645461526),(329,1040440377856041110),(343,824253300950163609),(345,11216408561937858002960),(351,106115489931423),(353,106115355779217),(354,12953534641),(359,11363649245956354228265),(366,1130533264413204676),(375,1139531663682019482),(383,574468258824014910867908100249),(390,104465886920854),(392,9076667379610442629270),(394,1107989974220185750),(396,7121258456901495808087),(397,981897982155915292),(398,7221399462647875081333182659067932),(399,125907236135081),(400,1697904892972556313),(401,126035017979635242799349786),(407,13245217146973293191193),(408,1044928033423761544),(415,8560320680631456932009),(416,70126220825225538492006569),(423,1576329145188196382),(424,15385052988466640101453),(426,76471531784143406464491670),(427,103374078517964623246032903),(429,106115557081245),(440,103915996954781),(445,548888),(449,4612231012263396040789),(450,14905541226988472623148),(451,1139516820879122591),(452,981897982156013608),(454,98967322140813),(455,1004414879170551860),(462,106115691282591),(463,1040432131384615062),(464,1040435979809554582),(465,106115691372716),(466,16711360662),(472,67102467358087024028598414),(473,1567320847227265052),(477,106115490046121),(478,9335043388884110270621),(479,1139540462862180517),(481,71335183677961894102401192),(488,75264118773202451481403598),(491,869294245160394853),(492,108311694327940),(493,109411205955716),(494,116008275722372),(495,124804368744580),(497,13134568226422474448932),(500,824245601549418526),(502,3456788386828252150479121295447848218536230916),(503,59489240672820323180530519413730222121),(504,11953940565911115702276),(509,116561924366468),(510,125358017388676),(519,12027736550504854511622),(521,14765719757),(523,117661570228358),(524,126457663250566),(525,126458200121478),(526,9334903781686459678748),(527,819738700769837109),(534,819754098429173814),(535,1040457421158785193),(536,119688268305299409180672066),(537,12101532534548031938567),(538,14905446628856040955950),(539,1139536612960837796),(540,15053020595190753755202),(542,112709740839044),(544,118758464233607),(545,113809252466820),(547,139102651064516),(548,120406322233476),(549,126457663250575),(550,224307217989731),(552,92367366332456),(555,12953313341),(556,7261835529744121302002566739337252),(557,15053034108739421585474),(564,107598235332395619655786537),(566,869296994207998111),(571,819740904289640502),(572,13208337187768711651407),(573,8191345248066774179987),(574,28867958020458762706045726030857752341798705135639),(575,108202919607636518030991401),(577,32039965697034236815712262),(579,14765719759),(580,1062977070844739758),(581,196269738541143),(594,14905446628855839596585),(603,1531292599561445461),(618,16712122537),(620,14966907031),(622,67103352950438941372235908),(623,188025011888207),(625,1067452076055625780),(639,1107986125795090582),(641,13134550211474074664996),(642,544992735691186244),(643,69519986897367911763853376),(644,139103590383803),(645,138555311235258),(649,8191327264458348617881),(650,139103590326429),(659,1477237858758156356),(660,4503239680942548364459905886658662),(664,139102919524565),(666,139102919237789),(674,139101979771037),(675,139104060186781),(682,262471399063922972237806936070),(695,1477295585937391686),(702,98966516727893),(704,15436906723),(724,13208364209916567371863),(725,113945317250806005604073494),(728,89464348029149190027550728),(732,1071984270166769830),(734,67102725657544451289243783),(737,1026919681288339541),(758,17614157418716658088526420750473674756),(759,11363649245956354228269),(763,106114684543133),(764,15975173135897138167840),(765,12101532530699741241369),(766,17613609726801645310645872814238875652),(768,114852565098902885036040252),(770,12483698857),(771,1639378441399271468),(779,1135037413527748780),(783,14899970253),(784,1648378493358686254),(785,1648386740299874350),(790,131407076245678),(796,92919404109959),(806,118761551667396),(833,9150584980637855449173),(834,475424289677508505380078796864),(837,1396163717401862163),(838,1513260607523635216),(842,421967749342159461738282148311800177803268),(845,1139516820879122589),(847,85770363379737),(855,1878070870179274802),(862,1031427681043259561),(863,9298230997419579277484),(868,139101174309023),(871,1751936540138848260),(872,11437553313091718209561),(873,1769950938648330244),(874,1787965337157812228),(875,122060086575261),(876,139100905914525),(877,1823994134176776196),(878,105015642783903),(879,1842008532686258180),(880,959366236768223379),(881,19932323944),(882,1139547607808778304),(883,3383607),(884,3547445),(885,130857723297873),(887,106115557138606),(888,98964502913049),(889,453137137361068122255013765184),(891,869298094457847977),(892,76170776059751847261405308),(893,8744801653059497803942),(894,2629943),(896,262470492037476332793191841836),(900,3514649),(901,3547417),(904,9298230997419579539660),(905,106115154444445),(907,2048756128993477166661839752503318),(908,3514655),(909,3547423),(910,9334872249348617928758),(911,55314591963022110528897048),(912,12953551007),(913,3252517),(914,14899970255),(918,3252519),(923,10957658747848140128288),(924,3481897),(925,3547433),(927,1783483730447679532),(928,12953510069),(929,1819512527466643500),(930,105015844151461),(932,32038895664264827462058000),(935,307041169708493860410606764060),(937,3416373),(940,3837377681477190942728),(941,2548009),(945,3547447),(949,12953551031),(951,106114684649631),(952,139101174472878),(953,139100905971886),(954,311992928795602618697247981598),(956,4464580466589988864008),(959,9076816018191838306482),(962,3547457),(963,3187055),(969,67103500420730666440957977),(971,1139514621720789020),(972,1107991073731813526),(973,14610298737421724516418),(974,229256362475570),(976,106115624247441),(978,106115490046097),(979,1139531664621707438),(982,76473634933671682308096188),(984,3984965149814021595172),(986,1108016912255041711),(988,1107986125795221654),(990,257522661221262928768196198422),(993,1139548157161939118),(995,8412697201091874013390),(998,1026900988382969956),(1000,954843394345042004),(1001,864771401797632064),(1002,1134987379439861884),(1003,80273342496894),(1004,963850593599782998),(1006,3416421),(1007,2535603289261842429467073706270749),(1008,3481957),(1011,116561924366501),(1013,3481959),(1016,9113718511886962851993),(1018,1026940575633998021),(1020,819735405523927094),(1023,1035908187637710950),(1025,16711999641),(1027,684627416702812184),(1028,810728206269186100),(1029,981897982155816976),(1030,3800484190580992409622),(1033,9335183005420965167254),(1034,24093073512),(1038,107598382910851808959569961),(1039,126034354072493372836585513),(1040,3416445),(1041,1026920232789541001),(1042,9076770979996205965510),(1043,3383679),(1044,1117012568181407864),(1052,92368640614409),(1056,16711868585),(1057,9150409303414520447096),(1059,119860794556553),(1060,12617964789823162097671),(1066,1040432131183337631),(1071,127005338443912),(1072,11437373174605322534943),(1078,106115020087441),(1083,139103791849648),(1088,16980123831),(1089,8560329705973257527462),(1095,92919001432197),(1099,1135006070667681844),(1104,1062977069301235887),(1105,968358042658701342),(1111,31133566511758590756814889),(1115,7261652348774667755353967336112166),(1116,1108012515215138985),(1117,14899937425),(1118,139101979811997),(1120,16980312269),(1121,12101519022650443505689),(1122,16980304085),(1123,12953510045),(1124,31133566403654604560826376),(1125,9335115477817450897565),(1126,972894629648474259),(1132,1544768760739938326),(1145,626466878999079603339101806748),(1151,119989097627488584571437060),(1156,1117020816129425449),(1157,11437553330685045284895),(1163,990910679572619397),(1168,125906229469331),(1174,14429905049),(1179,484579372508127609298420768501293839138852),(1180,13208364209916567281715),(1181,1035926876180766772),(1182,972895730904801415),(1184,10921224649951651635208),(1185,125352781979717),(1186,855784545655709849),(1187,99517749076101),(1189,1116972980930379896),(1191,100617462030469),(1193,125352782274665),(1198,116561924366473),(1204,792726452276879397),(1210,3969701442674456415904330652360672586038820868),(1220,4706083583113257583045430704406660),(1222,122105418945716624359235621),(1228,188023401332823),(1229,139101174423697),(1230,95118830051482),(1231,28412966809682178847457288),(1232,106115020243101),(1233,3383639),(1234,1544791851490902024),(1235,38385424085766964454301704),(1237,1071984270166614182),(1238,1823994134915129350),(1239,8117549264022925361292),(1240,154487222747158),(1241,154487692648470),(1242,3468379716618840883217),(1243,1004414879169675294),(1244,1139540462862532821),(1245,1396149973036736534),(1246,11437373172956055117855),(1247,1540278906014588959),(1248,1067469668241670228),(1249,139104798736604),(1250,106115355779241),(1251,13208364209916567396422),(1252,2810197),(1253,1107994922022486151),(1254,2941271),(1255,3416405),(1256,16577429685),(1257,119860794368133),(1258,8191345248066774188182),(1259,136905774579798),(1260,139103590645948),(1261,9076798003793396162710),(1262,16711876791),(1263,12617949331),(1264,106115624304809),(1265,1139548159443738805),(1266,120960709206169),(1267,16912425025),(1268,9335115478367810846884),(1270,106114684666013),(1271,139102986543292),(1272,2924885),(1273,1071983718196240553),(1274,1540287703248216083),(1275,855784546259771542),(1276,3514709),(1277,9335115471769868869828),(1278,139102986403949),(1279,22885113960),(1281,972895730300870806),(1282,3383655),(1283,2941285),(1284,1139541563179573456),(1285,7969961814377993781383),(1286,1139532766012637389),(1287,860291444891771038),(1288,139104999612573),(1289,12953567401),(1290,1139538263033618601),(1291,968374537145335958),(1292,139100503318685),(1293,689133764974985270),(1294,139101174366365),(1295,11437553318590417354790),(1296,106115489980583),(1297,136904768807128),(1298,1071984268623077543),(1299,83572547723273),(1301,1031427681043259565),(1302,71939646596761015184359593),(1303,1387141674270367780),(1304,12282405028),(1305,16712007911),(1306,1139532214645030940),(1307,1139531116677685405),(1309,1396149973036736550),(1310,1040433780048076967),(1311,16980025501),(1312,3514711),(1313,26296719400041920709574678),(1314,89464348029142593159110694),(1315,122060556402895),(1316,11437553318590417379366),(1318,9335160511064878760114),(1319,130857454403693),(1320,13134536697924198768681),(1322,1026926273861558336),(1323,1044961022799618244),(1325,136904768676053),(1326,1400671166997774358),(1327,3468379729264902455318),(1328,3514697),(1330,122060287893649),(1331,186923755470933),(1332,98966516178969),(1333,12101519014403300991001),(1334,1026919676791791668),(1335,103366375415972),(1337,886458763938104537795170590758),(1338,139102516584605),(1340,75566055071195379098968221),(1341,1139538264443338916),(1344,756695457309204614),(1345,12148162733),(1346,3481929),(1347,1481701871268839432),(1348,1121515068766847129),(1349,139102986444981),(1350,9335097462319832473764),(1351,93695551328666361425813529),(1352,18740379517029239962648584),(1353,126455112474729),(1354,3210048751039303434262),(1355,135804451750101),(1357,11437274089914821238809),(1358,6715326459403781218327),(1359,1396146124611698710),(1360,8560320698775009263749),(1361,10920927384338228887560),(1362,310363441660972703317831638025889200144406),(1363,1107986125592780823),(1364,2941225),(1365,936841641494454414),(1366,990912327162519709),(1367,15975159621249294188566),(1370,1108009767241474203),(1371,10268885001),(1373,1012738319093439244299231444996),(1374,16712007833),(1375,120960776314949),(1376,93696436993080272397582358),(1377,118211795779737),(1379,7221305374369186113955629134807062),(1380,38386604821515515600355359),(1381,130857454641328),(1382,19647073881740212246355976),(1383,38385793097212930845515784),(1384,10920940892388331929625),(1385,7748766872050519959116362566647870),(1386,12618144960200696913945),(1389,16712122597),(1390,2040023),(1391,139100368961693),(1393,12953567407),(1394,7674638264415529607304),(1395,16712122581),(1396,16712122599),(1397,2040039),(1398,1121523316177813670),(1399,963857191877664901),(1400,12617965749),(1401,14430150852),(1402,1108005919353659590),(1403,9150553435095270719608),(1404,869298644079460476),(1406,12953493677),(1407,31435871780660139646042134),(1408,32644834507279762436161544),(1410,16711999704),(1411,1139536064882180124),(1412,2150190453584401461496005454520324),(1413,972877037260972165),(1414,15643410979491829702687),(1417,2924825),(1418,12581165904211053658180),(1419,139104999022653),(1420,1121524412534521910),(1422,14899937487),(1423,118761685909663),(1424,14497276111),(1425,122060489293981),(1426,120411020517533),(1427,107598235332395620796637225),(1428,1135024764445753439),(1430,106115624198311),(1432,1603340298196131925),(1433,71937838568131166416920721),(1434,257522661737870855769774653481),(1435,139102986404021),(1436,12544925484194460246084),(1437,107603732844979536310083652),(1438,9076843046387409543207),(1439,9335047916675275423808),(1441,1108007568553975958),(1442,103366240837765),(1444,139105000005820),(1445,1135023662853726292),(1446,959382732328190084),(1447,9076843046387410083975),(1448,16980123829),(1449,124807187701924),(1450,15235195044),(1451,139101174407337),(1452,129756332302511),(1453,1040457422433992870),(1454,12101532530699741241361),(1455,9335097462319832539309),(1456,100063947726902),(1457,1107991623487602863),(1458,9335115476717939490980),(1459,31435871731106798842986518),(1461,125906229543045),(1463,1040435979809603759),(1464,1040435979809628310),(1465,999899734335545494),(1467,96766755176584),(1468,990895283188768901),(1469,1612345298226176038),(1470,886458763716739087169086742566),(1471,9150233644881339097129),(1472,96766755192972),(1475,139102718173394),(1477,14765719647),(1479,1135011022027219100),(1480,9076870068535266418886),(1481,972894631594369157),(1482,972894631594500229),(1483,1112507869511753861),(1485,25233924137),(1486,9297978755151536250903),(1487,1135032458745126981),(1488,7896021713497137275014),(1489,125355601207437),(1490,864774697043623965),(1491,16712007863),(1493,990910679572594820),(1494,1026919679208005684),(1495,1135032458745421929),(1496,11400574283493642354724),(1499,120960574963781),(1500,767579650548917637118966374425),(1501,860283745827127432),(1502,8412706192894945697949),(1503,8121049153),(1504,16711868629),(1505,1072180899449401205105204060198),(1506,12617998517),(1507,3456759802610970293228846808983953707041439748),(1508,139101979844796),(1509,196269604307029),(1512,36573843430014714292641833),(1513,9187528004530670469273),(1516,139102986404027),(1518,887303695062114436),(1519,10330424396851120906248),(1520,108202698242201285109932073),(1521,108202698242202934377373737),(1522,121510263562405),(1523,981897982156210240),(1524,9335174025162966974676),(1525,11437229051169969717255),(1526,119860593524862),(1529,11437260579116744433689),(1530,125358017388685),(1531,8412706206641659805853),(1532,74357498236005667501957255),(1534,128106796458149),(1536,1531349226088005717),(1539,881489780646695549698407440452),(1541,1603340298196131876),(1542,28412966809700321191993352),(1543,9298127387684947132540),(1544,262471398990104467994314948614),(1545,11437229051170506792998),(1546,13208364209916567396439),(1547,1026940575633997924),(1548,139102986346669),(1549,3088741),(1550,1540282755445891091),(1552,869298644079050780),(1553,139101174423733),(1554,18858582120),(1555,4464580457792821968904),(1556,1396170314471628822),(1558,7121289985950399578142),(1559,13134568226422474448964),(1560,756674014751826021),(1561,1333122667058085893),(1562,13134550210374026240036),(1563,1139531664621740196),(1565,138551351042169),(1567,120960709206212),(1568,881489781753121847771413585988),(1571,108312969494662),(1572,562167573797974272427183335774602568024070),(1574,1044941228167471268),(1575,15385071003414905503812),(1577,106114751381520),(1578,1603340298196131908),(1579,11437229051169768464409),(1580,9076843046387410460847),(1581,981902380337037398),(1584,1265568675265019912),(1586,106115154485405),(1587,89464348038150891455676424),(1588,9335183041156771053688),(1589,106115624304785),(1590,188023401275414),(1591,31133566489222998084861974),(1593,1026939476592181380),(1594,14765719697),(1595,118757523644425),(1596,71939646596776409890603142),(1600,2941239),(1601,995408780232728640),(1603,1878059875465732164),(1604,1337586683192983560),(1606,609136625549358428175966994566),(1607,27716837426),(1608,767589927709886204974876516390),(1609,936844940431990924),(1610,8412665660499171803277),(1611,7895918079571503816727),(1612,7951437456570546440298380358909958),(1613,16712122473),(1614,9076798002144061571143),(1615,130307430326404),(1616,196269000269892),(1617,11437445232199360462895),(1618,12148162597),(1619,206716307021865),(1620,16711868569),(1621,1121524411594997800),(1622,62871669684270893469147278),(1623,16711606441),(1624,16711606425),(1625,139102718173380),(1626,139105000005852),(1627,139103590645979),(1628,16711983287),(1629,8412688174648816631961),(1630,16712122521),(1631,118761685704857),(1632,117661771554950),(1636,13135149190774271000644),(1637,74357129233564152391721113),(1638,126458804101254),(1639,16711983320),(1640,1540282755446136863),(1642,1049447026616762533),(1643,14496768135),(1645,1026920232789540996),(1646,120960977641668),(1647,1044961022799421613),(1648,227055460081686),(1650,1062977070912282788),(1651,16711999717),(1652,37480722203628425615786021),(1653,272378244514564324466885181462),(1654,139104932896988),(1655,12654934865557425012774),(1656,10773348927599706152964),(1657,14765711573),(1658,227054990180374),(1659,9187527981989809660036),(1660,16711852215),(1661,139104060350652),(1662,8228238736214193266828),(1664,1540278906014588953),(1665,118761685459091),(1667,3088695),(1668,9224480049372071608498),(1669,108314513285254),(1670,120960574963865),(1671,16711876777),(1672,8117526774614171492486),(1673,66498779337642041645703302),(1674,136905708183705),(1676,14899970129),(1677,14764728401),(1679,1878068121399910453),(1680,1878068121399894053),(1681,11437553318590417354774),(1682,1139529467276443844),(1683,20871848040),(1686,130307766059224),(1687,544992735825420310),(1688,14899970193),(1690,1040432131183288470),(1691,11437260579116945760281),(1693,136903963312281),(1694,1108010315185176726),(1695,136903493345433),(1696,136905708314840),(1698,1261025489527685137),(1700,11437553313092724842521),(1702,139101174309021),(1703,14496768023),(1704,125906363785385),(1705,1139548159443738781),(1706,4990047236500344320192460119933062),(1708,14497210527),(1710,981901280825409620),(1711,1031427681311695017),(1712,14295441544),(1713,8412706206641659936900),(1714,1040435979809603750),(1715,1031430430090764457),(1716,99135754446456283975704613),(1717,26296571794562482897608708),(1719,136905708339413),(1720,14899847325),(1721,887308094182588581),(1722,584377824689863841435209760933),(1723,71335183677961894706446504),(1725,1040457421293019305),(1726,1842018981268332550),(1727,981897982155882520),(1728,1540282755446136857),(1729,1860038328989442073),(1734,3800484190578979160089),(1736,170980367065110),(1737,3468379733113528819743),(1738,13134550210374361849892),(1739,11437553330685045162015),(1740,3800484194429417340950),(1741,1540281106178498585),(1742,139104999669917),(1744,4990047236500344315675665480597638),(1746,13135149190774271000612),(1747,138003474981060),(1748,14161453220),(1749,16711999703),(1750,100616656593031),(1751,130306356584580),(1752,16712007893),(1753,4464580470438883541014),(1754,118761551691933),(1755,136904768659609),(1756,12953567281),(1757,124809335447748),(1758,10330568530181138620424),(1759,129757941997617),(1760,1121489226148790296),(1761,252559716987521837668862312452),(1762,1121523860765065240),(1763,1540282755445940231),(1764,8412679160296561352741),(1765,71335183682455599869984942),(1767,136904767946806),(1768,136905774579814),(1769,262470492037476332790507159556),(1771,1044931881915957381),(1772,139104060407987),(1773,116558701961241),(1774,120960709165209),(1775,130306893258909),(1777,864795044384989340),(1781,11437373172956055117849),(1782,1540300897387798553),(1783,139101174407344),(1784,10330316306611169271816),(1786,31435871794173688448458793),(1787,89464348038150891925479432),(1789,207264854818903),(1791,9076870068535266394151),(1793,117661570228361),(1794,89464348029142593159110664),(1795,972894630118334617),(1796,9076870068535266394247),(1798,11437445230550093045801),(1801,9076766458802244731033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756114 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a201cc6c70009 0x46c2b9849b156e 0x141a02ac11b0de6 0xd4e1ff84051af6) (w 0x12d652a8387173d 0x25141d6831f04b5 0x1adc29485af03d6 0x2dcc02a878d140a)) (q (w 0x1561a985490236 0xc7c0ab86dd0331 0x15cc2a08b9f0faa 0x55e6d6811b07c2) (w 0xc7c21b822d055d 0xf840ab88931112 0x15ac02a415780da 0x39c09e814102ae))) (q (q (w 0x1b1c25a83e100de 0xf9c00283830a92 0xfa2018c0310236 0x154c01883830d8e) (w 0xb242fb4031800a 0x246c363871c80ab 0x154c018889d0706 0x1b1c38f4031800a)) (q (w 0x384002855310a6 0x107c1c1803100de 0x98a018c06f0062 0x46c46a8b730752) (w 0xe0c474803911a6 0x154c018801d1132 0x7600280030a92 0x24a2018c9a50999)))) (q (q (q (w 0x1b1c61d887f1196 0x3c400e8d2e8073 0x8b6463889282af 0xc2123c685048e) (w 0x1b41238263880a 0x36b40ab813d00a6 0xe0c00e806f01ce 0x21f200ec0050d8e)) (q (w 0xb2450e815781ce 0x1bc00286c7120e 0x761c1801d1236 0x15f4438869b10b9) (w 0x1436382eb01c2 0x10b400e838300de 0x7603782eb003a 0xb72116c8810459))) (q (q (w 0x91e65a85e50c12 0x219a00ec4bb0039 0x246a157c871048e 0x91a16ec9071a9a) (w 0x1dc1168c3b146a 0xf8407386c707ce 0xe0c00289ff097a 0x55a00ec06f003a)) (q (w 0xe0c00e86c705ba 0x23a200ec06f000a 0x1b1c36188d51102 0x14001801d11a6) (w 0x1b7c2298438803b 0x29840d181710842 0xbf40118187102e 0x132c345854f0a96))))) (q (q (q (q (w 0xb4c00286bb060a 0x7433a88190ec6 0x68c25e407780de 0x153c35d868b00ee) (w 0xbf401181870a96 0x20643b18811139e 0x1400e806f0cea 0x28ec04a86c080ef)) (q (w 0xe641ca873e812b 0x162c32381cb012a 0x17fc30489270b0a 0xe63638c3b0072) (w 0xf2439f83350bdd 0x11341bf8399072a 0x1d3c343879d012a 0x4f4029842b08a6))) (q (q (w 0x1b54369872b0072 0xc07481b50976 0x209c3ee86e905a6 0x3c4361881714c2) (w 0x155420284df0a32 0x203c4d184cd1022 0x1dc6978105030e 0x20643b182fd0046)) (q (w 0x7403780050cea 0x156445e8d7e8073 0x15f443886830abe 0x256175885310ba) (w 0x5640abc2c50795 0x151c308817b073a 0x21e40b8c36f02b3 0xe444c88d511d2)))) (q (q (q (w 0x19cc2648555012a 0xbf401181870006 0x1b1c40c87631216 0x13340b980050d86) (w 0x1dc33a880f1346 0xe628c801d00de 0x133401c8c490979 0x203c4e789a300ee)) (q (w 0x19d40c380231022 0x1bc00e82fd05a6 0x2d5c4c54005800a 0x238c36386c31256) (w 0x1447e8003000a 0x1c4a001c005131e 0x203a00ec3bb00a2 0xe61698675191e))) (q (q (w 0x262a028cbbf0009 0x24ac4c786c31102 0xc01c891500a2 0x8cc0a34003800a) (w 0x4a4092894a800b 0x31b44e68b7a8073 0x224406d886e80a3 0x1de4e585ba80df)) (q (w 0x25644a80db10e5 0x6d643a80db10a5 0xb7c54183110f31 0x17a415b8dd6845b) (w 0xc46701823e85bb 0x2a321a9c5e11465 0x4644a5438383aa 0x189c2db43ad8226)))))) (q (q (q (q (q (w 0x10de297882887d3 0x15d42b88d710942 0x12d60298426889b 0x33bc68044bb950a) (w 0x20a43b989ee89bf 0x2aac2af8559012e 0x20a2283cd310956 0x25a402845298abe)) (q (w 0xadc42f8981101a 0x28b466086428aab 0x8cc40689810c4e 0x252c17182f7037e) (w 0xadc2aa806d00d2 0x1556264877306c2 0x20a42f0c55f0e49 0x1ab4358868f0c1e))) (q (q (w 0x28a2f7cc190aaa 0x8cc43b468382be 0xb8c34182f71052 0x4f403680691296) (w 0x1a0e4c98773056e 0x1ac4347860f1051 0x264c2f086830d5a 0xb8411582f28d07)) (q (w 0x28b432185b90aaa 0x26042ef8625142a 0x268c2688c6d07fe 0x20a42508a670f56) (w 0x8ae2f7852d0a7a 0x141e4c985070d05 0xadc341c6290c81 0x2cec342c7730d4e)))) (q (q (q (w 0x14b429e88290942 0x299a343c9930a0e 0x10c4a5428f851e 0x4f4036894a8d37) (w 0x17942ca46f38c72 0x185412d471d8c12 0x1c9e14b819c8e3f 0xfea394ca8d04b5)) (q (w 0x2d4c394472b88ca 0x90414a87731abe 0x13dc6874729847a 0x1cf62f48dce8e63) (w 0x1d1e03680690fa9 0x2ce23a6cdaf0b29 0x17b23b2cb3b13e2 0x109c53385270032))) (q (q (w 0x268c53089f9099a 0x41408687db0fc6 0x15ec202880d0b12 0x32842c4452787ce) (w 0x1ca60ec87288bdb 0x1baa3b3c1eb0479 0x101460a84210c32 0x193c50884768dd7)) (q (w 0xdd4445476d89aa 0x22223bbc0db0eca 0x13523c8c0db147e 0x195426a479f8c9e) (w 0xbda3d1c1d905ee 0x7e43de47c18caa 0x74c12d47cb881a 0x1f3e17a82fb05c2))))) (q (q (q (q (w 0x1fee3b78273079d 0x31b2402c00903d1 0x206e47d893b134a 0x203402881bf0ecd) (w 0x14bc29f80128ecf 0x21d658a84bc906b 0x1c742c981db0e55 0x138c6768adb0ca2)) (q (w 0x22b62f385830d2e 0x23ba45fcc410979 0x20a2467c87b06de 0x272409a48e582b6) (w 0x30a443a490b94ce 0x101c4d2493f8eba 0x26946804945826a 0x25fe630813892d3))) (q (q (w 0x11744c8c1db07f5 0x1aa432b85930b2a 0x2a1421449a58bce 0x2726362892e9353) (w 0x14944488995003a 0x1fac4168ad293d7 0x186c26687bb1482 0x30424f8c40b0a9e)) (q (w 0x25dc2aa81030212 0x22c440986ad196a 0x26544f885071832 0x2244421839f1302) (w 0x27ac4c98a19129e 0x2652084c0030a32 0x27fe00189eb8d8a 0xc4ff8741125d)))) (q (q (q (w 0x15ec1f385ec9403 0x354417b8977037e 0x210c1cf898105be 0x21bc0848003129e) (w 0x4261bd80031232 0x99a514c7311b81 0x264c4a7884313ee 0x21bc084837f1402)) (q (w 0x4260018a291232 0x1c0a133c9eb125d 0xd544584a29845e 0x1ba51cc0f101f2) (w 0xc4c981331432 0x1a1625086849433 0xc48c8a011431 0x1cf250cccaf1403))) (q (q (w 0x11c23b473d8d8a 0x286439e89070266 0x1db448d473d9402 0x4cc500873d195e) (w 0x1a7462741098212 0x1bac2ff88748e7b 0x1eac50283e70af6 0x1bae53387af150a)) (q (w 0x299c4bb85e5067d 0x42c26787b7139e 0x7444ca88b10aa6 0x11c4488525051a) (w 0xc08489ff125e 0x17bc28c822a83a3 0x2ce41b985548457 0x154c26787b7139e))))))) (q (q (q (q (q (q (w 0x2f2a115c22b1162 0x22c428386870a32 0xf9c11580f10216 0xf7a19fc0031326) (w 0x1ca438e806d00d2 0xdce0ec89210bca 0xdcc4bb833f1329 0x20a219fc0031326)) (q (w 0x14d42a08545090e 0xc06d889106ea 0x12e419f886f09f2 0x74400189930992) (w 0x14fc21b41d18212 0x10de15b8642867f 0x25e45cf84b50ecd 0x31b43dd8a85080a))) (q (q (w 0x3fc2f487a30aab 0xd4c36288711306 0x1a742c245ef8e62 0x250c533857b0d0f) (w 0x273c3ee87a312f6 0x265c07f8c6d0f6e 0x1ca633c8dd110e6 0x1ca239ec73d0f6d)) (q (w 0x17be39885ef0bd2 0x120a394c73103a1 0x21444f886eb0f96 0x1db617e802310d2) (w 0x31b43b384bb0f75 0x1db406d888b080a 0x1baa25dc3e70716 0x21a442889f11822)))) (q (q (q (w 0x12ec07f8105021a 0xd4c1c582fd0046 0x13543278a110bd2 0x1db606d88888977) (w 0x284425d892190ce 0x1c7225dc4d50c9e 0x135432884bb03b2 0x4240e885ef0e52)) (q (w 0x21cc508869e8977 0x17bc26a87290c9e 0x12ee25d810903a2 0x11c2f7c0db1115) (w 0x2142394c8691252 0x21c442e8525008e 0x340439e855493ff 0x15ec37589ff01fe))) (q (q (w 0x15561f38729080a 0x249c43380470ed9 0x17a41a987a30aaa 0x12ec0e881090e62) (w 0x11c5ab86e4808f 0x2402023c1d10976 0x1d9a084c003195e 0x23e447d881b00a6)) (q (w 0x15bc32141d194da 0xa8c14d82dd02aa 0x21ec4f683cd049e 0x31b43dd8a8501b6) (w 0x3fc1a988fb1276 0x2af442c810911da 0x1b1447782c90bd2 0x240c48280031202))))) (q (q (q (q (w 0x1cf46364109808e 0x10a216ec57b051e 0x3fc0e844bb80c2 0xd4c3988859115a) (w 0x32bc47685e90972 0x9620e8c0031202 0xfa41ff849b0af2 0x28f431388b90c86)) (q (w 0x17a41b186d90c0a 0x24e418243638cca 0x1efc3dd87630fd6 0x744084455598da) (w 0x14c6de4047808e 0x14b429e801a8213 0x203469087b683a3 0x16222b7c57b18da))) (q (q (w 0xbb63ee879d05da 0x26ac24786050621 0x81c69a829305ca 0xc461ff84cc8527) (w 0x33aa0dbc119036d 0x1bca394c54f0816 0x44c3eb447b88f6 0x2dec4c041138232)) (q (w 0xf6a08cc1eb040e 0xa5410b46f39396 0x49409487d48e7b 0x148428d87008ecf) (w 0x1c062f386768a37 0x264a3b6c2e71295 0x265400188ad8d8a 0x20a249cc003125e)))) (q (q (q (w 0x27542b9815b0942 0x129c41449ab9ae2 0x15c424385591397 0xebc18b49d58aee) (w 0x27fe0738890875f 0x231c4ff4a0180aa 0x190c2508e029433 0x26042ef885f145a)) (q (w 0x20b418586c10b4a 0x1edc52087630f3a 0x93c15184cf0f7e 0x24641da82d30216) (w 0x280445885531432 0xc26489950d02 0xf341bf83cf064a 0xc4c980470592))) (q (q (w 0xcfc209430b9272 0x11342ac855f1052 0x24e63628872889b 0x11a500c6c510b9) (w 0x1cc45008a4b81c2 0x3844394a018616 0x1cc40238a0114a7 0x1b1448e4a018616)) (q (w 0x298e070887094b3 0x2804023830b0e62 0x29c60ad81789403 0x214253bc2a30d7d) (w 0x374433c4a7d8a4a 0x2a666eb81e894ff 0x26a2555c73110cd 0x190c3dd80530936)))))) (q (q (q (q (q (w 0xa6c15189bf047e 0x1544f683cd10a6 0x21a4202857d0592 0x32bc175873110b6) (w 0x280402385e906a6 0x2af4433430b8616 0x11c070830a9353 0x26fe1ad88928617)) (q (w 0x102e206840b1ba5 0x1db6447876d1a69 0x2a5454280330851 0xce09a84070f76) (w 0x11ea447c8d9099d 0x26542a988b10236 0x265223dc5410a92 0x56c17748d98006))) (q (q (w 0x2604414813b10be 0x15bc22787251356 0x152c35a84391162 0x35f446c854f0aa6) (w 0x246424d82d30066 0x150423d85730ae2 0xc2c02380e71122 0xc2a4886f1292)) (q (w 0x14b429e88288277 0x1ad64d588b085df 0x150423d89190216 0x152400180e71122) (w 0xc2c023813b01e2 0x2a5209dc00310de 0x4f2206c1f9081a 0xb4c691411b8236)))) (q (q (q (w 0x54c19b83c091b3 0x6340c480a90a02 0x46c45883910356 0x1c3c03388d91232) (w 0x14c36780070dda 0x299c210842b080e 0x1d8c38d89cf150a 0x1efc3db87bb0f0a)) (q (w 0x252410c8995099e 0x126c07480d50276 0xc2c2a083e70ae6 0x21bc02380e71122) (w 0x98c4c040678006 0x16e2054c0530eda 0x210c26c8dd70c66 0x46e3b685df1196))) (q (q (w 0x101467586b30add 0x46408d89810af6 0x1fac46c89191b5a 0x133c3df87bb0ec6) (w 0x22441858541132a 0x19c001804701ce 0x19e001813b10de 0x4660738d4d1121)) (q (w 0x11c0338337925e 0x4f2033c0030616 0x1eda054cdad0152 0x27c426684390d5e) (w 0x232c4c0857b080a 0x1564414844f0c1e 0x22c46be85e11356 0xb4c085838b021a))))) (q (q (q (q (w 0x25244ca80a91232 0x224418585410276 0x19c07883e701ce 0xcdc001804710de) (w 0x19e001830b008e 0x1ac409dc61104b5 0x2be1c080ae866f 0x113c2f08c691969)) (q (w 0x154c2a588b10872 0x15044ca89490a9e 0x13662a986b48703 0x126c0198d7d0701) (w 0xb4c2a485410ae6 0x22444a4847b1232 0x21bc033897701ce 0xce00180470616))) (q (q (w 0x178465a84a718d1 0xc4bb85730703 0x1b7424b819c88f7 0x18242508a150c76) (w 0x14b429e88290bca 0x26542a988b108f6 0x2464001854912ee 0x26aa0cec0f10006)) (q (w 0x152407388910a82 0x67408588b101e2 0xcc023830b00ce 0x195c38e40338006) (w 0x22442a0819d996a 0x210c0ed800301ce 0x11ee001886f1232 0x150405483e1048d)))) (q (q (q (w 0xc48c80e71122 0x2a6001886f08f6 0x1aa40ce81d50181 0x15044ff40c18c12) (w 0x223c1c5899488f7 0x1a44302450185a6 0x18241c08cb50c8a 0x22c423d86338bca)) (q (w 0xcc05485010216 0xc2c0338977008e 0xad43d340338006 0x11c4ff8a1d06de) (w 0xc1858033125e 0xc185804708f6 0x96a019c04701c2 0x197c172806787d2))) (q (q (w 0x2a633686dd062e 0x216a0a9c153031d 0x1b643d6418f8e62 0x214443486651172) (w 0x14641ff85e9157a 0x290425e84d118da 0x23643ae8761139e 0x384657818f01ce)) (q (w 0x5e41bb818a8a03 0x1a3c0ad86ad0146 0x15042f08d311afe 0x113c1d2885110a6) (w 0x3c40868d7d0872 0x15241bd80e70a02 0x63c2a5854f0aa6 0x11c070830b195e)))))))) (q (q (q (q (q (q (q (w 0x1d8c46c40a38066 0x68c09a810d0f7e 0x153c1bd80d50146 0x384657818f0a96) (w 0x244a051c033008e 0x13dc2ba41359962 0xd8c3478d9c8317 0x18243078aab1afe)) (q (w 0x150446585ff1bbe 0x1694357874e86c7 0x12f42108ad308a6 0x2a143f5882d1492) (w 0x1eec5208763139e 0x27c426687bf0f6e 0x1a5c1b18869080a 0x214c2a085e106f6))) (q (q (w 0x3c408583a510a2 0xb4c051838b111e 0xc2c0198caf031e 0xd8e02380e101ce) (w 0xd8c1f083e7055d 0x39c42885410d2e 0xe2c44780f1074a 0x32bc0c782d30146)) (q (w 0x11c185803301c2 0x273c3ee88be8147 0x15bc3db867f031f 0xabe2bd83e718da) (w 0x1f74176867f117d 0x39c44a42ed939e 0xd8e39888728617 0x3c43c784b50279)))) (q (q (q (w 0x15ec1f382af05da 0x28c1b1413d880a 0x28e02380e10066 0xbb62bd83e705d9) (w 0x11c1b1c2eb0af9 0x12d6398885d1a9a 0x12d2280c9dd1239 0x116225ac04701c2)) (q (w 0x7141f6456f940a 0x1036086840c87db 0xabc32fc0f10749 0x19fe42b8abd1956) (w 0x268c50283ef0999 0xa5c3d343ef8dce 0x1ace1e786af8792 0x21441b7854102b1))) (q (q (w 0x3c407383a510a6 0x19fc0f98a951592 0x56616984b5080a 0x222c1d2c36f1b39) (w 0x39c65e864f0cca 0x19fc57588688cff 0x101c54a415982b2 0x11f4178467f83e2)) (q (w 0x1ba4706839507da 0x11f616987630e76 0x18ac24984970761 0x1ad640189288c57) (w 0x297c23e87bf1331 0x28d427b85710a92 0x3a406a86cf0ed2 0xb4c206869701ce))))) (q (q (q (q (w 0xdec42e86b503e6 0x56625a815911aa 0xdbc2a086af0e25 0x103642d82eb0afa) (w 0x11f62ee85e312e1 0x19a443e841d1b39 0x10340738cbd0c9e 0x32c4483440d82b2)) (q (w 0x564206885d0d5f 0x1f6c39d856e82b3 0x15ec0e385870fca 0x564439440d85a6) (w 0x4f456d897a8adf 0x4f633c85dd130a 0x2a541ce810b1169 0x7cc35582710792))) (q (q (w 0x10141b78a1d05a6 0x37444758895123a 0x39c09e864f0cd2 0x24cc0ac856f096a) (w 0x2d4442c413d82b2 0x9c61f3876482b3 0x15be47c8a6d1669 0x14642b7858309c5)) (q (w 0x1aac35688d111f6 0x1994327869713a2 0x197c02846b5997a 0x138c1e146ed91f2) (w 0x7cc37685e30b06 0xda446888fb11da 0x199433486b506da 0x1a5c0ac8cbd0ca2)))) (q (q (q (w 0x23ba0acc13d096a 0x4f40ac86b58dca 0x5661e981a2827b 0x23ec47681f31b19) (w 0x68c1b482708347 0x29a4271854687a7 0xf4c5a886e58d2e 0x23421e9c0e115d6)) (q (w 0xf4e07083d316a2 0x1c4c32d8b630f4d 0x21ec1b78d9d0a82 0x3841e980db1846) (w 0x4f21e9c13d096a 0xda44e846ed81c2 0x1c3c0d188f88e1f 0x223a389c6690cca))) (q (q (w 0x1b923b2c5530736 0x193c38985830156 0x4f637683d3027a 0x4f4468836905e9) (w 0x12d41e986550dda 0x4f437686b4827b 0x32f4070886a827b 0x36c1218a8a87a7)) (q (w 0x23f2121ccbd10d6 0x4f4495824307a6 0x347c3f485a88487 0xf4e2f985f10bea) (w 0x24541e98b5111f9 0x90c332866912fa 0x326c09ec13d1256 0xf4e1b681e88487)))))) (q (q (q (q (q (w 0x17042e28abd10d1 0x12d61218665027a 0x16541b683691ae5 0x2fa44d445a98b26) (w 0x4f42e084b9096a 0x17ba25ac2430ca2 0x90c332864f074a 0xe9609e85c5096a)) (q (w 0x170425c8be912e1 0x17ce2e686650ca2 0x234225ac0e10969 0x2ae32788df0156) (w 0x2ac5f48b5711f1 0x194409e85c10972 0x4f41d285f3096a 0x17045f440ab8486))) (q (q (w 0x4f425c85c5124e 0x2ac33289290ca2 0x189431d40ab8486 0x22c42f088e4827b) (w 0xe9608587648487 0x35cc1fd836d1791 0x175c2c98595005a 0x246225ac57f0c12)) (q (w 0xcac16245f39102 0x28742a083c902f6 0x39c44885f586de 0x2ac0018b511202) (w 0x1bb616983a48dcb 0x239c2e984b512ed 0x2ac25c82eb0232 0x46605589810dca)))) (q (q (q (w 0xfea025c04b0b75 0x1d960f087139792 0x15fc30485950b26 0x1da62e085d312ee) (w 0x12e43b48b5711cd 0x260408c890106d2 0x1dc208cc6e50156 0x30c44bd47698c4e)) (q (w 0x23e42e888d08edb 0x164c1b487648f4f 0x15fc30484b50b2a 0x1d962e08a9311be) (w 0x18240ed87130b25 0x1d92389c57f0e3a 0x12e42ea85cf051a 0x219c0b284168f5b))) (q (q (w 0x18f45168609090a 0xb243b886270c86 0x13241ae836d147a 0x18f415183cc91cb) (w 0x25c416487710c12 0x173c3b287ad11ca 0x1b942e084b90baa 0x1fac22c41198232)) (q (w 0xb4c0e3875f0e72 0x246437688b08dcb 0x364a3d6c76b0e42 0xe8c45889190aa6) (w 0x2652472c37f073a 0x2cd23d6c0ab0f5a 0x17341f38b370a32 0x14241628dee922b))))) (q (q (q (q (w 0x245648a89771353 0x11c2e2837312ed 0x1eb4480891511ce 0x2ac43789870232) (w 0x26544728ae28f5b 0xdb41b487711202 0xa3d6c0ab0f5a 0x46608c87ad0b92)) (q (w 0x10403847ad81c2 0x2ac3d6890091cb 0x1c4c3b4863c8f5b 0x2eb447d84e30592) (w 0x1d9407085c10d2e 0xc2ea85cf0b92 0x46608c84b90f5a 0x1f745338519180d))) (q (q (w 0xb12389c3e7139e 0x2d4408c47658a12 0x1a3c3128be68233 0x9b45e48b490c7a) (w 0x16541e1859304e6 0x249c49486090afe 0x170410c85d10b96 0x1eb62968b3e8ed3)) (q (w 0x117423288cb11e5 0x1c742c981db07f6 0x24a430484658afe 0x17042e785c9124e) (w 0x24bc001876911aa 0x23ce08c84b90156 0x2ac49785cf0005 0x172449449158232)))) (q (q (q (w 0x23540ec85950afe 0x245449386090baa 0x46449780030b82 0x96a055c8f30156) (w 0x18945f641198c4e 0x1a4462c833691e7 0x245635683378cae 0x105a4d5c2bd15c9)) (q (w 0x17842dc80a90252 0x18f2054c6d90416 0x274631383e9052a 0x2892500c60f17d9) (w 0x96c36e8317053e 0x1b963728e0c944b 0x292642d88690716 0x18ea1f1c5c707c5))) (q (q (w 0x35dc5a44a5f8c52 0x178c304864f0ca2 0x2222558cadb1557 0x1ec2559c88b1bea) (w 0x9623d8c5d3038e 0x96624d85ff07fe 0x2ade0708cb110e5 0x2e209ac13510d1)) (q (w 0x1edc21984cd0aa6 0x101415782ed0f1e 0x3845d385dd026a 0x2e617e85d307ce) (w 0x1a4455ccc5904b5 0x32c42e14ac58cae 0x1a3205ccab70172 0x109c210816f00c6))))))) (q (q (q (q (q (q (w 0x2a2346c405166a 0x2a636c83770c4e 0x36742a2848704d5 0x21cc44a84f70a82) (w 0x28ce5198a4884d7 0x1ab413285190dd5 0x13dc51186770c9e 0x384073826b1466)) (q (w 0x2aca132c0ab0ba6 0x1ac2375c5190a82 0x292427b86eb1a5a 0x2e413582650bba) (w 0x2ac2e980e701c2 0x20cc34b86ca84cb 0x207c3c784331afa 0x8c1f38265066a))) (q (q (w 0xaba135c5d30172 0x1294489822918ee 0x1ba417882d505a6 0x1ec440e83b30fca) (w 0x1bac32786a90bfe 0x28cc27b8a230cee 0x39c07081c70d2e 0x3a406a86db0e6a)) (q (w 0x1e3c2198d7d0f8a 0x174c01183e7103e 0x156442342af8156 0x3c42bb8571027e) (w 0x244c37688d91156 0x292437584f70d1a 0x1f1413582af0bba 0x1e3c2198d7d0f52)))) (q (q (q (w 0x99419a881f0eba 0x174c1f380e101ce 0x2e401180ab0d2e 0x13345838b8a827f) (w 0x38343b08a4101ce 0xe2c23e8265880a 0x25c2135c0ab12f6 0x13dc1358a2304ca)) (q (w 0x25ec070838b10ce 0x2ac05c813f1222 0x150419b8d9c8173 0x216433485dd14d2) (w 0x27f4580413f9962 0x24ec2b7857b0a32 0x174c536813f11f6 0x32c442c806511f2))) (q (q (w 0x15ac09e81d0827f 0xffc4cf413d8d4e 0x16e42a980f90352 0x2a410586271136) (w 0x288c09e8a690db2 0x216405584c90bba 0x7f422d413d9962 0x98c58080fd0a9e)) (q (w 0x24ec40d856f0af6 0x241409f813d11f6 0x23c4658885900ca 0x3f647c85d314da) (w 0x41429187dd12e9 0x1446b587e9021a 0x7cc0e181c916f6 0x68c2b785270af6))))) (q (q (q (q (w 0x3f44768aeb11f6 0x23c447c8a6d0ba6 0x2e634b80b911fa 0x164c2ca8bc90fcd) (w 0x178c3048b490cae 0x2e655880b881fb 0x133424d85490315 0xbb43c787b70842)) (q (w 0x2bac47085c5080a 0x23441f380e110ae 0x4f455888de827b 0x154c18840b98172) (w 0x265445887b70b72 0x2a440f820b0c4e 0x150426483350db2 0x4f63368541122a))) (q (q (w 0x96c246820b0b7d 0x1a3c34885731052 0x184431a862f0cae 0x15042a286b10d5a) (w 0x1004310413f8cda 0x1a242a486c1099a 0xab42528d31070a 0x7fc0318a451096)) (q (w 0x1b6c400872f0502 0x1edc41584331afa 0x9fc4ca87350f1e 0x261c19a86d9103e) (w 0xf9c0e385d31292 0x22442a080d501d2 0x4fc17e80ab01ce 0x22441f385d3027a)))) (q (q (q (w 0x1b0209ec59d01ce 0xc740b786210716 0x1f144008647132a 0x27e46be8a5114ce) (w 0x1d543ab84330fc2 0xbc413f878f1056 0x1a5c19a86d9103e 0xf9c0e385d31292)) (q (w 0x167405580e71122 0x2184121413f85a6 0x17fc40e87e50ec6 0x4fc2a286b102f6) (w 0x174c09e891905a6 0x39c448854107ce 0x346c210413d8156 0x1f8c4d18a61099a))) (q (q (w 0x26042028b270fb6 0x39c4488541027a 0x276209ec5d307ce 0x4fe09e897708f6) (w 0xe042f084711051 0x78c0058029135e 0x32d4347860916ca 0x152426c41a38a82)) (q (w 0x101463684cd01e2 0x1f140b7849e83ff 0x35f403184530f52 0x12f421984270842) (w 0x1edc3dd89cf150a 0x10140d183e103fe 0xf0c2e085d71302 0xddc65a89950cae)))))) (q (q (q (q (q (w 0x252434b816d0a82 0x4fc09e89770c12 0x4f605c890111ce 0x240209fc5d719c9) (w 0x2e605c813d13fe 0xcd42ff8bb105e1 0x5be36d8434827b 0x1ab435886910e3d)) (q (w 0xc941bc41a38db2 0x90e10583ae83ff 0x98e30a83bf1519 0x63a132cd830e05) (w 0x133c44787b70c96 0x15040d1418f87ce 0x7060e082f08347 0x89a121c66d0485))) (q (q (w 0x43433f426b80b2 0xabe0158bdc855b 0x2daa16ac4e90a25 0x171c23442ed85be) (w 0xc763368c588623 0xf4219bc5cb1bed 0x174c593438189ce 0xebe1ea840a870b)) (q (w 0x2fa21d9c10d0f95 0x7dc14243bf8bc6 0xa162e3840c83ef 0x1162149c5df0525) (w 0x13c454b43c3838e 0x30521e8cae70a72 0xf9c457440b8b8a 0x10ce2768256881b)))) (q (q (q (w 0xefe56d8651077d 0x4ea21ac4fd0e9d 0x4ee35686b10d22 0x1a3c07544598db2) (w 0x191222dc6ad0a8a 0x23ea234c9a5056e 0x1ce41e1447b95d6 0x196c18b43c3940a)) (q (w 0x1564294449f8c9e 0x13f60788ce089b3 0x80415b8dd70071 0x1e621aac77306aa) (w 0x266407889810cda 0x189c3b94513899e 0xfec2538bc90c76 0x15fc09f859303c2))) (q (q (w 0x1eaa291c6090bae 0x212a293c7b31786 0x14a624d84ab16ba 0x1a1431284370f9d) (w 0x14f429688290942 0x42c4c088b10a0e 0xf9c2e2822b01e2 0x170434b837312ee)) (q (w 0x96a21bc9870066 0x152c26745078c52 0x1d841a88a41075e 0x171c3de83090eba) (w 0x192c54a435183e6 0x2f121d7c0ff09be 0xf9c3bb44df86c2 0x219a09ac13512e2))))) (q (q (q (q (w 0x4d4028856f8f22 0x1b7442a830f03d6 0x1704078825b15de 0x8b426f8a8303ce) (w 0x19a416f8a31174e 0x30da028c0b90992 0x4d62a08375177a 0x2e409a805108ed)) (q (w 0x13dc3f8867a80a3 0x14642ff893e89bf 0xf9c35686ab0e26 0x190c15e88368c2b) (w 0x20da24ec49b093a 0x25fc28c81b31a62 0x1dcc313849d0eb2 0x153c2a5879b0c2a))) (q (q (w 0xbf4011818f0a92 0x3fc2ee80ab0716 0x1cfa24ec3e7111a 0xc142d881ed05b2) (w 0x19fe3ae87350612 0x1dcc346c6a313a1 0x127432b867f0e26 0x174c1f389450daa)) (q (w 0x3fc032888d1112 0x8c06f80db019e 0x1994055838b05fa 0x37fc181449d8bba) (w 0x18ac43a864b0af2 0x14b429e85ff1afe 0xbf435686ab0a32 0x18ac6bf467f8cca)))) (q (q (q (w 0x301c0f5853d0b6e 0x1ebc32587e10606 0xf9c17e8a670bda 0x79a315c7130eba) (w 0x3064239860f001a 0x18ac28c84830d62 0x196c34782f9037e 0x1c4c3ae867f0cae)) (q (w 0x177433282fd0046 0x219c1f3885110d6 0x26342f6462b826a 0x17b233fc64b05b2) (w 0x16e42bc83ff1ad2 0x19fc18181eb07d2 0x1ecc3d78763150a 0x9fc1f385d314ce))) (q (q (w 0x12ac4d545ed8c4e 0x153c0188053144e 0x1dcc2f684830802 0x3c408686db0c56) (w 0xe2c17e8023076e 0x21ac2ee86650156 0x39443383e70ba6 0x4d424e885101a6)) (q (w 0x2cf4268462b89be 0x1d743db86570612 0x17b230ac7130c2a 0xbf4011890b0db6) (w 0x1a8e02c89448bdb 0x153c0c786570d19 0x1dcc2f686a30906 0x394069862b0c2a))))))))) (q (q (q (q (q (q (q (q (w 0x219c42885d307ce 0x8c2ee849d10d6 0x1994055838b05fa 0x21e22f6c13509be) (w 0x2a9230ac85701b6 0x6d42a9810b093a 0x1854055838b0bda 0x222a24ec13509be)) (q (w 0x3fc446888906a2 0xd4606f80db019e 0x154c0858d911b2d 0x27c4241840c8bdb) (w 0x21a42e383b30c57 0xd44435886710a2 0x2541c58615093a 0x137c02882fd0046))) (q (q (w 0x14605c80ab026a 0xd460f985cd16cd 0x14602884b9077d 0x127647c80e71111) (w 0x9c2346c1350171 0x2e44bb88e70ba6 0x3c4393427180a2 0x1a9c04f818f0c82)) (q (w 0xbbc35285650ad6 0xe2c4bb88e70ba6 0x1a3403782831232 0x1dcc31389950156) (w 0x63e02880b904e2 0x212c3ca81b10bf1 0x6c62b98d310a52 0x212c1ff80630061)))) (q (q (q (w 0x195c15e82950b7e 0x183c35486410c9e 0x14447384d90ad2 0x2dfc0d840318c4e) (w 0x22440c780311a62 0x25dc1f388e70ba6 0x1bc14189190716 0xcd44ca80ab0d1a)) (q (w 0x14405c82710ee6 0x87422a858a8063 0xc1426584270842 0x1d8c54287e1143e) (w 0x1e6c33f87b30f5e 0x153c2a5848304c2 0x9c43b9827f0062 0x2654055838b130e))) (q (q (w 0x246435186db0daa 0x174c1f380b90506 0x3944bb88e700de 0x2524346889101a6) (w 0x18ac4c0403180a2 0x24641c586a30062 0x2e44a489870506 0x174c4ca80ab1122)) (q (w 0x1a3403783e711ce 0x2602018c05112ee 0x273c3ee88bf0af6 0x8b43db864f0cda) (w 0x3c408589190a26 0x154c0d283910e2e 0x174c1f380311162 0x224405c897711ce))))) (q (q (q (q (w 0x265405583b70d1a 0x136458e403180a2 0x34e4ea853d05de 0x246416f88230285) (w 0xe4438b80f10216 0x34c4588553034a 0x224405c89770062 0x2654055868d00de)) (q (w 0x13642b9403180a2 0x38428a890081cb 0x1440a1c86f00de 0x15945b9418f8062) (w 0xbd44098773196a 0xb7c17688431506 0x1d8c3f58b7c8363 0x98210ec7bf0f76))) (q (q (w 0x149c10e89990a96 0xe2c0f989f10766 0x10144ca81b11232 0x14544c088910b9a) (w 0x12e405c852301a6 0xc44738949130e 0x6c60c780510156 0xaa417784a10c81)) (q (w 0xcd440983c1196a 0xbb454182f51086 0x17b2130c60905be 0x1864130891903e6) (w 0x1e143f5882d15a6 0x26643df87bb1482 0x148c4c085cd080a 0x6944ca85530722)))) (q (q (q (w 0x239c25c85151122 0x6c4458818f0062 0xc605580b900a2 0x11c2e185c508f5) (w 0x146070803111fa 0x12e434b84e308d1 0x15f40d185830a82 0x23f402385c100a2)) (q (w 0x35fa028c03101c2 0x195c32e856914f2 0x214c1f486430bc2 0x199458282030c4e) (w 0x1164465860f056e 0x171443988690dda 0x10b442c857d0a82 0x21ac05185c1174e))) (q (q (w 0x2e602880310156 0x219c0d1860908d1 0x21ac05185c10172 0x12e4055854100a2) (w 0xc4398857d0062 0x2e62f7886880a3 0x203405180ff10d5 0x6fc05c856f0b8a)) (q (w 0x195450882f708ee 0x2af433c8ba70c9e 0x1441a987a30156 0x321c3f4418f8062) (w 0x25f44b9840b07ce 0x63c2e080a30be2 0x14405587a306a6 0x18dc2b940518062)))))) (q (q (q (q (q (w 0x81c421811b1bae 0x28e2a088cb0526 0x91c0ce802d1085 0x26042e289770182) (w 0x15042e08dad0146 0xef412a83408147 0x17144c088cb0c22 0x178431c8977082e)) (q (w 0x3062a085c10c66 0x30445886ed1329 0xcc26480a31232 0xc40738891130e) (w 0x240402880e110de 0x30651f80a380a2 0x8ac48c80f1073d 0x26041f38995086e))) (q (q (w 0x25dc4c380330b8a 0x304037803106e6 0x237a018c0510146 0x23aa028c5d50b9e) (w 0xc400180a38baa 0x46e22e83fa8183 0x63e2bf8d75027d 0xc405586c70181)) (q (w 0xc44a980028183 0x68e01880ab0d8e 0xc2e084b908c9 0x30401880ab076e) (w 0x1f5a0d8c1a30c12 0x17244c2422b8252 0x6c4018800304c3 0x2ae01880ab0d8e)))) (q (q (q (w 0x6c63b98bd904b5 0x9c62e785c912e1 0x189c42f8e031459 0x341ef428384aa) (w 0x2d2434280110026 0x1c74296853d0cae 0x2ac0d181d9033a 0x195c35640ab8182)) (q (w 0x23442e988f88183 0x2a60548914833b 0x19b445288850a82 0x22c405488908347) (w 0x6bc0d18d6f0a72 0x1aa2054c66d0352 0x63c4ec42938d1e 0x190a0c7c5d70c12))) (q (q (w 0xaec1e543418c4e 0xa021b9c36f08b2 0x14f46ae41c5838a 0xfcc2cc42818a5a) (w 0x9dc0f4439f8c26 0x96a0f4c2391bae 0x19b46d043b3852e 0x150444243bd840e)) (q (w 0x12ac1a0442d8a72 0x1d0a1a0c4590596 0x1d0a19cc339068e 0xff219dc33b0692) (w 0xb34321434788ba 0x8ec70185b88693 0x15cc39286370c62 0x201420b423b8bbe))))) (q (q (q (q (w 0x15cc37d87250476 0x4c1ec423b8bbe 0x10de1fc83f30022 0x4c22ac3dd0989) (w 0x1196008800d0fea 0x267a234c20b08b1 0x326223dc057080e 0x12bc53c44838da6)) (q (w 0x370a265c5430d1e 0xbf40118219030e 0xe6416980ff060e 0x61e40c87631bd6) (w 0x1dba271c36f0d65 0xdb61b6835d058a 0x154c4cf86270255 0x19422c846901f2))) (q (q (w 0x1324054842d0346 0x3512054c0ab110a 0x177c1a0412b8366 0x19403088eb109e) (w 0xd0607f8a9c8347 0xdec36786f501d9 0x11a66e386d481db 0x144e1cc81ed1475)) (q (w 0x3aa086c10d17d5 0xf646924529894e 0x44006801307ba 0x15dc2438531094e) (w 0x207a2b2c4f30a72 0x2afc40f456b976e 0xe861d183a08adf 0x34606880e30db5)))) (q (q (q (w 0xcea2c5c15b1ab9 0x162c0bd40d181a2 0x10b444285e1117a 0x34619a895b01a2) (w 0x19f219dc2d3059d 0x7cc6d9458b97a6 0x26f22e1c2d30b96 0x17b61cd810b14ba)) (q (w 0x21822fcc2c50799 0x18ae169810b14ba 0xbca2d5c5ab0ce9 0x184425463383a6) (w 0x93c12883b48c6f 0x184413786408c73 0x42c07f88528cff 0x3400884548d0b))) (q (q (w 0x115630984370026 0xb4c1428b17059d 0x38341dc82ce8c27 0xee616987630dd2) (w 0xb446ec813d0d59 0x2a8a09ec317093e 0x1aaa346cb7b1552 0x7a411c8dd707a6)) (q (w 0x150e2a18d5287a7 0x10da351ca870851 0x1a9665a82470d1e 0x267c02d80cd03f5) (w 0x13d42c5405b88f6 0x26146e88ae883f7 0x129c2988bec88f7 0x162e29c8577090e))))))) (q (q (q (q (q (q (w 0x21cc355c0d91129 0x14e427984e30d97 0x21ca2c5c58b120a 0xf8440e46cf8aca) (w 0x1b4e32c85ff098a 0x19643258da50d51 0x1f7429c856b059e 0x1b4c35646d9838e)) (q (w 0x14e436c833519f6 0x36443c46d38fba 0x159429c885709c6 0x204437486d28db3) (w 0x1744375c6751032 0x1bee06c88888deb 0xdbc2b286f510ce 0x2242359c5390d66))) (q (q (w 0x21bc27186f581b2 0x159429c86d90d66 0x268c6f6889a89c7 0x159442c8675101e) (w 0x1acc1b687208d67 0x162c27189010f4e 0x138e249864086db 0x1a0a2c5c4a10e4a)) (q (w 0x12841ae8771058a 0x1a3c262843706bb 0x14e467d86a90cb2 0x28ea1b6c36d0c12) (w 0x1bac4bd46b39a4e 0x1baa36cc76d11d6 0x1bae46a89270ed2 0x3d41b686d90d8e)))) (q (q (q (w 0x132c37a471386da 0x1946de88b109b2 0x15ac279870510de 0x174c25785390a62) (w 0xdb449788e7066a 0x1b4a2b5c60f1202 0x42405a46d38ea6 0xaa4158808b1096)) (q (w 0x6a407c83c1031a 0x39445885530722 0x1c1438a856510de 0xcd429c86d30efa) (w 0x1284497890111ce 0x183c2b588290ba6 0x17aa084c8e706da 0xaa432086450c4e))) (q (q (w 0x15ae47380650452 0x1aa43478829094e 0x12842b547158a72 0x1a440e3825b0e2a) (w 0x21bc39a85390d52 0x24044bb86d30aca 0xddc37a456b91ce 0x24042b2886f0ad6)) (q (w 0x25dc4ca81090ba6 0x2412084c71311ce 0x1bac47743778db2 0x36f21bbc3770d8e) (w 0x394458856b80ca 0x14e4382856510de 0x1b4a36cc4a111ce 0x24bc41486d90ba6))))) (q (q (q (q (w 0xddc473890112ee 0x33ec356860f0d1e 0x42629c836d0212 0xf8421380650d9d) (w 0x19d440b8a61098a 0x2a4c4758985080a 0x14e465a8659031e 0x1b4e2b2885c86ef)) (q (w 0x13141f0842700ca 0x101433a881714c2 0xddc36388d51252 0x32d432c818f1526) (w 0x1bf470643778a72 0xe440d589190782 0xa5c458884b061e 0x3941548295057a))) (q (q (w 0xfcc31484a10c82 0xcd4262825b086e 0x396497890111ce 0x9bc1cf858b1051) (w 0x26544c080e504e6 0x1964348868f06ee 0x63c6ec864f0cae 0x4243048cb513b2)) (q (w 0x2dea072c36d0a72 0x42c697410983e6 0x1784429418f8aa6 0x39429c8a8a852f) (w 0x1b3c36386d2857b 0x19409c436d857a 0x329c40c870b06ef 0x24cc4bd8895035e)))) (q (q (q (w 0xe4653a80ff11d6 0x22d407882431309 0x29ac6de8139080a 0x14e426283e100ca) (w 0x27c2af819e873f 0x22d436e8a01033f 0x1aa41bb80f101f2 0x14e432c84af018e)) (q (w 0x1c2c530839f04aa 0x19d416f8819102e 0x225448e81af0362 0x25ec49988eb0eda) (w 0x14e460c8a750722 0x6b4649883e86ef 0x1942fd81390936 0x14e426283e1055e))) (q (q (w 0x298440c870b10fe 0x2b1a1c8c675102e 0x133c2ff81bf0d76 0x196433086a905ee) (w 0x30640d88a750722 0x1f7440c87630a72 0x19d440789a31022 0x17440c7889f01fe)) (q (w 0x235407289070d8e 0x332435443918d8e 0x19b42df86570af2 0xffc494820b0c4e) (w 0x13141f08a6b080a 0x27c44f439f8a72 0x15242a983ff0932 0x67a268c4cf09a2)))))) (q (q (q (q (q (w 0x3c407c889f0dba 0x2f9c250862909a2 0x12bc06386a90c1e 0xe7c12a85390cb2) (w 0x1f744d18a610722 0x19d4408880f102e 0x235449385d10362 0x29d41b683770d8e)) (q (w 0xaf407285391832 0xb6410d893686db 0x153c2a583c10c96 0x1b9c6c18783060a) (w 0x1c1438187090fba 0x174c03281391522 0xcd41c580ff1292 0x25dc4738919166e))) (q (q (w 0x14e460c81b104fe 0x29d4448886f035e 0x86e4978565132a 0x154c07c89b30ad5) (w 0x174c68c897e86ef 0x1adc4cc439180ca 0x1e344d18a050816 0x90c4c0840514d6)) (q (w 0x22c426c839101e2 0xb7c49781af06ee 0x21bc473897707c2 0xe7e1bb88e68723) (w 0xe412185eb1449 0x1aa4327839f1162 0xe4430784a707ea 0x95453a8891098a)))) (q (q (q (w 0x21bc29c8c190362 0xb7c4978565132a 0x39415e836d0436 0x21bc1bb88b08073) (w 0x215420d4243925e 0x27c0cf84990252 0x132412184d90dba 0xb7c2b2899511ce)) (q (w 0x29d406382bd0436 0x20a431484a104aa 0x12bc32c86a90c1e 0x30641b681b10072) (w 0x162201cc0e50a72 0x174c04fc1c907d6 0x18ec66a82f6818f 0x131421b84a10c52))) (q (q (w 0x376460c81b10cb2 0x14e465a868f0c12 0x4ea01cc0e50072 0x2a9c5bd40e58ee2) (w 0x10144d18a0509a6 0x1814450825a8277 0x182432b86910706 0x150c355419f8bca)) (q (w 0x2fb445e86aa8437 0x1594439821b0d1e 0x7600e86aa8437 0x278c67d868f1401) (w 0x14e410d890506d2 0x90e40a840a8437 0x17042ef897b130a 0x128431486230c86))))) (q (q (q (q (w 0x20c43c3821b08e6 0xb241db86970d9a 0x86e29c80e504fe 0x19c42ef82030b71) (w 0x15e417484170cc6 0xff42c2800b0012 0x1aa42ff84c507c2 0x14e421f868f095e)) (q (w 0x14e423242bd84aa 0x183c253864085d3 0xaf616482bd05d2 0x1a3c354862f03d1) (w 0x102c43441e98a72 0xe545e3818686db 0x31541b68deb019a 0x7340e584c507c2))) (q (q (w 0x1aa419a865905e2 0x7a4174860f19f6 0xaf430c8627053e 0x1d8c37487dd140a) (w 0x19d440c8811101e 0x159416484c905a6 0x8c29c80e504fe 0x6b46a2418785fa)) (q (w 0x63c364889a8397 0xeac1b986fa839b 0x63c0c388671152 0x14e40728565039a) (w 0x21f420e845a830f 0x15941db885b01b2 0x23940aa42bd8a72 0xe8c10089f715de)))) (q (q (q (w 0x93c16483871336 0x61c15e88ec85d3 0x159429c80e505d2 0xa0c13841878992) (w 0x61c26485c1049e 0xe410d853901ca 0x133a0c3c5391516 0x1d8c4d18deb0d76)) (q (w 0xa5c40c880f01fe 0x15940e6818f0cea 0xb2425086430b82 0x73629c80e50c52) (w 0x268c56a85e11139 0x216c4898675101e 0x86c26482e9039a 0x128432185df0b82))) (q (q (w 0xb2429c80e50c52 0xe40c38b570aca 0x7362a985ec830f 0x73445881710de9) (w 0x244c44171880a 0x80c2dc84171c06 0x13240b889810bbe 0x2404072824f0592)) (q (w 0x20a42a4861e8437 0x7a42bd840519d6 0x1864313829f1302 0x3fc4bb82c90436) (w 0x14e407282e91232 0x26542b2886f0992 0x86e318857283d3 0x20a434785430de9)))))))) (q (q (q (q (q (w 0xb240f485c110ee 0x7a6480856510de 0x26542ef81711301 0x7a425086290c86) (w 0x132417489011232 0x3942b2886f0592 0xe40c38b570a72 0x26e4307846482e3)) (q (w 0x129c2b641878a62 0xa5e0308dbc83d3 0x134c0d184051309 0x36407c8dbd112a) (w 0x15242ac81a3916a 0x203c4d188190e16 0xa5c42742bd8cea 0xde40ad8d31116a))) (q (q (w 0x184415e8517064e 0x1a3c25786a90d5a 0x1c2c48289330a72 0x261214bc6751032) (w 0x19042ef86190816 0x1a4430282bd90ee 0x2fb430784a70d52 0x19d44078a05052e)) (q (w 0x1b3c29c897b12a6 0x58c0058d62852f 0x14e4279818682c7 0x15ec6e18306830f) (w 0x13141f085850c96 0x4e406b80cb1092 0x2064385876301fe 0x203c4d188110fba)))) (q (q (q (w 0x253c6b142e98cea 0x17fc174891d06db 0x10fc34784af0d52 0x254413f85390432) (w 0x25ec4a98a75112a 0x183c25382bc86e7 0x203c502837317da 0x61c43981af0cea)) (q (w 0x25ec4998953112a 0x30640d882b714ea 0x21fa14bc2970a72 0x227c06c85590996) (w 0x19b445c42bd831e 0x24a41ff845906e7 0x36456a84d310fe 0x15242ac889f01f2))) (q (q (w 0x227c56a892886ef 0xde4100815b0476 0xddc28b832704b6 0x1ab430882bd120e) (w 0x132434784af0d52 0x19d440789a30a72 0x8ee49385cf11de 0x177c30c840b1251)) (q (w 0x1a4430288770c82 0x2f9c30784a70d52 0x19d44078a050476 0x14e42e7856510ba) (w 0xdb4483423b924e 0xaf649385cf031e 0x253c36e801f0fa5 0x57c3c982e9120e))))) (q (q (q (q (w 0xaf444f85590a2e 0x1a3c25786a90bfe 0x21fc48f8219087e 0x30640d8827f14ea) (w 0x7e49385cf0a72 0x177c30c82431251 0x183c25388770c82 0x21742e7801f17ce)) (q (w 0x6c415b8927030e 0x1b1c29c823b1832 0x157c0d1401f852e 0x1c2c4d187250a92) (w 0x241433a8819101e 0x21cc29c893312a6 0x251c1fe41878aca 0x13cc6868cb30cc2))) (q (q (w 0x2aec40041a38a72 0x27d44e383eb0c46 0x1f744d18a050b0a 0x101433a8811101e) (w 0x254443989850af6 0x17fc2e085df12f6 0xadc31486410c86 0x128423981b104fe)) (q (w 0x14e40c381a31832 0x27cc49441878876 0x227c0c78ad5120e 0x268c2af8493091a) (w 0x21743928675101e 0x173c0c385390aca 0x52c6e9423b924e 0xfac1f28037029e)))) (q (q (q (w 0x1ae42c2818d0312 0x3664675871b0fba 0x3e40d087bf0f6e 0x10142bd855315aa) (w 0x61c363823a806f 0x7a4414401f803e 0x13cc06985310ac6 0x2fd40bc40d38a72)) (q (w 0x12bc2888891098a 0x14e42b180d9087e 0x52e26480d310de 0x3c407f849f1231) (w 0x1014151829f19d6 0x177c4c0862d0af6 0x190432286190b82 0x129c35486910c0a))) (q (w 0x15240a584d90c1e 0x34c43789770a72 0xdcc48c414b8992 0xffc2028d831302) (w 0x1846de899f0e06 0x224422c8d311096 0x6a42a980f901b2 0x29f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,1049457471775875225),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(13,981897982156111924),(14,7121267464100884422681),(15,76472970765295191944274007),(16,106115154387103),(17,1491011),(24,139096274690133),(25,9150346227178059522133),(27,1416244339703584984698826057661507440587546649),(28,1139547059462144087),(35,6235476935654773530676),(37,74357498236005667501695111),(40,125355600846953),(42,106114214781085),(45,1048253454226711510102863118545735276824829974),(51,74357498236005666696560806),(53,118757524643973),(55,1116978479696379989),(59,609136625549358419929361334407),(64,9076798002144061571207),(70,389300641935207681905832873525591345864708),(71,1544803397369626653),(72,138550545686580),(74,85772108546133),(76,932341890560434316),(78,139102718107836),(79,13134550210374361489413),(81,92367433441385),(84,2821360088036385160548224558185391778403942425),(85,16979255381),(86,98964167204916),(87,14905446628856175190060),(88,6494042131301458346120),(92,1035913686403563605),(93,229254953140309),(94,106111328239644),(96,139103456428220),(98,8191327264457945718919),(99,1603336999258103813),(100,968373436022988947),(104,42041135715426851699549518216667971590),(105,76473708639573287309090936),(114,139102986444974),(117,981897982156128310),(118,3099179118368118587396),(119,25389877416327517323706372),(122,105565196853300),(126,1139547610292060348),(132,13208332683068834242601),(134,11437373169107428777991),(135,207264720584789),(137,716156463525953662),(140,131407143190700),(141,116562259910788),(149,1261043631469543441),(154,1139536062198382749),(157,1022612828139940435103916474455),(158,2821379142020798025898426978793814455736508452),(159,129757876101284),(161,9335169519908903911509),(162,38085258972469627871150124),(164,990898033041580186),(165,42041865968847733482665767970468978741),(167,2821381864612648829966363970516228350394228761),(168,9261373529272213880982),(169,389329884951174371177438964367626783047694),(170,54408155911284314405404804),(171,106115624304826),(172,32039855016569794759639046),(174,16712007895),(177,4624934147632914869807479642095771),(178,8560081976655523029127),(180,1040435979809603753),(183,2150098845719558045365482201071620),(184,9335169519363242336343),(185,4464580491881843449881),(186,118761551708365),(190,923346238124040346),(191,544759510679549850211432243333),(197,136904097530009),(199,4686017987457581506591),(200,12953452607),(201,4464580488032411901977),(206,1026919682362122292),(207,1139548709803647145),(209,76472970765301789819740313),(216,1139531664151920812),(218,711654513232748574),(219,9297875169613139968124),(220,8781695141208258961583),(221,12953452605),(222,118758598451333),(224,11363464594523139973161),(226,49187399129987718660791845226631184389),(229,1261023840260243473),(230,4685864846376405737503),(231,129757942775889),(232,1139532215585505332),(238,99517413433477),(251,108210298305266000844955695),(253,1121513417351692441),(254,1842018981268103174),(255,7084410015749225414812),(265,130857722839185),(269,131407546138844),(270,103669226418631032005124134),(271,106115624247453),(273,38387195256937462955900969),(277,6752224486341374673022),(278,135252212621462),(279,227056064061462),(290,1135026966690889852),(291,1139536614571671721),(293,8412584595705879134365),(294,1035947774888738918),(297,10920940892388331913241),(299,118761685508249),(300,71636566447463096424087620),(301,12483674284),(304,126452293902441),(305,9335097462319832858797),(306,1265563178176536601),(307,136352327770232),(309,10920940892388331929607),(312,126459139006569),(320,1139532215988371540),(321,70126220897294127646212265),(322,3984960646211910934569),(324,129757876101316),(326,12953551017),(327,3800484193329906098198),(329,139104060408027),(342,391843407506776071),(343,108313439338637),(345,11216408561937858002960),(351,106115489931423),(353,106115355779217),(354,12953534641),(359,11363649245956354228265),(362,999917329071923353),(366,309516445693139239664316088342),(374,125906363785349),(375,1139547059999326328),(383,574468258824014910867908100249),(389,85770363379765),(390,104465886920854),(392,13134545706772720951337),(394,1107989974220185750),(396,7121258456901495808087),(397,981897982155915292),(398,1044962122311065775),(399,125907236135081),(400,1697904892972556313),(401,126035017979635242799349786),(407,13245217146973293191193),(408,1044928033423761544),(411,89464975227449398050234376),(412,14905446628856040898589),(413,11363649245956488470569),(415,1117014217448464504),(416,819741999438700567),(419,125358352932996),(420,1071984268623224977),(423,1576329145188196382),(424,3800421126440300650518),(425,16711999657),(426,5132063718108029397041607838261368),(427,103374078517964623246032903),(429,106115557081245),(430,1139540461989929149),(433,85772108210229),(440,103915996954781),(445,548888),(448,9187514498681872752846),(450,13134545706773861802025),(452,981897982156013608),(454,98967322140813),(455,1004414879170551860),(462,106115691282591),(464,1040437629076996246),(465,106115691372716),(466,572004985123258399),(470,9150301217023463555192),(471,31435871731111196889497625),(472,67102467358087024028598414),(473,105015844151468),(476,130870020457462092513321001),(477,106115490046121),(478,70126220951341721758015622),(479,139104932896980),(481,1052373858783932617113202999337),(488,16980582613),(489,5132068669869625429635903767519398),(491,869294245160394853),(492,108311694327940),(493,109411205955716),(494,116008275722372),(495,124804368744580),(497,13134568225872583925796),(500,9076843046387410395302),(502,421971238626495623837783361260723659489286),(503,8376949634513990102791236048298025),(504,11953940565911115702276),(509,116561924366468),(517,1612349146651205719),(518,3800484193329906098217),(519,12027736550504854511622),(521,14765719757),(523,117661570228358),(524,126457663250566),(527,819738700769837109),(534,139103052660764),(535,1040457421158785193),(536,119688268305299409180672066),(537,14429708441),(538,307041169782294347504327082012),(539,1031444175731146949),(540,15053020595190753755202),(542,112709740839044),(544,118758464233607),(545,113809252466820),(547,139102651064516),(548,120406322233476),(549,126457663250575),(550,1117011465515278456),(552,92367366332456),(554,76473302878761509206008014),(555,12953313341),(556,139102986289309),(564,983027757818548724375283187716),(566,869296994207998111),(571,819740904289640502),(572,13208337187768711651407),(573,16711139430),(574,136904834859108),(575,108202919607636518030991401),(577,402911604467305548626650698080924291088388),(579,14765719759),(580,1062977070844739758),(581,196269738541143),(590,1026919681556774997),(594,14905446628855839596585),(602,76473081517828224966885544),(603,1531292599561445461),(605,12101532530699875328017),(613,9335052420825128099997),(618,16712122537),(620,1117015316825890936),(622,67103352950438941372235908),(623,1121521663688900761),(625,1062972121566273712),(638,227059285344343),(639,1107986125795090582),(640,136903694204982),(641,13134550211474074664996),(642,544992735691186244),(643,131405532577964),(644,139103590383803),(645,138555311235258),(649,11437553313092724973609),(650,139103590326429),(653,2535563671855448907461402672087084),(657,1139537714687410357),(659,103064763508823717417771046),(660,981899631557787702),(664,139102919524565),(666,139102919237789),(673,1139548158973976733),(674,139101979771037),(675,139104060186781),(682,33249297426088228427325462),(690,16980287641),(695,8458309563629885174702225714749481),(702,98966516727893),(704,15436906723),(724,626468995062080380993931813032),(725,36574064795469738422878230),(728,89464348029149190027550728),(732,1071984270166769830),(734,67102725657544451289243783),(737,4464575966839457521686),(759,1035913683047981081),(761,1139547058119573558),(762,16980123805),(763,106114684543133),(764,12953567418),(765,12101532530699741241369),(766,17613609726801645310645872814238875652),(768,114852565098902885036040252),(771,1639378441399271468),(777,762647537981720837778584281129),(778,756690509506453544),(779,1135037413527748780),(783,14899970253),(784,1648378493358686254),(785,1648386740299874350),(789,28412966809700322802835487),(790,131407076245678),(793,846776247694762153),(795,1116971880478351369),(796,105015575683230),(806,118761551667396),(815,16711360535),(831,1139541561568633005),(833,1062963875161702575),(834,711652309847171095),(835,107599010100150317097918532),(837,1396163717401862163),(838,31133566489221897969254408),(842,421967749342159461738282148311800177803268),(845,9150337241971252297848),(847,85770363379737),(849,31435023104301719850500104),(850,9335083946572275892393),(853,85770363117593),(855,1121501870599700534),(857,4464580474287509905446),(858,1139547607807819828),(862,1031427681043259561),(863,9298230997419579277484),(868,139101174309023),(869,85772108546101),(872,11437553313091718209561),(874,1787965337157812228),(875,122060086575261),(877,1823994134176776196),(878,105015642783903),(879,1842008532686258180),(880,959366236768223379),(881,19932323944),(882,3800484176835083935785),(883,3383607),(884,3547445),(886,572004985123282975),(887,106115557138606),(888,98964502913049),(889,9076694401208206639236),(890,1116978477548347417),(891,869298094457847977),(892,76170776059751847261405308),(896,1121531562515169449),(900,3514649),(901,3547417),(903,139104798384309),(904,9298230997419579539660),(908,3514655),(909,3547423),(912,12953551007),(913,3252517),(914,14899970255),(916,314470019275912684101796749334),(917,121510263562372),(918,3252519),(920,16711491737),(923,10957658747848140128288),(924,3481897),(925,3547433),(926,1035927981732978822),(927,1783483730447679532),(928,12953510069),(929,1819512527466643500),(930,105015844151461),(931,9297920205609078169724),(932,32038895664264827462058000),(934,70126147164364328347664516),(937,3416373),(940,3837377681477190942728),(941,2548009),(945,3547447),(946,1139536612759666865),(947,9297983259302731743356),(949,12953551031),(951,106114684649631),(952,139101174472878),(953,139100905971886),(954,311992928795602618697247981598),(956,4464580466589988864008),(959,9076816018191838306482),(971,1139514621720789020),(972,1107991073731813526),(973,14610298737421724516418),(974,229256362475570),(975,16846364841),(976,106115624247441),(977,136904567070889),(978,106115490046097),(982,1139532215585603648),(986,1108016912255041711),(988,1107986125795221654),(992,16577372324),(993,1139548157161939118),(995,8412697201091874013390),(998,1026900988382969956),(999,103366241140905),(1000,954843394345042004),(1001,864771401797632064),(1002,1134987379439861884),(1003,80273342496894),(1004,963850593599782998),(1006,3416421),(1007,2535603289261842429467073706270749),(1011,116561924366501),(1013,3481959),(1018,1026940575633998021),(1020,819735405523927094),(1021,106114684592287),(1023,1035908187637710950),(1025,16711999641),(1027,684627416702812184),(1028,810728206269186100),(1029,981897982155816976),(1030,3800484190580992409622),(1038,107598382910851808959569961),(1039,126034354072493372836585513),(1040,3416445),(1041,1026920232789541001),(1042,9076770979996205965510),(1043,3383679),(1044,1117012568181407864),(1050,121509860581523),(1052,92368640614409),(1056,16711868585),(1057,9150409303414520447096),(1059,119860794556553),(1060,12617964789823162097671),(1066,1040432131183337631),(1078,106115020087441),(1083,139103791849648),(1088,16980123831),(1089,8560329705973257527462),(1099,1135006070667681844),(1105,968358042658701342),(1110,1135043454063018049),(1115,7261652348774667755353967336112166),(1117,14899937425),(1118,139101979811997),(1120,16980312269),(1121,12101519022650443505689),(1122,16980304085),(1123,12953510045),(1124,31133566403654604560826376),(1126,972894629648474259),(1127,9334903780586948034588),(1132,11437553318590417379350),(1145,1076487319165960318),(1151,119989097627488584571437060),(1156,1117020816129425449),(1163,990910679572619397),(1168,1026906487148806229),(1174,14429905049),(1180,83571272851480),(1181,1035926876180766772),(1182,972895730904801415),(1184,10921224649951651635208),(1185,125352781979717),(1189,1116972980930379896),(1191,100617462030469),(1193,125352782274665),(1198,116561924366473),(1204,31435281358738545006813192),(1215,31435023095294520595759112),(1224,8449563661043385049253),(1228,188023401332823),(1230,95118830051482),(1231,28412966809682178847457288),(1232,106115020243101),(1233,3383639),(1235,38385424085766964454301704),(1236,1139536612759666869),(1238,1823994134915129350),(1240,154487222747158),(1242,3468379716618840883217),(1243,1004414879169675294),(1244,1139540462862532821),(1245,1396149973036736534),(1246,11437373172956055117855),(1247,9298028311793223303196),(1248,1067469668241670228),(1249,139104798736604),(1250,106115355779241),(1251,13208364209916567396422),(1252,1116998269227999352),(1253,1117012568382750840),(1254,2941271),(1255,3416405),(1257,119860794368133),(1258,1117013668363755640),(1259,136905774579798),(1260,139103590645948),(1261,9076798003793396162710),(1262,16711876791),(1263,12617949331),(1264,106115624304809),(1265,1139548159443738805),(1266,120960709206169),(1267,16912425025),(1268,9335115478367810846884),(1269,136347831435329),(1270,106114684666013),(1271,139102986543292),(1274,1540287703248216083),(1277,9335115471769868869828),(1279,1116978477548609589),(1280,1139541012484046974),(1281,972895730300870806),(1282,3383655),(1283,2941285),(1284,1139541563179573456),(1285,7969961814377993781383),(1286,1139532766012637389),(1287,860291444891771038),(1288,139104999612573),(1289,12953567401),(1290,1139538263033618601),(1291,968374537145335958),(1292,9150454355901387808821),(1293,689133764974985270),(1294,139101174366365),(1296,106115489980583),(1300,154488296628246),(1301,1031427681043259565),(1302,71939646596761015184359593),(1303,1387141674270367780),(1304,12282405028),(1306,1139532214645030940),(1307,1139531116677685405),(1308,42041865872276319979451679392716234775),(1310,1040433780048076967),(1311,16980025501),(1312,3514711),(1313,26296719400041920709574678),(1315,122060556402895),(1317,6235476935654773530649),(1318,9335160511064878760114),(1319,130857454403693),(1321,83571340124213),(1322,1026926273861558336),(1323,1044961022799618244),(1324,100063947268150),(1325,136904768676053),(1327,1062977069368598703),(1328,3514697),(1329,1134990677303271477),(1330,122060287893649),(1331,186923755470933),(1332,98966516178969),(1334,1026919676791791668),(1335,103366375415972),(1336,990912325216346252),(1337,886458763938104537795170590758),(1338,139102516584605),(1339,76170886951897569451958444),(1341,1139538264443338916),(1342,5756068766866458976280),(1343,136904767946854),(1344,756695457309204614),(1345,12148162733),(1346,3481929),(1348,1121515068766847129),(1351,93695551328666361425813529),(1352,18740379517029239962648584),(1353,126455112474729),(1354,3210048751039303434262),(1356,574473093641755076055350427813),(1357,11437274089914821238809),(1359,1396146124611698710),(1360,8560320698775009263749),(1363,1107986125592780823),(1365,9335174033409303806120),(1366,990912327162519709),(1367,15975159621249294188566),(1370,1108009767241474203),(1372,74357498236005666696650924),(1374,16712007833),(1376,93696436993080272397582358),(1377,118211795779737),(1378,76473819464163364680687788),(1380,38386604821515515600355359),(1381,130857454641328),(1382,19647073881740212246355976),(1383,38385793097212930845515784),(1384,10920940892388331929625),(1385,7748766872050519959116362566647870),(1386,12618144960200696913945),(1389,16712122597),(1390,2040023),(1391,139100368961693),(1395,16712122581),(1397,2040039),(1398,1121523316177813670),(1399,963857191877664901),(1400,12617965749),(1401,14430150852),(1402,1108005919353659590),(1403,9150553435095270719608),(1404,869298644079460476),(1406,12953493677),(1407,31435871780660139646042134),(1408,32644834507279762436161544),(1410,16711999704),(1412,2150190453584401461496005454520324),(1413,972877037260972165),(1414,15643410979491829702687),(1417,2924825),(1420,1121524412534521910),(1422,14899937487),(1423,118761685909663),(1424,14497276111),(1425,122060489293981),(1426,120411020517533),(1428,1135024764445753439),(1430,106115624198311),(1432,1603340298196131925),(1433,71937838568131166416920721),(1441,1108007568553975958),(1442,103366240837765),(1444,139105000005820),(1445,1135023662853726292),(1446,959382732328190084),(1447,9076843046387410083975),(1448,16980123829),(1449,124807187701924),(1450,15235195044),(1451,139101174407337),(1452,129756332302511),(1453,1040457422433992870),(1454,12101532530699741241361),(1455,9335097462319832539309),(1456,100063947726902),(1458,9335115476717939490980),(1461,125906229543045),(1463,1040435979809603759),(1464,1040435979809628310),(1467,96766755176584),(1468,990895283188768901),(1469,1612345298226176038),(1472,96766755192972),(1475,139102718173394),(1479,1135011022027219100),(1480,9076870068535266418886),(1481,972894631594369157),(1482,972894631594500229),(1483,1112507869511753861),(1485,25233924137),(1486,9297978755151536250903),(1487,1135032458745126981),(1488,7896021713497137275014),(1489,125355601207437),(1490,864774697043623965),(1491,16712007863),(1493,990910679572594820),(1494,1026919679208005684),(1495,1135032458745421929),(1500,767579650548917637118966374425),(1501,860283745827127432),(1504,16711868629),(1507,3456759802610970293228846808983953707041439748),(1512,36573843430014714292641833),(1519,10330424396851120906248),(1520,108202698242201285109932073),(1521,108202698242202934377373737),(1522,121510263562405),(1523,981897982156210240),(1526,119860593524862),(1529,11437260579116744433689),(1531,8412706206641659805853),(1532,74357498236005667501957255),(1534,128106796458149),(1536,1531349226088005717),(1541,1603340298196131876),(1542,28412966809700321191993352),(1543,9298127387684947132540),(1545,11437229051170506792998),(1547,1026940575633997924),(1548,139102986346669),(1549,3088741),(1550,1540282755445891091),(1552,869298644079050780),(1554,18858582120),(1555,4464580457792821968904),(1558,7121289985950399578142),(1559,13134568226422474448964),(1561,1333122667058085893),(1562,13134550210374026240036),(1565,138551351042169),(1567,120960709206212),(1571,108312969494662),(1574,1044941228167471268),(1577,106114751381520),(1579,11437229051169768464409),(1581,981902380337037398),(1586,106115154485405),(1587,89464348038150891455676424),(1589,106115624304785),(1590,188023401275414),(1591,31133566489222998084861974),(1593,1026939476592181380),(1594,14765719697),(1596,71939646596776409890603142),(1600,2941239),(1601,995408780232728640),(1604,1337586683192983560),(1606,609136625549358428175966994566),(1608,767589927709886204974876516390),(1609,936844940431990924),(1610,8412665660499171803277),(1611,7895918079571503816727),(1614,9076798002144061571143),(1615,130307430326404),(1617,11437445232199360462895),(1618,12148162597),(1619,206716307021865),(1620,16711868569),(1622,62871669684270893469147278),(1623,16711606441),(1624,16711606425),(1625,139102718173380),(1626,139105000005852),(1627,139103590645979),(1628,16711983287),(1629,8412688174648816631961),(1630,16712122521),(1631,118761685704857),(1637,74357129233564152391721113),(1638,126458804101254),(1639,16711983320),(1640,1540282755446136863),(1643,14496768135),(1645,1026920232789540996),(1646,120960977641668),(1647,1044961022799421613),(1648,227055460081686),(1651,16711999717),(1652,37480722203628425615786021),(1653,272378244514564324466885181462),(1654,139104932896988),(1656,10773348927599706152964),(1657,14765711573),(1658,227054990180374),(1659,9187527981989809660036),(1660,16711852215),(1661,139104060350652),(1662,8228238736214193266828),(1664,1540278906014588953),(1665,118761685459091),(1667,3088695),(1668,9224480049372071608498),(1669,108314513285254),(1670,120960574963865),(1671,16711876777),(1672,8117526774614171492486),(1673,66498779337642041645703302),(1674,136905708183705),(1676,14899970129),(1677,14764728401),(1679,1878068121399910453),(1683,20871848040),(1687,544992735825420310),(1688,14899970193),(1691,11437260579116945760281),(1693,136903963312281),(1694,1108010315185176726),(1695,136903493345433),(1696,136905708314840),(1700,11437553313092724842521),(1703,14496768023),(1704,125906363785385),(1705,1139548159443738781),(1706,4990047236500344320192460119933062),(1708,14497210527),(1710,981901280825409620),(1712,14295441544),(1714,1040435979809603750),(1715,1031430430090764457),(1717,26296571794562482897608708),(1719,136905708339413),(1720,14899847325),(1721,887308094182588581),(1727,981897982155882520),(1728,1540282755446136857),(1729,1860038328989442073),(1738,13134550210374361849892),(1739,11437553330685045162015),(1740,3800484194429417340950),(1741,1540281106178498585),(1742,139104999669917),(1747,138003474981060),(1748,14161453220),(1749,16711999703),(1752,16712007893),(1754,118761551691933),(1755,136904768659609),(1756,12953567281),(1757,124809335447748),(1758,10330568530181138620424),(1759,129757941997617),(1761,252559716987521837668862312452),(1762,1121523860765065240),(1764,8412679160296561352741),(1765,71335183682455599869984942),(1768,136905774579814),(1772,139104060407987),(1773,116558701961241),(1774,120960709165209),(1777,864795044384989340),(1781,11437373172956055117849),(1782,1540300897387798553),(1784,10330316306611169271816),(1789,207264854818903),(1794,89464348029142593159110664),(1795,972894630118334617),(1796,9076870068535266394247),(1798,11437445230550093045801),(1801,9076766458802244731033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756114 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab4193861106f1 0x1a3c25785170d52 0x177c31641798a72 0x1a4412d8a150cfe) (w 0x129c67d86a91bc6 0x14e40bc88290c1e 0x132c6b8882882f3 0x52c0a788b102f2)) (q (w 0x265449785391202 0x52e26480d310de 0x1014675861b006d 0x17042ef89810af6) (w 0x3e444889871292 0x5e62028cea829f 0x189c4c0857b0b8a 0x17fc0a786430c32))) (q (q (w 0x1a3c29886a90ad2 0x25dc458856301f2 0x1324069886f132a 0x30640d882b714ea) (w 0x14e40b8801f0296 0x24620a7c5490072 0x101467580ff1472 0x177c30c89810af6)) (q (w 0x21dc67d86410b82 0x53c26c860f094e 0x34c43789770a92 0x30640d882b70992) (w 0x14e40b8801f0296 0x58c28b414f8072 0x58e414868f095e 0x18644c0857b02f1)))) (q (q (q (w 0x21dc32085c10bbe 0x3e40b1860f094e 0x29d44bb88b10aa6 0x30640d882b704aa) (w 0x3fc35141638a72 0x212c1aa80611232 0x5e624d84ab0c6a 0xffc2028a2d1301)) (q (w 0x17141418980830f 0x15cc31a818702f2 0x30640d882550992 0x1a3c35486ad0436) (w 0x29d444881af0a72 0x5e430f882882f3 0x21bc0a5814f02c6 0x14e4264899501a6))) (q (q (w 0xe400f892f12ee 0x18ac02d40d382e2 0x177c4c084051b32 0x116413f82b70c86) (w 0x3e40d480d91122 0x124c458856510de 0x14e410c85490abe 0x128449789771292)) (q (w 0x34c29c87251202 0x16e01c8171003e 0x25242af80371161 0x21bc4488473130e) (w 0xde2ef89810b82 0x1c920a5c9b10271 0x19042ff8995006e 0x6c415b86290c86))))) (q (q (q (q (w 0x16c53a8c190346 0xe400f89770a72 0x34c250843b02e2 0x32d40cf86a4803f) (w 0xe429c801f006f 0x7cc20283ae803f 0x16e27984868073 0x36f2069c6530989)) (q (w 0x4220a7cd830e06 0x134a0b1c3b90fde 0x1fac202840b0d6e 0x5c63b08a410ebe) (w 0x27ea0bcc7eb1619 0x61e29c843708aa 0x184a00fc3d1003d 0x23d408487ef0dd2))) (q (q (w 0x1994387890d12b2 0x257c4ab864f0cd2 0x62600f80ab11b6 0xb4c178810d01a1) (w 0x2ac49a81c70a26 0x3445a888f481a3 0x1d8c46d818f114a 0x173c33a88190dd2)) (q (w 0x2ac4ab895f12c6 0x220448640d1803e 0x7c05580d1021b 0x67e363896281a3) (w 0x257c06881a39246 0x2292068c01f0156 0x248c0c781e98d92 0x2ac00f89630d8e)))) (q (q (q (w 0x129c6ae421b8b9e 0x1b1c44089228477 0x7c10d890d12c6 0x255c4af80d10156) (w 0x2562068c0ab003e 0x218c01c821b95d6 0x32f400f80ab0ba6 0x236c33989570312)) (q (w 0x86a0c4c01f0156 0x2ac49188db02c6 0x137c4314243803e 0x23d446d85d30072) (w 0x7c4ab81890486 0x154c0a741898156 0x268c1ff8d008487 0x4e40f587030b72))) (q (q (w 0x6c214bc0ff1522 0x62410d41b19832 0x62600f80ab01a2 0xa7e055801f021a) (w 0x1a8a15ec5531819 0x33f2174c99f1a36 0x6cc4228d3100f2 0x49409487d105d2)) (q (w 0x229436e813d01e2 0x15ec34681eb057a 0x71c33485d3080a 0x10b422c824f12c6) (w 0x236c03280d9110a 0x32c4431829f1246 0x7c4ab8189121a 0x2a203cc0d10156)))))) (q (q (q (q (q (w 0x258c03c89590bba 0x248c46d80d90ce6 0x24346588863053e 0x2ac00f80d10312) (w 0x1ee4078814a80f3 0x256457884050ee6 0x28fc44281af15d6 0xa7c491807911ea)) (q (w 0x32c4334886300ca 0x7c46d8189121a 0xf4a03cc0d10156 0x17a416484d50c9e) (w 0x248c0b888d88153 0x255c63781eb0152 0x32bc48682d305d6 0x258c10d801f0156))) (q (q (w 0x1cc4486886301fe 0x2a6055801f195e 0x26d402983311089 0x6bc2aa86b7133e) (w 0x22145ab89230716 0x3fc1d78a1103d6 0x243443189630c9e 0x17a4657873109aa)) (q (w 0xd4c4ac84050b8a 0x2a447a801f0156 0x1e4055801f12ae 0x173401c407981a2) (w 0x3461df895e8153 0x17545cd83ef101d 0xda44d4413d880a 0x258c46d813d11ea)))) (q (q (q (w 0x4f600f80ab00f2 0x4320a5c5230969 0x1e40a58959027a 0x68c055801f12be) (w 0x4f6055801f12be 0x33b407e835d0501 0x7c05580790c12 0xaf44524171827a)) (q (w 0x13dc431819b00ca 0x2aac0ff83270cee 0x25643b9825b080a 0x189414c84970926) (w 0x1284322863b04de 0x3f42a0828112c6 0x1e430485e319da 0x5c4491813d11b6))) (q (q (w 0x357207ec01f0156 0x191425082810526 0x18242f282c910ee 0x7c07e80790156) (w 0x34400f80ab0346 0x7e00f80ab00f2 0x1e605982791959 0x32d44ec86570b51)) (q (w 0x26c65640d18c12 0x4f61ea84cc81fb 0x11a20b8c797119d 0x602081c4cf0206) (w 0x23fa0c4cbf7192a 0x23cc321419b820a 0x8ae092822a83ff 0x2362149c5c911f5))))) (q (q (q (q (w 0x26b419c429981fe 0xde29c8036853f 0x281467a83010b5d 0x3e40d0813885d3) (w 0x95612a81b08603 0x302a193c6251721 0x171c0e389c7140e 0x7b42fe43318be2)) (q (w 0x10c428f80ec8673 0x3b61bd86d50f36 0x16dc2da804f0421 0xd562a98cd0809f) (w 0x1c843b783590589 0x174c343435d95fa 0x1a821b6c3e714ce 0x1bbc29282bb149e))) (q (q (w 0x175c17a8891066a 0x192c1b689771342 0xe944c0890105a2 0xe6c34083510dda) (w 0x264c08586c5125e 0x20843ee89cf0062 0x24021b9c3550f6e 0x26040ec859f1a3e)) (q (w 0x12841418c4d0d7e 0x18f432183b504f6 0xf341e785c1064a 0xdcc47382c90066) (w 0x24bc41686c10c32 0xd5436287b71482 0x261c458839b0aa6 0x264c48c86810992)))) (q (q (q (w 0xa6c59640318062 0xa6e29685708067 0x25521b9c6c712dd 0x7c4924377803e) (w 0x1ab41b781a286f3 0xde20d1c68f0a5a 0x7c272854306e6 0x68e14d868f0346)) (q (w 0x221c43280d911ed 0xe1e00f81a30707 0x278c1bc801f06e5 0xdce296868f070e) (w 0x248c4f180d911e9 0x13944318885033e 0x14b434781a306e6 0x13b41bb419f8536))) (q (q (w 0x67e14d819f09e6 0x68e47a80ab11ed 0x30ba1b9c55b0e49 0x15742b9437987ce) (w 0x52e0a58a92870f 0x259202fc05f1be1 0xe4646e896b0ba2 0xe7e62d80ab1ab9)) (q (w 0x16fa1d5c073028d 0xee633584db0cba 0x4841d58b210019 0x14b429e84ed0282) (w 0x121400884188757 0x20641cd8aae87a7 0x2e6c16988a303e6 0x2fb41c4824d01d6))))))) (q (q (q (q (q (q (w 0x14f417781d1001a 0x37721f7c0f10a5a 0x15c42ab84870476 0x2d9424e423b89da) (w 0xc6c167846108ba 0xbc407381bf10f2 0xff619a836f05a6 0x18245ae83e7182d)) (q (w 0x1ac404e83891016 0x205c3748a6107fa 0x126c24386751032 0x2740a58050813b) (w 0x121c6ee8ca91396 0x8ec27685710aae 0x377424388810a52 0x27627685710aae))) (q (q (w 0x2740a5c4a70035 0x37742b884870aae 0x12a41d5c4ed0756 0x155c2438ddd0036) (w 0x2721fec4ed0ae2 0x12e427683fd18ea 0x136c33583ee813b 0x4c1ed83dd09ba)) (q (w 0x128c2b389d30022 0xfbe296853d09da 0x15d42ad80e70635 0x14b42a0853d09da) (w 0x22041f783aa8637 0xfbe04e84b91952 0x15d418d855b03a1 0x276276809d07de)))) (q (q (q (w 0xa042ad8a650755 0xa0604e84ed0a72 0x8ea18dc3d9088d 0x27604e82810aca) (w 0x27211dc55b14c9 0x129c6ee409d96a2 0x2e1c07387d08503 0x45c1ee80151012)) (q (w 0x2d5c276814119ae 0x6f404e82b5143a 0xa6a00ac09d09da 0x1dc4146429b8aae) (w 0x54200ac09d002a 0x6409c409d8c9e 0x54624583788033 0x5d20e0c34b0381))) (q (q (w 0x2d5455043ab8cc2 0x1b1c3eb43ef83c2 0x243c055890c87fb 0x10762ac819e8837) (w 0x8a222acd3d169d 0x116e15880630e6e 0x16c4167809f1611 0x15ec39987510fb6)) (q (w 0x28a409c44618b8a 0x11a61ad83c888cb 0x221406c874111e9 0x11ce4638cb110c6) (w 0x10e4245c54b1331 0x102c1f286df0c36 0x2814188809f13ea 0x1cd439987dd1346))))) (q (q (q (q (w 0x5ba188c57b0ba6 0x268c167816f93ea 0x1f943ed8b090dd2 0x174c58083e307d6) (w 0x7d40e384050af6 0xf8e032868d03de 0x2904230809f02dd 0x1fa43f68a050fba)) (q (w 0x17fc32086190816 0xac442284ab07c6 0xc442d882290552 0x71c34681f503de) (w 0x174c032895b126a 0x7743e8409f8af6 0xc4c36e8129024a 0x28c2092c2df061e))) (q (q (w 0x218c0328225037e 0x19a409281eb1962 0x7ac5bd87ef0e76 0x4962e98669024a) (w 0x4a609c80f109fd 0x281409d86b70815 0x22140d781290e06 0x27c47a82df024a)) (q (w 0x11cc49182bd114a 0x1945758959080a 0x32c443189570cd2 0x32bc46d409f92c6) (w 0x11746e5409f813e 0x1bbc3e741258876 0x23440ce85fa8253 0x23da09dc8f514da)))) (q (q (q (w 0x3204084416f803e 0x7be304813e83bb 0x138215ec53b0301 0x19bc09182d5199a) (w 0x108216ac4e9095a 0x19d2188c4790806 0x121420c43e38b96 0x1d441e1875487d7)) (q (w 0x14ec26343c385a6 0x108622f85708817 0x3c4325855d116d 0x1186295857088bb) (w 0x14ec67944738aae 0x13b408e8a0288f3 0x33c06f86da893b 0x12d627384c2893f))) (q (q (w 0x132e1e48745079d 0x202205c4f30815 0x155c04044d18ab6 0x136e00f89928103) (w 0x137608a811f0fb1 0x8c3458deb01dd 0x2ff426140ef85fa 0x12a45f644df82ea)) (q (w 0x177432144e18946 0x144e644822889cf 0x261228fc411064d 0x19dc2e08b050072) (w 0x9b413b84888073 0x178c52d4489849e 0x14a60548dd08a47 0x137c256803912dd)))))) (q (q (q (q (q (w 0x14a629489d68073 0x14a427880391add 0x21cc278850111d6 0x14060f98a9e8073) (w 0x2652263c02d098d 0x194c26f40398072 0x13d468a8db709bf 0x7cc2028a948a63)) (q (w 0x265429880388aab 0x14c608981408073 0x14c62988025028d 0x12d22b4c4f11a1d) (w 0x15a44ca44b5895a 0x319a01cc9630072 0x38344c2456b80ca 0x12e0258c8c8adb))) (q (q (w 0x161633584111049 0x2fb22c4c5370825 0x258c590858908e6 0x167e4f389328b17) (w 0x162e4b184e50b15 0x78a05fc0bf02ed 0x14340b541778dee 0x9d44ce80bf0302)) (q (w 0x2254115817704a2 0xaf205fc90501b2 0x36444a80bf0052 0x126c2fd40bf920a) (w 0x1e241a786d707e2 0x160c36a86df0f92 0x7447581e506ae 0x225416b84cf0a92)))) (q (q (q (w 0x268c53080d905e2 0x203c40b873b0dd2 0x6fc4a886751032 0xcd448280f112de) (w 0xe43a080bf04e6 0x2bbc0c1801712c6 0x28a00ec1330b16 0x4cc577801d0042)) (q (w 0x78a00ec0390b16 0x9cc1d1801d1426 0x764b18741017e 0xb4429d80d3062d) (w 0x364178889503d6 0x206439d86e9044a 0x35cc03285d51736 0x9cc1d18a1311d6))) (q (q (w 0x8648281bf066a 0xe3406c82bd1129 0x1d0401083bb120a 0x7601c8963003a) (w 0x1d8c18282d105e9 0x254c07f86751032 0x25bc01c89e106fe 0x76400e891d0b16)) (q (w 0x2fe2e086be8043 0x10e43248c350c01 0x208401a86df060a 0x35c06587630fba) (w 0x204419085510a9a 0x19d46978c271032 0xa8c45a81a1017e 0x25444c7837f073a))))) (q (q (q (q (w 0xcd44bd80ff132e 0x2fe2408622806b 0xd9c44a80350799 0x74c01086ef056a) (w 0x7c00e891d03b2 0x6fc01c858b12de 0xd625884c28043 0x190c56584ab010d)) (q (w 0x5ec195825b0c4e 0x225429d83cb0302 0x190a069c335069a 0xbc31380d798f2) (w 0x37444a8dc306b6 0x7ac4a880d9019a 0xc1c1bf82870796 0x28bc3a886e71bd6))) (q (q (w 0x9842e4857f01a6 0xb4c07f801f132e 0x8640df82c90b82 0x24144a981d503b6) (w 0x309c0c284d281a7 0x2f1c6e18849007a 0x3741a5833d0eea 0xc1c5178287019a)) (q (w 0x1d8c37489a31bd6 0x34c33a8819101e 0x864010890505a6 0x265c0df8951131e) (w 0x3fc1db8963003e 0x7448e858b12de 0xcf419c40218072 0x28bc0e080cd01ba)))) (q (q (q (w 0xb4c3b186e9060e 0x33440c8b9a819b 0x6fc4a8898f120a 0x23ac07f801f132e) (w 0x34e2958cdc819b 0x6220b5cb9b11d5 0x72c44a83670a76 0x2a0401f8b8082ef)) (q (w 0x5dc4278b771746 0x17ea0bbc1331746 0x175c1f08591039e 0x34c25581fe830b) (w 0xa2430585d7109e 0x22541b382bc81a7 0x34c05381cb010e 0x7840c282890c16))) (q (q (w 0x2614154817703be 0x3fc0df80a904a6 0x206439d870b11d6 0x3340b5881714c2) (w 0x2474010896f0146 0xe42c58963003a 0x862ea8252803b 0x25bc00f801d0b3d)) (q (w 0xaba00ec0390b16 0x7c4f340a784ea 0xe601c858b12de 0x26f2066ca1b0281) (w 0x28bc3a886e70322 0x130429d8895069a 0x4c425888cd120a 0x6fc6b08cd70462)))))))) (q (q (q (q (q (q (q (w 0x22d44b7801f132e 0x6f406682fd0a62 0x258c279814109e6 0x21cc01c89330b16) (w 0xae407e40cd803a 0x14ac0398bed09c2 0xd9c0128bab0a6e 0x358466b82730dde)) (q (w 0x13cc06689051c0e 0x21cc01c893312c6 0xbf41da40d3803a 0x5041e281131436) (w 0x93c128826d04e6 0x3f617584f303c6 0x34c07e80251ac1 0x21cc01c8933019a))) (q (q (w 0xa2200ec963003a 0x276a01cc1ef1322 0xb2411c40cd8aae 0x3f629984c081a7) (w 0x44e16983c3059d 0x2d320b5c9dd1235 0x335c0a384c1004e 0x19120bbc53b0816)) (q (w 0x19320c2c60b0bca 0x14ac00d418987e6 0x62c2b884a1039f 0x79627b8589071e) (w 0x15c42bb84a7136d 0x23e40ce875883ff 0x14640f288f5199e 0x126c27b818303fe)))) (q (q (q (w 0x2344255883b00c6 0x103447d419d8e62 0x333c40188f90457 0x14640ce8b1f11ee) (w 0x7940ff88d111ea 0x6760c184f70e62 0x2af20f2c6c51209 0xa9405241ff8bc6)) (q (w 0x94619283b4814b 0x365a115c5dd0455 0x23b448281f303ba 0x23ec65488f713ba) (w 0x7fc47c84f71006 0x67444d873111a2 0x776151825a833b 0x15ec2e6832f0b59))) (q (q (w 0x744209801a84a7 0x52a0e8c29b1642 0x2b740d1414b8942 0x23d20d1c9030972) (w 0x68e48181a307a2 0x52a136c1a1134d 0xa1e2b885770aae 0x3502152c1a117bd)) (q (w 0x23b215ec4eb0cce 0x149411542d7918e 0x231c573887b11ea 0x23e405488ed0cd2) (w 0x68c2f485e311a2 0x23dc47d819d10b2 0xbc0ac422b95ba 0x108c03884fb05b6))))) (q (q (q (q (w 0x126c255814b1592 0x190c02985a30c36 0xa8c0ed81550d82 0x3134019839b0aa6) (w 0x27b444d83cd049e 0xb2406d887b00aa 0x290447c8a85105a 0x11c68085c50f76)) (q (w 0x19f447684f111ea 0x23ec47e8ba71276 0x67442c81a30d02 0xbe1158add11ee) (w 0x2a4023cba711d9 0x23dc115802f11a2 0x23ec0ce885915ba 0x190c13d81dc805f))) (q (q (w 0x225a0aac3250c8a 0x16240e741db82de 0x73e27282871642 0xf2a0eec75b0da1) (w 0xb6419c422b86b6 0x1c8415d835a850f 0x17dc43d42f18bee 0x23d40ce885901b6)) (q (w 0xbc33285dd1ade 0x4ea183c901120a 0x16dc24d857f06a6 0x1b040f5861909ce) (w 0x20b416b839b0da2 0x1eec5208763150a 0x3e443d84cf0f7e 0x1a04183889b01b6)))) (q (q (q (w 0x35bc47a819d10b2 0xbc33281a30bba 0x6a09dc901120a 0xd6c39043078c4a) (w 0x1c2c02f889b0afa 0x23d407f84cf0f7e 0xbc33285dd1ade 0x2164166883b0576)) (q (w 0x4ec16488d1033a 0x177402389051202 0x11e4828901005e 0x24044828dab005d) (w 0x14bc18387108277 0x126c2b9857d1ae2 0x23e42e985490eb2 0x7f2183c85900ca))) (q (q (w 0x10e416b8969080e 0xc1c292852110f6 0x23f447885d300ca 0x152c42c81a30d2e) (w 0x29b447c819d0a9e 0x23d409d88f7008e 0xbc33285dd1ade 0x29a216bc901120a)) (q (w 0x216416b88d100aa 0x11c2a9889b033a 0x35bc47a813b11ee 0x241401786650bba) (w 0xbc3328adb1202 0x1d92017c901120a 0x147a023c2bb0ee2 0x182c144413b8cd6)))))) (q (q (q (q (q (w 0x29216bc437033b 0x19bc66540a5892e 0x13bc08e89da860f 0x155c1c0432f8cce) (w 0x2b4480434b888a 0xae404b8078815b 0x4ee2eb813a812f 0x19bc17381270625)) (q (w 0x84e166821285cf 0x6e2ab855b0035 0xeca189c53314e1 0x221a137c32504de) (w 0x20ea1a7c86501b2 0x1ec23843538396 0xa8c18b407b87ea 0x6e6336820b0372))) (q (q (w 0xd5e16f832505e9 0xd5e1ab80c316e1 0xd5c331832915e1 0xd5e16f857f0cda) (w 0x15fc1058cdf04b5 0x9ec17c438186ae 0x19c0efc1df0b2a 0x15fc33683570702)) (q (w 0x30ec4cb406785be 0xd5e361896e85f3 0x2b14356872b0b25 0x1340dc87730c12) (w 0xb7c336820f1106 0x164a0dcc57f16be 0x2dac0dc860907b2 0x6e603382df0afe)))) (q (q (q (w 0x1f5a1c0c6c312c5 0x15fc0ef438d8d86 0x83c03b41df85be 0x1de16f857f0cda) (w 0x2e9c1c7c6c31295 0x1dc3eb83b38faa 0xb7c5b581b900ce 0x10dc52b801080ef)) (q (w 0xc5c1968663095e 0xb7c2d98417009a 0x15fc18e8cdf04b6 0x136312866d00ee) (w 0x78400e838f0fa9 0x2a841ec41b9841e 0x2e9c0dc43178b2e 0x83c18b84b90c12))) (q (q (w 0x15fc033804d0b76 0x311c2c9866d00ee 0x1342dd820f062e 0x19b403b80670afe) (w 0xf6c0f08316809b 0x15fc2db85b5041e 0x134336807700ce 0x19b420a8bf8809b)) (q (w 0xfdc312800c80ef 0x18241d941b987b2 0x164c0f0843d11e6 0x96c3bf81b90b2e) (w 0x16ec2da820b03be 0x1dc03382df0cda 0x2ae20dcc57f009a 0x165c1fb800d0efe))))) (q (q (q (q (w 0x19b40ef83db03c2 0x15fc03b806705be 0x13602681b90822 0x132033c4b31499) (w 0x1bbc515404d8bae 0x2ac43240778746 0x2ac46e41b990c6 0x2ac4b541df91b6)) (q (w 0x14dc1c4420b92be 0x2f940f7420f8a56 0x3ba18bc6090512 0xc841848019007a) (w 0x2064385876301fe 0x3be0fe878a8033 0xc7629585371051 0xcba190c12309b9))) (q (q (w 0xd94319432d8ac2 0xe3e2a08d30865f 0x202193c5d7064d 0xe9c03b40818966) (w 0x556137815480ef 0x1ca208fc11f1415 0x193c56243b38c36 0x49623381248777)) (q (w 0x15aa01cc6090071 0x93c14143c38b9a 0x40e09e81028507 0xc7a09ec5c91305) (w 0x240a17fc1d505fe 0x34a18fc87101c2 0x337c0ec8d67147a 0x30ec2cf43c58afe)))) (q (q (q (w 0x21c4361887287e3 0x102e35d8d82880f 0x13a0b4c3a302d1 0x13e31f85b7052a) (w 0x1262069c1d901a5 0x7643a642958942 0xc7a211c57f085e 0x1b0c61d82c902ca)) (q (w 0x2421182090156 0x10be25c80030b82 0x167c164816514a5 0x10bc00185c10156) (w 0x12e421180910412 0x2400185c10156 0x8262ea88e882cb 0xc05581650d86))) (q (q (w 0x28e00181650146 0x5965d786c312a5 0x28e00180ab0146 0x59605581650005) (w 0x175447583c50de1 0x2ac4f386c31266 0x108e0b280030b82 0x129c14182ff04b5)) (q (w 0xf340aa83250942 0x175447582c9079e 0x279c361893310e6 0x12e426484230b82) (w 0xa0e0b280ab0006 0x1dbc0aa84a705fd 0x38443882bf079a 0xb2448186ed1166))))))) (q (q (q (q (q (q (w 0xef448d8c3b078a 0x15fc14189970412 0x12e426480a302ca 0x28e00185c10156) (w 0x59613086c30279 0x28e00180ab0146 0x255a028c2c900a1 0x7f2130c9650156)) (q (w 0x7f2141c13901f6 0xc3a02bc28300ae 0x3c03a42838746 0x28c492400f8016) (w 0x88203ac92f1246 0x46c02742219826 0x15fc33581e103b2 0x13e2eb8289027e))) (q (q (w 0x46e2ae8421163d 0x259a15fc4ed0281 0x129c12642ff803e 0xa6c2a08577090e) (w 0xf1617f84eb077b 0x24a2210c55b148d 0x26142a2836f0d8e 0xef61de82fe8847)) (q (w 0x150425387250499 0x14d407088fa885f 0x13b44348573085e 0xef417f84e512b2) (w 0x108c12643bd8a82 0x26041de855b0aae 0x224a17fc2ff078a 0x28c4b643bd803e)))) (q (q (q (w 0x13cc27683c592c2 0x10be2ac84608847 0x22ca230c4a10489 0xa646a4896d0aba) (w 0x29042a48d808533 0x2c144c144678ec2 0x240c2338298892f 0x1cc4474429990e2)) (q (w 0x15c422f857488cf 0x25e43d1831e88bf 0x260c52589610b8a 0x2584233887115d6) (w 0x15a44b688e91316 0xc7e474884111d2 0x53a233c0611099 0xd4424b414f80ca))) (q (q (w 0xe2c18f8d4f06a3 0x3812269c4f7132e 0x324c1b844dd8ba6 0x12a403e853f0302) (w 0x6bc122884d1126 0x4e42ac855f0366 0x360c0a787031166 0x21c414c80ff00ca)) (q (w 0xc7c2a4899709a6 0x299c06d8434829f 0xa664a6898b12f2 0x15c20d7c1af1125) (w 0x2a424b44358a76 0x134c43844e1863e 0x8341d844d389c2 0x32340258aed0126))))) (q (q (q (q (w 0x34040d983ff109a 0xbf43848a410272 0x15fc33280ff076e 0xfa42de404b8bb2) (w 0x2bb42db848f082e 0x12c3b0830903d6 0xbf4264857f0bb2 0x199407f838b076e)) (q (w 0x3652025c2431166 0x16c40e187350fba 0xc2432582d90672 0xa62049c5d3060a) (w 0x299c46184cf08a6 0x1d844e78a851482 0x1004049875d0ebe 0x174c4b480df019e))) (q (q (w 0x260c0258979173e 0x258407f80a900ca 0x134c27b84f110e2 0x8644a6898b0716) (w 0x265c025c14f063e 0x2c7c24282448127 0x13dc24e832d0236 0x53e2538460819f)) (q (w 0x18c667875912f1 0x90e24d831f109a 0x21b414cc0e71205 0x19f449885c10486) (w 0x33c4b689970096 0x10bc4b08b231126 0x53c2ac85710a32 0x53e27b816b09ee)))) (q (q (q (w 0x224c29b829912c1 0x15642af82450a7e 0x13dc0a785770316 0x12c1ae8930829f) (w 0x246c067896d132e 0x224a067c14f1962 0xd420a7c53f01ce 0x22cc48d8b9d0736)) (q (w 0xc7c56e896d1962 0x33e27b80cf132e 0x1624590834b0489 0x12c4b684f1160a) (w 0x2c7c459404b932e 0x7cc2fd8acf0936 0xaf44c185c1173e 0xc7c0328b0502ba))) (q (q (w 0x265c27580cf10e2 0x12c4b0809312da 0x3be077840e8097 0x25b2025ca610095) (w 0x22ca0c5c0931b56 0x2a3c184830308ba 0x62c4c181f30b9a 0xe2c02587610fda)) (q (w 0x24c4b684eb132e 0x12e0678871063e 0x21c40548add12d9 0x125c049c31f019e) (w 0x224c610824a8317 0x3840d18ce701b6 0x260c0c584f112c2 0x86402589310126)))))) (q (q (q (q (q (w 0x12e0678871063e 0x4bc40688551305 0x30841b8879901e2 0x224c0df800b0012) (w 0x36c5188cdb05ea 0xb7c4b6866910e2 0xc7c10c89790346 0x13c44b084eb019e)) (q (w 0x22ca005c04b1236 0x21c407880f909fe 0x213459988b28127 0xaa415881eb1b7a) (w 0x8a411289310f6a 0x224c0df8c2106e2 0x1ccc06d8a3105ea 0x24c63689a30e06))) (q (q (w 0x2c02689830b9a 0x246c33481a305be 0x21c418f80650096 0x2584275896d019e) (w 0x13c44b080e109e2 0x5aa005c0cf10e2 0x36d2005c00b0096 0x14bc28b404b8956)) (q (w 0x1aec4cb409382b6 0x4be1cd88b2819f 0xf320adc5e501a5 0x19a44c982f9058e) (w 0x340c1e2416b861e 0x62e2118747119a 0x8a600580a31325 0x8a44b0818b1ac1)))) (q (q (q (w 0x5020c5c00b1326 0x12415342438846 0x1262eb820d0b72 0x90c106c1fb1325) (w 0x92e0c5822912c2 0x10dc251809b0165 0xd415c82af0a56 0x2c2c3ea80731756)) (q (w 0x13240c18ba11046 0x2be466b818b0496 0x8a44b08e0706ca 0x19845854035828e) (w 0x22cc0db809b9726 0x8a44b08147006a 0x258410684230496 0x258201ac18b0452))) (q (q (w 0x264a0dbc22903f6 0x62e0c581b713ce 0x45e09081170fa9 0x6de257852b1a19) (w 0xd601a818b1261 0x27944b684f302ee 0x45c01a896c8317 0x13cc0a081470136)) (q (w 0x1d1a01ac18b0a76 0x8a44b681471a06 0x25b4276803512c2 0x62e01a89610452) (w 0x285a090c121057d 0x70c6ca41fb85be 0xb645b5833912f2 0xc24168864b05b6))))) (q (q (q (q (w 0x20443b187dd060a 0xe6c00b86751032 0x90c45980f1022e 0x25344c58c3b06ba) (w 0xd44b0822912da 0x265c0c5820911d2 0x45c496891a822f 0xd44b0822912da)) (q (w 0x45c6548992822f 0xd44b0822912da 0x45e3628924806b 0x38447b821907ad) (w 0x83649280db110e 0x221a121c6c512dd 0x90c4b680db026a 0x160c07088f70432))) (q (q (w 0x11bc30b4135841a 0x7940d1420d84fa 0xbe339802f11de 0x220404840ad815a) (w 0x2b4477802f1202 0x5bc27681d08123 0x5be0218216815b 0x3d601780f51201)) (q (w 0x1864109835310f5 0x240c360860f117a 0x3dc5f986c30c92 0x157400d889b0736) (w 0x1c2c41385730a92 0x19d440c880f0ec6 0x241404888ed01ea 0x24140ed802f1202)))) (q (q (q (w 0x76a00dc02f1202 0x24601789010aae 0x67c3478cb514d9 0x10ac44b802f1202) (w 0x24433a881714c2 0x12ac0a5883b00c2 0xbc480801b0936 0x129c0c2401b920a)) (q (w 0x24040ed89048123 0xe444b414b805e 0xb24048814b039e 0xa4c5d685d511a2) (w 0x2414017890101ea 0x1504534401b8036 0x241444b88f50036 0x225a048c02f1202))) (q (q (w 0x241400d80910a72 0x225a00dc02f1202 0x24140178901015a 0x309a00dc01b10b2) (w 0x360a017c061034e 0x20643b1880f1582 0x1244225409181fe 0x3d63498332815b)) (q (w 0x2eec05a84630111 0x1bbc1b2826f0542 0x1cc41ab896a8113 0x8820a5cb51006a) (w 0x6160f687630e76 0xf8a0cfc6ef0035 0x32da0d1ca8f1a0e 0x15944aa41cf8a5a))))))))) (q (q (q (q (q (q (q (q (w 0x221c175838301ce 0x259a0edc36f03a3 0xc5c1bf85d517a2 0x11c4ec8cfb0796) (w 0x76c440890f0c12 0x7b66d3854283cb 0xf840f683e712a9 0x15042a385ff103a)) (q (w 0x329c40887dd03a2 0x23740f289650722 0x7460ed828d0ce6 0x7440edcb510035) (w 0x1b1c361892512da 0x14f462d41d192de 0x306c1bc41e58a5a 0xda400d41ed8cea))) (q (q (w 0x4d609a8954842f 0x7ac6c180cf0611 0x20643b1880f01fe 0x19d40c5887102b6) (w 0x10c37c40cf803e 0x17041f780d30482 0x7646b389c5019e 0x354448d40cf803e)) (q (w 0xa9a067c01f019e 0xb240c68af90116 0x186435c871b13c2 0x6b456a8ceb0f7e) (w 0x1d9c42688b31652 0xe8c186816b01e2 0x319419783bd132e 0x21c426482df129e)))) (q (q (q (w 0x15ec202813d0316 0x7c4c180cf12f2 0x22c0c9891a8117 0x21c44c1813d080a) (w 0x34a045c01f0316 0x2ebc33a40d38bb6 0x34e069808a827b 0x5a20adc2030251)) (q (w 0x34ba0b4c2df065e 0x56c0698baf0632 0x21c40b4891b01fe 0x265a069c01f006a) (w 0x2ebc09e85ab0122 0x21c407f81eb1306 0x34c045801f006a 0x8040944091819e))) (q (q (w 0x34c04580911236 0x1bbc578408b803e 0x8bc40740919236 0x246c18680f10cea) (w 0xe9c5b789830066 0x246c16f82090122 0x33e00589928123 0xb457940918122)) (q (w 0x25b416f8c0f05ee 0x2444b6866f045a 0xa404440919236 0x4e442680531776) (w 0x2be41b38c2500be 0x21c461081a101ee 0x2a0c1ce88b3006a 0x24447482f505ee))))) (q (q (q (q (w 0x15745a140898412 0x3c407f88b312da 0xd4438830517e6 0x19541688d2706fe) (w 0x22604882090112 0x34213855b1939 0x1304261852b07c2 0x21c403284e50756)) (q (w 0x34e3308655006a 0x224c3d081cb1099 0x4a601a88710a76 0xc0442680971165) (w 0x17ec03281cb0936 0x344c1f08c2115f2 0x21c409484c51a22 0xfd42624129806a))) (q (q (w 0x25b407f81290a6e 0x298440c870b01a6 0xb8c3ea8675102e 0x34e01a88710cc2) (w 0xd44388db90041 0x25e465388190e76 0x34c17b81bf16d6 0x4f637183c28253)) (q (w 0xd64335850b1a11 0x1e84426415b85ea 0x308401a8871035a 0x56c4b680ff184e) (w 0x12c4032813d1306 0x21c409487d519b6 0xbd417b81bf006a 0x244104808901a6)))) (q (q (q (w 0x36fc4bf412991d2 0xb0c058415b8a26 0x6b40d0884d1166 0x19ac6aa84368163) (w 0x1b844b688b302be 0x56c07880ff01ee 0x29c09e89830162 0xf842c8858f0b1a)) (q (w 0x1f5425884c5001e 0xd443882fd16d6 0x6fc1b383591842 0x34c17a8af905ee) (w 0x23a404882090112 0x3fc4b6400f8252 0xb40588c3f184e 0x3c4118cdb1746))) (q (q (w 0x308417b803510e2 0x34c17a8af906b2 0x23a404882090112 0xd443880650252) (w 0x1344008400f91d2 0x329409e40a78102 0x23a432a866b1306 0x824048803510e2)) (q (w 0x2c40ba80a68163 0x3e256800f09ca 0x309c0d0835d1165 0xd4438806501fe) (w 0x3c4b6820911d2 0xb840ab400f8122 0x2240078c2105ea 0x15fc2eb8cde801f)))))) (q (q (q (q (q (w 0x246166884c8113 0xc8a053c4e508e5 0x2c634482d9072a 0xa1a069c5331559) (w 0x6ec089412985b6 0x258209ec2230552 0x259a0abc96d0452 0x4dc112415b95d6)) (q (w 0x3ec3b1873b07da 0x170c40c839501e6 0x3ce0f986750d66 0x185a049c5590125) (w 0x28c1c040fb88d6 0x5a60ab813783a2 0x5ae4b780a312c5 0x62e44380a31109))) (q (q (w 0x6a0c6c6c31129 0x10418641938e82 0xb3405a40438086 0x6ee632801a816b) (w 0x3a104c7c30035 0x3e4b681570116 0x742045c03510e1 0x7c4b24221803e)) (q (w 0x8b6275829a8447 0x258a117c3f70019 0x150435842438d8a 0x221405588868497) (w 0xa1e070892284fb 0x2172146c6c50015 0x27c4aa4287850e 0x14fc297800c813f)))) (q (q (q (w 0xa6613d86168527 0xa9e10182b50471 0x8c18281290611 0x12bc07e412985fa) (w 0xabe17a801a81fb 0xf6a15cc22312f1 0x325a149c293106a 0x341ee42bf81fe)) (q (w 0x13042638da8858f 0x4d609a896485b7 0xb1a07acab501e9 0x2a6415342c78022) (w 0xa9e1278203056a 0x226215ac66715e9 0x1b140e688d505e2 0x1014055800b11d6))) (q (q (w 0x234a17acaeb11c2 0x32ea17ac2f51962 0x6c33d8655199e 0x6a17ac4f705ea) (w 0x35641c442f986ce 0xc3644c842f0b12 0x267c02980b51071 0x2e5c63943198342)) (q (w 0x21e418c8857063f 0x121c2ba853b092a 0x101457386530942 0x23ac2a98aeb11c2) (w 0x234c5e088dd0216 0x13c4667830d19f2 0xc661a384be861b 0x194c186820f0981))))) (q (q (q (q (w 0x2372107c4f115ce 0xb64469430d95ba 0xa2c463879d0a36 0x1edc1478ceb0766) (w 0x366434088790c06 0x36c0a88ad501f2 0x77c20282290aa6 0x238c46b8add11ba)) (q (w 0x15ec33e85c111d6 0x333c46f8aeb11c2 0x26620a8c20f11b6 0xbd42a98879011e) (w 0x2bac47080ab0452 0x215c186808f87ce 0x333c46f88eb02a2 0x21e20a8c20f11b6))) (q (q (w 0xd7400d82f101ce 0x83c46d81511132 0x77e070801a82a3 0x54427b885706ba) (w 0x2682145c20f11b6 0x1bb41d2801b05a2 0x21e446388d3051f 0x83c46d88eb01b6)) (q (w 0x13ac46e84f710ae 0xa2c44c415182a2 0x10dc25f415182a2 0xbe07b802e841f) (w 0x34c189836b010d 0x23041c440d3887e 0x8b4275828b9642 0x23a436288ea845b)))) (q (q (q (w 0x54446a822d05eb 0x237400f82f4845b 0x546116815111aa 0xa2a116c4a71419) (w 0x23ac36188e90536 0x1852145c15111ce 0x15042b942f5917a 0xc362ad84a10c2a)) (q (w 0x1a3c29689e303bd 0x235417a830d0712 0x236c27688570d8e 0x544473828b09ca) (w 0x23a400f88dd11d6 0x5460a888e708a2 0x15520efc2e30035 0x74c00d428b8216))) (q (q (w 0xb8e179801a83a7 0x6a179c2f70035 0xd6400d42f5862a 0xc361b2801a85ef) (w 0x6a17dc2fb0035 0xb7c00d41d783ae 0xc56175837c85bf 0x6a170c2e10035)) (q (w 0xd8400d432386be 0x7660ec801a865b 0x78a0f0c1e10035 0xdd400d41e385d6) (w 0xcce537801a865f 0x6a1a3cafd0035 0x1dcc00d434b968a 0xd4e3dc801a86a3))))))) (q (q (q (q (q (q (w 0x6a1abcb6b0035 0x2d4c00d43598f42 0xd865aa801a86bf 0x6a1b2c2eb171d) (w 0x2e8400d43679772 0xdae610801a86d3 0x6a1b7c86d0035 0x284400d41498292)) (q (w 0xdd6685801a86e3 0x6a1bec9e30035 0x145400d40c98192 0xe0e29a801a8703) (w 0x6a1c4c8cd0035 0x2b7c00d42ed85da 0xe9e4ef801a8723 0x6a1d5c6bd0035))) (q (q (w 0x95400d43b18f82 0x6c60d8801a84ab 0x6a1d9c3ef0035 0x336c00d435d86ba) (w 0x136026801a877b 0x6a03bc0770035 0x87c00d43c58f32 0x13e027801a843f)) (q (w 0x6a0fdc1fb0035 0x26c00d4035806a 0x22e045801a8137 0x6a0a5c14b0035) (w 0x22400d400f801e 0x6e16d801a8113 0x25aa153c2eb054d 0x86c4af42db83a2)))) (q (q (q (w 0x25ac01889948437 0xe4c1cb87428063 0x1c36d86ff0222 0x3842788954800f) (w 0x37242f181118cfa 0xbc41a742eb8432 0x1ccc3738c57114e 0x7cc16981330786)) (q (w 0xbae1758aeb12ce 0xbac46e85e90221 0xd3e07089548223 0xe4e0e88cb112d5) (w 0xe5e10d80ab12cd 0xc8e170832305c5 0x83a0b3c50d02cd 0x67a107c4e5095a))) (q (q (w 0x13cc0bb4097812e 0xce413586da82ef 0xce667c899484d7 0x1f521ebc8ad1329) (w 0x2d8448d431b8636 0xf76362898287b7 0xf864af8ca906ed 0x2814181864b17c1)) (q (w 0xfb640c880f0ec6 0x30ea114c0ab0451 0x24bc27284ad170e 0x5c21f7c93315d6) (w 0x183c35883f581b6 0xa1c36189310f5a 0x156c2ab8be70266 0x24bc1f789231266))))) (q (q (q (q (w 0x169c648428795d6 0x7cc1f643ef87fe 0x62e0c5889087db 0x28c48c8a190325) (w 0x2464496896a87ef 0xbbc2bb43f787ee 0xec433d440f9642 0x112e27b8146882f)) (q (w 0xd14443824b12d9 0x2322125c3350686 0x105c4aa8dc907ce 0x259c658890f1512) (w 0x9402984f715d6 0x259403688dd004e 0x44a1a1c44b03fe 0x92e14285ff0496))) (q (q (w 0x23741258cb1121d 0x1cc44b28aeb12ce 0x195433d424b92d6 0xd0c39883bd09ee) (w 0xef2125c96b0496 0x13dc33d86550296 0x4f446e414b8686 0x2bac4b3814b0e62)) (q (w 0x24941c9890f12ca 0x7fc4b7896b0496 0x137c20b413d92d6 0x92e17084ca8297) (w 0x243a1a1c1d10279 0xb1a15fc341057e 0xd42163c4b1095e 0x7c4b5439394be)))) (q (q (q (w 0x34612380d0877b 0xc1a123c04d009d 0x20420c430789da 0x20633384eb056a) (w 0x20215ac6c50451 0x1ac2040caeb088a 0x14f44f74419865e 0x4f405581d0888b)) (q (w 0x14e4243444b8156 0x1144272822088a3 0x114427884e5077a 0x114e00a822088a3) (w 0x114443185f506c5 0x118656e886e88bb 0x117400a844b06ed 0x7c088437788a2))) (q (q (w 0x112e228820b06ee 0x2b7422ec0e112bd 0x112e1bb84510896 0x7a2231cadd12ed) (w 0x17dc6ed41e988a2 0x54403284dd0552 0x1cec22888a503d2 0x112c2e786751032)) (q (w 0x35244b141e986ee 0x20643b181e908d7 0x112c1bb85cf0cea 0x27042a341e988a2) (w 0x376c22881e90d2e 0xdda0f4c45106ee 0x21da0f4c1e901c2 0xa9c072405180a2)))))) (q (q (q (q (q (w 0x173c60b852d01cb 0x17540a882c910ee 0x21dc01c81e90b82 0x17042ea81510592) (w 0x9c40e7824c8073 0x7a416488770072 0x17540a885c90b82 0xde01b82228073)) (q (w 0xa6c0c380510fe9 0xe401b844709ca 0x7a42ea85cf02a2 0x2bac12640378b82) (w 0x3944c040399052 0x171401c852d0102 0xb2443b81e9006e 0x5744bb40518b82))) (q (q (w 0x174c028815081cb 0x14601b85c101ca 0x1a3c43b822f07f5 0xbbc354804701a2) (w 0x170402882bd0c12 0x11e0f48037118a 0x17d40dc80d904f9 0x11c2e08abd07a2)) (q (w 0xde01b8047077a 0x25ac09e811110c9 0x155c4144047803e 0x5422e886e80a3) (w 0x2b7402388c5008e 0x39c4284047808e 0x22f4068cddb10c6 0x107423588a481cb)))) (q (q (q (w 0x25ca088cd5d10c6 0x354c1b141879662 0x3846bf852d0d1e 0x1d8c072811103d2) (w 0xdc0f486751032 0xde0238453008e 0xdc00f88c503a1 0xf9c4bb4037808e)) (q (w 0x39601b81da808f 0x2482088c01f05b5 0x9ac3a141cf94ce 0x9f20f4c2fd0046) (w 0x25543cf8d9d01b6 0x6e2111c3d1003e 0x4441e882230e62 0x88e110820a8223))) (q (q (w 0xf44117c0db12a9 0x7c443886505b6 0x7c1a18111065e 0x7c1e8896a8223) (w 0x6e400f834e849b 0x444126820b0e62 0xe5a088c01f03a2 0x6e409a8aeb0152)) (q (w 0x4440a8824d0416 0x9ae00f813c849b 0x886110824d849a 0x542138c40508fd) (w 0x17141bc427d8756 0x66608e8198854f 0xbbe48680a3121d 0x27a20dec4ed0379))))) (q (q (q (q (w 0x9821a7c6090bc6 0xe4a130c6e5077e 0x178c67681e50942 0x9841268609069e) (w 0xd3e3398aeb12ce 0xdde33985e30499 0x141a126c6730499 0xe4c2448a090a12)) (q (w 0x794130834f0942 0x9343048ced0a72 0x39449283770716 0x7964b78aeb12ce) (w 0x4460f2811102a1 0x7960888ba7121d 0x7942f183d10269 0x4444878caf02a2))) (q (q (w 0x446339813d10ca 0xb6a01ec03d084d 0x2e5463941e58222 0x9361a184ad09d2) (w 0xbe417b81670191 0x2b0c4f2837507b2 0x335a064c4e904ae 0xfe4126416789d2)) (q (w 0xd0c56181670192 0x59e12081508193 0x1d8c182837f0bf1 0x192448e86751032) (w 0x19d440888210d42 0x17fc2cc8c008483 0x273c1b086c30482 0x9062ea86751022)))) (q (q (q (w 0x63612085250319 0x192c3ef835712ed 0x5c182812905a2 0x165c4bb4017930e) (w 0x11a120c5c10ba6 0xffc1f584250bae 0x211c1518af50c7a 0xb145ac83cd0936)) (q (w 0x208454286a10bfe 0x90400b875d0ebe 0x2464340839b0a4a 0x6344ca88b11122) (w 0x9c029815115ba 0xbdc17c833506c2 0x941d8834b033e 0x9e361895e802f))) (q (q (w 0x3c400b804792c6 0x5040a3803504ae 0x6f40ed84ed197e 0x5e064834315ba) (w 0x340c01a838d1295 0x32656e801509da 0x3220c6c2f905f5 0x19d200bc343002e)) (q (w 0x542064c5c907da 0x7640a841bd8592 0x90615d83ce83b7 0x5e1a18121002d) (w 0x2f82090c1df05e5 0x48c1a941df9902 0x93638081508247 0x92e17d824b055d)))))))) (q (q (q (q (q (q (q (w 0x51c20b802519ed 0x92c1868abd09ee 0x98600e82f284af 0x5d421b84a300f1) (w 0x6dc17981e70986 0x9c130406b80d6 0x6de10b803500f3 0x6dc018c0a30061)) (q (w 0xb0c1ac82a100d6 0x4c41b480c3033e 0xc3417c80170992 0x335c12b824b05ee) (w 0x6541e6406b8282 0x50403588bb059a 0x30e264803080d7 0x9c0b54195802e))) (q (q (w 0x13cc1b7819512be 0xd400b84c900d6 0x9e12b824b042e 0x92c10b80470069) (w 0x335c039406b84ae 0x1ce6b084f30136 0x132412b803100d5 0xd740138073002e)) (q (w 0xc3423680c2804f 0x105a018c01705ee 0x1655e84f7000a 0x8c40cf8a770799) (w 0xc3410b81d90466 0x1ce626819e80d7 0x4c41b4838900f1 0x85c01a80170992)))) (q (q (q (w 0x1cc11a83cd073a 0x335c0a3814100d6 0x9c0028031061a 0x13cc02340178496) (w 0x85c01a8031002e 0x64c01380050496 0xe2e58002800b 0x54200bc06902a1)) (q (w 0x15540a840278bd2 0x1cc40a8403185a6 0x11e658887c806b 0x2c643988385011d) (w 0x154c4cc87b70fba 0x2272034caeb1226 0x1448e806905e2 0x11e02388c7157a))) (q (q (w 0x11c034c0e70009 0x42c3988030808f 0x1a444a82f1116a 0x11c5758005130a) (w 0x16942d08ad280d3 0x290468f87eb105a 0xc2035c7b70f76 0x222c039c0050cbe)) (q (w 0x11c39880e715d6 0x1cc4554079800a 0xe94575807905e2 0x1a400282d30e62) (w 0x32a409e4047808e 0x11e339804700d3 0x2e72039c53f0501 0xc44bc811308ae))))) (q (q (q (q (w 0x246c68785e302a2 0x260c27a8d3f1b6e 0x4f4575800502ae 0x9aa018c6731952) (w 0xc601886731952 0x1cec0c2874903d1 0x41402e8063067a 0x31bc34681130fde)) (q (w 0x7cc2e282d30212 0x1e61428603038e 0x542034c67300d1 0x141db873100f2) (w 0x19cc10d895b0062 0x11c0348cb1121a 0xc40ff89568063 0x194c18f4031808e))) (q (q (w 0x13d46db85e31a2a 0x47c16a40318062 0x1a60bc8b7a808f 0x54203cc60d0c81) (w 0x284c0a8408f847a 0x4260858ce08137 0x44e2a086110831 0x247408fcd271a6d)) (q (w 0x15602a81508263 0x5ae279842f0c71 0x140bcc3fd0fa5 0x220407287f8830b) (w 0x6de00f87d4832b 0x6de0db831b0fb1 0x6563ea819502f1 0x201a0ecc4d502a1)))) (q (q (q (w 0x20a465481e981c2 0x6dc1cf87d1032a 0x110c21e87d50892 0x6dc56e839e832b) (w 0x1f54221843d0892 0x8c600f8110836f 0xb5a05ac4ab0169 0x150420c42338876)) (q (w 0x8f616f8282846b 0x3ba024c6270091 0xbe404b40ef87aa 0x1a62028068812f) (w 0x1a125c6a70725 0x1b0c0ca400786f6 0x8a42e282dc84af 0xb040a8426187ce))) (q (q (w 0x74e0e9815084d7 0x542140c5e702a1 0x177c0a842838bca 0xa8e1658150850b) (w 0x54215bc2b702a1 0x75c0a8406d80da 0x806100815083af 0x542101c20302a1)) (q (w 0x7540a84207840e 0x816102815083ab 0x54211cc23902a1 0x8fc0a84237846e) (w 0x84610c821082a3 0x79a10ac2190429 0x8640f141e78432 0x1f54072817883c7)))))) (q (q (q (q (q (w 0x252a0bcc1b71296 0x1f4a0dbc1b707fa 0x5e43fc81b70326 0x6561c68179832a) (w 0xb643a441b79296 0x1d8c0178a9b18ae 0x5e210cc6751032 0x76c2cb423f8d86)) (q (w 0x2dec5038d948583 0xa0c16042c38af6 0x61412b87d68583 0x1f4c3628178830b) (w 0x1f5c0c2894b0062 0x12d20c2c1e902f3 0x6160c287d107b2 0x1f5c0c2823f1295))) (q (q (w 0x19dc0548026830b 0x33e43ff86530ff2 0x201c1ec8aeb0986 0x6143ec81b702f2) (w 0x61427881b6830b 0xaa426e81bc830b 0x61407087d0836f 0x94a0c2c179100e)) (q (w 0xf9c13081e9954e 0xb7c3348adb0f9a 0x201c0c280a90ff2 0x2bac3ff840502f2) (w 0x94e07f8260847f 0xb045d387cd0ff2 0xf7c1ec823f004e 0x1ffc0c28179100e)))) (q (q (q (w 0x9dc11c418595d6 0x18640f5863d0d7e 0x95e013867c847f 0x5e440384f10152) (w 0x6143e88aeb0ffe 0x5e467c87f882f3 0x5e64a581850fa2 0x252c0bc8add0fb1)) (q (w 0x12f20c2c19502f3 0x230c24d85730a32 0x298440889cf07ce 0x19020cac675102e) (w 0x2443214277841a 0x224c25086250396 0x14dc295853b048a 0x24629d81af1262))) (q (q (w 0x189416682770131 0x72c12285d7109a 0x224c29b852b0122 0x369a048c6d70ae6) (w 0x24c06983130056 0x213429581cb1126 0x129c25582c7048a 0x22cc49880910942)) (q (w 0x309a015cb4b1306 0x3094015409181fe 0x264c11485490aa6 0xae4b680ff0016) (w 0x25b204cc17312d9 0xb9c0c240d39a5e 0xc44944173804a 0x96a0d7caeb10d2))))) (q (q (q (q (w 0x892122c26b056e 0x1e3c39a8059007a 0x1462ad8050807b 0x4c008800d02f1) (w 0x19cc22f8b210102 0xfcc2cd405989d6 0x10fc11940818c16 0x6f4141864482f3)) (q (w 0x21213bc4a70c16 0xa601481e30376 0xa4042cdbb0b31 0x224406c83328053) (w 0xa4041827504f2 0x2a448c84a708e2 0x2604279886f04ee 0x14dc1f98c3f12d6))) (q (q (w 0x64a014c60b09e2 0x11c403f808503c6 0x182c01484a900f6 0x25ac13b80a91232) (w 0x21bc29b83f3187e 0xa6278898109e6 0x30fc4b5801f07ad 0xa4497853707e6)) (q (w 0xa742df402989e2 0x2dc01f80b280f7 0xa60bc8028807f 0x358203fc3871165) (w 0x4540a0408380da 0x51c0218184810b 0x51c00b81848087 0x402e81c4816f)))) (q (q (q (w 0x246a000c72d0206 0x1764388961008e 0x38320bcc215061d 0x52c33e41bb83be) (w 0x75c17d414b8cf6 0x59c39e808e838b 0x856140867883bf 0x2984076c31101d9)) (q (w 0x10c43504281940a 0x11fc2ca84810bfe 0x1fac3238579099a 0x1d7c0dd821d1042) (w 0x1a5405781bf0eba 0xb4c0f981c1145e 0x11fa057c229068a 0x281465184cd017e))) (q (q (w 0xb4c3a886e71346 0x81c1428150817f 0xc3c13782388377 0x70461980068583) (w 0x1d8c16981f31c1a 0x19d440c86e90e76 0x8f2003c101020e 0x8f6186819f0402)) (q (w 0xa9c281831119d1 0x80c1f442c98af6 0x7cc53942cb850a 0x203c50288190ec6) (w 0x44009818485ab 0x14f4296800d801a 0x29ec43b87e68023 0xca432b82450b26))))))) (w 0xa0c30489d9196a 0x27 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,540425229171120850173548098840799606022175),(1,544992185599828009),(2,12953264180),(3,1393961289188134250352855782340666219632459799),(5,16913473660),(6,14631420108),(7,9298122889581065871412),(8,16980353230),(9,1139536614571802664),(10,139102650900633),(11,84121834545192),(12,933433086857085603257308643353),(13,990910679572586548),(14,11073994836),(15,2072663),(16,10921017453581997211673),(17,1491011),(19,16712015912),(20,1031443625975324792),(21,343040185281366277900021572928108706930713),(23,4464580470437608366097),(24,16711688345),(25,12953444519),(26,16711360552),(27,139101173375029),(28,981897982155620454),(30,15348159481073740578823),(31,936845489248239751),(33,7969849224387309486212),(35,8486475169637701443737),(36,8523427190833897922695),(37,118761551274129),(38,127008962437172),(39,589330793846625478553500041268),(40,1117015317564457080),(42,106113543675944),(43,123622995615119366364069913),(44,16711925975),(45,120960574939289),(46,623991301004421281664473677848),(47,10330361345906179227665),(51,9335160511064878801074),(52,38387195256955055276081183),(53,56993226487386434706685604706931613735),(54,84121834528808),(55,1116978479696379989),(57,118211258589337),(58,1117010369560707136),(59,1031430430359216180),(60,1071982619355644077),(61,74357719596934552016511119),(63,9298149923279095169054),(64,1044961021927202980),(65,117108257103912),(66,118759537975443),(68,127008962355252),(69,138546787024920),(70,389300641935207681905832873525591345864708),(71,1044926384022028328),(72,36573843357953270420283400),(73,1126020317460029597),(74,85772108546133),(75,62871669760841433184608308),(76,623986461906518564225799348249),(77,12953567272),(78,1130522268155822230),(79,9187505487084369928276),(81,8120885333),(82,131402243891334),(83,14698602709),(84,463918594066292761),(85,16979255381),(86,15436669071),(87,1361640227110483112251390132695489912764755614353040135641523143360516),(88,15385156547615750807578),(90,106112604029064),(91,972861641950527528),(92,1035913686403563605),(93,229254953140309),(94,106111328239644),(95,498224729159432235607303071175583115681833),(96,139103456428220),(97,1116992773749923925),(98,8191327264457945718919),(99,1603336999258103813),(100,4464575975086398824489),(102,1108005919353659542),(103,16912449656),(104,116558702772277),(105,76170222400698066922094614),(107,71939646596776407676010630),(114,16980123703),(117,981897982156128310),(118,267917366293711336718677490948565858301919954787680260),(119,30830781623002576042795014),(121,21103948867122305534606380336213729305),(122,609134811717835086471494066354),(125,1135037413527888044),(126,120411020501149),(129,14648255077280829923332),(132,1860038328989442079),(134,1139527266909978678),(135,207264720584789),(136,139104932773974),(137,139099832033332),(139,963875881897402454),(140,131407143190700),(141,118761685885087),(143,36573843245363281145356313),(144,11007057972),(145,9076766458802043297844),(146,8560325190828690899118),(148,767554863178799545422083964932),(149,1261043631469543441),(151,9297870651718048931895),(152,450648259927776755169659969561),(154,8412679184485817065497),(155,117661972275321),(157,127008962699471),(158,117658012811350),(159,129757876101284),(161,9335169519908903911509),(162,38085258972469627871150124),(164,990898031430942772),(165,136903694917684),(167,9298154421375526936629),(168,1044931881714384936),(169,389329884951174371177438964367626783047694),(170,127557309030589),(171,138552828133500),(172,32039855016569794759639046),(173,136903559790678),(174,16712007895),(177,31133566489228495978668073),(178,138553901129833),(179,1044931881580167208),(180,138552828133497),(181,8080633276020989206681),(183,1035927981531652233),(184,1139514613868953628),(185,7932924201697455186054),(186,118761551708365),(187,14295474329),(188,609136019573621941037566050345),(190,923346238124040346),(191,544759510679549850211432243333),(194,9798992004),(195,1603406818850963541),(196,125908578640077),(197,1117010369560412188),(198,106113879220276),(199,4686017987457581506591),(200,12953452607),(201,12953509940),(202,67099847569107649196007449),(204,8191322747111201783961),(205,14647106643980540108804),(206,127008962617540),(207,106115557081140),(209,36573806351875132920946713),(215,136896043286552),(216,139102986289204),(218,711654513232748574),(219,10921341783677694550024),(220,1139528367697231896),(221,1040432131048800296),(222,12953460776),(224,11363757328498919055401),(226,103363018915880),(229,1261023840260243473),(230,4685864846376405737503),(231,12544812876609643839573),(232,14362288214),(233,95118829191208),(234,125905692565544),(235,90718635196456),(236,16712122408),(237,125905154768936),(238,10957937967175269867545),(239,70126183859667699789512744),(240,125905155432500),(241,774709854475821097),(242,16980295766),(243,1026915284114505769),(244,40877472992081418899487696265335218199),(246,4464598511778985189461),(247,139103724937380),(251,108210298305266000844955695),(253,968374536339898420),(254,1842018981268103174),(255,16711983257),(256,100617059360808),(257,127005338427432),(258,100616522227752),(259,127005875298344),(260,1139548157161881652),(261,1139547059529613432),(262,138554371768461),(263,8449599697538193727694),(264,819750800901324841),(265,130857722978449),(266,136905708314664),(267,139101174472756),(268,20106723629172992364101927523747880985),(269,116556286443604),(270,103669226418631032005124134),(271,106115624050740),(272,139103523487799),(273,139104865665236),(276,8322211925),(277,869299193499730077),(278,139103120851149),(279,963886874261430297),(280,16980582614),(281,1040457422635442381),(282,139104059891764),(283,792724804889280552),(284,1044931881714614312),(285,118761685901457),(286,9076667382909312073768),(287,76170886951889318751567911),(288,12953551023),(289,116556621840449),(290,12483698728),(291,71939794170730649237487668),(293,76473118375285377283366964),(294,1121531562515169320),(296,860291444891828382),(297,3800484190580992565273),(298,139102986395700),(299,16711876648),(300,71636566447463096424087620),(301,12483674284),(304,463926292795531286),(305,9335097462319832858797),(306,1265563178176536601),(307,136352327770232),(309,11879686184),(310,38385424085766414564270088),(311,12819341489),(312,108202919607636519171842089),(315,125907840278568),(318,1031427681042202664),(320,321053638041412640022970799063141983885994336731578372),(321,15638241320),(322,15638257704),(323,8523400182981101879321),(324,129757876101316),(325,3800421122591674408991),(326,138555176247361),(327,7121150347418211377183),(329,995408780702490758),(330,1071978770998018190),(331,4827787959666002072814074915397640),(332,1135037413527748797),(333,139102919524567),(335,262463238002875734110222098438),(337,11879456808),(338,10330424396301230874632),(339,1603340847884836949),(342,391843407506776071),(343,12617924660),(345,11216408561937858002960),(346,69824827531329),(347,11879702568),(348,125358687879268),(350,16711983319),(351,963870386418819095),(352,609136623999638260204197675048),(353,31435871794170939534786596),(354,12953534641),(355,117112150016204),(356,3992318007128340062201930750295545948561506370),(357,1108012517094187048),(359,11363649245956354228265),(362,113945317250806006073974825),(365,16644751446),(367,12282388532),(368,12550823988),(369,103366039732276),(372,1022571721747150195295640870967),(373,616558824216299311820578299929),(374,125906363392052),(375,963886880704634934),(376,12953313437),(377,11946721332),(378,1107989974219931700),(380,106115556941876),(383,139103657238630),(384,10330568511489306730504),(387,999917328870596761),(389,85770363379765),(392,108210962388052657274740804),(394,9298010295745312423989),(395,1139537714687484116),(396,68916889258320926755922052),(398,1117014217918627960),(400,824242854582845526),(401,102815344336948),(403,1108012517295775942),(406,139100906020916),(407,139100905775156),(408,3948067158065498464297),(409,103366375276596),(411,89464975227449398050234376),(412,117110270312568),(413,11363649245956488470569),(415,1117014217448464504),(416,819741999438700567),(417,14362550358),(419,12953428020),(420,1071984268623224977),(424,139100905914420),(426,1540300897387995167),(427,125906027847732),(429,106115557081245),(430,12953313332),(431,124807187562548),(433,85772108210229),(434,1135011021691519029),(435,767579649921268967602357805081),(437,869298640253255708),(438,107606942294677604379828265),(440,139104999415860),(441,14765711567),(445,548888),(446,1139548159443738676),(448,139103590129716),(449,139102919041076),(450,13134545706773861802025),(455,139103120367761),(456,139099228053556),(462,106115691282591),(464,1040437629076996246),(465,106115691372716),(466,572004985123258399),(467,12617670708),(470,9150301217023463555192),(471,31435871731111196889497625),(472,16577232948),(473,1044961021926613044),(476,71939609662750368669941926),(477,9335183032362355581100),(478,139104865665144),(481,10920936392636995239961),(482,1107991073731559476),(488,16980582613),(489,1035947775090065607),(493,138550679904310),(494,1135033558458220609),(496,1139527264225919060),(497,206716307038249),(500,9076843046387410395302),(502,113945095885355379990126633),(503,6288096687799387399363561903341623),(504,16913006713),(506,9334903728360145715225),(507,9150454339408713392182),(515,138548666638360),(517,15237582609869749805081),(518,3800484193329906098217),(519,9335169512766306910328),(521,14765719757),(523,136903694516276),(525,1139528367697477686),(527,819738700769837109),(528,120960776331471),(529,1135026413377650809),(534,139103052660764),(535,120411020501151),(536,119688268305299409180672066),(537,14429708441),(538,122060287942813),(540,15053020595190753755202),(544,118758464233607),(546,16980222140),(550,1117011465515278456),(554,609136625549164755797656281223),(556,139102986289309),(557,257511175503594338563137994769),(559,14899937485),(560,118207701516312),(561,125358754955364),(562,3800421109945612812296),(563,1134986279256268809),(564,106115624190109),(571,819740904289640502),(572,14430150813),(573,16711139430),(574,136904834859108),(577,402911604467305548626650698080924291088388),(579,14765719759),(581,1540300898462031959),(590,118210788843673),(591,1824004582758621190),(594,14905446628855839596585),(603,1531292599561445461),(605,12101532530699875328017),(620,1117015316825890936),(621,136347764326487),(625,1062972121566273712),(638,227059285344343),(640,11437445226701668032534),(642,544992735691186244),(644,139103590383803),(657,136904567349461),(659,103064763508823717417771046),(660,9187591007088241090585),(674,139101979771037),(682,3800421122591674408982),(690,16980287641),(694,93700237089895309034037289),(695,8458309563629885174702225714749481),(704,15436906723),(706,1040450275608510671),(708,14497259725),(732,1071984270166769830),(759,1035913683047981081),(761,1139547058119573558),(765,12101532530699741241369),(771,1639378441399271468),(784,1648378493358686254),(795,1116971880478351369),(796,105015575683230),(833,1062963875161702575),(834,711652309847171095),(845,9150337241971252297848),(847,85770363379737),(849,31435023104301719850500104),(853,85770363117593),(855,1121501870599700534),(858,1139547607807819828),(863,9298230997419579277484),(869,85772108546101),(872,11437553313091718209561),(874,1787965337157812228),(877,1823994134176776196),(883,3383607),(884,3547445),(889,9076694401208206639236),(890,1116978477548347417),(901,3547417),(908,3514655),(913,3252517),(914,14899970255),(924,3481897),(925,3547433),(927,1783483730447679532),(929,1819512527466643500),(937,3416373),(945,3547447),(949,12953551031),(951,106114684649631),(956,4464580466589988864008),(959,9076816018191838306482),(978,106115490046097),(995,8412697201091874013390),(1006,3416421),(1013,3481959),(1021,106114684592287),(1039,126034354072493372836585513),(1044,1117012568181407864),(1057,9150409303414520447096),(1088,16980123831),(1110,1135043454063018049),(1117,14899937425),(1121,12101519022650443505689),(1122,16980304085),(1123,12953510045),(1145,1076487319165960318),(1156,1117020816129425449),(1163,990910679572619397),(1174,14429905049),(1180,83571272851480),(1182,972895730904801415),(1184,10921224649951651635208),(1185,125352781979717),(1189,1116972980930379896),(1193,125352782274665),(1198,116561924366473),(1215,31435023095294520595759112),(1228,188023401332823),(1231,28412966809682178847457288),(1233,3383639),(1235,38385424085766964454301704),(1244,1139540462862532821),(1245,1396149973036736534),(1246,11437373172956055117855),(1247,9298028311793223303196),(1249,139104798736604),(1252,1116998269227999352),(1254,2941271),(1255,3416405),(1258,1117013668363755640),(1260,139103590645948),(1262,16711876791),(1269,136347831435329),(1270,106114684666013),(1279,1116978477548609589),(1280,1139541012484046974),(1282,3383655),(1287,860291444891771038),(1296,106115489980583),(1306,1139532214645030940),(1307,1139531116677685405),(1312,3514711),(1313,26296719400041920709574678),(1321,83571340124213),(1322,1026926273861558336),(1324,100063947268150),(1325,136904768676053),(1328,3514697),(1329,1134990677303271477),(1341,1139538264443338916),(1342,5756068766866458976280),(1343,136904767946854),(1346,3481929),(1351,93695551328666361425813529),(1354,3210048751039303434262),(1360,8560320698775009263749),(1370,1108009767241474203),(1382,19647073881740212246355976),(1384,10920940892388331929625),(1389,16712122597),(1390,2040023),(1395,16712122581),(1397,2040039),(1403,9150553435095270719608),(1407,31435871780660139646042134),(1408,32644834507279762436161544),(1417,2924825),(1422,14899937487),(1423,118761685909663),(1424,14497276111),(1425,122060489293981),(1426,120411020517533),(1444,139105000005820),(1445,1135023662853726292),(1453,1040457422433992870),(1468,990895283188768901),(1483,1112507869511753861),(1485,25233924137),(1487,1135032458745126981),(1490,864774697043623965),(1491,16712007863),(1495,1135032458745421929),(1520,108202698242201285109932073),(1521,108202698242202934377373737),(1523,981897982156210240),(1526,119860593524862),(1529,11437260579116744433689),(1531,8412706206641659805853),(1550,1540282755445891091),(1554,18858582120),(1558,7121289985950399578142),(1577,106114751381520),(1579,11437229051169768464409),(1589,106115624304785),(1594,14765719697),(1596,71939646596776409890603142),(1601,995408780232728640),(1609,936844940431990924),(1615,130307430326404),(1620,16711868569),(1622,62871669684270893469147278),(1624,16711606425),(1625,139102718173380),(1626,139105000005852),(1628,16711983287),(1631,118761685704857),(1639,16711983320),(1653,272378244514564324466885181462),(1656,10773348927599706152964),(1660,16711852215),(1676,14899970129),(1679,1878068121399910453),(1688,14899970193),(1693,136903963312281),(1695,136903493345433),(1700,11437553313092724842521),(1703,14496768023),(1708,14497210527),(1712,14295441544),(1714,1040435979809603750),(1717,26296571794562482897608708),(1719,136905708339413),(1720,14899847325),(1729,1860038328989442073),(1738,13134550210374361849892),(1740,3800484194429417340950),(1741,1540281106178498585),(1752,16712007893),(1762,1121523860765065240),(1772,139104060407987),(1773,116558701961241),(1774,120960709165209),(1781,11437373172956055117849),(1782,1540300897387798553),(1789,207264854818903),(1796,9076870068535266394247),(1798,11437445230550093045801),(1801,9076766458802244731033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756114 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x914284830b0659 0x150400884a10c8a 0x182436389630026 0xac419b42d78506) (w 0x38411a42dd80c6 0x3774173c873012a 0x7c0e88bed094e 0x32d434783730d8e)) (q (w 0xbde304801f03a2 0x7ac33782df1c25 0xac416e8227123a 0x13b445d884f00c6) (w 0x39c17385d50d8e 0x150400888950ab6 0xf8c40c873b05ee 0x182400f81d1130a))) (q (q (w 0x189c02742dd8d8e 0x32d41dd81e306a2 0xc5c131802d13b2 0x175c2bf81ef0512) (w 0x258c00f81d105ba 0xb616b86090d8e 0x2984164851d0979 0x205c4e787dd140a)) (q (w 0x2fb20f1c811101e 0x744276829b0826 0x190a0f7c6c7003e 0x16e42bc863d04b2) (w 0x80c31382cb056e 0xe0c5004259850a 0x21cc0708095046a 0x7441b986c703de)))) (q (q (q (w 0x146428241ef803e 0xee414e80a084c7 0x13b445d80c5093a 0x2862ad8411052a) (w 0x250c4a9826303dd 0x1b1c4b1802d0d8e 0x248c072810c805b 0x2c842098be6818b)) (q (w 0x13b400a829b021b 0x7be016801f03a2 0xb406283f513b1 0x113c0338be684c7) (w 0x9a430389c31bb2 0xa9c6ca87f70bfe 0x204438587dd00ae 0x1a5c48386751032))) (q (q (w 0x15e2bd85c9123e 0x19c5f383f50889 0x74402b866f05be 0x15e01680c5003e) (w 0x2f9c0d081710889 0x15cc2ae8557113e 0xb400f81d100ae 0x1e3c3ee82a680af)) (q (w 0x184354842b0bfe 0x12ac5f3883f0d1e 0x31402b849b094e 0x91202bc5c9005a) (w 0x19e31d86411212 0x18a403385ff03d9 0x249c52a80570942 0x6c412a82630b02))))) (q (q (q (q (w 0x24a442e85c901c2 0x7bc01680c50ce6 0x11141b980ea80af 0x107c1be82170d1e) (w 0x7bc02b80e51102 0xb4062801f03a2 0x92c1af8a7a80af 0xb52033c28303b6)) (q (w 0x1d8c1cd83ed07de 0x13b459041719032 0x7c0e880570022 0xb40628a35174a) (w 0x220423b41ed80ae 0x7b4072801503df 0x7c0e880570a82 0x43202bc02d018a))) (q (q (w 0x744276829b005a 0x384062410d803e 0x7b6016810d10ba 0x17ea122c609048d) (w 0x19d440b8a611a32 0x249c52a85cf04b2 0x7b40d88627048a 0x314086885d050e)) (q (w 0x74402b866b005a 0x1ec24c410d803e 0x3ac2ad84a10822 0x195c3478627088a) (w 0x107c1be81b1042e 0x43407280151102 0x15c335802d018a 0x28d200ac01f03a2)))) (q (q (q (w 0x3940f7407b974a 0x4431280a100f6 0x74402b80150a82 0x231401680c5003e) (w 0x10a200ac01f03a2 0xb624d84ab08ce 0x22ca02bc01507e1 0x260c438891b0346)) (q (w 0x246c08f88b280f7 0x2a448d40a190e2 0x3fc06940c59306 0x15ec68f881081a7) (w 0x21a442d88670cea 0x19d434c810e81d7 0x3ae43180eb10ce 0x15d2086c27110d1))) (q (q (w 0x540b2410f89e6 0x13b409b8422823f 0x5c44594137802a 0x5964cb89831236) (w 0x594361830b12c5 0x47c0b2c675002a 0x5a20b8c1370332 0x2d2c4b14169802a)) (q (w 0x14340b84199802a 0x15c422f800d1646 0x15a0b8c1371642 0x5c40b441a3879a) (w 0x5c602b81a3037a 0xaec0b8846906c5 0x5c60cc80570346 0x383204dc09b00ad)))))) (q (q (q (q (q (w 0x260c48d88b30736 0x315c00341a3932e 0x22d416981f30a02 0x1b0c4c7891d130a) (w 0x2e6c40c87630346 0x540b8855d0136 0x1e0b484c9023e 0x3431c8b230629)) (q (w 0x2c8422f8433064a 0x5a400a8137079e 0x2820b8c057037a 0x47c02b801505e2) (w 0x294a0f6c00706fe 0x7b406841ef8d86 0x1c0cc817103de 0x474056819681a3))) (q (q (w 0x2c8c2868165093a 0x2c842b8845f001a 0x3440b4811f026e 0x246c0798870815b) (w 0x7bc4cb898b1306 0x47c00a80d1015a 0xc52056c1990046 0xf3c6ee83250a7e)) (q (w 0x28407080ea81a3 0x540de827701a2 0xdfc0cc811f00ae 0x129c003855d0c72) (w 0x2b42ad8557001a 0x15b448e40a182d2 0x20643b181a30d86 0x2b42ae80a11736)))) (q (q (q (w 0x540b4800706fe 0x28606c8892800f 0x1b2a056c01510e2 0xb2056c0ad0d86) (w 0xb64c18871080a 0x21cc42784050975 0x74401686c3130a 0x15cc69884e50936)) (q (w 0x2984056853b086a 0x47c00a8675102e 0x54203402d800e 0x3462c4800c815b) (w 0x3ae272855b0aae 0x1284079c52b0019 0x13cc08785890ae2 0x476590800c821f))) (q (q (w 0x596272811b085e 0xb20cbc01507b5 0x260a016c007021e 0x26644c241a39332) (w 0x203c4d181a30d86 0x68e08f80150cea 0x1c0d180eb03a1 0x2132003c02d0a92)) (q (w 0xdaa016c8b3005e 0xcdc15483cb01b6 0x206439d81991306 0x26c03280150cea) (w 0x14056811f032e 0x1a7a075c057000e 0xcdc15483cb05f2 0x19407586c3130a))))) (q (q (q (q (w 0x206439d81990136 0x14056811f0cea 0x3ae0cb8057000e 0xbe428c8283039d) (w 0x12ac1e7857302aa 0x273c0cc835d005a 0x47c00a86751022 0x3ac0cb8005015a)) (q (w 0xb60038057037a 0x36c1e782f91129 0x6640de802d0d86 0x15c0038005015a) (w 0xb6424f8742805b 0xc2401d861d04be 0x32416a83370606 0x262c4c181f30786))) (q (q (w 0x20643b1873b132e 0x51201dc0650cea 0x100c0fb825f05b2 0x32416a83370606) (w 0x263c4c281f30786 0xb4032803b0d86 0x66401180eb06fe 0x281440c873b0ec6)) (q (w 0x47c00a8675101e 0x15c0038005015a 0x4bc03d402d832e 0x97c10c403b932e) (w 0x7cc1e1833703ee 0x1b0c4c78985116a 0x1cec3b180650076 0x19d44078a051032)))) (q (q (q (w 0x14056811f002a 0x15740cb8057000e 0xf3a01dc169005a 0x25e45cf81e306d6) (w 0x19d40cc80231306 0x6f4227811f002a 0x15c01d8277000e 0xb42ad8557001a)) (q (w 0x7e40fe407b82d2 0x12dc18883090872 0x25ec4a180f70af6 0x1ec3618985116a) (w 0x26c13b837f030e 0x1574006844f0076 0x2984016855b0aae 0x1d8c4e787dd140a))) (q (q (w 0x2064408880f102e 0x47c0b481990cea 0x1c00280ad0046 0x22ca016c19700ae) (w 0x11e40b2889304da 0x260c06281f303a2 0xb40cb8015132e 0x1c00280ad00ca)) (q (w 0x86445a403b80ae 0xf0c0b281f704be 0x1cec50281d10ef2 0x203c05481f30ec6) (w 0x19d44c789851032 0x47c032803b0d86 0x15c0038005015a 0x3ca01dc02d032e))))))) (q (q (q (q (q (q (w 0x21340ba84c10476 0x224c07b8c250396 0x12b427284791166 0x2b400a800f06ba) (w 0xbca007c057000a 0x1d8c45a8bf305a2 0x19d400e881906ba 0x26c1bf800f0d86)) (q (w 0x2b401684b90076 0x15c0cb8007000a 0x4dc65f4007823e 0x231c1b1800702d2) (w 0x3e0cc800700ae 0x245cb82e502f1 0xf3402181bd058a 0x20c05b4009810a))) (q (q (w 0x2e6a016c4f3010a 0x744016803b9bf6 0x13cc087805d0a92 0x12e400382fd10e2) (w 0x10e00a8983001e 0x34202ec8c70141 0x1ee2728b21014e 0x15c00a805d0085)) (q (w 0xec0e84043800e 0x43c01680470a92 0x3c003887309e6 0x3e02186c3130a) (w 0x15c01dc8c70d55 0x3c02186c3000e 0xccc0e983a2801f 0x10e0de823d078e)))) (q (q (q (w 0x15c0078193000d 0x12cc1838170800f 0x554253800d0aae 0xa140de83cf079a) (w 0x3e0b4800700ae 0xf3415d80e7137d 0x15c00a81990792 0x129c0a78ddc808f)) (q (w 0x26ec07880cd001a 0x19ac0cb804706fe 0x2e6c40c8763000e 0x108c0b48b21001e) (w 0x32fc00a8199015a 0x2b400a842302d2 0x5ac0bb8314801f 0xc940aa84a1001a))) (q (q (w 0x6f41e7802d079a 0x108c2c48007050a 0x32023c057002a 0x3592042c42f0abe) (w 0x358417280531282 0x26e1e682a9058a 0xf9432586070b0d 0x25e40e3881f059e)) (q (w 0x97413d8273027e 0x1dac19a809b0746 0x63c000891b0fe6 0x1f744d180851166) (w 0x2044407873b0dd2 0x11c2ea8b9b1032 0x1ec2c4854903a2 0x265c211800f021e))))) (q (q (q (q (w 0x2b4003859d002a 0x1cc006400180ae 0xc2c007cb21164a 0x2b40b48199026e) (w 0xf32023c0010d86 0xf3c0168239141e 0x16240428285037a 0x203a039c4f3021e)) (q (w 0x1902053cb9b0212 0x15bc295856711e6 0x9bc13d813f12f6 0x26c1a6876b0746) (w 0x1cec053891d017a 0x17545cd88191022 0x74404288b500e6 0x1ec2c4801d0a92))) (q (q (w 0x11c25c84f3021e 0x15c05680010d86 0x298c0cc4001800e 0x11e00a80010266) (w 0x1aec01580d90031 0x15c1db80d30cea 0x544cb80070b3a 0x40e880470972)) (q (w 0x80c02480d680e7 0x26e2bf82850c4e 0x1c04d822b0141 0x1cc5d78001037a) (w 0x15c00a804700f6 0x1d845208dec8143 0x183409f40a79bd6 0x29c459839d03aa)))) (q (q (q (w 0x1cc5d780a106fe 0x265c000807b03a2 0x15c0038047002a 0x28402e891a8143) (w 0x28600a800100ae 0x1cc48d805d00ad 0x1754023800100f6 0x662023c0150142)) (q (w 0x37aa02ec00101c2 0x1ce0de87630322 0x26e0de809b0455 0x31e42dc8045046d) (w 0xa1431382030c86 0x28602b81bd000e 0x96c1ad832b02f5 0x225429d809b0142))) (q (q (w 0x15fc09f860d01b2 0x1cc40c867512a6 0x12e403d801d03a2 0x11c361800100ba) (w 0xec0cb8057000e 0x11c361800100ae 0x4c462981908077 0x225417888b5005e)) (q (w 0x402b819701b2 0xec2ea80470d86 0xbc4638056805f 0x402386c30d56) (w 0xb2c2bf86be8003 0xd1c1e7819f0c4e 0x542017c1bd050a 0x80c63c85b9008a)))))) (q (q (q (q (q (w 0x67c0aa86510c4e 0xa141e683cf005e 0x1c00a802f837a 0x4a201dc0570002) (w 0x6646ca80c70386 0x7445f9807b0c96 0x262c0c780f70736 0x1d8c4bc8193032e)) (q (w 0x19d440887dd1032 0xec2ea8015132e 0x15c0008005015a 0x1fc28c80ba808b) (w 0x5940cc88c30936 0x205c530881112f2 0x2b401d85d50cea 0x544598001000a))) (q (q (w 0xac6c1404780ae 0xedc02381d10122 0x203c03280070b3a 0x175400a89970cea) (w 0x400280ad0076 0xac04c404780ae 0x16741db81d10122 0xec03285d5000e)) (q (w 0x15c0008005015a 0x11a015c015132e 0x40c98197008a 0xcac0a4404580ae) (w 0xfa420a8293076a 0x1b440f5804796b6 0xdac1e5839d1166 0x19ac0c989971126)))) (q (q (q (w 0x4ec044857f0bae 0x664003804501b6 0x1ec33a88190ec6 0x540c981970056) (w 0x14056803b0baa 0x224a022c0570002 0x840df80db0646 0x1cec02282a9058a)) (q (w 0x1ec0cc86751032 0x17540c981970056 0x400280ad0076 0x11a015c01500ae) (w 0x25ec2eb857f0276 0xc2432581eb06da 0xdfc0c180f717e6 0x6544bd40458cd6))) (q (q (w 0x22d42ae839d0112 0x1c03d8199008a 0x273c40c8763032e 0x64c33a88110fba) (w 0xec2ea802b0d86 0x15c0008005015a 0x741b38018808b 0xdfc02281d10146)) (q (w 0x65c44a82f90796 0x64c33a88190ec6 0xec2ea802b0d86 0x15c0008005015a) (w 0xac36180948033 0x5b402b8001000a 0x20404b8c2c808b 0x213c45a85d70112))))) (q (q (q (q (w 0xf2c1bf8366808f 0x324c106821280bb 0x11c02e819f0c4e 0x4e445a884f0956) (w 0x74407f83010396 0x1144b1801d00f6 0x19400380150032 0x20643858763032e)) (q (w 0xac36181930cea 0x14056803b0baa 0xb8a003c0570002 0x840cf82e1037e) (w 0x1c15482bb058a 0x175433a88190e76 0x400280ad0076 0x4541e2400180ae))) (q (q (w 0x81409681fa800f 0x66253800c802b 0xa1415b820302a1 0xae5bc82e28043) (w 0x216a01dc2e10efd 0x702022c907000a 0x14433404785a6 0x1ec4af4057924e)) (q (w 0x129c207405d95ba 0x1ce14d84211052 0x15746b887250019 0x174070886e80ff) (w 0x20606c886e80bb 0x8b414d84210019 0x25607285f28123 0x2662ab855b041d)))) (q (q (q (w 0x3a04dca7d10c5 0x294109400f89da 0x9e413d803f0166 0x1e941e683a90746) (w 0xbc437a403f8956 0x14e404c80908143 0x27fc4af409989ca 0xfdc4af40a580f6)) (q (w 0x2b6178892e814f 0x2ce08381010da9 0x29205bc4ed1279 0xf4a007c05d001e) (w 0x17624e8b1f0236 0x2572052c3dd1309 0x7540b3859b024a 0x2ee127826b0c1a))) (q (q (w 0x2f611c816f02cd 0x222a007cadd001d 0x622063c2ff01b2 0x136c4b540298052) (w 0xb3401f40c9801e 0x24bc050886e819b 0x22c40e689948143 0x3c4b584050142)) (q (w 0x246446386f481a3 0x24bc437898101a2 0x924148815281a3 0x40c38687fd0c42) (w 0x3746cd8c1d0d82 0x1d8c38c8a41105e 0xe6c6a484010ec2 0x1a0407c81cd01b2)))))))) (q (q (q (q (q (q (q (w 0x10422a40d38aa6 0xfc11c802500e2 0x246433682070376 0x1674142899501a6) (w 0x3c4b581bd01a2 0x264c05088b110de 0x2652012c92f012a 0x22c448c80a901a6)) (q (w 0x21bc007896b0142 0x9449780951326 0x94463892e804b 0xc72012c0811122) (w 0x3c1de403f892a 0x1c64f580c88083 0x7cc54a4025804a 0xeb40a0408185a6))) (q (q (w 0x257a041c08309e6 0x18e404180a181ce 0xf3419283151122 0x940de83cf012a) (w 0x30c4af4083925e 0x24bc041817700aa 0x1c4012800f12d6 0x9401680a680e3)) (q (w 0x264c133807105fa 0xfc656402d8082 0xb342558c7500f2 0x1b044bb884b0c32) (w 0x20bc19d8047011a 0x1d8c07187530e32 0xe6c4de875d0ec2 0x152426c88b10216)))) (q (q (q (w 0x264c0878681069a 0x261c4a480950b12 0x13cc016800f12d6 0x22b201fc891004a) (w 0xfc020c92f0aca 0x3f4414403f804a 0x14ec279858900b6 0x26540128919007e)) (q (w 0x12f42458158807f 0x16e2028527043a 0x265406182b50159 0xfc4af80e71122) (w 0x28201fc00f12d6 0x136a038c02509e6 0x257a03cc92f0d8a 0x158c1fb850f0982))) (q (q (w 0xbf44ea84870ae2 0xfc012800f00e2 0x224400480a08107 0x138a004c025007e) (w 0x257c087831d0ace 0xe8c137827b07ee 0x1dac1b280830012 0x7c4c986c5125e)) (q (w 0xbf4012800f12d6 0x22444ca8071007e 0x9ec09f83188013 0xb1c42183a104e6) (w 0x16242438577122e 0xbf4053876b028e 0x1cca041c025007e 0x19040db814109fa))))) (q (q (q (q (w 0x123419389770532 0xc742a485670926 0x3c4b5810f0b12 0x9401f876b0cda) (w 0x7c03880830142 0x212c031800f12d6 0x7c4c989c9005a 0xb64ca800f12d6)) (q (w 0x264c01680cd1391 0x25ac4ca8009003e 0x26448803f001e 0x102016c5390415) (w 0x9401f8009118e 0x10615a895e804b 0x24bc007896b004a 0x265401f8009118e))) (q (q (w 0x21ac018892a8013 0x24cc0188872804b 0x219c0188926807f 0x218c018892280e3) (w 0x23609e88648107 0xa2a050c11112d9 0xbac49240a785a6 0x2612056c009001e)) (q (w 0x33e448740c38152 0x1a14018889e8193 0x3361698555014e 0x34644f803110a5) (w 0x35e0188cf910b5 0x37600484f104ad 0x2552071c6c50141 0x322075c00f01ba)))) (q (q (q (w 0x240078955015a 0x3c00480e301d6 0x2f2056c00f12de 0x3263fd876f049e) (w 0x8c2056c0e10159 0x376a071c009001e 0x10140e688a500aa 0x240568aeb12b2)) (q (w 0x3ae65c809e80ab 0x3ac486805512c5 0x24007825709e2 0x1546d8892280ab) (w 0x1560708009004e 0x3ce65a865714f5 0x3e66b785391385 0x3e400980d90859))) (q (q (w 0x9c00782210c12 0x14ec26040138012 0x194c36280d9112a 0x2401384f11ade) (w 0x4c005824300aa 0x2a009c00900aa 0x3e6004800f0462 0x247402a80e30519)) (q (w 0x9c5d380130012 0x244a009c0e10012 0x245758929006e 0x2a41e8841a806f) (w 0x2b4004800f006e 0x21421a40378026 0x22ac44584f10b12 0x38406980d912b2)))))) (q (q (q (q (q (w 0x2b401b80c51226 0xde009800915d6 0x152424d84f10ae9 0x3844cf86a3121a) (w 0x2a420285cd00ca 0x21458e800c80ab 0x2162788589085e 0x214062c0e11219)) (q (w 0x2a40078055057e 0x15600480ad0026 0x69c43e804b1079 0x13c4042889d0342) (w 0x2a402a80c50097 0x240568013006e 0xdc06383dc806f 0x243202ac00915d6))) (q (q (w 0x316114800b07a2 0x2402a80a90d8a 0xde0098037015a 0x15601b847b0011) (w 0x2b402a80a91239 0x267a009c0370026 0x33e400940378aa6 0x38407540558012)) (q (w 0x15400780130012 0x2457580a48027 0x6bc04280cc80ab 0x240078013011a) (w 0x1b1404288b4814b 0x2340528055014e 0x1a5c004800f0026 0x241c69f885c814b)))) (q (q (q (w 0x4c06b8939014f 0x32c452c40ad8012 0x29406b80a7015a 0x4c06e800901f2) (w 0xf84121800a814b 0x24052808310c6 0x1ac52140a58026 0xb4c2a9839b06aa)) (q (w 0x216c34088530d0a 0x2ec65c803f0ede 0x9c05282290972 0x2345758869080a) (w 0x3c01a885d037a 0x1a12035c0130012 0x9846e282fd0192 0x21740de806b10ce))) (q (q (w 0x21a401380a5011a 0x24575800f006a 0xad4439406b8026 0x2940358009006a) (w 0x1ae0078013011a 0x186c4cc89cd0219 0xba2053c5cd0a9e 0x1d0c02387510d72)) (q (w 0x10c402d83950732 0x941148aeb014e 0x41436d819b03e6 0x6bc2e684050102) (w 0xab41bd80e90012 0x4c04680a505a6 0x2401f806b001e 0x121c00c403f8026))))) (q (q (q (q (w 0x320a00cc4f71a76 0x194c04980191ab2 0x13dc43f86770c9e 0x334073803f0062) (w 0x3c035808d014a 0x242f18013035e 0xfe65c885a8033 0x6401f80310d5d)) (q (w 0xa0200cc0090026 0xb0c3ed87e303ea 0x15ec29080d501d2 0x10341f381c7070a) (w 0x6bc2e6801900e2 0x2941148009004a 0x3c009806b011a 0x263c05f80ae8033))) (q (q (w 0x1b142e684050bc6 0x1b6c00482290032 0x66c3fe82ad020a 0x1ac16980e90aaa) (w 0xdec007808d014a 0x154362897b0026 0x6404682290156 0x960078013014a)) (q (w 0x2ac012816300a9 0x234052801900d6 0x62012c00f0026 0x23405282290d8a) (w 0x21cc018c013001e 0x14c241403f8026 0x207c01e8735028e 0xf9c0e380d501d2)))) (q (q (q (w 0xdec33e85c108fa 0x8a400c834500d6 0x13dc012808d014a 0x3c0098009007e) (w 0xc40ff897a804b 0x3b2004c009007e 0xf4290878f0fd2 0xcc406a80e9103e)) (q (w 0xf9c0e3857b081a 0x9420285cd0012 0x8a40358019068a 0x3c009808d014a) (w 0x3e04280d08013 0x8e2004c0010011 0x28dc03f40138546 0x96119800c8033))) (q (q (w 0x222c49482f11155 0x7ac009884e8063 0x139429c80908027 0x260c17f888a807b) (w 0x662a08018807f 0x264a01dc0090075 0x11e04c80010a46 0x240ed828301e5)) (q (w 0x264c02383bc80ab 0x1ae005805b8002 0x1c6004832d0a11 0x1ac02d80470461) (w 0x219202dc6c5008f 0x4437406b8686 0x24ba040c00500ff 0x16e02d80858002))))))) (q (q (q (q (q (q (w 0x962af85590049 0x16e004808100b5 0x20600481e11541 0x16c048c0011329) (w 0x24e004812080b7 0xecc0b3869b0471 0x76c0498283037a 0x11a04cc92f0012)) (q (w 0x264052c00113d6 0x1ec4b540998002 0x189400640a78002 0x12ac69886430a22) (w 0x5240c08087059a 0x204052892f05f2 0x26042bf80890bae 0x26402d80a70152))) (q (q (w 0x2400080290a76 0x96c1628048810f 0x145c0af81611296 0x175c040831d1052) (w 0x2241ce80250afe 0x9600486530c9e 0x212c255809718d5 0x154c13282a48093)) (q (w 0x25e20582968103 0x20a401282e101e9 0x18940cf825b058e 0x2241ce857f0c4e) (w 0x25c38140258012 0x3fc03281ad0396 0x9402480a91302 0x22404088b1073a)))) (q (q (q (w 0x22442eb86c5125e 0x29c0548981010e 0x11c02d809900ca 0x401480090002) (w 0x64a012c001132a 0x11e49780298012 0x940008919014a 0x942f18db0804b)) (q (w 0x15543258afe804b 0x77a024c40503e6 0x249202dc18500da 0x1b60048865000a) (w 0x21e00481db0319 0x28204bc0090645 0x7fc43140998452 0x44af40a1804a))) (q (q (w 0x28601280a1014b 0x15400884a100cd 0x2417140558012 0x29e00482f280cf) (w 0xaba055c00905e9 0x2416f40ad8012 0x2ee00482e0815f 0x67a05fc009065d)) (q (w 0x241a840c78012 0x33600482088193 0xe02068c00906ad 0x241c140d38012) (w 0x35e0048cf081ab 0x1ad206cc0091ad5 0x2417640dd8012 0x38e004837081c3))))) (q (q (q (q (w 0xec2073c0090721 0x2412a40e98012 0x3b600481b081d7 0xf1203bc00900ed) (w 0x2402640f38012 0x3d6004821e809b 0x22a027c009009d 0x24044408b8012)) (q (w 0x6e004801a8113 0xd7207cc00905f1 0x2420b40fd8012 0x40e00481da8203) (w 0xe9a002c0090009 0x2411a41058012 0x4260048112820f 0x52a085c00903ad))) (q (q (w 0x24091410d8012 0x44e004827c821f 0x1a08ac0090389 0x2401740078012) (w 0x10e0048042805f 0x8f200ac0090029 0x2402b411f8012 0x116004804480af)) (q (w 0x22a004c0090055 0x34c045402b80aa 0x32a4255840e8243 0xffc04e412389da) (w 0x192c19a8be11692 0xc2418183c101e2 0x1ce43738a050f02 0xac403182270e66)))) (q (q (q (w 0x17340d281231096 0x17400088911162 0x16741c584ed0536 0xd0c654812103e6) (w 0xac04580a10452 0x141a18ca9010a 0x1fa015c0a10452 0xac0dc805d857a)) (q (w 0x242015c08b004a 0x21cc11483431952 0x1102015c02b0142 0x16c00b808f09da) (w 0x27aa00bc1030126 0x5c03580750146 0x16740128005006a 0x57403f40178506))) (q (q (w 0x28401580170506 0x18e074821480b7 0x16c43280a310de 0xac0508103002e) (w 0x140008266802f 0x333c4ca405b9952 0x1ac27b899480d7 0x1ae01580010d8a)) (q (w 0x16c03581ff00e9 0x16e0158025000a 0x3f442e405d80ba 0x1a14439806b8d8a) (w 0x17443285cd0092 0x5e015801700b6 0x940448119009d 0xac00089808057)))))) (q (q (q (q (q (w 0x18240f28071057a 0x284362808b0452 0x40ff8017132a 0x1400081ff125e) (w 0x382451082108057 0x2bac03f40498b6e 0x5e00b802b10d2 0x264a015c0b30251)) (q (w 0x13e15e80550002 0x96c305803b0071 0x4ec33582cb027e 0x40c4c0857f0112) (w 0x257c0a1899280ab 0x4cc15e80250002 0xaf404880170d8a 0x55c118820a80b7))) (q (q (w 0x40c031405d804a 0x4362805c80c7 0x18c4ca405d80b6 0x2bac061896e811f) (w 0x402e808f132a 0x2f202dc01700b6 0x6f42ce82390066 0xa0c000892f00aa)) (q (w 0xce15e805b0206 0x1c8c1da874b0565 0x35c12f8c6b012e 0x89c06f80f9037e) (w 0x1ce4448884b0786 0x269c3af81a1034e 0x257c2c181830da2 0x17340f98065004a)))) (q (q (q (w 0x400b805b125e 0x22c202ac033057a 0x16c497805501fa 0x2ad202ac2bd0002) (w 0x35c42bb817d09ae 0xec01c84a7033a 0xcfc024862704b6 0x175c044857f01f2)) (q (w 0xaf44c0866b0276 0xcc099805500de 0x257c02d892f002e 0x265415e80250002) (w 0x18a019c2bd0002 0x9403a89250152 0xee037895e8073 0x940998063010e))) (q (q (w 0x156054896a8093 0x3f41e181dd114d 0x19e407480a9037e 0x1240f980550bc6) (w 0x16c01980010072 0x2bac03a4039802e 0x12ac1a440559252 0x17c360884b0c32)) (q (w 0x360c5208703105a 0x3fc1cd85531bda 0x17422688b080bb 0x260406d85d70316) (w 0x1a04099896b09f2 0x9410d80e502ae 0x17e07c80ac80bb 0x19e432a80db1116))))) (q (q (q (q (w 0x12402e8aeb0bc6 0x9401c821b00aa 0x5c02d80330002 0x24cc05480488073) (w 0xe44b780170002 0x29fa00bc03300b6 0xe400b89950bc6 0x13ac12640178002)) (q (w 0x448c40338cce 0x21f201cc017057a 0x19e432a80db00be 0x7fc42d86c5120e) (w 0xbbc48d89190bc6 0x9448680390836 0x5e00b891d002e 0x260201cc14d0161))) (q (q (w 0x264105404995ba 0x56c4b5405b82ae 0x17e099806e80bb 0x32432882010581) (w 0x944b0828314f6 0x5c0898103015e 0x13c000805a810f 0x44f58025010e)) (q (w 0x80411c404f80c6 0x21202dc1bd018e 0x44c337811f0066 0x1d2019c04f002e) (w 0x94141806300b6 0x13c00b81130206 0x27406640338066 0x1c276810f0de6)))) (q (q (q (w 0x132405780e10642 0x1e03880170cde 0x19bc0008adb12bd 0x1ba027c025002e) (w 0x44c980d3000e 0x2654362804f076e 0x2652003c2bd0002 0x5c02689850006)) (q (w 0xe01280a50066 0x1c012822302ad 0xc16d40338d8a 0x5c65c80070066) (w 0x214002807e8007 0x34457b40078006 0x25ac03b866f0156 0x5c0578001125e))) (q (q (w 0x231c02f40338006 0x132403a800112be 0xc00b80250066 0xe00b8cb9000e) (w 0x3ca003c10b014d 0x540038185024e 0x2b2003c66f015e 0x189448440178176)) (q (w 0xce362808a804b 0x33aa026c1f3134d 0x15ec2e28d99047e 0xae2027c003080a) (w 0x4231405b8006 0x5fc0f3406392ca 0xc031407181ce 0x18c264805a80c7))))))))) (q (q (q (q (q (q (q (w 0xc362805680b7 0x1d6362805a80af 0x33e412b80a91221 0xc575897109e2) (w 0xf3c05481bc80ef 0x222446380f91222 0x249c03b895701b6 0x18c02d805700ea)) (q (w 0x44bb8aeb12e2 0x2dc0c240578006 0x111408a8105001a 0x472006c4ed0536) (w 0x2fc2a2805b8536 0xac39f406389da 0x1a9c25086828057 0xadc03980c90022))) (q (q (w 0x13b456e800d0192 0x13b4116805a801b 0x1b9c01c802a80e7 0x70c0e4877b0efa) (w 0xcd413f845b0782 0x144008844501da 0x6ac15880730ab6 0x18c4c3884b1122)) (q (w 0x461c58ca90246 0xae276811b00b5 0x22c448c85d30021 0x3456e802b125a) (w 0x1b141bd80570116 0x36000808d08c2 0x11840028ca9125d 0x36006806d0002)))) (q (q (q (w 0x27b2008c0af0159 0xae0de80f90482 0x1614260852b0f8d 0x16e00184e5095a) (w 0x212c1538b130255 0x144165838f1302 0x1164060864f0bfe 0x2fc07181070a8a)) (q (w 0x1bc0678add0a82 0x4cc07b807b12be 0x36c4af406395ba 0x6401e806d9122) (w 0x2b7403188b10aba 0x196c0564073819e 0x129203ac0bf01c6 0x32c36d829f0072))) (q (q (w 0x2f8c0e482ab0812 0x1ce43f583c315a2 0x2a3c0f9875d0ebe 0x8c10d895b110a) (w 0xfa01cc38b05fa 0x22445758065009a 0x6a403d803901b6 0xe6067807300ea)) (q (w 0x4cc03d81b51149 0x157402c895e807f 0x1cc02c805e80e7 0xe401f855d007a) (w 0x33c006805700ea 0x37449740398002 0x33c0728039007f 0x1c48c40398002))))) (q (q (q (q (w 0x1c2003c3b715ba 0x2fc08480d501d6 0x243202fc0030a82 0x1b427589dd08ee) (w 0x1c067805f00f6 0x16403640078266 0x1c2ae8019007a 0x2b7404a4007819e)) (q (w 0x3401c8007007e 0x25aa003c001019e 0x6401d40398222 0x18c4c088b100b6) (w 0x24bc09985d30b8a 0x17040ae80cf012a 0x81c0b982c08033 0x544c080c90042))) (q (q (w 0x19bc2e985c50022 0x57400c8919015e 0x33c01c80070b82 0x1e000800d00ae) (w 0x1ec01d40118d8a 0x3ba00ac1330056 0x1c1c542842708ea 0x4e4026897f03e2)) (q (w 0xf9c07b8065134e 0x60403e80508033 0x8607c84ab0ae6 0x3ec10980250c89) (w 0x31ac31c8021067e 0xc16684ab01f2 0x640d3884b00de 0x4cc458807b12be)))) (q (q (q (w 0x24bc00a82fd0d2e 0x15c00680070022 0x4449780fd0002 0x11a00acadd0002) (w 0x1c00089190d8a 0x12200acadd002a 0x24bc34b85c5005e 0x1c00085d30d8a)) (q (w 0x17040ae801500ae 0x5c1da4015802a 0x249407c80f50482 0x9a008c0150022) (w 0x19a45d38ae7026a 0x3f408b40178006 0x5c00380110033 0x3400a800112d6))) (q (q (w 0x86278822e8023 0x1ce411281bf014d 0x2a3c03286550ebe 0x8412b867b03e6) (w 0x243c02e88a70736 0x34000896b002e 0x6400a8011110e 0x1742e28015000e)) (q (w 0x1e0008057002a 0x32cc4dc801b193d 0xcc00184f3005a 0x21bc002892f0992) (w 0x21bc002892f0082 0x33a006c0070002 0x1c00086c5003e 0xf3c15082508023)))))) (q (q (q (q (q (w 0x14c31b80b5079a 0x22c40de82fd0102 0x56015889101fa 0x24bc00a80291231) (w 0x1c00680010022 0x19c13a81e6802b 0x2600181810012 0x132445680030441)) (q (w 0x5e00380011232 0x14ec5fb86610011 0x202004c00301f2 0x1c004889100ca) (w 0x24bc48c800d002a 0x6600088b1002e 0x192c3d587db06d9 0x644af83a51b06))) (q (q (w 0x1c02b88b10aa6 0x264c48c800d002a 0x400b892f012a 0x400b892f01fa) (w 0x1c0148078801b 0x1a12006c00d0002 0x216c130822900d6 0x1c02b886910c6)) (q (w 0x95c278803515d6 0x560068027174e 0x132406282210015 0x2e0018027174e) (w 0x86c49181bd009d 0x24a4015888a802f 0x5e00b826101b6 0x6645282611155)))) (q (q (q (w 0x1b1400c8553002d 0x19cc57580570682 0x9c5d3825709e2 0x340058697002a) (w 0x1b140054017800e 0x241a005c007001a 0x2c02a892304a6 0x13c400a801701fa)) (q (w 0x15c0138257174e 0x2e00680070992 0x5600684f10219 0xa3400182210835) (w 0x3400384c9002a 0x15c034800e802b 0x340d781f3000e 0x72406c400f8016))) (q (q (w 0x98420682c30a4a 0x3c0418229002f 0x6bc02285c703e6 0x340038057002a) (w 0x22aa007c0230016 0x2407e888b0102 0x19457580a91252 0xd0401b889c8013)) (q (w 0x12c489840501fa 0x1c0328009120e 0x3c005800d15d6 0xa3c0184009802a) (w 0x86c49480db0172 0x2c3398aeb0152 0x3400a80090266 0xafa00cc00f000e))))) (q (q (q (q (w 0x2434489826101fa 0x540048019120e 0x1c2648057001e 0x26a004c00d15d6) (w 0x21a442e840d118e 0x1a74580400f8452 0x8a42bd8405081a 0x19402b83e7000e)) (q (w 0x24a446385ee802b 0x27c008800f002a 0x2e9c6588ae70b82 0x2bac00580090cd2) (w 0x1c2648057001a 0x9c5d340078006 0x2e00380908013 0x360d9806108c9))) (q (q (w 0x1c43980350015 0xebc0068012801f 0x25bc07f85c5080a 0x2bac4c2802714b6) (w 0x3c48e897b0016 0xc0038963003a 0x1c001897a801b 0x2b74129896e8023)) (q (w 0x440038aeb130a 0x34009c007123a 0x2c004800b001e 0x762004c0071266) (w 0x1c00e800b01d2 0x4c3348042801b 0x3400780090016 0x408089948013)))) (q (q (q (w 0x258c00e887309e6 0x14499400d800e 0xce2007c00710e6 0x6a456640138002) (w 0x26542948ae6802b 0x344b1891d0002 0x258a000c0070012 0x600380010026)) (q (w 0x1642ae80151169 0x2774032891d03e6 0x26142758ca910e6 0x24cc004800715d6) (w 0x25bc006c0070016 0x353c1304013800e 0x56000800b09ee 0x7cc17e8023002d))) (q (q (w 0x4400480010b8e 0x2c00680990026 0x2c57589850002 0x54439400d800e) (w 0x5600380130022 0x19a4130840503d1 0x2448e8943015e 0x600180070002)) (q (w 0x340058011002a 0x4439400d8026 0x344c24001800e 0x36003800b15d6) (w 0x140064011876e 0x1c56e896e800b 0x3e008800e801b 0x2bac00780c30019))))))) (q (w 0x2600380090016 0x2612006caeb0015 0x2a000c97b0002 0x44b7400f95ba) (w 0x340058009000a 0x78003000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h10 h28 h36 h41 h44 h58 h59 h64 h80 h81 h92 h112 h120 h122 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,Z967,(R u36 Z1770 36),Z2770⟩,⟨⟨Z291,Z3947,Z291,Z291⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R u57 Z3106 57)⟩,⟨⟨Z524,Z4047,Z524,Z524⟩,Z1358,(R u37 Z2285 37),Z3428⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4151,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z1554,(R Z2537 u81 81),Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1011 u28 28),(R (R u36 Z1839 36) u44 44),(R Z2829 u56 56)⟩,⟨⟨(R Z347 u69 69),Z3967,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1169 85),(R u120 (R u112 Z2045 112) 120),(R Z3183 u58 58)⟩,⟨⟨Z547,Z4066,Z547,Z547⟩,(R u21 Z1467 21),Z2346,Z3489⟩,⟨Z778,Z1579,Z2598,Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3904,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1041 u92 92),(R u101 Z1892 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z446 65),Z3995,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1221 120),(R (R Z2166 u74 74) u122 122),(R Z3237 u59 59)⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u92 92),Z4089,(R (R (R Z614 u74 74) u80 80) u92 92),(R (R (R Z614 u74 74) u80 80) u92 92)⟩,Z1511,(R u112 Z2371 112),Z3522⟩,⟨Z894,(R Z1627 u28 28),Z2647,Z3733⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3927,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨(R u10 Z475 10),Z4027,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u121 Z1268 121),Z2220,Z3328⟩,⟨⟨Z660,Z4122,Z660,Z660⟩,Z1533,Z2421,Z3578⟩,⟨Z929,Z1712,Z2682,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u36 Z1775 36),(R u120 Z2790 120)⟩,⟨⟨(R Z298 u69 69),Z3953,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1141 21),(R u101 Z1987 101),(R u57 Z3118 57)⟩,⟨⟨Z530,Z4051,Z530,Z530⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2304 101),Z3437⟩,⟨⟨Z747,Z4157,Z747,Z747⟩,Z1559,(R Z2565 u58 58),Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1015 u28 28),(R (R u36 Z1843 36) u44 44),(R u120 Z2842 120)⟩,⟨⟨Z359,Z3973,Z359,Z359⟩,Z1182,(R u112 Z2052 112),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z555,Z4072,Z555,Z555⟩,(R u85 Z1482 85),Z2354,Z3496⟩,⟨Z783,Z1585,(R Z2615 u59 59),Z3696⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3913,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1050 21),(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨(R Z455 u74 74),Z4006,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u120 Z1226 120),Z2170,(R u64 Z3277 64)⟩,⟨⟨Z618,Z4097,Z618,Z618⟩,Z1517,Z2382,Z3545⟩,⟨Z899,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u36 Z2655 36),Z3753⟩⟩,⟨⟨⟨Z175,Z3933,Z175,Z175⟩,(R u21 Z1083 21),(R u101 Z1938 101),(R u121 Z3029 121)⟩,⟨⟨(R u10 Z479 10),Z4032,(R u10 Z479 10),(R u10 Z479 10)⟩,(R Z1282 u81 81),Z2253,Z3339⟩,⟨⟨(R Z669 u69 69),Z4128,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1539,(R u112 Z2466 112),Z3598⟩,⟨(R Z934 u81 81),(R u36 Z1727 36),(R u120 Z2691 120),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z983 u81 81),Z1808,(R u120 Z2794 120)⟩,⟨⟨(R Z326 u5 5),Z3958,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1145 21),(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨⟨Z534,Z4057,Z534,Z534⟩,(R Z1390 u92 92),(R u101 Z2317 101),Z3449⟩,⟨⟨Z763,(R Z4161 u127 127),Z763,Z763⟩,Z1563,Z2586,Z3656⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3887,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,(R u37 Z1876 37),(R u120 Z2888 120)⟩,⟨⟨(R Z400 u80 80),Z3978,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1199,(R u121 Z2100 121),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z564,Z4077,Z564,Z564⟩,(R u85 Z1493 85),Z2361,Z3506⟩,⟨Z791,(R Z1601 u127 127),Z2630,Z3713⟩⟩,⟨⟨⟨Z139,Z3918,Z139,Z139⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R u121 Z2936 121)⟩,⟨⟨(R u10 Z465 10),Z4017,(R u10 Z465 10),(R u10 Z465 10)⟩,Z1235,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3318⟩,⟨⟨(R Z640 u5 5),(R Z4101 u127 127),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1521,Z2400,Z3563⟩,⟨Z908,Z1659,Z2662,Z3763⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3938,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1106 85),Z1957,(R Z3050 u127 127)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2261 112),Z3384⟩,⟨⟨(R u10 Z684 10),Z4141,(R u10 Z684 10),(R u10 Z684 10)⟩,Z1543,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3608⟩,⟨Z944,Z1737,(R u37 (R u21 Z2716 21) 37),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3864,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z989,(R Z1814 u100 100),Z2806⟩,⟨⟨Z335,Z3963,Z335,Z335⟩,(R u85 Z1159 85),Z2009,(R u64 Z3161 64)⟩,⟨⟨Z543,Z4062,Z543,Z543⟩,(R u21 Z1449 21),Z2329,Z3465⟩,⟨(R Z773 u80 80),Z1571,(R Z2592 u122 122),Z3663⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3900,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1037 u92 92),(R u37 (R Z1888 u5 5) 37),(R u120 Z2904 120)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3983,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1216,Z2117,(R u64 Z3220 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4083,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1503,(R u112 Z2367 112),Z3512⟩,⟨(R u21 (R u1 Z842 1) 21),(R u64 Z1610 64),Z2643,Z3719⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3923,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1073 85),(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨⟨(R u10 Z471 10),Z4021,(R u10 Z471 10),(R u10 Z471 10)⟩,(R u57 Z1248 57),Z2214,Z3323⟩,⟨⟨Z647,Z4117,Z647,Z647⟩,Z1527,(R u112 Z2412 112),Z3570⟩,⟨Z924,(R u101 (R u65 Z1692 65) 101),Z2675,Z3774⟩⟩,⟨⟨⟨Z284,Z3943,Z284,Z284⟩,(R u85 Z1110 85),(R u37 Z1961 37),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z519,Z4042,Z519,Z519⟩,(R (R Z1339 u74 74) u122 122),(R Z2273 u100 100),Z3417⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4146,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,Z1547,Z2488,Z3613⟩,⟨Z956,Z1758,(R u101 (R u85 Z2742 85) 101),Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,(R u36 Z1771 36),Z2771⟩,⟨⟨Z293,Z3948,Z293,Z293⟩,(R u21 Z1131 21),(R u37 Z1973 37),(R u57 Z3111 57)⟩,⟨⟨Z525,Z4048,Z525,Z525⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2290 37),Z3432⟩,⟨⟨Z724,Z4152,Z724,Z724⟩,Z1556,Z2541,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1012,(R (R u36 Z1840 36) u44 44),(R Z2830 u56 56)⟩,⟨⟨(R Z349 u69 69),Z3968,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1170 85),(R u112 Z2046 112),Z3193⟩,⟨⟨Z548,Z4068,Z548,Z548⟩,Z1470,Z2347,Z3491⟩,⟨Z779,Z1580,Z2601,Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3905,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u101 Z1894 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u65 Z447 65),Z3997,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1222,(R (R Z2167 u74 74) u122 122),(R u64 Z3265 64)⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4090,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,Z1512,Z2374,Z3524⟩,⟨Z896,Z1634,Z2649,Z3746⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3929,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1080 21),(R u101 Z1935 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u10 Z476 10),Z4028,(R u10 Z476 10),(R u10 Z476 10)⟩,(R u121 Z1271 121),Z2221,Z3331⟩,⟨⟨(R Z665 u69 69),(R Z4123 u127 127),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1536,(R Z2434 u127 127),Z3579⟩,⟨(R Z930 u81 81),(R u36 Z1723 36),(R u120 Z2684 120),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,Z980,Z1782,(R u120 Z2791 120)⟩,⟨⟨Z300,Z3954,Z300,Z300⟩,(R u21 Z1142 21),(R u101 Z1988 101),(R u57 Z3124 57)⟩,⟨⟨Z531,Z4052,Z531,Z531⟩,(R Z1367 u59 59),(R u101 Z2310 101),Z3439⟩,⟨⟨Z748,Z4158,Z748,Z748⟩,Z1560,(R Z2567 u58 58),Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1016,(R (R u36 Z1844 36) u44 44),Z2851⟩,⟨⟨Z374,Z3974,Z374,Z374⟩,Z1187,(R u120 (R u112 Z2057 112) 120),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z557,Z4073,Z557,Z557⟩,(R u85 Z1487 85),(R u112 Z2356 112),Z3500⟩,⟨Z785,Z1587,(R Z2616 u59 59),Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3915,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1057 21),(R u101 Z1901 101),(R u57 Z2927 57)⟩,⟨⟨(R u10 Z460 10),Z4011,(R u10 Z460 10),(R u10 Z460 10)⟩,(R u120 Z1227 120),Z2188,(R u64 (R (R Z3285 u48 48) u56 56) 64)⟩,⟨⟨Z619,Z4098,Z619,Z619⟩,Z1518,Z2394,Z3547⟩,⟨Z901,(R (R Z1656 u80 80) u128 128),Z2656,Z3754⟩⟩,⟨⟨⟨Z178,Z3934,Z178,Z178⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R u121 Z3039 121)⟩,⟨⟨(R u10 Z480 10),(R Z4033 u127 127),(R u10 Z480 10),(R u10 Z480 10)⟩,Z1288,(R u112 Z2255 112),Z3341⟩,⟨⟨(R Z670 u69 69),Z4130,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1540,(R u112 Z2472 112),Z3601⟩,⟨Z936,(R u36 Z1728 36),(R Z2697 u100 100),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z984 u81 81),Z1809,Z2796⟩,⟨⟨Z331,Z3959,Z331,Z331⟩,Z1154,(R u101 Z1998 101),(R u121 Z3150 121)⟩,⟨⟨Z539,Z4058,Z539,Z539⟩,(R Z1391 u92 92),(R u101 Z2320 101),Z3458⟩,⟨⟨Z766,Z4165,Z766,Z766⟩,Z1565,(R Z2588 u122 122),Z3658⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3892,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1031,(R u37 Z1879 37),(R u120 Z2889 120)⟩,⟨⟨(R Z403 u80 80),Z3979,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1206 u56 56),(R u121 Z2102 121),(R u64 Z3213 64)⟩,⟨⟨Z565,(R Z4078 u127 127),Z565,Z565⟩,Z1496,Z2362,Z3508⟩,⟨Z794,(R Z1603 u127 127),Z2639,Z3715⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,(R u85 Z1064 85),(R u37 Z1907 37),(R u121 Z2937 121)⟩,⟨⟨(R u10 Z466 10),Z4018,(R u10 Z466 10),(R u10 Z466 10)⟩,(R u57 Z1239 57),(R (R Z2195 u44 44) u59 59),Z3319⟩,⟨⟨(R Z643 u5 5),(R Z4102 u127 127),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1524,Z2401,Z3564⟩,⟨Z920,(R u37 (R u1 Z1666 1) 37),(R u36 Z2663 36),Z3765⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3939 u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1107 85),Z1958,Z3052⟩,⟨⟨Z515,Z4037,Z515,Z515⟩,(R (R Z1336 u92 92) u122 122),(R u112 Z2262 112),Z3399⟩,⟨⟨Z695,Z4142,Z695,Z695⟩,Z1544,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3609⟩,⟨Z945,Z1755,(R u37 (R u21 Z2719 21) 37),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,(R Z1815 u100 100),Z2823⟩,⟨⟨Z336,Z3964,Z336,Z336⟩,(R u85 Z1166 85),Z2011,(R u64 Z3162 64)⟩,⟨⟨Z544,Z4063,Z544,Z544⟩,(R u21 Z1456 21),Z2335,Z3467⟩,⟨(R Z774 u80 80),Z1572,(R Z2593 u122 122),Z3665⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3901,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,(R u101 Z1889 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z3985,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R u120 Z1217 120),(R u10 Z2135 10),(R u64 Z3221 64)⟩,⟨⟨Z600,Z4084,Z600,Z600⟩,Z1506,(R u112 Z2368 112),Z3515⟩,⟨(R u21 (R u1 Z847 1) 21),Z1614,Z2644,Z3721⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3924,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨⟨(R u10 Z472 10),Z4023,(R u10 Z472 10),(R u10 Z472 10)⟩,(R u57 Z1251 57),Z2217,Z3325⟩,⟨⟨Z648,Z4118,Z648,Z648⟩,Z1529,(R u112 Z2413 112),Z3572⟩,⟨Z925,(R u101 (R u65 Z1698 65) 101),Z2677,Z3775⟩⟩,⟨⟨⟨Z286,Z3944,Z286,Z286⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z520,Z4043,Z520,Z520⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2276,Z3418⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4147 u127 127),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,Z1550,(R u57 Z2490 57),Z3614⟩,⟨Z957,(R Z1760 u100 100),(R u101 (R u85 Z2745 85) 101),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R u36 Z1773 36),(R Z2776 u56 56)⟩,⟨⟨(R Z294 u69 69),Z3950,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R u57 Z3112 57)⟩,⟨⟨Z528,(R Z4049 u127 127),Z528,Z528⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2296 37),Z3433⟩,⟨⟨Z734,(R Z4153 u127 127),Z734,Z734⟩,Z1557,(R Z2562 u58 58),Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1013 u28 28),(R u36 Z1841 36),(R u120 Z2838 120)⟩,⟨⟨(R Z352 u69 69),Z3970,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1171 85),(R u120 Z2047 120),Z3194⟩,⟨⟨Z550,Z4069,Z550,Z550⟩,(R u85 Z1475 85),Z2348,Z3493⟩,⟨Z780,Z1582,Z2607,Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3907,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),(R u101 Z1895 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4001,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1223 120),(R (R Z2168 u74 74) u122 122),(R u64 Z3268 64)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4092,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1513,Z2375,Z3525⟩,⟨Z897,(R (R Z1653 u80 80) u92 92),(R u36 Z2650 36),Z3749⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3930,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u121 Z3027 121)⟩,⟨⟨(R u10 Z477 10),Z4029,(R u10 Z477 10),(R u10 Z477 10)⟩,(R u121 Z1274 121),(R u112 Z2250 112),Z3335⟩,⟨⟨(R Z666 u69 69),Z4125,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1537,(R u112 Z2462 112),Z3589⟩,⟨(R Z931 u81 81),(R u36 Z1724 36),(R u120 Z2686 120),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,Z1785,(R u120 Z2792 120)⟩,⟨⟨Z305,Z3955,Z305,Z305⟩,(R u21 Z1143 21),(R u101 Z1995 101),Z3129⟩,⟨⟨Z532,Z4054,Z532,Z532⟩,(R Z1388 u92 92),(R u101 Z2311 101),Z3445⟩,⟨⟨Z749,Z4159,Z749,Z749⟩,Z1561,Z2577,Z3652⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1018,(R u37 Z1873 37),(R Z2858 u127 127)⟩,⟨⟨Z376,Z3975,Z376,Z376⟩,Z1193,(R u121 Z2093 121),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z558,Z4074,Z558,Z558⟩,(R u85 Z1488 85),(R u112 Z2358 112),Z3501⟩,⟨Z788,Z1591,(R Z2618 u59 59),Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3916,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u10 Z462 10),Z4013,(R u10 Z462 10),(R u10 Z462 10)⟩,(R u120 Z1228 120),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨Z621,Z4099,Z621,Z621⟩,Z1519,Z2395,Z3559⟩,⟨Z903,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u36 Z2657 36),Z3756⟩⟩,⟨⟨⟨Z181,Z3935,Z181,Z181⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u121 Z3040 121)⟩,⟨⟨(R u10 Z481 10),Z4034,(R u10 Z481 10),(R u10 Z481 10)⟩,(R u10 Z1296 10),(R u112 Z2256 112),Z3351⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,Z1541,(R (R u112 Z2482 112) u128 128),Z3603⟩,⟨Z941,Z1729,Z2700,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3862,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z985 u81 81),Z1811,Z2797⟩,⟨⟨Z332,(R Z3960 u127 127),Z332,Z332⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R Z3155 u127 127)⟩,⟨⟨Z541,Z4059,Z541,Z541⟩,(R Z1392 u92 92),(R u101 Z2322 101),Z3462⟩,⟨⟨Z769,(R Z4166 u127 127),Z769,Z769⟩,Z1566,(R Z2589 u122 122),Z3660⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3895,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1034,(R u37 Z1880 37),(R u120 Z2897 120)⟩,⟨⟨(R Z404 u80 80),(R Z3980 u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1213,(R u121 Z2106 121),(R u64 Z3214 64)⟩,⟨⟨(R u10 Z566 10),Z4081,(R u10 Z566 10),(R u10 Z566 10)⟩,Z1500,Z2365,Z3509⟩,⟨(R Z801 u48 48),(R Z1605 u127 127),Z2641,Z3716⟩⟩,⟨⟨⟨Z149,Z3920,Z149,Z149⟩,(R u85 Z1066 85),(R u37 Z1908 37),(R u121 Z2938 121)⟩,⟨⟨(R u10 Z469 10),Z4019,(R u10 Z469 10),(R u10 Z469 10)⟩,(R u57 Z1242 57),(R (R Z2196 u41 41) u59 59),Z3321⟩,⟨⟨(R Z644 u5 5),Z4114,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1525,(R Z2406 u48 48),Z3568⟩,⟨Z922,(R u37 (R u1 Z1672 1) 37),(R u36 Z2667 36),Z3769⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3940,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z516,Z4039,Z516,Z516⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2265,Z3412⟩,⟨⟨Z707,Z4143,Z707,Z707⟩,Z1545,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3610⟩,⟨Z946,Z1756,(R u37 (R u21 Z2720 21) 37),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3868,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z992,(R u36 Z1819 36),Z2824⟩,⟨⟨Z343,Z3965,Z343,Z343⟩,(R u85 Z1167 85),(R u36 Z2024 36),(R u64 Z3172 64)⟩,⟨⟨Z545,(R Z4064 u127 127),Z545,Z545⟩,(R u21 Z1462 21),Z2336,Z3470⟩,⟨(R Z775 u80 80),Z1575,Z2594,Z3666⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3902,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1039 u92 92),(R u101 Z1890 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u1 Z417 1),Z3987,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1218 120),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3227⟩,⟨⟨(R (R (R Z612 u74 74) u80 80) u92 92),Z4087,(R (R (R Z612 u74 74) u80 80) u92 92),(R (R (R Z612 u74 74) u80 80) u92 92)⟩,Z1507,(R u112 Z2369 112),Z3517⟩,⟨(R u21 (R u1 Z849 1) 21),(R u64 Z1621 64),Z2645,Z3722⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3925,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1076,(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨(R u10 Z473 10),Z4024,(R u10 Z473 10),(R u10 Z473 10)⟩,Z1256,Z2218,Z3326⟩,⟨⟨Z651,Z4119,Z651,Z651⟩,Z1530,(R u112 Z2415 112),Z3574⟩,⟨Z926,(R u101 (R u65 Z1703 65) 101),(R u120 Z2678 120),Z3776⟩⟩,⟨⟨⟨Z288,Z3945,Z288,Z288⟩,(R u85 Z1112 85),(R u37 Z1970 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z521,Z4044,Z521,Z521⟩,Z1341,(R u37 Z2278 37),Z3424⟩,⟨⟨(R Z721 u80 80),Z4148,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1551,Z2511,Z3615⟩,⟨Z959,(R Z1761 u100 100),(R u101 (R u85 Z2746 85) 101),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3835,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,(R u36 Z1774 36),(R Z2777 u56 56)⟩,⟨⟨(R Z296 u69 69),Z3951,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R u57 Z3117 57)⟩,⟨⟨Z529,Z4050,Z529,Z529⟩,(R (R Z1365 u28 28) u59 59),(R Z2299 u41 41),Z3436⟩,⟨⟨Z736,Z4156,Z736,Z736⟩,Z1558,(R Z2563 u58 58),Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1014 u28 28),(R (R u36 Z1842 36) u44 44),(R u120 Z2839 120)⟩,⟨⟨Z353,Z3971,Z353,Z353⟩,Z1180,(R u120 (R u112 Z2051 112) 120),Z3204⟩,⟨⟨Z554,Z4071,Z554,Z554⟩,(R u85 Z1481 85),(R Z2353 u48 48),Z3495⟩,⟨Z782,Z1584,Z2613,Z3694⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3910,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1048 21),(R u101 Z1896 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z450 65),Z4003,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,(R (R Z2169 u74 74) u122 122),(R u64 Z3271 64)⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u92 92),Z4094,(R (R (R Z617 u74 74) u80 80) u92 92),(R (R (R Z617 u74 74) u80 80) u92 92)⟩,Z1514,Z2380,Z3543⟩,⟨Z898,(R (R Z1654 u92 92) u128 128),Z2651,Z3752⟩⟩,⟨⟨⟨Z162,Z3932,Z162,Z162⟩,(R u21 Z1082 21),(R u101 Z1937 101),(R u121 Z3028 121)⟩,⟨⟨(R u10 Z478 10),Z4031,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u121 Z1277 121),Z2252,Z3337⟩,⟨⟨(R Z668 u69 69),Z4126,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1538,(R u112 Z2463 112),Z3591⟩,⟨(R Z932 u81 81),(R u36 Z1726 36),Z2688,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,Z1791,(R u120 Z2793 120)⟩,⟨⟨Z308,Z3956,Z308,Z308⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨⟨Z533,Z4055,Z533,Z533⟩,(R Z1389 u92 92),(R u101 Z2313 101),Z3446⟩,⟨⟨Z750,(R Z4160 u127 127),Z750,Z750⟩,Z1562,Z2583,Z3653⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,Z1022,(R u37 Z1875 37),(R u120 Z2886 120)⟩,⟨⟨Z398,Z3976,Z398,Z398⟩,Z1194,(R u121 Z2096 121),(R Z3209 u122 122)⟩,⟨⟨Z560,Z4076,Z560,Z560⟩,(R u85 Z1490 85),(R u112 Z2359 112),Z3505⟩,⟨Z789,Z1596,(R Z2619 u59 59),Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3917 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),Z1905,(R u121 Z2935 121)⟩,⟨⟨(R u10 Z463 10),(R Z4015 u127 127),(R u10 Z463 10),(R u10 Z463 10)⟩,Z1229,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3317⟩,⟨⟨Z622,Z4100,Z622,Z622⟩,Z1520,Z2399,Z3560⟩,⟨Z906,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u36 Z2661 36),Z3757⟩⟩,⟨⟨⟨Z184,Z3937,Z184,Z184⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u121 Z3041 121)⟩,⟨⟨(R u10 Z484 10),Z4035,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u10 Z1305 10),Z2259,Z3375⟩,⟨⟨(R u10 Z678 10),(R Z4132 u127 127),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1542,(R u112 (R Z2483 u80 80) 112),Z3604⟩,⟨Z943,Z1732,(R u37 (R u21 Z2710 21) 37),Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3863,Z35,Z35⟩,(R Z988 u81 81),(R Z1813 u100 100),Z2804⟩,⟨⟨Z334,Z3961,Z334,Z334⟩,(R u85 Z1157 85),(R u101 Z2000 101),Z3158⟩,⟨⟨Z542,Z4060,Z542,Z542⟩,Z1393,Z2325,Z3463⟩,⟨⟨(R Z772 u80 80),(R Z4167 u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1570,(R Z2591 u122 122),Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3896,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1036 u92 92),(R u37 Z1885 37),(R u120 Z2901 120)⟩,⟨⟨(R Z405 u80 80),Z3981,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u120 Z1215 120),Z2112,(R u64 Z3219 64)⟩,⟨⟨(R u10 Z567 10),Z4082,(R u10 Z567 10),(R u10 Z567 10)⟩,Z1501,(R u112 Z2366 112),Z3510⟩,⟨(R u21 (R u1 Z836 1) 21),Z1606,Z2642,Z3718⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3922,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1068 85),(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨⟨(R u10 Z470 10),Z4020,(R u10 Z470 10),(R u10 Z470 10)⟩,(R u57 Z1245 57),Z2197,Z3322⟩,⟨⟨Z645,Z4116,Z645,Z645⟩,Z1526,(R u112 Z2409 112),Z3569⟩,⟨Z923,(R u37 (R u1 Z1678 1) 37),(R u120 Z2674 120),Z3773⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3941,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z518,Z4040,Z518,Z518⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u112 Z2268 112),Z3415⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4145,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,Z1546,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3612⟩,⟨Z954,Z1757,(R u101 (R u85 Z2736 85) 101),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3872,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1001,(R u36 Z1822 36),(R Z2827 u56 56)⟩,⟨⟨Z346,Z3966,Z346,Z346⟩,(R u85 Z1168 85),(R (R Z2035 u48 48) u56 56),Z3178⟩,⟨⟨Z546,Z4065,Z546,Z546⟩,(R u21 Z1464 21),Z2339,Z3488⟩,⟨Z776,Z1577,Z2595,Z3668⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3903,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1040 u92 92),(R u101 Z1891 101),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z443 65),Z3990,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,(R Z2164 u122 122),Z3231⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4088,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z1510,(R u112 Z2370 112),Z3521⟩,⟨Z883,(R u64 Z1626 64),Z2646,Z3724⟩⟩,⟨⟨⟨Z158,Z3926,Z158,Z158⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨⟨(R u10 Z474 10),Z4026,(R u10 Z474 10),(R u10 Z474 10)⟩,(R u121 Z1265 121),Z2219,Z3327⟩,⟨⟨Z657,Z4121,Z657,Z657⟩,Z1532,(R u112 Z2417 112),Z3577⟩,⟨Z927,(R u101 (R u65 Z1704 65) 101),(R u120 Z2680 120),Z3778⟩⟩,⟨⟨⟨Z289,Z3946,Z289,Z289⟩,Z1129,(R u37 Z1971 37),Z3105⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,Z1355,(R u37 Z2284 37),Z3427⟩,⟨⟨(R Z722 u74 74),Z4149,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1553,(R u121 Z2516 121),Z3616⟩,⟨Z962,Z1765,Z2753,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
