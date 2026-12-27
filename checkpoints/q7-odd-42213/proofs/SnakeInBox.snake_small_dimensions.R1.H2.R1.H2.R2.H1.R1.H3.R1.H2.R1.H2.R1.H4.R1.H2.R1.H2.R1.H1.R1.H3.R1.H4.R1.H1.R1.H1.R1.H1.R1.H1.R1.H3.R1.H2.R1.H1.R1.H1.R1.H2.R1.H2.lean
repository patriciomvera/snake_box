import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2755541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506533) (lf 57349) (lf 57349)) (lf 106113677910161) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 110512261111943) (lf 109961632350236) (lf 110512261111943) (lf 110512261111943)) (lf 10920940892388331929636) (lf 630851) (lf 16040960177)) (node (node (lf 29139004497941) (lf 1925187) (lf 29139004497941) (lf 29139004497941)) (lf 11215908654132681343016) (lf 14027432081) (lf 3522823)) (node (lf 972865490711134344) (lf 12953542813) (lf 14832853147) (lf 3211583))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (lf 55528894308389) (lf 8412634141899923931268) (lf 130857387704486)) (node (node (lf 42333143965709) (lf 12214255651) (lf 42333143965709) (lf 42333143965709)) (lf 483375) (lf 1794243) (lf 2056419)) (node (node (lf 99516339658901) (lf 138553766936676) (lf 99516339658901) (lf 99516339658901)) (lf 12953460881) (lf 8043744303020015894674) (lf 3408153)) (node (lf 981886983952629915) (lf 1135012671697354908) (lf 68725718556749) (lf 3342663))) (node (node (node (lf 4765048839) (lf 3195259) (lf 4765048839) (lf 4765048839)) (lf 810742502202318980) (lf 127007486189767) (lf 876643)) (node (node (lf 96217938927759) (lf 100067638165556) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 14832738501) (lf 2056379)) (node (lf 118208171548823) (lf 169328347856932) (lf 990910679573102740) (lf 3522847)) (node (lf 10551960982613844549658) (lf 106115691372703) (lf 6376054815) (lf 3342673))) (node (node (node (lf 22541666164743) (lf 9664659472) (lf 22541666164743) (lf 22541666164743)) (lf 100616656707719) (lf 12101424440460528091144) (lf 15906480301)) (node (node (lf 1812111379) (lf 126456051843126) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 16040730831) (lf 991297)) (node (lf 1261025489527668744) (lf 105015642742935) (lf 119311441764553) (lf 3326251)) (node (lf 35736342749209) (lf 12953460897) (lf 761889) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (lf 106113677861009) (lf 97926681115943859833552900) (lf 1062975421309026468)) (node (node (lf 110511187370117) (lf 10469965852) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824421) (lf 745551) (lf 15973843120)) (node (node (lf 46732801155093) (lf 16913031292) (lf 46732801155093) (lf 46732801155093)) (lf 11879702697) (lf 5839167571) (lf 3244301)) (node (lf 50029859676187) (lf 16980074653) (lf 9224371956933029675162) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (lf 88255274378863047984037892) (lf 56630151028807) (lf 66527500755045)) (node (node (lf 112710479126669) (lf 1925155) (lf 112710479126669) (lf 112710479126669)) (lf 1532077) (lf 5436448837) (lf 1859763)) (node (node (lf 117110136316053) (lf 983147) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 1531274456545771588) (lf 3522841)) (node (lf 51129237069845) (lf 1564735) (lf 121510733455517) (lf 3457353))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (lf 30239724216359) (lf 127007083520135) (lf 1925347)) (node (node (lf 1187857) (lf 125356405981236) (lf 1187857) (lf 1187857)) (lf 1417357) (lf 15906480269) (lf 1711436586065690716)) (node (lf 100615985488019) (lf 169328347742228) (lf 188022797295698) (lf 3309861)) (node (lf 122606352326807) (lf 12953575583) (lf 14967070935) (lf 3473749))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 127005875364007) (lf 114912455614661) (lf 9298226494919463764140)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 16040845519) (lf 3195139)) (node (lf 1261025489527668744) (lf 104465886920854) (lf 119311374647496) (lf 3260721)) (node (lf 18143888220177) (lf 680003) (lf 6913040483) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (lf 303139) (lf 125908377215173) (lf 56631493189671)) (node (node (lf 110512261177481) (lf 100066161770526) (lf 110512261177481) (lf 110512261177481)) (lf 96768366002340) (lf 12175328519692063703106) (lf 15839396016)) (node (node (lf 46732801122309) (lf 13422755912) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766697) (lf 5839151123) (lf 3457297)) (node (lf 10404369013426501156891) (lf 12953428125) (lf 6241869853) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (lf 125905692598437) (lf 56629748359175) (lf 66527500754985)) (node (node (lf 17043571204103) (lf 100066832859176) (lf 17043571204103) (lf 17043571204103)) (lf 1417261) (lf 7315497029) (lf 8389615707)) (node (node (lf 117110136283269) (lf 16912449656) (lf 117110136283269) (lf 117110136283269)) (lf 3959840787) (lf 12544200348022960848916) (lf 3326235)) (node (lf 10805813397) (lf 34638576148511) (lf 139103053717661) (lf 3195211))) (node (node (node (lf 13355835527) (lf 3178881) (lf 13355835527) (lf 13355835527)) (lf 56627600613383) (lf 7896134315035445444742) (lf 68726792429613)) (node (node (lf 82209907429036952849072140) (lf 138550545711156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288719399) (lf 7449747535) (lf 16040845503)) (node (lf 118208171532423) (lf 99517749035156) (lf 122610110881943) (lf 3408169)) (node (lf 8191210140627843104918) (lf 12819292335) (lf 14967038111) (lf 3408215))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 1035923583082487942) (lf 114912455598217) (lf 16040911055)) (node (node (lf 7748434236364146507923) (lf 117660629778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452239) (lf 5436465225) (lf 3326211)) (node (lf 119307817394327) (lf 8254906427) (lf 1794139) (lf 3473717)) (node (lf 4362346525) (lf 1728707) (lf 1876069) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 117111747289221) (lf 13208364209916567142438)) (node (node (lf 7379454317793297612932) (lf 126454441230366) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 96768365985928) (lf 1925325) (lf 811091)) (node (node (lf 117108257235091) (lf 14362280022) (lf 117108257235091) (lf 117108257235091)) (lf 12953460909) (lf 14295916691) (lf 3490067)) (node (lf 120407194837147) (lf 16980025517) (lf 6241820701) (lf 3293509))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 98530627489893313900199942) (lf 57731139051561)) (node (node (lf 9961593105863934074886) (lf 126455112319016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315234853) (lf 14027432133) (lf 2072827)) (node (lf 100615582834835) (lf 12550856883) (lf 990910679573217476) (lf 3522845)) (node (lf 1302559) (lf 106115691405495) (lf 1826911) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 85771570872336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88859811120685952352403462) (lf 1646665) (lf 15906676941)) (node (node (lf 7674638256168252850316) (lf 109963377180726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243495) (lf 5302181903) (lf 15973728446)) (node (lf 7895918115861830975622) (lf 170428463505458) (lf 999917878962176150) (lf 3162411)) (node (lf 18144022470681) (lf 1581121) (lf 6376103969) (lf 3359067))) (node (node (node (lf 92918464454791) (lf 92369446043676) (lf 92918464454791) (lf 92918464454791)) (lf 26940786663461) (lf 972888033719779464) (lf 16040714415)) (node (node (lf 46730922074131) (lf 15772155968) (lf 46730922074131) (lf 46730922074131)) (lf 26941189333009) (lf 12396576851988690042896) (lf 3514795)) (node (lf 720660063086346376) (lf 1532059) (lf 104576584825608357357961242) (lf 3408183)) (node (lf 88521357631633) (lf 55530505183301) (lf 13134568226422340206628) (lf 3375461))))) (node (node (node (node (node (lf 155655) (lf 3539301) (lf 155655) (lf 155655)) (lf 88521223381137) (lf 55531042021381) (lf 129757741859012)) (node (node (lf 92918464454789) (lf 116558702215196) (lf 92918464454789) (lf 92918464454789)) (lf 10920940888539839889416) (lf 745549) (lf 16040730801)) (node (node (lf 46731190542357) (lf 983107) (lf 46731190542357) (lf 46731190542357)) (lf 11215841098488869093392) (lf 14027399313) (lf 3178761)) (node (lf 972865490711117960) (lf 16980123835) (lf 16846151899) (lf 3244351))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 55528088969221) (lf 8412670172895966150788) (lf 127008761233574)) (node (node (lf 9887797121270329483268) (lf 12885426211) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 876591) (lf 1925339) (lf 2056403)) (node (node (lf 117108525703317) (lf 15435915366) (lf 117108525703317) (lf 117108525703317)) (lf 7084346957107568115856) (lf 1744981) (lf 3424537)) (node (lf 981886983818403986) (lf 1135012671697289372) (lf 68725718556701) (lf 3375433))) (node (node (node (lf 9666409167489381498887) (lf 3219847) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 1026915284316102788) (lf 113812943986823) (lf 1007723)) (node (node (lf 113811198697607) (lf 105565196386356) (lf 113811198697607) (lf 113811198697607)) (lf 1417381) (lf 15906480325) (lf 16846119099)) (node (lf 100615582834823) (lf 169328347856916) (lf 1761367) (lf 3178789)) (node (lf 86441664369572614550798350) (lf 12953575607) (lf 6375989279) (lf 3375445))) (node (node (node (lf 40133852209159) (lf 138548129792016) (lf 40133852209159) (lf 40133852209159)) (lf 127005875314855) (lf 12101532526851584983048) (lf 139104127590605)) (node (node (lf 3422724115) (lf 12214689846) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 14966972615) (lf 211114555015232)) (node (lf 153933775577108) (lf 104465887019174) (lf 119311441764505) (lf 3178801)) (node (lf 2214846489) (lf 106115624206496) (lf 663585) (lf 3162463)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 725166411895472272) (lf 117111747322053) (lf 129757741613220)) (node (node (lf 110512261111941) (lf 138548935098396) (lf 110512261111941) (lf 110512261111941)) (lf 92919941079177) (lf 876623) (lf 130857723101360)) (node (node (lf 29139004465157) (lf 125357748158536) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783057) (lf 6107603027) (lf 3326221)) (node (lf 32437673615379) (lf 12953493677) (lf 1810525) (lf 3375425))) (node (node (node (lf 13221568645) (lf 3506547) (lf 13221568645) (lf 13221568645)) (lf 88255274414894044026257412) (lf 43435608825863) (lf 57731273498697)) (node (node (lf 112711552868493) (lf 983075) (lf 112711552868493) (lf 112711552868493)) (lf 1925293) (lf 7315529805) (lf 1728691)) (node (node (lf 99516339626117) (lf 1925240) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 12544200348022960848916) (lf 3244315)) (node (lf 10478164982626875818004) (lf 35738356244535) (lf 139103053766813) (lf 3490121))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (lf 56628003282983) (lf 127008023109831) (lf 2056427)) (node (node (lf 26939175854089) (lf 126455917625396) (lf 26939175854089) (lf 26939175854089)) (lf 1941677) (lf 8707854109071898083468) (lf 16980484317)) (node (lf 118208171532435) (lf 12148170917) (lf 188022327492678) (lf 3211559)) (node (lf 122606218043535) (lf 105015911309471) (lf 14967070879) (lf 3490133))) (node (node (node (lf 22541666230281) (lf 98966247473176) (lf 22541666230281) (lf 22541666230281)) (lf 127005338427527) (lf 110514274869385) (lf 1957999)) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 14966972559) (lf 3227907)) (node (lf 88520954929301) (lf 855784546461073558) (lf 119311374647448) (lf 3326257)) (node (lf 35736342732825) (lf 811075) (lf 106993846205060452603936802) (lf 3408225)))) (node (node (node (node (lf 106662426886276) (lf 3244397) (lf 106662426886276) (lf 106662426886276)) (lf 319523) (lf 117111478853765) (lf 13208364209916567371846)) (node (node (lf 110512261243017) (lf 105563719991326) (lf 110512261243017) (lf 110512261243017)) (lf 792726454291169416) (lf 1695949) (lf 1007715)) (node (node (lf 83417800140907063963435012) (lf 138551887888456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318390276241) (lf 6107586579) (lf 3522833)) (node (lf 10404369013426366930962) (lf 16980123821) (lf 68725718605853) (lf 3178821))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 56630687948871) (lf 57731273269289)) (node (node (lf 25840603766799) (lf 105564391079976) (lf 25840603766799) (lf 25840603766799)) (lf 3288703013) (lf 5167947789) (lf 8389615675)) (node (lf 6641530511650192507012) (lf 12282405043) (lf 1531274456545656852) (lf 3391773)) (node (lf 10537312397) (lf 34638307647519) (lf 139103053652125) (lf 3244363))) (node (node (node (lf 11208417415) (lf 3211649) (lf 11208417415) (lf 11208417415)) (lf 56628540203047) (lf 8486430125394151096454) (lf 13429720636300764741676)) (node (node (lf 82209907429036952849072136) (lf 105565330604086) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228259887) (lf 5436465167) (lf 16779165918)) (node (lf 118209782210711) (lf 1499191) (lf 119311441649815) (lf 3457321)) (node (lf 8191210140627843072142) (lf 12819292319) (lf 14966972575) (lf 3473751))) (node (node (node (lf 79791760533807327459983364) (lf 10201530392) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1035927981128999046) (lf 972891882211819716) (lf 16040911023)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 8781505959783715618958) (lf 5436448841) (lf 3350935)) (node (lf 88520954912905) (lf 8254873627) (lf 6376104027) (lf 3506485)) (node (lf 2214797329) (lf 1859779) (lf 57731139018789) (lf 3539297)))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (lf 29140078370853) (lf 125907840311429) (lf 13208364209366475784230)) (node (node (lf 1155085) (lf 10604183582) (lf 1155085) (lf 1155085)) (lf 385069) (lf 1695939) (lf 811059)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 106114751733905) (lf 14698602707) (lf 3522835)) (node (lf 102814874558611) (lf 16980025501) (lf 8389369933) (lf 3342661))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (lf 125906229502117) (lf 98531217785703672605851654) (lf 66527500509225)) (node (node (lf 9961593105864873598982) (lf 11275165736) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7315234829) (lf 14832771277) (lf 16980599003)) (node (lf 118207768879251) (lf 12282388627) (lf 990910679573217428) (lf 3359007)) (node (lf 52231030431771) (lf 106115691405471) (lf 6376087639) (lf 3178833))) (node (node (node (lf 1122313) (lf 86871082516496) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 40136939708425) (lf 15906676909)) (node (node (lf 7674638256168252850312) (lf 116560447045686) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468967) (lf 7449862223) (lf 137454927200446)) (node (lf 7896026202252887867526) (lf 170427993702438) (lf 972895731106496662) (lf 3195179)) (node (lf 18144022470673) (lf 1441187619047604256) (lf 778321) (lf 3391835))) (node (node (node (lf 110510650499207) (lf 98966515908636) (lf 110510650499207) (lf 110510650499207)) (lf 22542605918217) (lf 972891882211819656) (lf 16040911055)) (node (node (lf 46731190509587) (lf 12885884992) (lf 46731190509587) (lf 46731190509587)) (lf 35737416605737) (lf 14027448521) (lf 3547567)) (node (lf 7969714099905612644488) (lf 2056379) (lf 14967087323) (lf 3473719)) (node (lf 106113677910173) (lf 55531042054213) (lf 13134550210374361710628) (lf 3391845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893785) (lf 97926090784102505085681668) (lf 129757741858980)) (node (node (lf 110510650499205) (lf 125354795368476) (lf 110510650499205) (lf 110510650499205)) (lf 10920940892388331929608) (lf 876621) (lf 15906513073)) (node (node (lf 29138736029701) (lf 1597560) (lf 29138736029701) (lf 29138736029701)) (lf 11215908654132681342992) (lf 941365585509941392) (lf 3326217)) (node (lf 17044376608787) (lf 12550840477) (lf 14967070875) (lf 3309887))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (lf 55528894341157) (lf 1630279) (lf 130857387475110)) (node (node (lf 86321394720901) (lf 15301640227) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 2056371)) (node (node (lf 99516071190661) (lf 15436021862) (lf 99516071190661) (lf 99516071190661)) (lf 1466419) (lf 51132995624981) (lf 3473689)) (node (lf 981886983952621714) (lf 1135009372759752860) (lf 105181121517887267174711324) (lf 3408201))) (node (node (node (lf 9597689991) (lf 3277179) (lf 9597689991) (lf 9597689991)) (lf 1026919682631049348) (lf 127008023060679) (lf 1941739)) (node (node (lf 927837190414786694) (lf 13087703092) (lf 927837190414786694) (lf 927837190414786694)) (lf 11611185293) (lf 13758931085) (lf 2072701)) (node (lf 118207768879239) (lf 1387137825643986964) (lf 52232641470535) (lf 3195173)) (node (lf 10551960982613844549646) (lf 106115691307167) (lf 52232909938719) (lf 3391829))) (node (node (node (lf 40134925950983) (lf 85772107743256) (lf 40134925950983) (lf 40134925950983)) (lf 127004935774343) (lf 12101532530700077023240) (lf 139104127590573)) (node (node (lf 5570207763) (lf 12214796342) (lf 5570207763) (lf 5570207763)) (lf 16040468655) (lf 16040714439) (lf 3162371)) (node (lf 153933305774088) (lf 104465887019158) (lf 119311441666201) (lf 3211569)) (node (lf 2214846481) (lf 565315) (lf 1585318752055590944) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 864779649745649816) (lf 125907840344261) (lf 1892455)) (node (node (lf 92919001391241) (lf 92369580261406) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 745539) (lf 130857723101360)) (node (node (lf 46731190509573) (lf 126457259802696) (lf 46731190509573) (lf 46731190509573)) (lf 12953460911) (lf 5704933395) (lf 3211535)) (node (lf 50029859659795) (lf 12953493661) (lf 6241869909) (lf 3408193))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (lf 99517413531813) (lf 56630687899719) (lf 57731273498665)) (node (node (lf 918828892453732493) (lf 16912449571) (lf 918828892453732493) (lf 918828892453732493)) (lf 1532079) (lf 5436448781) (lf 137454121795762)) (node (node (lf 117108525670533) (lf 16912449643) (lf 117108525670533) (lf 117108525670533)) (lf 3959873587) (lf 1531274456545771540) (lf 3277083)) (node (lf 10478164982626875817996) (lf 35738356211759) (lf 139103053717709) (lf 3539273))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (lf 30239321546759) (lf 127008023044231) (lf 1941613)) (node (node (lf 44531361882121) (lf 12080472116) (lf 44531361882121) (lf 44531361882121)) (lf 15906218125) (lf 5436465223) (lf 139105000063196)) (node (lf 118209782145171) (lf 99517816152213) (lf 188022797295686) (lf 3309863)) (node (lf 7010483411371519295630) (lf 12819325111) (lf 14967038159) (lf 3539285))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298439) (lf 119310502125705) (lf 1648378493627121710)) (node (node (lf 14161207443) (lf 109964048269376) (lf 14161207443) (lf 14161207443)) (lf 12819226767) (lf 16040714383) (lf 3252619)) (node (lf 119307280507029) (lf 1531963) (lf 119311374549144) (lf 3375413)) (node (lf 2214830105) (lf 1614019) (lf 15504023779) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 417827) (lf 125907571875973) (lf 13208364209916567371814)) (node (node (lf 6198790635083801870468) (lf 109961766567966) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 92919873962120) (lf 1679555) (lf 1007699)) (node (node (lf 86321931657363) (lf 14228062292) (lf 86321931657363) (lf 86321931657363)) (lf 11879686313) (lf 14430150867) (lf 3358995)) (node (lf 10404369013426501148690) (lf 16980123805) (lf 6241820749) (lf 3195205))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 56630151012359) (lf 66527500738633)) (node (node (lf 43432789811215) (lf 109962437656616) (lf 43432789811215) (lf 43432789811215)) (lf 3288702989) (lf 7315628109) (lf 8255135803)) (node (lf 7822230220957683957892) (lf 12550840499) (lf 121510599237843) (lf 3440925)) (node (lf 14832345237) (lf 11732417495893935570990) (lf 995415378645057692) (lf 3260747))) (node (node (node (lf 13355901063) (lf 3309953) (lf 13355901063) (lf 13355901063)) (lf 56628540137479) (lf 8486466154191170060422) (lf 13429788191944845393964)) (node (node (lf 6493974569610265067656) (lf 12214362166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719375) (lf 6375989319) (lf 16779165886)) (node (lf 118209782145159) (lf 34638307680295) (lf 122609976533143) (lf 3506473)) (node (lf 8191210140077751713934) (lf 12819226783) (lf 1004422578034032798) (lf 3490135))) (node (node (node (lf 79791760605864921497911300) (lf 138548666662936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1035927981531652230) (lf 7969930299079227113608) (lf 1958095)) (node (node (lf 15944596496403) (lf 126456722931776) (lf 15944596496403) (lf 15944596496403)) (lf 1450033) (lf 5436448785) (lf 3416479)) (node (lf 119307817394325) (lf 1564859) (lf 6376087635) (lf 3522869)) (node (lf 4362346521) (lf 1613893) (lf 59930162274341) (lf 3195235)))) (node (node (node (node (lf 2483134469) (lf 3244399) (lf 2483134469) (lf 2483134469)) (lf 55528357437477) (lf 125908377182341) (lf 131407143297191)) (node (node (lf 15944059559941) (lf 138549069316126) (lf 15944059559941) (lf 15944059559941)) (lf 483373) (lf 1794255) (lf 679987)) (node (node (lf 117110136283283) (lf 126459138850916) (lf 117110136283283) (lf 117110136283283)) (lf 12953460905) (lf 14430134419) (lf 3178773)) (node (lf 120407060603027) (lf 16979959965) (lf 6241755165) (lf 3211591))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (lf 125905692565637) (lf 98531217821735768159698950) (lf 893035)) (node (node (lf 87420906365063) (lf 11275272232) (lf 87420906365063) (lf 87420906365063)) (lf 11879686309) (lf 15906513101) (lf 16980598971)) (node (lf 87421443301511) (lf 12550824083) (lf 972894631594852500) (lf 3408159)) (node (lf 52231030431759) (lf 12953575611) (lf 6376087583) (lf 3211601))) (node (node (node (lf 22541129293831) (lf 105562780467216) (lf 22541129293831) (lf 22541129293831)) (lf 96218610196615) (lf 44535120453641) (lf 16980484301)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243471) (lf 14027448519) (lf 1024121)) (node (lf 7896026205551422750854) (lf 170428463505446) (lf 999917878962077846) (lf 3244331)) (node (lf 2214846493) (lf 12953575601) (lf 778273) (lf 3490139))) (node (node (node (lf 92919001325703) (lf 100066027552796) (lf 92919001325703) (lf 92919001325703)) (lf 26940786663433) (lf 972891882211803272) (lf 16040911023)) (node (node (lf 46732801122323) (lf 138551351017536) (lf 46732801122323) (lf 46732801122323)) (lf 26941055115281) (lf 14027448465) (lf 3383707)) (node (lf 972865490711134356) (lf 12819325083) (lf 14832853203) (lf 3506487)) (node (lf 88521357598865) (lf 46734143692805) (lf 13134568226422339960868) (lf 3424613))))) (node (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 106113677893777) (lf 97926681079912863791333380) (lf 125909249589412)) (node (node (lf 92919001325701) (lf 126454307012636) (lf 92919001325701) (lf 92919001325701)) (lf 10920940892388331913224) (lf 647235) (lf 15973843152)) (node (node (lf 46730922074117) (lf 16912449603) (lf 46730922074117) (lf 46730922074117)) (lf 106114751783081) (lf 1728595) (lf 3178765)) (node (lf 32437673631771) (lf 16980074677) (lf 14698569883) (lf 3326271))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 47834058006599) (lf 1071983720075411622)) (node (node (lf 112709673787525) (lf 15435874339) (lf 112709673787525) (lf 112709673787525)) (lf 1433773) (lf 1679437) (lf 1859795)) (node (node (lf 117108257235077) (lf 138553901154406) (lf 117108257235077) (lf 117108257235077)) (lf 3691421747) (lf 51132995510293) (lf 3490073)) (node (lf 1286173) (lf 1135012671294636188) (lf 139103053766869) (lf 3424585))) (node (node (node (lf 10134560903) (lf 3309947) (lf 10134560903) (lf 10134560903)) (lf 1368103) (lf 118210990497927) (lf 1958123)) (node (node (lf 927837191354310790) (lf 109963242962996) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218149) (lf 15906611405) (lf 8389501021)) (node (lf 118209782161559) (lf 1387137825643986964) (lf 1540282755446358086) (lf 3227941)) (node (lf 10551960982613777399822) (lf 12953575599) (lf 12913148743045081579550) (lf 3424597))) (node (node (node (lf 22541666164741) (lf 86871619387416) (lf 22541666164741) (lf 22541666164741)) (lf 100617059360903) (lf 12101532530700077006856) (lf 130307497500845)) (node (node (lf 10109185075051814354963) (lf 138550679928886) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 12819226791) (lf 13893165199) (lf 3187075)) (node (lf 153933775577096) (lf 100617260679318) (lf 119311307448473) (lf 3244337)) (node (lf 4362346527) (lf 581699) (lf 1859683) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (lf 864779649745649808) (lf 112713432342661) (lf 57731273252903)) (node (node (lf 110511187435657) (lf 98966650126366) (lf 110511187435657) (lf 110511187435657)) (lf 792726454291169416) (lf 876635) (lf 15973613744)) (node (node (lf 46732801187861) (lf 13422649416) (lf 46732801187861) (lf 46732801187861)) (lf 11879702673) (lf 6107619411) (lf 3293455)) (node (lf 50031738740763) (lf 16980123829) (lf 8389369947) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 47833655336967) (lf 66527500755017)) (node (node (lf 918828892453707908) (lf 98967321215016) (lf 918828892453707908) (lf 918828892453707908)) (lf 128655344124076) (lf 6241755205) (lf 25233924200)) (node (node (lf 117110136348821) (lf 16913358972) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 1531270608053633044) (lf 3293467)) (node (lf 10478164982626875768844) (lf 35738356211743) (lf 121510330736797) (lf 3162443))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (lf 56628540153895) (lf 8486466157489772093634) (lf 68726792429645)) (node (node (lf 26940249612297) (lf 12080578612) (lf 26940249612297) (lf 26940249612297)) (lf 1433647) (lf 6376005711) (lf 16846282975)) (node (lf 100615985488007) (lf 12148056213) (lf 122610110881991) (lf 3375401)) (node (lf 8191075032088930599054) (lf 12819325087) (lf 122609976598687) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 125354526933016) (lf 40134926016521) (lf 40134926016521)) (lf 819750800968704134) (lf 119311039013061) (lf 1958119)) (node (node (lf 14161240211) (lf 116561118134336) (lf 14161240211) (lf 14161240211)) (lf 16040583343) (lf 1712209) (lf 3293443)) (node (lf 88520954929289) (lf 4228341787) (lf 119311240331416) (lf 3391797)) (node (lf 2214830097) (lf 1630403) (lf 1053968771944571074) (lf 3490145)))) (node (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (lf 811043) (lf 125908377247941) (lf 13208337187768711561254)) (node (node (lf 7379454313395251101828) (lf 125354929586206) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 96768366002312) (lf 1794253) (lf 1007667)) (node (node (lf 99516071190675) (lf 138552693194836) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766673) (lf 14698586323) (lf 3391763)) (node (lf 87421711769747) (lf 12148121757) (lf 8389369941) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 56630687883271) (lf 66527500738601)) (node (node (lf 43432789794823) (lf 125355600674856) (lf 43432789794823) (lf 43432789794823)) (lf 7315267629) (lf 7315496973) (lf 13946297033705294348346)) (node (lf 87421443301523) (lf 12148170899) (lf 119311307530389) (lf 3490077)) (node (lf 8117288054694580748428) (lf 11732417495893935505438) (lf 1135028616763637916) (lf 3293515))) (node (node (node (lf 13356032135) (lf 3342721) (lf 13356032135) (lf 13356032135)) (lf 88859811084653856798556166) (lf 8486466157489704943750) (lf 16980484325)) (node (node (lf 7674638247921714299016) (lf 13087719478) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449485359) (lf 7449731143) (lf 16779034814)) (node (lf 6715326495144419672198) (lf 1396149973036711974) (lf 999917878962176198) (lf 3522857)) (node (lf 1318945) (lf 7084410014100092207262) (lf 778333) (lf 3539287))) (node (node (node (lf 84122371432583) (lf 86871887822876) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 936859236700815496) (lf 1958063)) (node (node (lf 29138736029715) (lf 12885778496) (lf 29138736029715) (lf 29138736029715)) (lf 35737416622121) (lf 5436416017) (lf 3482023)) (node (lf 119307817394313) (lf 1532083) (lf 6376087579) (lf 3359031)) (node (lf 88521357631641) (lf 46734412161093) (lf 13134568226422340206660) (lf 3309923)))) (node (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 29139809902597) (lf 7822338331541218279556) (lf 130857387704518)) (node (node (lf 24740957921293) (lf 12080021539) (lf 24740957921293) (lf 24740957921293)) (lf 385059) (lf 1925327) (lf 1666398938913718322)) (node (node (lf 86321931657349) (lf 15301804132) (lf 86321931657349) (lf 86321931657349)) (lf 11879653521) (lf 14698569875) (lf 3375385)) (node (lf 120409073901723) (lf 864793395117523100) (lf 8389369885) (lf 3227975))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (lf 125906229436549) (lf 118211393167559) (lf 909419)) (node (node (lf 96216999387271) (lf 138549740404776) (lf 96216999387271) (lf 96216999387271)) (lf 1450157) (lf 14027432077) (lf 2056411)) (node (lf 100615985504407) (lf 1482805) (lf 990909030104334484) (lf 3490079)) (node (lf 10551960966121102983182) (lf 106115691372719) (lf 6376054863) (lf 3244369))) (node (node (node (lf 40133315338247) (lf 109960827043856) (lf 40133315338247) (lf 40133315338247)) (lf 127005338443943) (lf 12101532530700077023300) (lf 16980484269)) (node (node (lf 1204243) (lf 125356540198966) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 14966989007) (lf 1024065)) (node (lf 1253401) (lf 1396149973036711974) (lf 999917328870719638) (lf 3309867)) (node (lf 18144022437905) (lf 12953575585) (lf 761937) (lf 3244381))) (node (node (node (lf 110511187370119) (lf 105563585773596) (lf 110511187370119) (lf 110511187370119)) (lf 26940786647049) (lf 647245) (lf 16040960209)) (node (node (lf 15944596496389) (lf 876611) (lf 15944596496389) (lf 15944596496389)) (lf 35737416572945) (lf 14027432137) (lf 3490055)) (node (lf 972861642219094152) (lf 12953542837) (lf 16846135515) (lf 3522871)) (node (lf 106113677910169) (lf 55530236715013) (lf 130307497681061) (lf 3457381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x151a35bc6430d6d 0x16fc2a34933885a 0xccc1b249358866 0x24e62848548926f) (w 0xef61de83c7055d 0x153249dc84b0ff5 0x59c38f86fd0f9e 0x153249fc5c1127b)) (q (w 0x4241a149418b82 0x17342ab4943864e 0x251e42787ce928b 0x1a6c1ad49498f46) (w 0x20243be894b8c2e 0x1f4c3ea86f70df2 0x10b4319824f0a9a 0x253642787768def))) (q (q (w 0x58c1ac894f8e3e 0x254e0848951864e 0x312424c84b1091 0x1aa431040c585e2) (w 0x255e35186d292ab 0x14ec32b80330841 0x145c35d86cd0a72 0x256e4a3871e92b3)) (q (w 0x1a742a4495d8a92 0x2586193835892bf 0x14b24b1c6b90d99 0x5042ac49658a12) (w 0x4c4209853c92cf 0x25ae080834292d3 0x195c464496d8d3a 0xf1415748c991a2)))) (q (q (q (w 0x7fc0c043bb8776 0x25be2f48612878b 0x25c648885671229 0x212c399497390e6) (w 0x25d6094853a8e67 0x1f3e3e7884f0f85 0x25de28485470a56 0xbca4bcc84b0f19)) (q (w 0x195c4b1497b8cee 0x25fe47e88f312fb 0x209e37e88270d3d 0x17444c0c3c90dad) (w 0x202441287d29307 0x261e4a6876c930b 0xf0c4c4c66f0da9 0x226444e898b8d72))) (q (q (w 0xf4c1b4498d9122 0x264634c85fa931f 0x1f124c9c3d306c9 0x265e3f589959096) (w 0x14ae28485e50a56 0x2666476856711dd 0x1dba3f7c7f10fdd 0xd124bcc3db12f2)) (q (w 0x156a4cdc6f50ede 0x20dc3e3499d888a 0x6bc29887350f8f 0x265e4cb85e48e6b) (w 0x102c29c499f8a66 0x1744223855c9343 0x269610288769347 0x258a4d3c311055d))))) (q (q (q (q (w 0x102c2a049a98cba 0x26b63bb83569357 0x1cda4d7c3270689 0x1f9c3db46f98df2) (w 0x1cde15284910ebe 0x191c4d8c677055d 0x26d622380129367 0x195c4dbc6770d11)) (q (w 0x7fc1e483e29373 0xa9437987609377 0x1dbc42588328ec3 0x26fe28a853a937b) (w 0x17ea4e0c26106d1 0x17444b349c38d36 0x27162d8853a92cf 0x271e23c84b908f5))) (q (q (w 0x1dba4e4c2bd055d 0x241400949cb9096 0x1f2c3f88772920b 0xc9c2978345139b) (w 0x24442b28918939f 0x1ffc41287c893a3 0xda24e9c5fb0a5e 0xf3415749d584b6)) (q (w 0x1f2e3f887ca93af 0x20d24dac3ef1369 0x26544194835906e 0x276e427880493b3) (w 0x1aac1b349dd8ff2 0x27764ee861693bf 0xa924f0c69d0a5d 0x99414b475f8ebe)))) (q (q (q (w 0x147c0ce858893c7 0x147e18a8298833b 0xc46188822d0531 0x60a4f2c31d07c5) (w 0x6ba4f3c2050242 0xb1c34449e98b3e 0xa5a4f6c29913d7 0x20dc42649ef863a)) (q (w 0x26ae2d789aa93e3 0x181a4f9c11f0305 0x1b0c35649f58822 0x27de27f847c8d87) (w 0x1a741a149f98816 0x1e9e41b87a693f7 0x1ae436949fd8fda 0x280641786ea93ff))) (q (q (w 0xaba501c0050eba 0x1eca502c3870732 0x280624880051402 0xd02503c0230505) (w 0x20bc3d94a09864e 0x283619383569417 0x283e1c4839d055d 0x1bc2508c2210bf5)) (q (w 0xcdc07846f18de6 0x1c1c41f87ae8de7 0x1a642fb47078922 0x1bd43e287fb0a52) (w 0x1f1619c86ac8deb 0x1df43fdc7f10fa9 0x285611082809427 0x1ab250bc339055d)))))) (q (q (q (q (q (w 0x43c2964a198d76 0x19343444a1b8b32 0x88431c85fa943b 0x23cc1fd88ec943f) (w 0x137433084a49443 0x288e1f7868f0d12 0x289634782c10d0d 0x19a2513ca130a99)) (q (w 0xaba512c687144a 0x284c1ad4a298d82 0x28b6193854d1457 0x1eaa517c4dd0d1d) (w 0x1bec3944a318fe2 0xf8c1c883ba8e53 0xfec2944a3383f6 0x28de081887a946b))) (q (q (w 0x123e3c7c71099 0x26b2375c6ed0dd6 0x1a7429646ed8dfa 0x12f4334484d868a) (w 0x118a4d6c6890d1e 0x1ac0b34a398c72 0x1b0e28d86c29477 0x208a51cc0711471)) (q (w 0x285c1b24a3d8ec2 0x1bec3ab4a3f84d2 0x1dfe37d877e8eaf 0x26ba520c25f055d) (w 0x1bec3ba4a438212 0x1dd650182a48df7 0x118a3aec75d0549 0x1ecc2484a0380e2)))) (q (q (q (w 0x29161bf82ae8f67 0xe161cb8385055d 0x16221cbc8f910fe 0x66635f85cb0332) (w 0x1dbe3b7884b0e41 0x1e92523c2c30481 0x12ec3434a499276 0x293608483449497)) (q (w 0x1c943d4c8250f51 0x28de0848a36949f 0x29460fa81ed10fd 0x1c824a7c94f02cd) (w 0x1b940024a53932a 0x166429646e58dce 0x1d4a52ac88b0dcf 0x16e436c4753904a))) (q (q (w 0x2966515854a94af 0x28a252dc6fb1499 0x294c0b14a298c96 0x294c2964a5d8a5a) (w 0x24fe0f1893e94bf 0xd72391c8370e45 0x1ae436a4837875e 0x298e3b7834494c3)) (q (w 0x181a532c32706b5 0x1a742a54a67883a 0x1a2e300868a94d3 0x5a2535c07102cd) (w 0x18e41414a6d820a 0x1ddc1ad4a6f8442 0x293c0b346fd8dfa 0x29c619283648eef))))) (q (q (q (q (w 0x29ba539c41d0a81 0x65c0784a7580e2 0x213c3a74a778236 0x29ee1d78a0c94f3) (w 0x152a53ec5150ab1 0x2912509c35f1426 0xaa41d34a458716 0x261c1a143a18742)) (q (w 0x29fe3ab8280874f 0x17e2540c5150a79 0x12f43444a838d36 0xba40634a858d1e) (w 0x152c34c8612950f 0x40c2d189649513 0x2a3635486089517 0x36a547c30d07c5))) (q (q (w 0x168c2964a918182 0x61c0c487369527 0x294e5298160952b 0x2a5e004800702b1) (w 0x1ff254cc2bf07c5 0x53448247fd93e2 0x14b254dc05313e3 0x291254ec9390f9e)) (q (w 0x202a54fc38f125e 0xe441574aa18fe2 0x297c0b04aa38702 0x1e56421879494bf) (w 0x1eaa4c2c9850a95 0x293c0b047ab9542 0x15c1b34aa188ca 0x1a6430b4aa580aa)))) (q (q (q (w 0x2aa64a48462954f 0x152a555c5ed0c41 0x142421689650f9e 0x60c0148350955b) (w 0x202c30b4aaf824a 0x1f563ea869b0fe2 0x2ac61f183bf1545 0x2ace558830d1545)) (q (w 0x284a55ac30d1489 0x1b223eac54b0faa 0x20223e3c5310f8e 0x29e44024809904a) (w 0x284e2128626900b 0x5f23ffc8250ffd 0x150253cc181004e 0xb841f14ab78b16))) (q (q (w 0x2aee553854a9573 0x2af62a689471061 0x243255fc3c306c5 0x9ba560c63b0c62) (w 0xd86173836100a6 0x14f24e4c2e31391 0x1a8436a4ac38252 0x2a3a563c627158b)) (q (w 0x19bc3694a8f877a 0x2b2e35483509593 0x2ba566c5151585 0x1bc40024acf8992) (w 0x6bc04f8a948de3 0x24920edc1db0356 0x1bc2334ad1849e 0xf8c1df8a4495a7))))))) (q (q (q (q (q (q (w 0x2b5e05e80da95ab 0xd8c33b866f04e1 0xf444eb4ad98daa 0x2b6e11f835093af) (w 0xd8a56ec66b0da9 0xf4436a8adf85d6 0x17a430a4ae18d72 0x2b96161835095c7)) (q (w 0x576004800702b9 0x1e3a1bdc37b0d59 0xb841b4478f8f22 0x2ba64eb893695cf) (w 0x10b4575c5e90c2d 0x2bbe1e1893695db 0x2bc61998ae11409 0x90a579ca290da9))) (q (q (w 0xd4429e8af58822 0x294e529853295ef 0xaba57cc3bb07c5 0x2a4a57dc3930706) (w 0xab41d24afd821e 0x1a9436a43a5854e 0x2c062f6861e95ff 0x2b9e1df8ae707c5)) (q (w 0x119254ec5091539 0xc3457d4b039292 0x2c1e015853c960b 0x28a23a0c7910e81) (w 0x2c2636c86d70cee 0x101c2488a0b0f2d 0xccc09f89929417 0x2ad655a8ad49617)))) (q (q (q (w 0x1b5a56ac6a10c11 0x2c3651482af079e 0x2c3e48983fb1241 0x2c4601682c50485) (w 0x2a1a062c4ed0189 0xfbc22b4a87809e 0x113e1f7844e88af 0x17ba229c3ef08a5)) (q (w 0xfbc22845ef87e6 0x14861f8852088a3 0x107a211c3ed0845 0xfb4210441f87da) (w 0x11561f784548843 0x2b32334c6450cd1 0x18f432a4acd8ac6 0x194e31e86528cab))) (q (q (w 0x95a12cc21304b1 0xf9420442578426 0x101e1f284068813 0x10f221cc3e70871) (w 0xf9c21d443d87ce 0x19b631f866c8877 0x17aa202c3e50809 0x84411445eb8c82)) (q (w 0x8ae108822a8453 0x278a4d1c1511345 0x18ac57649e38102 0x27b618a89ec95db) (w 0x2562155c2ab1445 0x1bbc00249598942 0x1637480048ddf 0x10a374c6ff0085))))) (q (q (q (q (w 0x1c5407340438e02 0x1c0638b80e68dff 0x39a38ac71901cd 0x1d6415240e78e36) (w 0xa963ad82a48e2f 0x124238cc7af0921 0x1ed4248471b8f62 0x1d6e3db84908eb3)) (q (w 0x15e2248c7b90921 0x1f6c2bc47af8fb2 0x15e63ee85788f63 0x17aa3dac7f50bd5) (w 0x20a434f45eb8fee 0x1ee6416869e8f6f 0x1ada34fc82b0d3d 0x210435b47d9908a))) (q (q (w 0x1ade42386b68fb7 0x1bfa39dc84f0e75 0x213c3d746ff909e 0x1c0642587008f5f) (w 0x1eda3d8c84b0f61 0x209438847b79096 0x1c9e3f887268e23 0x1ba239fc7f10e7d)) (q (w 0x1fc438a46e98fe2 0x15e63f885788e2b 0x1c4a39cc7910e71 0x1e4402147138f22) (w 0x39e3c880e68087 0x20623c8c83f0fc5 0x20fc38b47dd907e 0x1c6641f87188e2f)))) (q (q (q (w 0x20423a2c8430e89 0x210c00247e39086 0xa9642182a4800b 0x1ed238dc8430e35) (w 0x210c3ed47b59086 0x1d1e41787468fb7 0x1e7a3cbc82f0f2d 0x207c3b4479f905e)) (q (w 0x1d6640f87588ed3 0x1cba387c7e70e1d 0x1f9c3cc472f8fce 0x1bbe3f386ee8f33) (w 0x1e1a3adc7e70eb5 0x1e2439847878f12 0x1c163c487048e63 0x1daa385c7890e15))) (q (q (w 0x126c009476b8f12 0xfc61f880128937 0x4a1f6c3ed0025 0xfcc00943ef87de) (w 0x125624a801287e7 0x4a250c4a10025 0x2424009478991d6 0x1fc646b80128fcf)) (q (w 0x1292009c8c50025 0x2c25240118022 0x3e00784a48017 0x1ed2252c2170bd5) (w 0x28fc1b445eb842e 0x1fd624b89588f6b 0x1fde0a181390f11 0xd02408c2210bf9)))))) (q (q (q (q (q (w 0x11f240cc2211386 0xa4121481f8822 0x2062412c35115ca 0x241240cc9cb1276) (w 0x24ac005800f0022 0x50c09c83ec9053 0x50c09c89049057 0x20be1d78358905b)) (q (w 0xd6241fc2630c45 0xc541cf48418efe 0x195c36686910d7a 0xcd432d83a29087) (w 0x8d456583510c0a 0x1b0457283a2908b 0xcdc1a848478d4a 0x275c1b2484b846a))) (q (q (w 0xadc2588736909f 0x23162fc85fb0c7a 0xf5a46bc66f0d11 0x1ae44ff86d705de) (w 0x144421786ea91d7 0xd42484c5490a9a 0x18d448949598466 0xf344e449c39242)) (q (w 0x255414b829506c6 0x25521e6c2630cde 0xe9c4b04a238cde 0x28fe1d783a7864e) (w 0x188432d825f1451 0x17b433788d70daa 0x2c141e383e29627 0xbb406a4b1595f6)))) (q (q (q (w 0x1e4c2024b1785c6 0x14342858a009633 0x16640818a529637 0x26544f08342963b) (w 0x9443ba49e19396 0x1ae436b424b8496 0xc5c18582ae963f 0x2c86351855a862f)) (q (w 0x2b8a591c0ff02d1 0x8441404b25849e 0x1ca40b34b278426 0x2cae07c81629653) (w 0xd92596c32f06b1 0xccc597c1530782 0x2cce2c685289663 0x22461e183c91121))) (q (q (w 0x20a259ac3c91135 0x2c7c2748b378b92 0x1a741ac4b3994c2 0x26544a6852d1677) (w 0x2cf60b187210e3e 0xfb2262c4c5015d 0x101259fc447023a 0x2d062fb85f90446)) (q (w 0x1e225a1c0f302c5 0x3d40b14b458262 0x2d261278616968f 0x26825a5c43f1289) (w 0x3d437749a18b5a 0x3c0088788969b 0x8541ad4b4f8016 0xfec23342138426))))) (q (q (q (q (w 0x9341ad4b5180e2 0x29404280dc96a7 0x2b5e03d8ad696ab 0x7b45288b3110f9) (w 0x2d66030816696af 0x84410b85f91149 0x78c5ab8876842f 0x40c0b14b5783da)) (q (w 0x249a5adc38d1116 0x2d76212844512de 0x4bc5afc5610a75 0x2d8628a887f11da) (w 0x24122e7c5cf0ab9 0x16da5b1cb5515ae 0x5544f84b658af6 0xfa41f2852893e3))) (q (q (w 0x2da6079816896cf 0x2c7a5b5c72916b1 0x2cc444e4b6d87a6 0x19543f1876496df) (w 0xadc2558b71860a 0x1c64407865496e7 0xb44033828296eb 0x1dac3cc8305080a)) (q (w 0x12c432a8817102a 0x2dd22fac2b70bea 0x1c5c3b1476b8c7a 0x842fe4b75860a) (w 0x13e438c87ba96ef 0x1c6c1f58b4096f3 0x1e5627c87bd0f2a 0x1e6a3dec2b70ca9)))) (q (q (q (w 0xf9401084050de2 0x2dee33789fe9683 0x9f41ad4b7d91c2 0x2dfe394877f02ce) (w 0x28e61f383e51471 0x17ba5c0c6410bf1 0x27fc19986ad0cde 0x23e446985150d72)) (q (w 0xbac5024b8391de 0x2c9447a4b858c8e 0x2e1e4ff866b0cde 0xf0c5c4c38b1611) (w 0x5540a687e69717 0xb4c168835c971b 0x142c51a84f8971f 0x193c20086f49723))) (q (q (w 0x1eec53584f89727 0x174444947bb8e32 0x2e5e5be88e6972b 0x59a5cccb311319) (w 0x224a5cdc5f904fe 0x2e6447e8b9d96da 0xb445714b9f972e 0xcb45bf42d785ae)) (q (w 0x2e1c47e4ba196ea 0x19c0838168970f 0x2e965c78ba09747 0x17e45d3c7ff1071) (w 0x1c025d4c5e90d5e 0x143407c818b0662 0xc145ba8765000a 0x14cc2008b1a8317)))))))) (q (q (q (q (q (q (q (w 0x2d6a198cb670a5a 0x20f43948701871e 0x2d6c081839696b7 0x2e8c0c582cf0662) (w 0x2d64419899516ce 0x238a0c5c83d0e52 0x1aba198c8f71716 0x28020c5c3310316)) (q (w 0x14a4296840101f2 0x26545d18b5916ce 0xe5e41e88330e52 0x23120c5c5b90315) (w 0x2d9c13f83970546 0x59c34d869d065a 0x1ca45bf89951276 0xa8e357883d1066))) (q (q (w 0x24ec1f486991189 0xacc3578833072e 0xcc40c5829d0536 0x228a0c5c5b90546) (w 0x2ea214dc8ad071e 0x120c57187bd04f2 0x276c16b85c70cda 0x184a13cc6af1062)) (q (w 0x1f7413c84d509b6 0x1d943b187e30f22 0x20c44ed82d7060a 0xc1213cc5e90d5e) (w 0x171c3f28769171e 0x2e3a151c83d0efe 0xcc6357883d0efe 0xa8c198848f1741)))) (q (q (q (w 0x2e92151c6af107a 0x20f43bf82a30916 0xa6c13c8b9f0d5e 0x1a6c5bf42798b72) (w 0x20f4419893b0bf2 0xacc5d48b9f0d5e 0x9e62dc8279056e 0x222a151cb8311f9)) (q (w 0x3d4198c38f071a 0xa6c1828765000a 0x122e5c58b96872f 0x59c033839705ae) (w 0x1ca44ed8b5902c6 0xe5e357883d1062 0x122a247cb8b11a9 0xe5c15b82b31752))) (q (q (w 0x17e2151c2a3091e 0x1c413f85fb0bea 0x2dfc49d81670d36 0x20f441987290eae) (w 0x170c0c582a30d5e 0xa6c2ee82790b7a 0x62e37086dd0b72 0x9e63578b291079)) (q (w 0x20cc35742a380d6 0x1c9c41d86ae872f 0x1774151818a8917 0xf4c2e886d68317) (w 0x224c469848f8d72 0xe345ab45c791fa 0x17945b98b9a8beb 0x24ec4ed87ef05ae))))) (q (q (q (q (w 0x20cc418883b0e52 0x1d8e2f486af107a 0x1da62e385f5173e 0x1da43b185d11319) (w 0x17d415185c70bea 0xe6c52845f58b8e 0x1d8e0f6833111fa 0x9fc34d8b730bf1)) (q (w 0x1dfc0b38b7f171e 0x19bc53047698e52 0x1f8e2e8889c8f23 0x1ef23f2c4a90809) (w 0x1e6c3f285fd0956 0x12ae37586f11026 0x20cc49d87630ed1 0x1b8436e86af107a))) (q (q (w 0xa7c5b9821691ab 0xa7e1b883b6842f 0x17da4c6c66f0d1d 0x28ec46a4a018bd2) (w 0x1ca43f787630bca 0x17d4357883d1076 0x70a2fac6dd0dc2 0x122426983b50326)) (q (w 0xfec18284f9053a 0xed65b986f50952 0x64c24484831721 0xa8416982d50386) (w 0x1cac3b387bf076a 0x3e408186eb0f06 0x2d9c5d18b5902c6 0x1c414142a1932a)))) (q (q (q (w 0xacc5d484ab04b2 0x143b3874b060a 0x2dda1dacb730dd6 0x1ebc3dd44838446) (w 0x17f434986410952 0x6fc13f84d30bf2 0xed407280e102ce 0x2dcc0b1848316b2)) (q (w 0x123451c879481c3 0x38424388ff0902 0xb540e240e196e6 0xa8407081bf85a6) (w 0x28c43f785e5042e 0x1ca43ab87411276 0x20f441988311076 0x234a070c1e30d5e))) (q (q (w 0xa864738217871e 0xa0c3a988390d5d 0x1ac0f1827885ab 0x1ac3b440e181c2) (w 0x24ec3f781670bca 0x20f4419883b0e52 0x17d40f180e10d5e 0x38637086dd0316)) (q (w 0x62e25784b50bf9 0x1f8407c80f50b49 0xed63d987590dd6 0xd8a240c2b716e1) (w 0x14545af44838666 0x1ef43b08816890f 0xe3c47b448d8c7a 0x2d022fac92d0957)))))) (q (q (q (q (q (w 0xcb41ad47618a4e 0x1d9e2f080e08ec7 0x171a3b4cb6111dd 0x17da3c1c2a11732) (w 0x19bc36c4795896a 0x1eee49387e30f5f 0x1eec36c866b1649 0x1eee44e87e30792)) (q (w 0x1da213fc27f04f1 0x16342c887698662 0x16743b447e18b16 0x1843f083b50b2a) (w 0x59c0b1807100ce 0xe3c5b743b58b16 0x1f7c2d247e18b8e 0x1d8420280f50f2e))) (q (q (w 0x12042fe45a58a4e 0x20cc3a0893b037e 0x121c48b4481907a 0x120435747df9226) (w 0x11fc24487e10b4a 0x1c4033806100d6 0x122c0b38163076a 0xd921dac2a10bea)) (q (w 0x120619985c71122 0xed62eb827f0769 0xcbc03887610bf5 0x2dfc0b381630d36) (w 0x24ec0c58b6b0e52 0xed4357883d1066 0x386070876704fe 0x384483838f11d1)))) (q (q (q (w 0x111430f40e18536 0xa6e28a853e84ff 0x3821dac50308ed 0x1c423240e18dc2) (w 0x1d8631e8b808b4b 0xfb23b3c4f108c9 0x1c40b447e1806a 0x236c24388d891ab)) (q (w 0x38636e80e0890f 0x248246cc01f0505 0x23cc46dc6dd071e 0x1b6a070c0e10dc2) (w 0xfd414d48ff8cde 0x88c03382869473 0x2d5e39381629653 0x14ec29c8b3f0ab5))) (q (q (w 0x23b428a856112d2 0xe3c4734b3f91de 0xa6a59fcb3f126e 0x1e2447788ed0826) (w 0x1f7c0aa814d071e 0x2d144774487890e 0x2d6e09887e6968b 0x5545a2838f122e)) (q (w 0x2cfc24380e90542 0x1d4c142448780e2 0xd8c0b382470e4a 0xe6c43f4b3f8666) (w 0xcc45afc8fd168b 0x2d9e518883a96c3 0x2dae47c8af111f9 0x2dbe3aa872702cd))))) (q (q (q (q (w 0x2a7a5b5c6dd16d5 0x121e2438b71877e 0x2dac2438b71167d 0x1b7415086dd0b16) (w 0x1892243c6e101c2 0x1c43b44b3f8cde 0x2d0c29d476982ce 0x28e25b5c5150ac2)) (q (w 0x13c40b4846701e6 0x1ecc5b588ed00e2 0x23a447b88ef0dd6 0xe3c3ef4a3996b2) (w 0x20f43948b430fbf 0xe3c4834b438d5e 0x2dc61c7891696d7 0x28c451c80711685))) (q (q (w 0x1abc41d883d0e52 0x118c278843c96e7 0xa6c3ef83f508ce 0x5a414280f3049e) (w 0x143ce8b7116e6 0x16745a38a3916d6 0x2ca436e87690b22 0x1d5c5188b59164e)) (q (w 0x1abc41e883b0e52 0x1b842c580e1090e 0x121e1cd88fc81c3 0x2d822c8c30d055d) (w 0x1b8407085970b32 0x1b745af40e18bc2 0x1f7e47c8b4e8ed3 0x27fc2e685c91352)))) (q (q (q (w 0x1b7447e8a050cee 0x58a51cc6e111f2 0x2c9e357883d0e52 0x2afa5a1c6dd1685) (w 0x122c0b44b478666 0x2dae0388278969f 0x234a51cca391686 0x29841d489d7167a)) (q (w 0x40c1cc8a050cee 0x23e447e848710fe 0x38607086e10dba 0x1b7447e44879472) (w 0x122c3804b3d8dc2 0x22743f189808e03 0x1c0636e87009303 0xcc2243c4871472))) (q (q (w 0x7d43b44a398dba 0x121c0f68a3903da 0x13e438587c0890f 0x1f7a385c4ad0146) (w 0x16b42d385611696 0x2cf447788ed0a2a 0x19ac51247c18dc2 0x155c29e8b5d0982)) (q (w 0x218c28a85610a06 0xe3c48b8913125e 0x13042db4b4380d6 0x15840d38b5d8a7a) (w 0x245c48983310a2a 0x3cc5a1857b071e 0x1ca44ed816702c6 0x1f04357883d1062))))))) (q (q (q (q (q (q (w 0x19d44ff47c18dba 0x9c25b8c5cd1687 0x120c44e815515c2 0x18341998b310902) (w 0xa863c182a11122 0x12062438b6b0f81 0x1abc241c8091071 0x171c5ca8b87090f)) (q (w 0x38607084808b8f 0x20c44ed838f0f75 0x40c19847838d5e 0x120438080e08f77) (w 0x7d436e85c681c3 0xa82240c0e103c6 0x7d413b86dd0f06 0x38624080e103c6))) (q (q (w 0x23ca150c01107dd 0x171e07084818dc2 0x1c063ad88150ca5 0x1e0e21e879f0f65) (w 0x38607088db0b8d 0x12022e3c4ef08f5 0x18dc46d80e10c6e 0xbec3af40e181c2)) (q (w 0x9a4310448185ee 0x1b8447847c18ce6 0x2c2246dc0e11073 0xe3c48d4ae1877a) (w 0x38607088db0dba 0x1b6a0fcc1f916c5 0x1b7c47d48db8d42 0x2bda5b1c0e11663)))) (q (q (q (w 0x25a419b811d15ca 0x111c0aa855a95ef 0x13fc205847496e7 0x156c2e480471052) (w 0x111c28a8b4b0aae 0xe644eb86d696ef 0x14542af4b7f8d72 0x1ca45b4829a9703)) (q (w 0x1a3425d86cc96d3 0x173417188290cba 0x19dc4ff86d50b92 0x24c449586b9140a) (w 0x2e1e1fd89149707 0x2e462d985ab1051 0x38448c8b631705 0x1b3c1f08a8496c7))) (q (q (w 0x17242e68ad91052 0x2bbc5c58ab502aa 0x2b6649583330786 0xd841ae862715a1) (w 0x1b4c36c86a10752 0x2c94492436184ee 0x206c33683610cde 0xfe4212871b0abe)) (q (w 0x1ea45c7846708ca 0x1c7c392894d13b6 0x24a42de85c302ce 0x16e403886391206) (w 0x12e425d8b6886c3 0x19845928691101a 0x19bc35f89251052 0x1b5c584866b0cea))))) (q (q (q (q (w 0xd8444d83c90db2 0x247c31c85150bb6 0x2b64472891100e2 0xd8617a85b904ee) (w 0x176c0b38a4f16a1 0x247c31c8361122a 0x1e0a1b0c91100e2 0x1194127824d07f2)) (q (w 0x1d4c3d4828508ce 0x16f42e181670e4a 0xa122e1c0710c72 0x93c5928783900a) (w 0x293e335866f124a 0xf2444d85db0b85 0x24a41b08a4f0db2 0x1c448f86391206))) (q (q (w 0x9dc56c88e51222 0x3845b189190b72 0x1c943d4846686c3 0x167c1c688888b87) (w 0x17e434986c88bb7 0x212449d82b70566 0x7040c7871a95a3 0x2dd418283b10eca)) (q (w 0x13dc27884f315a2 0x1cec3f681bf0bca 0x59c390871f0e46 0x6fe1c58ae0831f) (w 0x176c0c7889b0ba2 0x240c49589291156 0x1c448f863907b2 0x9dc56c88e51222)))) (q (q (q (w 0xc341de8af2831f 0x112c31343058632 0x198435086bf1052 0x1cee4958ae10da6) (w 0x109429c8b8708c5 0x1b54563854f0d46 0x198426184c7077a 0x1cec2e485cd1052)) (q (w 0x93c27789250d1a 0x1fb414285e5048e 0x1c9439187530f52 0x24ac31c8a4f060a) (w 0x247c0c785db02ce 0x2b64472891100e2 0xe3c498418f84ee 0x38448c8361031e))) (q (q (w 0x93c141418f96c6 0x24ac2dc81be86c3 0x6fe49581be8bb7 0x176a391c94f06b9) (w 0x20922edcb6301c2 0x103c27f8475004e 0x15442aa8a9b1052 0x2bbc55f85c90b9a)) (q (w 0x185a39dc3331716 0x17a43168b2509ae 0xecc3ba44d7849e 0xd6c1ae832d065e) (w 0x253e3378a848eeb 0x87414082b70bf1 0x1dfc3ab893b0eea 0x1a7a3bac80d100e)))))) (q (q (q (q (q (w 0x1ac42c7818d0af2 0x1c6c498832f0a26 0x1a343ce865d000a 0x185c26b866b0872) (w 0x24a44558775164a 0x93c2f484a71206 0x253c492818d8c5a 0x18403588610642)) (q (w 0x10e627f845900ce 0x15e63378305129d 0x63405b84350dd1 0xa1414182f50446) (w 0x135c406880b0eae 0x87451e40b7849e 0xa0c19683b30cda 0x1d4c1ad835d164a))) (q (q (w 0x1c7c392894d13b6 0x59c31680b7049e 0x13fc21c8579124a 0x17442e6889b1052) (w 0x1cec47281bf0b92 0x24ac49488ab04ee 0x2d8c0708919123e 0x2de2ed818f08b2)) (q (w 0x20a20c6c4ef0bc9 0x23ea0c7c4fb09fe 0x7b40fa8889071a 0x264a05bc0e1016e) (w 0x130421040e182a6 0x4740dfc53b0a7a 0xbbc58644358012 0x10e61cc8b1f13fe)))) (q (q (q (w 0x18922edc6b90d59 0x2e8c375469f8ce6 0x2032374cb591656 0xf54584473b8efe) (w 0x202e2858b328eeb 0xa12376c6ed0e9d 0x1e0c30b494f96de 0x1e0e31685e9049e)) (q (w 0x164251ec4e50db5 0x1bf438f45918632 0x2a6e1cc83bc949f 0x179256cc6a506a1) (w 0x24ec2fb4af38fd6 0x10fc22382a09657 0x2cce08e83ee8543 0x11f25a8c51512d1))) (q (q (w 0x108c23c4b63881e 0x19242f749c7938e 0x11ec01584728bdf 0x2da608e853c8c93) (w 0x258a5c1c6770da9 0x1b525c3c65d0b5a 0x17da5cac67707aa 0x2e661fc8b978c9e)) (q (w 0x7125cdc4c30841 0x94c1ab4b9f875e 0x9541ad4ba1875a 0x2e963af86ef1747) (w 0x134626884cd0c25 0x155a5d5c81b0cd9 0x19bc30f4bad8b92 0x2ec62728452975f))))) (q (q (q (q (w 0x2ba5d9c7ef1075 0x9606c80db004a 0x13ae275804d018d 0x1b325dac4e308ad) (w 0x1a643e34bb78cae 0x1f2c29846938d26 0x1b242fb86951002 0x51c0be45318d26)) (q (w 0x1f1e33783048d27 0xd1a5dcc6590d21 0x51c2ac4bbb8df6 0x2efe33b8afa977b) (w 0x18741384bc194c2 0x156a5e1c05705d6 0xfc24efc14713be 0x138c2294bc580fe))) (q (q (w 0x22e25e4c559178f 0x2bd25e5c8b50c5e 0x2b2c3034af58826 0x1b943c98406979b) (w 0x31606286da880f 0x1e4e1a88ae50485 0x3125e7c5170a7d 0x2a9c49940c58d4a)) (q (w 0x196c11d8604954f 0x2f4e0878a9c97a3 0x28d25eac3d50dad 0x18125ebc9330f9e) (w 0xbbc56f4bd98bda 0x2f6e28a855a95bf 0x13ac0ac804701ad 0x2f760e485510416)))) (q (q (q (w 0x2f025efc0d70415 0x13bc3464a9b9536 0x2f8e216854c97c3 0x1daa5f2c05304e1) (w 0xb9455142b98572 0x2f9e51983c90db2 0x1b6436b8adf1451 0xb406a4be993ae)) (q (w 0x251c4ed8a8897d7 0x2fb62dc89389513 0x14ca095c12b15b5 0x15d42964bef87f6) (w 0x253441845738ae6 0x2fce2f686ac97e3 0x1dca5fac3270685 0x2fde1a18b5796ae))) (q (q (w 0x14ea5fcc10103d6 0x2c725fdc5390066 0x4040b14b1d83da 0x2ffe0fa816297fb) (w 0x286c600c9cd0685 0x1b62602c10f1807 0x30042974c078cee 0x302e41886ae9813)) (q (w 0x104c2a04c0d928e 0x110430f4c0f825a 0x158c4b34c118cf6 0x43c1a14c138a2a) (w 0x305e36e8906982b 0xe5a5b3cb670d5d 0xb1c1204c199276 0x3076049817e9837))))))))) (q (q (q (q (q (q (q (q (w 0x6824dfc563137d 0x104429e4c1f86f2 0x19d42e986d89843 0x336066870a9847) (w 0x200a385c8410fad 0x1ae45ca484194fe 0x2e5637d880294ff 0x30962ac84e30ab5)) (q (w 0x5e2613c77f12c1 0x14f20fec1fd011a 0x14ea614c53b0982 0x112c4a24b5d96ba) (w 0x30b633a86d89857 0x1562617c3a907c5 0x2eba618c55700aa 0x14c2ad4c338bda))) (q (q (w 0x30de0368166986b 0x268261cc07d052d 0x27124d0c5150ac2 0x14542b18c3b8246) (w 0x30fe27d847c987b 0x1aba620c31d1871 0x112423c4c438c76 0x311e3518c30988b)) (q (w 0x9d2624c31d0d21 0x312e14c82950612 0x14ea626c6370d5d 0xb8c3464c4f8a32) (w 0x314e28c8c2098a3 0x1aba62ac5ed0c0d 0x138436c49d993b2 0x24c23d4c5789be)))) (q (q (q (w 0x316e222862498b3 0x267262ec51b1861 0x24c412499d8a3a 0x318605480dc98bf) (w 0x19d45304c638a02 0x319e27d868e98cb 0x31a608081ed17ed 0x10442394c6b864e)) (q (w 0x1a22636c43f09f6 0x114c2ab4c6f8cf2 0x30a42db849d0af6 0x305e60b890298e3) (w 0x2bec639c3c71705 0x240437088e90d72 0x2e0a480cc171206 0x4a44df4c178d72))) (q (q (w 0x31d628d8558937f 0x180a63bc6a70c05 0x306e35386071836 0x602629c11918a5) (w 0x196c3054c7980fe 0x31f616d866c98f7 0xf4c4c986a50dad 0x32061e1836898ff)) (q (w 0x277a641c26306cd 0xd424efc0490096 0x5fa642c235022e 0x196c3024c5f98be) (w 0x32261e9836a990f 0x11cc32484c30845 0x323608481629917 0x2c1632b8b050d11))))) (q (q (q (q (w 0x269a647c95f06b5 0xc2434449a7860e 0xa5a648ca0f0ce6 0x115a649c25f0612) (w 0x11cc23e84e50096 0x10b413d8462992b 0xd41204c9795da 0x3f408886f09933)) (q (w 0x146408e86f29937 0x327e4eb8a60993b 0x2534650c95f06b1 0xdd41574ca3928e) (w 0x2ff2652c6cd0596 0x146c5d64bfd83b2 0x24c2b38182975b 0x199e3338608994f))) (q (q (w 0x1bbc3a38b530451 0x152a114c75f0eba 0x1dfc4a3835b0082 0x10ea654c83d1062) (w 0x1fec49c4cab899a 0x32be4b08cad8efa 0x185a658c12515b5 0x10b449f4985930a)) (q (w 0x51c2ad4cb380e2 0x25660988958996b 0x22aa5a8c56116a1 0x1b844514cb78dba) (w 0x32ee1df89d49973 0x2aaa65ec56712d1 0x1b744564aab84d2 0x33064ec852c997f)))) (q (q (q (w 0x602661c06b02d1 0x25346054cc593be 0x331e35583509817 0x33263578bf106b5) (w 0x3082515ca2b0a91 0x32e2665c5150ac2 0x295a65cc8ab071e 0x130c20f4a578cd6)) (q (w 0x333e3bf835a999b 0x32fa4b2c59712c9 0x1a7a65cc8ab1972 0x19bc4d6469f84be) (w 0x2bde28c8af6997f 0x2912668c1e902d1 0x2792547c38b151e 0x13942284cd38786))) (q (q (w 0x1f40bc4cd58c42 0x104429f4cd78286 0x319e33a8c6699b3 0x228a66dc33906c5) (w 0xd024c5c6e11316 0x15a266ec83d0df6 0x15a60be81790126 0x227c10882150681)) (q (w 0x272c1cb4cdf9972 0x22a45df8b04872f 0x1de44e583409153 0x227c10882150426) (w 0x273429642119972 0x85609d899c8427 0x1aba44fc035083d 0x229c45488a50c52)))))) (q (q (q (q (q (w 0x20cc370898b1146 0x228e4558cdf1396 0x22b445182111141 0x22860938b5c8423) (w 0x1db2108ccb70421 0xfac25248a38dfa 0xfae1f585ea894b 0x314a0e5c1cb09d5)) (q (w 0x159410a44eb8ace 0x17ae3148aea842b 0x31b2452c62915c5 0x169c3fa48a78ac2) (w 0x211e35c88468feb 0x2e7a454c6291751 0x15845bb48ab83c2 0x262e1028ab2915b))) (q (q (w 0x2c924cec3371909 0x146421a4aeb8c5a 0x15e624c8578886b 0x2f722d0c5a11725) (w 0xcc4e34b0582e2 0x18dc48e4b2588f2 0x2044824b778c62 0x16542484b93917a)) (q (w 0x17a45084b9f8b1a 0x84407f8b4c9423 0x2b065608bca969b 0x2ea63148c191421) (w 0x2efe35789e11065 0x2f2e1278327199d 0xb5c16f86ed0501 0x1bb6575824f0c5a)))) (q (q (q (w 0x93c19386fd0e9d 0x1ac428687b88dfb 0x12c43de86ef080a 0x17e4462801b08b6) (w 0xf45e588030bf6 0x203c37e82830502 0x24043af87170f32 0x93c316861709ae)) (q (w 0x88419386ed0bd2 0x1bf61088aeb0c7e 0x144e35a85130f71 0x1acc2028b1b0f71) (w 0x12c43d9876b0f2e 0x142c58c47978422 0x1ad428987b90dca 0x12c415b86fd0f2e))) (q (q (w 0x200c2fd85f908b6 0x18fc26b89011796 0xa0c01e828115d6 0x17a4127862d0c2e) (w 0x207433644d78422 0x1ad611383448a27 0x1e5e12880610505 0xd22203c211080d)) (q (w 0x1b342c5852d139a 0x1ffc64b85fa8f33 0x1f0c3e489db0f52 0x23162f48509146a) (w 0x2c664a68947191d 0x2e7a44fc4c1113d 0x84451a852f1936 0x3066288854a97bb))))) (q (q (q (q (w 0x2e542fd4c53885a 0x256c49c4c6d868a 0xfc2642c16312b7 0x1aac014882500fa) (w 0x17a42168612991f 0x23fe35c88fe8c27 0x21d44738b0b1139 0x98414a4c9791a2)) (q (w 0x2fc41ac4cb780fa 0x10b42a54bf18d5e 0x2cce0988b329973 0xd6a667c51b0abd) (w 0x1c740894cdf865e 0x8aa670c2110dca 0x2c64418422b8566 0x303449c4ce3989a))) (q (q (w 0x291412f8c70981b 0xf84251815d051e 0x2fec0bf8b5d03fe 0xccc04380070306) (w 0x4a4119838d071e 0x31c64ac86ab197a 0x1b5265ec2eb0da9 0xa3c65e8a450c8e)) (q (w 0x1a9404383df07c2 0xa3a65ec9590466 0x191c52289a705d6 0x5741e489e499cb) (w 0x32f40bc89590666 0x4a40438c710ac6 0xfb42db853e98e3 0xa3a65ec4950942)))) (q (q (q (w 0x108429f4ce7863a 0x33ae36e892a99d3 0x2a3a676c92b151d 0x33b436e892f925e) (w 0x33b60b88a8f871e 0x33ae5228ceb153d 0x5e41f0828f04ba 0xd443558cbd00fa)) (q (w 0x31c4094899d046a 0x33be676838d071e 0x127c32285050d19 0xa3c12e8a450932) (w 0x5e4672820907c2 0x1aac19b8cbd00fa 0x159c638812906a2 0x127e1c6837f071e))) (q (q (w 0x323c0bc83df0da9 0x10842db853f0a32 0x192c32384990946 0xe341c785670252) (w 0xfc412e8c388843 0x19e422780588933 0x15ec674444f85e2 0x30c36c85d5092e)) (q (w 0x324c12e844f05e6 0x158c2b38499197a 0x269c522838d071e 0x127c1bf8c710842) (w 0x5e41ef81ff19de 0x33a2061c12919da 0x32740d084970b02 0x7fc06184998a32))))))) (q (q (q (q (q (q (w 0x159c638812902f2 0x33bc676838d06fe 0x4a46478cbc8187 0x291457c8498948b) (w 0x269c061817700fa 0x33b4677849f0842 0xe2c1c7837f071a 0x30e2b38c710252)) (q (w 0x2912210c25d051d 0xe3c63882971872 0x60a24cc235071a 0x10d224fc3e1051a) (w 0x8d414b84990126 0x126609480c3093e 0x127e15782eb1359 0x1f44d38421055d))) (q (q (w 0xcdc5ae8cbd0946 0xe3c1bf838d0d56 0x31c409483510716 0xfc465e44218186) (w 0x2d74251849e948b 0xe3c1bf8a450a32 0xa24116823518e2 0xa2c0bf805313ce)) (q (w 0x126406181290842 0x7bc43b40c38842 0x79442c442190b6 0x2afa210c42103ba) (w 0x212c21a449984c6 0x12c2ae449f823a 0x17142a444a3808e 0x216e3d0843a90b3)))) (q (q (q (w 0x59a43bc6a70a7d 0x84454a4a4583c2 0x76e10881da952b 0x1b92125c2110495) (w 0x84400246e58422 0x2be61088b1a800b 0x1baa378c2110de1 0x84437746eb8422)) (q (w 0x1d7e108875e8ddf 0x1c5a3aec2110eb9 0x84415247178422 0x24261088908854b) (w 0x120239bc2110e6d 0x8445ba44818422 0x1ba610886e89637 0x12325a0c2111681))) (q (q (w 0x8445d2448d8422 0x2e961088c9a96eb 0x1752108c2110451 0x13bc34842298af6) (w 0x2462647c2f518e3 0xa5a64dc8730ac6 0x241265ec07d04c2 0x95a672c115023e)) (q (w 0x1d7a3a6c6ef0e9a 0x13dc4314ce98dde 0x2e942484ced9226 0x33c6258865499df) (w 0x1d4381c6e50e05 0x197427f868699e7 0x33de378849099eb 0x33e6278842708bd))))) (q (q (q (q (w 0x276c1ad869b0c29 0x33ee41e88310efe 0xd1267ec6570d21 0xa41484cff8442) (w 0x1a943664d01852e 0x341652086249a07 0x3be07785870345 0x161e355814706c9)) (q (w 0x182a53ec14714f9 0x7846424d07847a 0xa9c156839e9a13 0x16fc2dd87b29a17) (w 0xd9412d8a169a1b 0x275c36d4a1786d2 0x2b616680ac9a1f 0x1502688c3f719ed))) (q (q (w 0x344e20981270ace 0x2132509c2471425 0x20f441986fb132a 0x12c228484d8d5e) (w 0x345e60589609a2b 0x187a68cc221050d 0x10ea68dc62100ae 0xd9a68ec7b30f3e)) (q (w 0x3a40c14d1f828e 0x93c5064d218302 0x3496127835c9a47 0x1b52693c1df02cd) (w 0xf761ee86470c96 0xa12325c24f19c5 0x2f941b24ce3849e 0x21042fc4be586c6)))) (q (q (q (w 0x216e378885a9083 0x180a534ca6906b5 0x5e264cc6051932 0x4640be4d29823e) (w 0x4ec08c817e9a57 0x34be0a381809a5b 0xf761ee86e111f1 0x1dfc47ccb3b0a95)) (q (w 0x2cee4188947107a 0x24aa39bc3ad0e6d 0xcac12543dd87ba 0xfec508492b8652) (w 0x2a9e2168aa69a63 0x2aea039c70300e5 0x51c1b44703886e 0x34ce03882869577))) (q (q (w 0x2a9a61ac0571869 0x114a553c94713b6 0x18cc4624d3580ae 0x28544028ae2918b) (w 0x19143238688900b 0x292422f43dd87ba 0x1dc0c046458bee 0x191e1fa8ab680ef)) (q (w 0x8841a04a4981e6 0x34de0288452956f 0x33da69cc3fb0a5d 0xca41a04d3b81ee) (w 0x10263cd84089a7b 0x29da69fc6ef0901 0x29de28c833b0292 0x350611184030bf5)))))) (q (q (q (q (q (w 0x94612884370bd5 0x1baa5dfc109177d 0x29a26a1c75d049a 0x642534c03d0076) (w 0xf041f14d4586de 0x29ce0968a729a8f 0x34a26a4c06f08c9 0x257c4174d29810e)) (q (w 0x9543814d4b8b82 0xb6416f86149a9b 0x35462b28c1c9a9f 0x19526a9c087051d) (w 0xfec4c84d559026 0x286a6abca351323 0x73a6accc150d3a 0x26546ac4d5b80a2))) (q (q (w 0x4443754d598df6 0xf402082849abb 0x13542a54d5f8876 0x1bc421b854a9ac3) (w 0x10043ca85289ac7 0x35964a389388f2b 0x33da6b3c3d30f21 0x93c5758cdf0c7e)) (q (w 0x2d161c78b449ad3 0xa0c14382d104b1 0x35b60298abe9ad7 0x142429685d9164d) (w 0x17663578833132a 0x1da26b7c0410505 0x303437085d90206 0x30342ec81031472)))) (q (q (q (w 0xa943c083b68ed3 0x77c6a287149473 0x1d4596832f03d2 0x124439887050de2) (w 0x12bc1fd840314d2 0x14bc0b181650ae6 0x14242a584d50a5a 0xf2447f40759272)) (q (w 0x1c5632b88de8e0b 0x209a398cb9d11a5 0x8ac14148ff8d6e 0x216c3a4824f19c6) (w 0x8ac14247498dde 0xb7c1db422b8506 0x6c22d840694d3 0x6c22d8a0a973b))) (q (q (w 0x15cc2a5816509aa 0x14b429784af1272 0x1b7445f445b8a12 0x15ce1108348895f) (w 0x23426a2c8170ca9 0x1b8446183950dba 0x1da460685d9146e 0x1da408485d88ed3)) (q (w 0x8941a44769981a 0x35ce1ee8ae89ae3 0x101a6bac07f0fcd 0x2e74216824f140e) (w 0xff42138cf6940f 0x21ac1c78874973b 0x35e61e183649aef 0x188a6bdcaef11cd))))) (q (q (q (q (w 0xefc1574d7d84da 0x35fe1ee83650772 0x209a46cc01911b1 0x35aa321c6430c82) (w 0xbe43ae4d6b8e96 0x360610d834885f3 0x230a068c0d100e5 0x1d6c2524b5f96be)) (q (w 0x23fa252c427085a 0x23fe21384a50eb6 0x21f643e839511a5 0x275a64fc3dd193d) (w 0x360e1b589d787ba 0x182a17cc2fd05f1 0x34414242fd8cae 0x87c4d740d19202))) (q (q (w 0xb7405d42858222 0xb763368aea8177 0xd5c1b8c371104d 0x17d62fa88cc9b0b) (w 0xcb41ab836f0359 0x93c03980cf05f2 0x11fc259885b0e92 0x24043758527080e)) (q (w 0x101e10e875c819f 0x225a3a4c39510f5 0x25f444bc8df16da 0xdac02782709b0f) (w 0x1b6435286770cde 0x10bc5ce404f8dae 0xdd44d84b9d87ee 0xbf41618b0913fe)))) (q (q (q (w 0xfd42dc89b187ba 0xf4c02781d29b13 0xf46b7404f827e 0x2dec44c4d6f8a96) (w 0x362c5b68b7c9b17 0x100468686eb04a2 0x20c44ed85b91032 0x20cc49d82210ec2)) (q (w 0x44448085c10d5e 0x7fc027476181fa 0x23f443a88e7113a 0x14b42c585c11b0e) (w 0x14a25bec5b90a12 0x361c44b858b1b12 0x13a44bc5b90a12 0x239c445889d040a))) (q (q (w 0x170444b88fd10ea 0x225e2dc8b7d021e 0x13c5bec5c11139 0x21d4473888b040a) (w 0x43c2dc876111fa 0x303437088970ae6 0x20f437d8833132a 0x2c7a027c7690d5e)) (q (w 0x92c30a47618786 0x2fd244bc32b0652 0x1abc41e8d878df6 0xd6c127885a9b13) (w 0x2e7c29483f70a96 0x2e9437585bf1a1a 0x30344808d8901fa 0x251c41989950efe)))))))) (q (q (q (q (q (q (q (w 0x190c41e86fb050a 0x1abc1938ca91062 0x1882027c04f0a12 0x1b5a142c5ed0cde) (w 0x10ec2a54d898786 0x13e36e804e9b17 0x3636217806508c5 0x152a6c7c24f0c31)) (q (w 0x35845058d91885e 0x1d8446140018002 0x50c3f34a0b9182 0x2b9457481391ac3) (w 0x2484473833315b6 0x2ba61ee88d110ea 0x2dfe1ee8b7f11c5 0x16e44608b6d111d))) (q (q (w 0x2c2c44948c18b82 0x85e10b838f10da 0x325c2e088c10dc2 0x13c60687690b82) (w 0x8c00d82829183 0x216a011ccdf0de2 0x249a585c021173a 0x364e123824f050a)) (q (w 0x9346cac03d0455 0x9346ca854a9b2f 0x9023a2c745000a 0x93c21d46658cca) (w 0x36661d48b1e9b2b 0xef26cdc5ed0c05 0xf7415743bd87ba 0xeee1ee83ba855f)))) (q (q (q (w 0x28ca3dac3dd0f69 0xf744d64a3387ba 0x283e1ee8a0e935b 0x2a8a1c2c3dd0709) (w 0xf745124aa387ba 0x2ac61ee8ab0944b 0x272255ac3dd1569 0xf7457d49c987ba)) (q (w 0x28161ee8a0495f7 0x2bc2586c3dd1619 0xf744274af187ba 0xf361ee83cc909f) (w 0xc5a005c3dd0015 0xf74007431787ba 0x461ee8010801f 0xc1221cc3dd0871))) (q (q (w 0xf74570430587ba 0x2a6e1ee8a9a95c3 0x16425e0c3dd1781 0xf743e3459187ba) (w 0x2c561ee8b148f8f 0xa82559c3dd1565 0xf745f442a187ba 0x2f9e1ee8be697d3)) (q (w 0x32924c5c3dd1315 0xf744d34ca587ba 0x32461ee8c90934f 0x285a65fc3dd197d) (w 0xf746874a1787ba 0x34161ee8d049a1f 0x2c6a1eec3dd1481 0x1d1c5c782f90566))))) (q (q (q (q (w 0x35bc6cb8d5f065a 0x1e745858b9d1952 0x1d5c3bf85090e8a 0x844188947107a) (w 0x290619688268e8f 0x152a585c32d1b09 0x240402785090e8e 0x23043578831128e)) (q (w 0x30342dd85bf0d8a 0x232a3a3c4ab04ee 0x1c1644788c30e0a 0xfac3c3829f104d) (w 0x23fa14fc79d0f42 0x10ec1fb84a506e2 0x152c3218249053e 0xc0718cdf165a))) (q (q (w 0x13c28487050e8e 0x20f43bf85b91202 0x23043578831128e 0x16ec2df85c10d8a) (w 0xd5a071c277181a 0x185c336869b05be 0x34214fc24f1b1e 0xa7c067835d0176)) (q (w 0xfdc259807303de 0x1c4c39c84910952 0x30342dd85bf0b82 0x1c34011882319c2) (w 0x1d0c11585090e8a 0x251c4ed87030dca 0x24043bf8cdf1062 0x84127804f0ed2)))) (q (q (q (w 0x2304357883d0eae 0x363a010c2770d8a 0x84242863f140e 0x38c1278cdf0e06) (w 0x20f43ab877f1202 0x1abc41889db128e 0x8613b86c51182 0x1ce66f88d90225)) (q (w 0x2ee1278b450e09 0x17d438c871d00e6 0x8429485990b2a 0x1da4480804f0a12) (w 0x20f43ab877f0b72 0x23043578833132a 0x16ec2df85c10d8a 0x8a010c277181a))) (q (q (w 0x17d40008b9f0176 0x14b429785990b2a 0x240402785090042 0x20f43ab877f0b72) (w 0x20c44a38833132a 0x170436288c10d5e 0x9dc60685bb0b7e 0x865bd89228003)) (q (w 0x2a3a000c6e10001 0x23f444e807383fe 0x13c36e88d110ea 0x30342e080010ed2) (w 0xf243d740bb84ee 0x3463598a40819f 0x2cf2009c00b0025 0x600080bb07b2)))))) (q (q (q (q (q (w 0x2d7c4488b1f192d 0x325c10b8a0a8177 0x13c60685b90b82 0x38e36e82770ed2) (w 0xe0018d691b15 0x8746af82d30ebd 0x9442a5832d06ba 0x1bac654824d1ade)) (q (w 0x34343ad879f0006 0x1d5c3bf85bf0b76 0x20c44ed8947107a 0x1c144684003989a) (w 0x2c2c534835c8227 0x276c2f48aeb049e 0x2404201800283df 0x265451a85290802))) (q (q (w 0x462685091066 0x2ea001cc0d01c6 0xc2dc85c10b32 0x1da4606804f0dba) (w 0x2d8408940bb84ee 0x16645cf878703de 0x13c28485c10b7e 0xc36e85b91202)) (q (w 0x1dfc4188277181a 0x405d8c4d107a 0x443f340038dc2 0x845758b7e8177) (w 0x16e4357883113b6 0x233431f8001181a 0xc4968277009e 0x1b7443a40018dba)))) (q (q (q (w 0x8619984988007 0x33aa027c6dd1139 0xdfc4d340e38cee 0x28dc5f3888e8227) (w 0x42466041ef8212 0x2a8a10bc8c310da 0x8ae1e183e3060e 0x32a2039c0731119)) (q (w 0x133c22f429f864e 0x38c4d642d389aa 0x38e18e80930622 0x44c1f1838b0779) (w 0xdc61c883bc860f 0x10ee18e83eb87c6 0x2f32242c7cf1971 0x1eec43a4499846a))) (q (q (w 0x176443a44a58dba 0x33aa252c4a50dba 0x19dc55144b384b6 0x43c5f388648beb) (w 0x7bc43586b390ce 0xef20f7c5b90b82 0x3c00947038cb6 0x12940f740138022)) (q (w 0x12961188c8683df 0x7be28481ef1981 0x1ce00085c100e5 0x16e45f385c11119) (w 0x1c16457810f10f2 0x20cc4ca852d00e6 0x7bc00085090d5e 0x26ec2e0804e80e7))))) (q (q (q (q (w 0x1ce0f78073063a 0x285a0f7c23118f5 0x31fa386c13f07a6 0x1cc59e4713827e) (w 0x1c664eb8b0880e7 0x264c0fe80c503a5 0x31666b813f07a6 0x16e436286b31aed)) (q (w 0xe3c3a441d38b82 0x33040e981030212 0x269a0e9c0730a12 0x223c0fec9bb0706) (w 0xef44d383e28d67 0x1c1238ec3930706 0x20cc4ca852d071e 0x1c1600085090d5e))) (q (q (w 0x1d0e38e81ff1349 0x1acc3a189d91435 0x14242e08705071e 0x2d120e9c07303a6) (w 0x142410b886d0206 0x1cc0e9886d0bb2 0x17661ea8c06842f 0x1e2412382370529)) (q (w 0x5e409b813d06b6 0xfdc47988ed0126 0x2e9429484910802 0x20cc14f877f132a) (w 0x234c3578327107a 0x43c43f81f7018a 0x142407984391186 0x31600088b311d2)))) (q (q (q (w 0x330214fc5e90bf1 0x16ec4498509018a 0x1cc2dc85c10b7e 0x23aa039c21703a6) (w 0x1b8403940c5866a 0x2c00780ba80e7 0x74e1e782ae8177 0x17aa10bc6771409)) (q (w 0x17ea2f5c96f18fa 0x43c43546b38bd2 0x1b62382ca3710ca 0x175c03947438cd6) (w 0x1d603a845a80e7 0x35222dc23518a9 0x50c4e040d58182 0xc2418a82ae8e8b))) (q (q (w 0x2c9a3a4c2930e8f 0x35dc436476983b2 0x1e761e18bc08f0f 0x2342039c0731819) (w 0x139436947bb9af6 0x17523e7c45709c6 0x209e58f8a6109d2 0x1f7a432c9d7142d)) (q (w 0x197c4b148678b56 0x223e33b8a0e911b 0x33d434882e51409 0x1f7a460c65d09fe) (w 0x1a3247fc5cb0ba6 0xe1c50287470cee 0x1ae432e86cd0976 0xc541618298934b))))))) (q (q (q (q (q (q (w 0xccc2598abe9383 0x1ac635887b093b3 0xd023d8cd6111cd 0xcec6414a07844a) (w 0x19bc18a86889417 0xee61dc82ae942f 0x290664186a9107d 0xa6212bc2d904ad)) (q (w 0x29a611a837f134e 0xa3a1dcc3bf0771 0x3442596c25d00fa 0x17a43ca4b5f87fa) (w 0xa423cac93b132a 0x22025b0cd01048a 0x22064768913072a 0x32dc65e83cb1391))) (q (q (w 0x185449143cb8e8a 0x190431f824704c6 0x2dee4a3895e8c83 0x1b7449686e10955) (w 0x8aa255c073119a 0x190c418422b840a 0x1902466c3270d5e 0x238c47b8abf090e)) (q (w 0x23dc6c486a5119a 0x445d85b90dc2 0x142425588cd11c6 0x2412000cc0d00e6) (w 0x188a039c14f0292 0x40c43944ab99aa 0x103c23a46419112 0x23364168d729177)))) (q (q (q (w 0xa5a471c5971539 0x166454e4b7f9a2a 0x4dc09e8904971f 0x4f63398620826f) (w 0xa5a5cec5c11271 0x1a325e6c30904ba 0x281436583090cf2 0x19040f58a5c981b)) (q (w 0x20a20f5c8731112 0xe6c4444c558b96 0x121451a4c7b8b32 0x7cc43044858a12) (w 0x31fe024890498fb 0x7aa643c6570c09 0x28120f5c8890b32 0x325e14a829905c2))) (q (q (w 0x32a6043807d0fcd 0x325a660cccd0c09 0x10442d4c97846a 0x335e3bc835899ab) (w 0x181c30280331999 0x10dc12a87d4999b 0x34462cb8a5c99c3 0x20a268ac0551ab5)) (q (w 0x10bc5544d5b8cea 0x170c0b34aa99b22 0x27fc1778ca48b87 0x1dd45864d61963e) (w 0x35a653f8a0e8eeb 0x24126b7caf11261 0x276447d4d7384c2 0x23940008d6f0dbe))))) (q (q (q (q (w 0x1b1c59549d98002 0x2cae3e58a348d8f 0x321c043807d07e5 0x267611a899d192e) (w 0x16e46b7cac91249 0x362e1c788fa9b0b 0x364632c840d0c15 0x13dc24c80e31221)) (q (w 0x1fa429485e507ea 0x1f444a380f3132a 0x21842e08939153a 0x14240ff82091136) (w 0xef2071c30703ae 0x16e402d8b890622 0xe343208a9d14be 0xc1c0eb80e310e6))) (q (q (w 0x1b1436f859711f6 0x24e2071c0010a12 0x1f0c4a384851b0a 0x3152183c509146a) (w 0x418343118ba6 0xa5c17386d898ab 0xe1c50287470cee 0x124405886f09b0b)) (q (w 0x624269840116f2 0x7040e285290bca 0xebc3a089950fd2 0x226c3eb87d1128e) (w 0x36142dc83111272 0x240428480fb021a 0x24440498c7b134a 0x16e46c240b183e2)))) (q (q (q (w 0x247c63d80b1153a 0x2c644489110126 0x2c24d2c3cf0e8d 0x247c62a80b18736) (w 0x24c435c8c7b133a 0x276600089d901c6 0x14244ec839b03d5 0x7ae00080e31262)) (q (w 0x362a4ecc57b0b69 0x4071893103d6 0x7ae36387d081c7 0x2a8c1c886771359) (w 0x407188ce8d8f 0x12140f58cb881c7 0x4f20f5c5090bd2 0x2dfa242c2af07ba))) (q (q (w 0xce44aa84e50e8e 0x25561318c831482 0x11e423e84dd08ad 0x8dc20a860a9483) (w 0xd6c26a8cd496f3 0xc9c284854b1272 0x315655283ee96ff 0x29625ebc50917ad)) (q (w 0xee2178aa90076 0x343467c89491271 0x4445d286eb173e 0x1cda4a4c59501fa) (w 0x1ea41ac8cf90756 0x1f343e482250efe 0x16344a4852f139e 0xc9c1fd803b0b2a)))))) (q (q (q (q (q (w 0xc9c602403b8a12 0x5240a787e68e6f 0x2aa61d78cae939f 0x8dc1474c058b82) (w 0x335636f89309907 0x361600088fb0002 0x218450d84f7132d 0x75c10282091112)) (q (w 0x362e5e98888932f 0x265c1f183c71546 0x165c4dd889b0b82 0xc7400088730a12) (w 0x36760ff8d469b2f 0x21cc66982051b15 0xd7c1028c2e99a7 0x1f5c087877f1112))) (q (q (w 0x23941938939153a 0x26ec44d85c119a6 0x24c4f782470b2e 0x21cc18e8d971222) (w 0x449880e30002 0x76452e435f9b0a 0x2392617c8890b46 0x334e18e8d471286)) (q (w 0x804430806d02c1 0x1bec3948cd303ae 0x1424084852d0f9a 0x351e00080e30b2e) (w 0x250452f845d0bc9 0x351c44d85c103c6 0x1f0c4ca89470fd6 0x428485970a5a)))) (q (q (q (w 0x1a426a3c0e30212 0x75c6464d8b89fe 0x1f3437d872919a6 0x165c28481090a5a) (w 0x16c2e34cd39262 0x250452f85e5084a 0x334c44d85c103c6 0x1f0c4ca89470fd6)) (q (w 0x24442b585970a5a 0x14242a185231a8e 0x57c6c280011262 0xd7e071835f0212) (w 0x34220f0c1e102c5 0x193463845c78b82 0x10ee102843a98e3 0x334e21b843319ed))) (q (q (w 0x34a408a83cb1209 0xf2e09f81f70ad2 0xeac6708ba50685 0x1edc24887590fb2) (w 0x1b1428489cb0f2a 0x17a4071832706be 0x1704656882e8fb3 0xc9c3ec8cd6995b)) (q (w 0x1c2c49c47d981c6 0x4240fa8c848e17 0x20b404383cc99af 0x1a6c1a3495592aa) (w 0x36641ac4ce193a6 0x34a629787cd0efe 0x273629789cd19c1 0x1ae4481803b060d))))) (q (q (q (q (w 0x226c1af8b6d11ca 0x38c00085b90b82 0x95421b8a588077 0x2e946a3cd6f19c3) (w 0x1ae44818509173e 0x36165b688e5064e 0x35341d583ad19d1 0x276c1ac8a0716fe)) (q (w 0x1f0c3bf86fb128e 0x240c6c285290f9a 0xd7c5b688e5064e 0x44407e80010a12) (w 0x351c3754b7f81c6 0xec5bf84011a1a 0x16fc48180fd0222 0x2db447283270d72))) (q (q (w 0x16e42e0889b06be 0xee000850901c6 0x239419385091a51 0x16e42e0889b16da) (w 0x2dfe00080e306be 0x1adc0c880e70f71 0x1f6467083ab0dd6 0xd7c36285090bd2)) (q (w 0x1cb46b780e3064e 0x100c686875b0eb2 0x1cdc01d8b7f0802 0x16ec2df89030a12) (w 0xd7c5b688e50d72 0x42dc85c11136 0x7f447d403b81c6 0x226c01d80e790e6)))) (q (q (q (w 0xee000835f0b82 0x14bc35bcd650f85 0x25ba396c50907f6 0x327c492866b19a6) (w 0x1d6648189c1079a 0x1d644eb8571104d 0x1f4c40487951382 0x14242a189390fa2)) (q (w 0x38c08880fd06be 0x1d6600083cd124a 0x15a409f882d010e 0x407985430a46) (w 0x119c01e845e8f2b 0xfec51a84f71292 0x2e945cf47b98a12 0x244404987588fb3))) (q (q (w 0x1f4c4ca87a90f72 0x218448189390fa2 0x22243ca81f70406 0x7de00080e3021e) (w 0x24c4e0888f193d 0xd7c000872d1222 0x2e3c444420383ee 0x40fb82030e5b)) (q (w 0x33843c8892483ef 0x142407e81110dde 0x1d7c1a183271206 0xeac1d686fb140e) (w 0x24e438587d70752 0x40fb88e5064e 0x2e3a0fbc35f01c6 0x23ec21d8889021e)))))))))) (q (q (q (q (q (w 0x443980e303ee 0x33d4188403b8076 0x19f41ea8a6083ef 0x1ae45ea8a0e8407) (w 0x239439b8889075b 0x16e42e0889b16da 0x41af80e30a12 0xb940438c828e17)) (q (w 0x219464f825b105a 0x209a172c39d141e 0x1e562d5875993ae 0xb9444486b71435) (w 0xd7c071850911ca 0x401d891f10e6 0x1d1c63742e58e16 0x195c35bc389141e))) (q (q (w 0x1c2e2d985ab1052 0xeb436686630621 0x226c38583ad8d72 0xc9c39b8cad1112) (w 0xd7c071850905ca 0xee000803b123e 0x2a72172c31d19f9 0x7f444d87b98b82)) (q (w 0x10ec444810f0b32 0x38c439803b11f6 0xaba01dc00106be 0x16cc4d4488f827a) (w 0x23941af8b6d0622 0x117406649498002 0x5c2a385e5099a 0x5a46b881af0b72)))) (q (q (q (w 0x1ce44a387eb16da 0x1f0c4ca87290df6 0x222450d85990f9a 0x4241af85091292) (w 0x447281f501c6 0x171c44d40178076 0x38c01d8109002e 0x16e45b640178002)) (q (w 0x1c2c1d6891e819b 0x170466b43ad923e 0x864260860a8b8f 0xd24188865712fa) (w 0x286c3e686fb16da 0x171c44d83ad1112 0x14244728017123e 0xec084835f0002))) (q (q (w 0x272c4a1401781c6 0x5c1d6cbff0e42 0x5e071803b0212 0x3362e080cd1135) (w 0x25262cc81ed14b9 0x16e42e08be71135 0x2f561ca888896ff 0x42400b88fb1292)) (q (w 0x38c00085090076 0x1c7c0b1403b86be 0xd7e08483ac81c7 0x135a1d6c5b310cd) (w 0x1f2c50d486793b6 0x13dc5694bff8ee6 0x1fe43ab886698df 0x17a411085f91006))))) (q (q (q (q (w 0xe4c1de4867864e 0xe4c1de8bc09907 0x2c2e4a68b0a9783 0x330a51dc1f31475) (w 0xf945af4cc383e6 0x2d7e175836887cb 0xe7466bc677193d 0x19c43124ce1941e)) (q (w 0x33d6211847699d3 0x14ba5ffcbff0691 0x1bec4ca8a430be6 0x142449c87d70fa2) (w 0x19c434745f38212 0x298433e8afa9487 0x222267ec393077a 0x265c1028d0d8b32))) (q (q (w 0x34a667e8924932f 0xb843124d478002 0x180c33286069acb 0x105411f86068ccb) (w 0x21c667e88709adf 0x26da6b8c9a7052d 0x195c1c18afb0b22 0x16643dc49b796ee)) (q (w 0x7f44438899021e 0x33f44db88b90876 0x10ee6948d4710e2 0x1ee667e89b71171) (w 0x10ec67e838f1195 0x21c63f4818c8877 0x1d4c4048d4109ad 0x17a43bc877b1276)))) (q (q (q (w 0xd6c443c3270442 0x2b9a44cc327049e 0x300a4dbc1ff027e 0x300e0878509064e) (w 0x23943b085b9171d 0xe54444810f1806 0x1a223b0c38f119e 0x195c5c7cd7105d6)) (q (w 0x22144d3809315f6 0xe0c36288791102 0x269c4dc4879872a 0xe0c434886f15f6) (w 0x21be4dc88b690d3 0x86434489af0e29 0x35c414c82eb04b6 0x6bc05081da8e2b))) (q (q (w 0x108442f890f112a 0x24d438a808d0126 0x1f0c37d8739128e 0x14242cc8a1b0f9a) (w 0xb3c08780010c52 0x18c42c8886f03fa 0xe0c57d80010c52 0x24044348879072a)) (w 0x1d8400086290c62 0xa18876 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,138548666638360),(2,1769950938648330244),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,981897982156111924),(11,6235476935654773530689),(16,1040437629077069993),(17,67963069564372893894241612690201296902),(18,515044718053547161499015979150),(29,761166618121920597),(33,15975195640698048151559),(39,138549069291550),(57,824246153117728888),(58,39190326541199315507543636593363489667171653722132),(59,7969714099905612619911),(80,626455993759315139337138905112),(86,1067465272343003277),(88,2821354635209967233985609422898683849881428023),(91,1026920226614485017),(93,1135026966690889852),(97,959372835650085017),(98,76472749309785218502516894),(102,1139511319092518999),(103,127008492757151),(104,15237573608719084118071),(106,53199193144132843315757192),(112,118209782366367),(113,226501543010324),(115,9334813697053286727704),(119,116010960257179),(137,106115020234921),(149,1031423832416821381),(155,716156463525953656),(158,127008761045158),(174,963870386419851397),(197,13134550210374026240036),(198,1585381974108504096),(199,119860794826872),(204,990912328638914717),(206,9224371956933029240979),(223,68916741670855888258367620),(229,122607224676495),(233,105015038804127),(240,1261043631872221204),(245,309516445693139239664316129348),(247,125907236135081),(251,9335124480617383977080),(252,515043811359123902082040602744),(257,139103724495007),(264,3456759802112509794809503356645026060241616900),(265,1391662868097286164),(266,1040449724912705683),(267,16980500661),(276,1004424227301474462),(277,869295344739131545),(293,2150190453584585897409895756611588),(296,108203325431501441642864647),(299,10847144917140509089798),(300,10847144912193109417990),(316,544992731664162824),(319,1071983720075550921),(322,15504023718),(333,990910129817288852),(335,13134568226422474448932),(336,8043748802220925706372),(337,4464580462741094080529),(338,1769972931565568044),(341,1071976571437711533),(343,12483674284),(348,37480722203628425615786021),(361,12101532538946816909380),(362,4464580462741496823816),(363,13208337187768912715823),(366,906280311418238056168472035369),(370,1139536613766340777),(380,14610298719827592028177),(382,139103590449316),(386,15973490865),(387,75562291399406159449989193),(392,122609238007928),(395,106115355779217),(408,106115019800604),(431,382841706145816601),(432,89464348038150891455676424),(440,12953575581),(445,124258908332210),(450,12148129949),(459,20737630312),(464,138551351476380),(466,138550546129052),(467,34088551882772),(470,9335047910077265846336),(474,905332389907144840),(476,106115691372716),(477,106115691282591),(478,12953575596),(482,7969862721992052097160),(485,529902416634851859739517853816),(486,127005875314824),(494,1040433780048076967),(498,262470492295739760873408970758),(501,106114684551325),(502,108311694327940),(503,109411205955716),(504,116008275722372),(505,124804368744580),(514,11953868503918762827780),(515,119687567306487366009823269),(516,15052993570294320373764),(527,954875284611965060),(528,86871888756769),(529,1026937276964839556),(538,8412688192242479177875),(540,139103120564383),(541,9334921752106047807512),(542,12027736550504854511622),(551,4848065412375731341483195644313735),(552,963883583378350214),(553,1035941177416278150),(554,1035945575462789254),(555,1035945575865442438),(557,1040457421158785193),(576,14905446628855839596585),(577,3088743),(578,1040455771220181161),(579,24093073512),(581,18858582120),(582,37480722140567033904218156),(583,139102650818719),(584,15053020595190753755202),(586,112709740839044),(588,1031432078955454612),(589,113809252466820),(591,7969952816526467080339),(592,120406322233476),(593,999917878961578119),(594,125909249401001),(597,8523413693230765883526),(599,138549740380200),(601,869295345544536231),(610,887303695062114436),(616,13208337187768711651407),(619,59488956659663841706005026728650768388),(629,1031441426146336915),(649,217710752022574),(655,95119098544264),(656,981902380739747986),(661,232760535889618946930870845460),(664,7707625167042290613445145177653268),(692,64685353530066221921386644),(697,1387164214124421140),(700,15503827137),(707,968389931113570457),(712,12953534641),(720,15385147564608570695757),(722,99135754491495030974652441),(737,31435023117832310411698184),(739,3210116310531473399833),(743,7969961827575153287318),(748,14899601567),(749,139103389237426),(757,906280312082334367367880622150),(759,15436906723),(761,259997937095254872873389957145),(762,16040599709),(777,108202919607636520111628361),(800,702645112807268373),(801,227056332455986),(802,267426484283635819374929559620),(803,972894627433259077),(804,972891882211819653),(805,36573806527536961952342057),(809,1639370194458083372),(810,1639378441399271468),(818,76473007717332334281031812),(819,8449626711987856973988),(820,1135037413527748780),(822,201218077605934),(837,8781681617762845589669),(841,7969961814378463568020),(847,127006881996969),(856,126035128804232467466305562),(857,13134550211474074664996),(858,11363649242107861958661),(859,1139540461989732509),(865,1017933926738911410),(867,1135032463376384157),(882,1751936540138848260),(883,1531270608053313556),(884,119996218156275477900427289),(885,1787965337157812228),(886,886396201694677381888801579044),(887,1823994134176776196),(888,1842008532686258180),(889,7748447747163028619411),(890,126034501659974905484714052),(891,3800452665382795665449),(892,3514653),(893,3547445),(894,886396201694690895436865437737),(895,15237379927543069704211),(896,269902968788186869195566759980),(897,130307497402559),(898,810733705034899477),(899,9924825742699498405954),(901,9335083947119078514808),(902,824253301151490201),(903,3318031),(904,3481873),(905,122058072907929),(907,1751958533056086060),(908,14899667116),(909,14499618272979467206722),(910,139101174309024),(913,2287643984012358393864),(915,3514649),(916,3547417),(918,5755924634635550236692),(919,3318043),(920,9335052405971721043998),(921,3416349),(922,227806659927749071908561387532),(923,382851051994652701),(924,3547421),(925,2941239),(927,3514655),(928,3547423),(929,14899724399),(930,855784545856987271),(931,12483698857),(932,837762450564874376),(934,252559716987521837668862312452),(937,3481897),(939,3547433),(940,9335034403675826389150),(941,14942340130748496445506),(942,1783483730447679532),(943,1819512527466643500),(944,1139516816650592341),(945,170428262178854),(947,12101532530150321209352),(948,4464580457243334615060),(949,37480722203628425615786028),(951,2531609),(954,14899576991),(955,180871810457608),(959,3547447),(961,31133566412661804285370376),(963,684615317376630808),(964,864771401797632064),(967,3547457),(968,16980435134),(969,8412530547011919970436),(970,76472712515376812037226653),(971,89464348038143194538647559),(972,626473226449374387265144651796),(974,16980123831),(975,3252551),(979,3449161),(980,3481929),(981,2941257),(983,15503966398),(984,76167972019532010070442038),(985,14610298737421724516418),(986,1040435979809554582),(987,1878068121400131634),(988,9334921788392213389414),(989,9298028290349390544948),(990,1639378441399271473),(992,127008761110703),(994,1126024165750956215),(995,15503728817),(997,3514709),(999,1126026365042745478),(1002,257522661221316976362241056806),(1004,262471398990104467995925585926),(1005,1769982831532654650),(1006,3187055),(1007,981897982156210240),(1008,108312969494662),(1009,1135029716073283614),(1010,11953868506667541897220),(1011,1134987379439861884),(1015,3514721),(1016,819735405523927094),(1018,1139531116745236680),(1019,7084373967159050666048),(1021,3514711),(1022,3121509),(1023,3481957),(1026,272378244514577812723161440294),(1028,3481959),(1029,186923084324932),(1032,107598382910851808959569961),(1036,15385052987364913618985),(1039,8449581680390435315848),(1042,8412530547011919970441),(1043,1139530566855016606),(1044,119860593524856),(1045,887309742174822532),(1046,824242854582845560),(1047,1396151622304153631),(1050,3449209),(1051,1396151622304055327),(1052,117660630065238),(1055,1040455772025577641),(1056,267426484283635801780595769380),(1057,626466878999079603339101806748),(1058,76170776109298042581254292),(1059,1130509071734243476),(1060,3416445),(1061,1031423831812767891),(1062,36573843380487762640928788),(1063,100617260728470),(1068,1540281106178916383),(1069,252563344724350999821138575364),(1074,100616858050710),(1075,267426484357436292723412115460),(1080,1855597951750733856),(1083,1022438075987951764),(1086,1139510765578272796),(1091,770030140307300700825265283113),(1094,16980345005),(1095,1040455771220181158),(1096,106115690315806),(1099,3991983132392807325053001755908692344842821636),(1100,31435871794169838010015785),(1103,995412079304810661),(1104,623987674226953477861527462021),(1105,169878237888550),(1106,13208413752811003355174),(1107,1031442526463713481),(1108,544994935452770340),(1109,86441664383096057816621070),(1110,968391031363002488),(1117,65289669028073076425818245),(1120,139101979877557),(1122,255046176864326375480163336233),(1124,1067452076055625780),(1126,6752323577078518677624),(1130,10330505466592283009044),(1131,15839584432),(1132,10920940888539839766533),(1133,130857119236286),(1137,563001636306984980),(1141,9335052405979909374110),(1148,12618969110135272095799),(1151,1004414879975858240),(1152,67),(1154,80273342496888),(1156,119998505593084561551015940),(1173,2150190453584401461496005454520324),(1175,1135013221117460604),(1177,12618036868861838114889),(1178,1540287703248683087),(1179,104465887043734),(1180,188022797295701),(1181,3416421),(1182,3468379737510031597576),(1183,391851652568784904),(1184,188022327394335),(1185,1387155418165714969),(1186,972895731106570438),(1187,3383639),(1188,382851050249592852),(1189,108210298305266001851637798),(1190,3383607),(1191,31433842382079912250122248),(1192,2287643992258695602196),(1193,3136225745947647541273),(1194,69823362190028924658065528),(1195,15973728467),(1196,959366238378991749),(1197,154487692648533),(1198,154487692648530),(1199,188022797295667),(1200,170428463505461),(1201,16980476124),(1202,1531292598621872148),(1203,972895731106177177),(1204,7969952822025367494789),(1205,1387137825643929625),(1206,1387154318519672857),(1207,13208364209916567396422),(1208,977365239832674376),(1209,977347095474798616),(1210,8117540287063797440665),(1211,28413151353713249686683668),(1212,1391648023146528800),(1213,855780697969049742),(1214,16980418780),(1215,990897479460094016),(1216,9298285031266909650974),(1217,137453383458975),(1218,31435871780660140451610662),(1219,2548021),(1220,16779108542),(1221,106115154288793),(1222,15503851696),(1223,100616455315606),(1224,107598235323379625314820132),(1225,100617260621974),(1226,3416405),(1227,3914903716443262526492692961632309),(1228,8006751703236677795904),(1229,1878030185027371028),(1230,1139536611954204825),(1231,28413151344703301518360596),(1232,1139528917520589001),(1233,972895730502197383),(1234,105015240106143),(1235,106115355779241),(1236,16980345037),(1237,7969952819276588228756),(1238,1135037963283333292),(1239,1387138925356941332),(1240,139103590662340),(1241,16040542380),(1242,968384434159108228),(1243,869295345141801113),(1244,139103590285487),(1245,106114684543129),(1246,3088693),(1247,990910129817165977),(1248,11611218056),(1249,9298185943824139755625),(1250,9335025395928627650708),(1251,68916741666347340694356100),(1252,105015844151461),(1253,3416373),(1254,257522056684620191652699734036),(1255,9297983259302731743356),(1256,977365239832690760),(1257,257522057164249056065618214932),(1258,855784546259771542),(1259,12819292332),(1260,1004424227167240348),(1261,3383655),(1262,13171443699621292458022),(1263,7969961814377993674887),(1264,1878047778421514260),(1265,1040442026653720711),(1266,106115624149152),(1267,7969862734086948462728),(1268,10478313601414578995212),(1269,130853696282789),(1270,130853494923400),(1271,106114214838408),(1272,968374535333118072),(1273,7969714102104837128325),(1274,1031448573777617060),(1275,972890232944361608),(1276,972894631259349128),(1277,169330361147412),(1278,2892105),(1279,16980492510),(1280,13134568226422474448964),(1281,99135754459968184181399577),(1282,16980025518),(1283,1387164214124494893),(1284,169328482099236),(1285,1040432130579153043),(1286,1396149973036736550),(1287,16979968157),(1288,107598235332395619655786537),(1289,1071983720074371111),(1290,89464348029142593159110694),(1291,129757875642537),(1292,1139534965237235890),(1293,1531270608053510173),(1294,15973351533),(1295,107598124629397786098835497),(1296,8412616123095850721344),(1297,15503614118),(1298,1135037963283595468),(1299,170980367065158),(1300,16845750444),(1301,3468379744108645072934),(1302,3468379737511575330854),(1303,130855776870576),(1304,3514697),(1305,106114684543133),(1306,12544240884268099321929),(1307,810733700538114069),(1308,32038895686787773401235486),(1309,153934379556881),(1310,1126021966526472382),(1311,292764215905869844),(1312,69521204585161854402232454),(1313,127007553347760),(1314,1261043631872221192),(1315,98967322140804),(1316,972894623742074901),(1317,130857723207885),(1318,11363577184513824161817),(1319,154485075099686),(1320,105563585519641),(1321,27808430103891370167140360),(1322,102767992528886346759684116),(1323,12751593567),(1324,3210102802481504731174),(1325,15975263202941212065817),(1326,3394583760613008416788),(1327,27808430166941764950327304),(1328,16980492478),(1329,1265540635704983572),(1330,170427993727014),(1331,1031448573777313925),(1332,1031430429688012936),(1333,1261048030589878297),(1334,10330415389651463372805),(1335,89464237222577360865640456),(1336,104465886789683),(1337,8449599696438547423365),(1338,89464237222577360865640473),(1339,959367336615452819),(1340,972865490711134341),(1341,11437274089915827929119),(1342,8191327264458348617881),(1343,16979976351),(1344,972895731307806868),(1345,13134568226422339821604),(1346,15973589168),(1347,113260906135695),(1348,15237506058024617959494),(1349,12544348967910376710169),(1350,1062975419295621284),(1351,12953493664),(1352,62870636662092569238446216),(1353,12544348966810663755796),(1354,2150128559605231334346751075393563),(1355,963857191877664901),(1356,106115624181920),(1357,16980123829),(1358,423388948346871828),(1359,106115020210300),(1360,257515709381291294091886362632),(1361,12953436317),(1362,109413689344135),(1363,124825428261900238379884582),(1364,28412966877254317213392927),(1365,1071983720276615343),(1366,3800443658184346378260),(1367,7969808689242353901701),(1368,869295345208918173),(1369,106115154313373),(1370,106115154485408),(1371,1387164214124494889),(1372,869299193432563872),(1373,968378385771577497),(1374,207264250781766),(1375,106115154460838),(1376,1035937876733272169),(1377,7969952822025031950489),(1378,15973769406),(1379,1071983718196297894),(1380,16779108574),(1381,124806717800596),(1382,968391031027835033),(1383,1067447680156934276),(1384,126035128849273411609174061),(1385,99135754491495030840434705),(1386,1130533264211607716),(1387,62871559003799854343397511),(1388,138000857333908),(1389,1031423832416747653),(1390,16778772591),(1391,131403921899695),(1392,14899749036),(1393,13208364209916567396390),(1394,99517749108884),(1395,869295345141809302),(1396,76167787430468789033402392),(1397,13208364209366676987945),(1398,13208332683068834390054),(1399,106115154485398),(1400,16980041909),(1401,1873549128207302688),(1402,7859218307238809895077),(1403,7969952817076222886035),(1404,262468981064678267941168398340),(1405,16980123822),(1406,12544348966810663952413),(1407,15973466291),(1408,130857387729094),(1409,12654934852911363571720),(1410,37056632180424777868648959363538632844),(1411,7969952822021810364549),(1412,14899724460),(1413,15237452002731508555814),(1414,122057469034655),(1415,9298185943824139460677),(1416,125355601207437),(1417,1040457420756091049),(1418,16980123808),(1419,7047444454062500708488),(1420,1860038328989442086),(1421,32038895664264827462058000),(1422,382843353668198408),(1423,16980361406),(1424,1130522268155822230),(1425,10330320812410021150725),(1426,68916741666347340694462600),(1427,544992731664162836),(1428,89464348029139843910148101),(1429,15827761329388399509577),(1430,6494042136800291659911),(1431,968380035039117471),(1432,12885926008),(1433,959376134184804486),(1434,106115690856478),(1435,1004420928229703800),(1436,1139528916916486264),(1437,1697904892972613687),(1438,16913006713),(1439,15503769766),(1440,25390246441303524251942918),(1441,16980361423),(1442,139100368142364),(1443,106115154485414),(1444,108202698242201285109932073),(1445,972895731106570441),(1446,14942159953224739758086),(1447,4464580457792821952520),(1448,968391031363379333),(1449,1396146124410396679),(1450,62871559003799854209179781),(1451,169876694179860),(1452,1261030437799796743),(1453,76170185763930494244798588),(1454,76170370389032406965518484),(1455,1076464776828543126),(1456,8412526042313049579686),(1457,7969930301278451204229),(1458,1135029716476592284),(1459,22079807592),(1460,7969952822025031950483),(1461,4464580480333884162073),(1462,139103120580767),(1463,163279624413192),(1464,16980304079),(1465,7969961829224622252167),(1466,421967749342159459622661963987299036446724),(1467,1035953266741813289),(1468,1062975419631083653),(1469,227055460081715),(1470,1134993975838236759),(1471,869281047799128151),(1472,999917329072046230),(1473,16778772655),(1474,139104261415079),(1475,16980287693),(1476,122058744250549),(1477,122058744193205),(1478,9298127387684947132540),(1479,71333744638241872654180488),(1480,1139532215585316984),(1481,7416248718502241697832),(1482,2924853),(1483,107599010100150317097787460),(1484,107599010100150317097787465),(1485,1067478469435760772),(1486,188022327517215),(1487,15053020596840490975298),(1488,11437445232199360462895),(1489,1396172513025081351),(1490,15089819494550180372486),(1491,3088741),(1492,4464575992129231691817),(1493,215511728767022),(1494,120411020517574),(1495,15503999174),(1496,1076486768202145926),(1497,3088737),(1498,1035950524204638342),(1499,139105000005852),(1500,125908041703600),(1501,1950087779065298964),(1502,8191327264458147291289),(1503,4464580486932766040089),(1504,2072769),(1505,131404995559591),(1506,7785431306752970793092),(1507,1035950523265114246),(1508,569517707998579934010404946054),(1509,1950115267191676969),(1510,96218609942663),(1511,990912328840544404),(1512,125909249466541),(1513,3468402264857574285341),(1514,139101173907484),(1515,31133566520768538924982345),(1516,129757876101284),(1517,972895731307823254),(1518,462801633332154305006859991991716107689990),(1519,4219177001118470015299023543566472),(1520,130857722839121),(1521,1540287703718486089),(1522,8486358058452854882472),(1523,122058743996573),(1524,122058073063596),(1525,53198824209243672341971077),(1526,188031454339157),(1527,12544240884268099248148),(1528,544992733677674546),(1529,1126026915805282482),(1530,169328482099220),(1531,238718270189019156),(1532,292763116192899097),(1533,990910679573217413),(1534,1261037034802487321),(1535,3136315816839542448148),(1536,187470289715220),(1538,3210116310531607797791),(1539,14899724463),(1540,3136315825087020679188),(1541,20871848040),(1542,9335047911177784303785),(1543,8117540287063193264261),(1544,127008761307337),(1545,118211795476633),(1546,1387155418031472669),(1547,16980099247),(1548,188022327394323),(1549,8449559153044570308740),(1550,7969898756286629200020),(1551,119857371906203),(1552,8449581680390569533588),(1553,13893091487),(1554,972895731106570390),(1555,238048428613685),(1556,972894631594926228),(1557,1040450275608510671),(1558,14899863742),(1559,386275075616503031670912524308),(1560,999917878962176135),(1561,15504023750),(1562,972895731106242695),(1563,1261048029985841169),(1564,792726454291079303),(1565,9335025395928627650713),(1566,1139528917520195737),(1567,972891332455989384),(1568,869287647956377735),(1569,206716306792489),(1570,8523368650087397916807),(1571,1130525566757953671),(1572,129756332302505),(1573,8486322021958314688646),(1574,206716307021865),(1575,990910679572709523),(1576,1071986467646464175),(1577,1540287703248609299),(1578,896316943107244164),(1579,14027448510),(1580,7969930299079226892441),(1581,1071983719337238694),(1582,999919528296767623),(1583,564565947324798962360032346260),(1584,62871706577752443885592712),(1585,7563957791726800871560),(1586,16980238526),(1587,13893181616),(1588,29140413816857),(1589,30240126771225),(1590,257522057164172478927826354196),(1591,12101532526851450544145),(1592,11812053073),(1593,16778797231),(1594,999919528296767638),(1595,129757741736132),(1596,7969898751338826875015),(1597,1139510219580874837),(1598,79172890533913),(1599,752181411314696312),(1600,106115154362518),(1601,16980123839),(1602,3468379745756368805908),(1603,139103590695076),(1604,824256599485046934),(1605,71637267500358471861739718),(1606,1261054628464951321),(1607,15838355505),(1608,1139540463600345245),(1609,127005338443912),(1610,72241804197143180798927044),(1611,1139536611954204808),(1612,8707894651362471149736),(1613,977398225181523992),(1614,959366236768223379),(1615,139104194322604),(1616,12618969113984703643703),(1617,1860038328989499447),(1618,1139548159443722414),(1619,7859218291844841676948),(1620,9297920205609078169724),(1621,12027736547755672788998),(1622,3210116310531607773215),(1623,3468379745758382317621),(1624,1031423832416788613),(1625,3800421132486674997273),(1626,7969961829224420925593),(1627,824251651548455047),(1628,1540287703248683081),(1629,869295345141883030),(1630,824255500174696583),(1631,1135034114992636076),(1632,69219342056131922356371588),(1633,1261030437329993745),(1634,65289927183388373549236359),(1635,116010624778388),(1636,544992733207871526),(1637,1031442526463664276),(1638,8449626715836416032917),(1639,999919528229519510),(1640,10330307299411780313096),(1641,2150190460839210870385628521054212),(1642,16912416833),(1643,139100503269548),(1644,8449599694789079015572),(1645,104466155495590),(1646,207261499015204),(1647,170427993604115),(1648,16980041885),(1649,89464348038150891925479432),(1650,707149264137011320),(1651,869287647956467848),(1652,127007486165158),(1653,12953493678),(1654,1135017066924834897),(1655,2150158272886700134584118252052486),(1656,1639378441399214124),(1657,178283314408939000453610389508),(1658,564564738657337360201624387716),(1659,262470492037476332790507159556),(1660,12101532534548770398276),(1661,13909340484717529980966),(1662,16980435137),(1663,11363649242107862130708),(1664,96768366002309),(1665,139104060407987),(1666,8781690619463803961513),(1667,1062975419295572101),(1668,28412966877254315602550804),(1669,105565197295772),(1670,85769960792149),(1671,1126030763625996460),(1672,4612068869477838823444),(1673,990909029500002437),(1674,8191250673024489439367),(1675,544992733677674549),(1676,89464348029142593159110664),(1677,130857387704455),(1678,2150187984958800258232302042628102),(1679,968374537145335961),(1680,972865490711109768),(1681,11437445230550093045801),(1682,1396172513494884393),(1683,1261024939771830280),(1685,7969952794534355320979),(1686,7969961830870668173448),(1687,7969961814378463568008),(1688,881444743842984925567394422825),(1689,89464347903039054343864345),(1690,1035941177416278183),(1691,1035941177416278159),(1692,12544240880419607224340),(1693,17614096554156082120614521895129235460),(1694,169328750534692),(1695,2150098845719447346883892655210500),(1697,17613609726801645310645872814238875652),(1698,1837536825003573292),(1700,99135754491495030974652433),(1701,12618969110134936494111),(1702,108211478896886720403791879),(1703,13208337187768711503919),(1704,7933005268139210096788),(1705,6494015113553259995269),(1706,1783493629475127340),(1707,881516070503235680685217357860),(1708,1950287892530503709),(1709,131406270922872),(1710,119989023840511190087385094),(1711,6612798422729536300421297610293289),(1712,139104999948508),(1713,1012738319093439253098075930628),(1714,1071983718196191407),(1715,139103724560543),(1716,16979845277),(1717,7951437456570546440298380358909958),(1718,869295345343062151),(1719,1031448572972146821),(1720,869296994006646920),(1721,6752269531133741400184),(1722,76169742915970285777748092),(1723,869278299288141848),(1724,106115154460822),(1725,9298028307393566179382),(1726,1040455772025577607),(1727,869295345343234198),(1728,1387137825308483604),(1729,824256599887757462),(1731,238047958835220),(1732,137453853221047),(1733,129756131041456),(1734,99135754523020228232028167),(1735,108202919607636518030991401),(1736,125907840344228),(1737,9298190405637694103591),(1738,807160482324201356930176049158),(1741,129757876101316),(1742,869295345208909977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755541,get4 s2755541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c57d89a7171d 0x231c43588af1192 0xe3c1c186c50142 0x1d8400086290c62) (w 0x17044cb40a18876 0x2c5428481ff1136 0x21cc050838f119e 0x76c317800083b7)) (q (w 0x1ee2050c43b0142 0x76e000863104ee 0x23820feccfd1195 0x96c5b0443b99fa) (w 0xd2242fc8df0e2b 0x18a40fe48698ede 0x1c9c3e5807483fb 0x1dcc4a689470c86))) (q (q (w 0x142419389430eda 0x24040fe843b00eb 0x18a43dc89a70e2a 0x21ea0fec0010be2) (w 0x142448080751292 0x10ee1c78395146e 0x217a321ccd71161 0x10ec32189a71372)) (q (w 0xe4c0ed8afb03fa 0xe3c1ca8a370706 0x1d2050c0a10ec2 0x326203ac1091202) (w 0x195c2f686050586 0x18c447988f503b7 0x33a20fec2770c6e 0x3244421443b8882)))) (q (q (q (w 0x8dc20f84b90982 0x195c2f68c870c06 0x18d431788f311ea 0x190e0fe88b308b2) (w 0xea465783cd11a5 0x230c56487910b72 0x22cc43680930d72 0x432188ed03fa)) (q (w 0xf36050852311f6 0x219235bc6b70759 0x2fd446987f71382 0x43c29687cd0df6) (w 0x162c5bc86b710fe 0x18a4479897f0cae 0x21b404983cd11ea 0x22cc46186c50a12))) (q (q (w 0x432188ed03fa 0xf36050852311f6 0x327c38ac65f142d 0x19bc2dc85f311a6) (w 0x230c31488f51592 0x435c81fd1166 0x17ce1e680a111f6 0x2ff444988ff0e61)) (q (w 0x21fc3e68d910e52 0x1adc296821900ea 0x25fc32b858b0f32 0xf3408485f311e6) (w 0x22cc46186c50a12 0x190c35c88ed03fa 0x28429188fb0002 0xf3627d8a4280eb))))) (q (q (q (q (w 0x1f7c27f865d0d21 0x1aec35e8747079a 0x16640ee85e48be7 0x2d14184868f09de) (w 0x24e44a387e9140a 0x19bc2dc88ff1126 0x23d42f988c11592 0x18d431488b311da)) (q (w 0x28447d80010c6e 0x11a46b245f380ea 0x281433986870d12 0x23b447a85ed0c06) (w 0x190e32b863b0c62 0x1a445c284710e91 0x18bc18488ed0d12 0x17b447a8a05070e))) (q (q (w 0x22cc11a82fd0c0a 0x17cc47986570c86 0x1d405088fb0002 0x197c15f868880eb) (w 0x327c65788e48143 0x1e442dc83a90142 0x11c635c8ac90cde 0x233a2f9c30f1521)) (q (w 0xe743ca464388e2 0x1b2c3cc87051ad2 0x1ade36685090a86 0x1ffc14fc62d053d) (w 0x1cc633c86868d7b 0x2ffa3a4c31116d9 0x14246708889021e 0x1d86467891f0442)))) (q (q (q (w 0x18b43b0889911c9 0x190c467891f124a 0x1d8615e86908c87 0x15c419584ad19a5) (w 0x302439a89770a56 0x182c6c883f50b6a 0x86410f892503e2 0x1e642c584711112)) (q (w 0x148c35c897d19c2 0x240c49486570a12 0x14ae46780cd00ea 0x43c39acce11111) (w 0x190c48888cf0a56 0x63c39888288a57 0x1a845db85b30b56 0x195c1ce8a0f1932))) (q (q (w 0xe7439b8888873b 0x190c284852b11ca 0xe7645e88cf1222 0x1912295c69b0681) (w 0x16ce277864d084a 0x2f72321c7c1055d 0x28c43e58cf91b1a 0x1cc61fd86390a12)) (q (w 0x2004295c52b143d 0x240c398877307f6 0x226a398c2211252 0x286c39a47958406) (w 0x33449987d1132a 0x247c0ed89250a12 0xe7446788bd0e62 0xc9c1278a588e6b)))))) (q (q (q (q (q (w 0x2494216873511ca 0x1cc448f850903b6 0xe761ce88cf117a 0x30521cfc375073d) (w 0x15dc0c84731864e 0x15de33e8aaa8323 0xd02265c0a90995 0x16140d247358436)) (q (w 0x283c6028794834b 0xbe01784c48b0b 0x333a056c4c90159 0x158c53e44c58b92) (w 0x1e661998cb08f2b 0x34b23dcc62d1421 0xfa457c47f78ac6 0x210e2e884389003))) (q (q (w 0x2162246c2b70919 0x18c467148598a1e 0x21ae31c8d3090bf 0x347242dc3e710b5) (w 0xccc062486f87ce 0x21e61f38cd2818b 0x2012227c673089d 0x4043b448058c5a)) (q (w 0x219e316886690f7 0x184a26bc22109ad 0xfec46246138c56 0x221631688869103) (w 0x1b1a227c2eb089d 0x1c40b246c7872a 0x2256578839c910f 0x187a3eac3af0fa9)))) (q (q (q (w 0x19e4347489989ba 0x1af43b8467989f6 0x22be4c38d228d7b 0x22c64ed875309ad) (w 0x1b32462c78b07b5 0x13fc32e8c950982 0x226c1e9874914c2 0x1ae406684711a12)) (q (w 0x1d41af88e50a86 0x21cc2a185230ad6 0x130417e4471919e 0x25f435b87490432) (w 0x2494315891f0cae 0x5c46786b91ace 0x24441ce892900ea 0xd7c03a401788e2))) (q (q (w 0x5c2e3889a86bf 0x21cc1af88e500ea 0x21c28f4017919e 0xcec1a389050432) (w 0x264c37d8745064a 0x286c3e683d30e1a 0x150c29183cb1112 0x4fc1ce88cf0a12)) (q (w 0x269436c4017802e 0x22221afc67518ce 0x5c47287371ad2 0x25f200bc509119e) (w 0x338439643cb8e16 0x239400b889b0b82 0x5c44d85c11552 0x11ea00bc075119e))))) (q (q (q (q (w 0x1cec30b447180fe 0x85e10b8c9e8b8f 0x1ade00b8c7b1539 0x1c2e50283110bb1) (w 0x5a101c2031409 0x5e35b85b90872 0x1adc00b85c11135 0xf34170826e802f)) (q (w 0x12423b443b8876 0x261434d8a588d6f 0x1cb61cd839c8e1b 0x276c49a851315d5) (w 0x93c140874f128e 0xeac46242818c5a 0x101c14043ab9616 0x10dc02e87828503))) (q (q (w 0x21841d582810dd6 0x197434682f5061e 0x2204188891109fe 0x249436c824f0bd2) (w 0x1d4284820307aa 0x19dc16789031252 0x10042698a9480bb 0x71429485e505f6)) (q (w 0x26543f483db0382 0x1f444a3878f0e82 0x17041d7895f0fae 0xb3c02e889b195a) (w 0x240c4948509140a 0x7c400b80fb021a 0x1cb4444859900ea 0xe7448f889511ca)))) (q (q (q (w 0xb9c142405d917a 0x15ec36c40fb8f22 0x2444171818f021b 0x19dc31986890d0e) (w 0x16d4171810c8407 0x2edc32b88c10d12 0x1ae450286770736 0x1f5453f889a821b)) (q (w 0x80c0868911085a 0x281407d8925049e 0x2bc432b8bb711ca 0x1d435c85090a46) (w 0x1e6457288cc821b 0x43402e42038666 0xfb202ec39d117a 0x212c64b84150102))) (q (q (w 0xc441af410d8932 0xf540fb86d88503 0x226c50781f78cee 0x33844728327195a) (w 0x5c087888900ea 0x190217dc8cf1222 0x2bc447280b10736 0x2444494810d00ea)) (q (w 0x5c079805d05f6 0x11642a189548163 0x18ac492810910e6 0x43c44483cb123e) (w 0x24a402e803b002e 0x1614472410d8162 0x247c3158925021a 0x5c08788890796))))))) (q (q (q (q (q (q (w 0x24a402e803b00ea 0xf2c320403b8162 0x31ec183891f133a 0x5c01d88cf0d72) (w 0x22e200bc0b100ba 0xee5bb88b70c52 0x5e00b86e100e9 0x275a02ec6a906c9)) (q (w 0x235a03ac7910e2a 0x195c5ec82850512 0x436049851e8163 0xbee31a86291219) (w 0xbec485862f1239 0x4400583f285f7 0xce42424307801e 0x98c4eb83630d52))) (q (q (w 0x19bc05089d6861f 0x25740f0435f8f22 0xeae0358860873b 0xd121e5c95d02c5) (w 0xf2a200c32b16ae 0xc42a043cb8a22 0x134e20e8a67080f 0x20a2289c5ed13e9)) (q (w 0xaba28fc5a70b5a 0xfbc41f458585c6 0x46c48245b587e6 0x3c00883ec8e2b) (w 0x24f2396c41d082e 0x216a217c063085e 0x146b54737807a 0x1d1628385488e77)))) (q (q (q (w 0x842254c4a908c5 0x240419382210436 0x152c2df87368423 0x104c2b647378a92) (w 0x1e0e28785488e9f 0xd023ccc5110a91 0x4e450547d58d3a 0x216e0798bf4907f)) (q (w 0x22f444acab7123d 0x1ed61dc87b4916f 0x10ea45cc327156d 0x147c0c7844108e2) (w 0x25f444a443b8b4e 0x239419382770876 0x147c652443b86be 0xbd41498c6704be))) (q (q (w 0x1ae41a083db0432 0x239419387910752 0x24c67e88fb06be 0x272c3c5843b117a) (w 0xc9c1ac8779129a 0x1e441d4835f11ca 0x313c482435f9222 0xa4c63380530a3e)) (q (w 0xf6c0ae821905ea 0x272c3c5817b0682 0x28fc3bc894d01e6 0x150c0dc83af12c2) (w 0x57647283270126 0x19741bc831103a1 0x258c6528137055e 0x4de35c8d13111a))))) (q (q (q (q (w 0xa062d682810a3d 0x226a09bc1f7026e 0xa6209bc13702ba 0x25f4689888d048a) (w 0x5760498c670a3e 0x1a040fbc3110db1 0xa044b142938cba 0x283c10783cf0526)) (q (w 0x57418f83090e8e 0x329c093882c8503 0x4da149c0930302 0x4de1ec833f0502) (w 0x193411086bd156d 0x10ee4be8963123e 0x572140c2810525 0x23ec43988bd063a))) (q (q (w 0xa4e376866c82bb 0x24143318517001d 0x147c68989630a72 0x320c20884eb18ca) (w 0x104463b8c2088e3 0xcac5a046bd8cae 0x145c29c46ed8692 0x198c4b148958b4e)) (q (w 0xfd444a88268cc7 0x23063e987a908be 0x174c188851f0cc5 0x23161278b188cc7) (w 0x247c1de862b1181 0x17942c5897d111a 0x153427b89470fd2 0x2444104842d10c2)))) (q (q (q (w 0x150c13b815d0e3a 0x7742e0815f07b2 0x5761ca88891136 0x10cc110829315d5) (w 0x1fec238854d123e 0x1dec3be89111012 0x22f4127835b0dee 0x249419f832702ba)) (q (w 0x135a0aec89b0b82 0x1d4c4048cff0216 0xc9c3bc877b1396 0x1dc43a980228527) (w 0x1408586b518da 0x17a41498b5319be 0x93c19382210c5a 0x198c616851e8047))) (q (q (w 0x22f4011891f12fa 0x23940ae80e70792 0x2494481815f0f3a 0x8e1ca888907b2) (w 0x2394073c32717ed 0x4040f6879d0217 0x215c3ee802310e6 0x1b8c444885310a2)) (q (w 0x8e36283d9072a 0x3cc44485071389 0x1fec0f08bfd0a92 0x20bc651877d0e3e) (w 0x57619385c1075e 0x7da238c32717f1 0x258c33b83d50cba 0x11c444485b1141e)))))) (q (q (q (q (q (w 0x25b20fbc15d1136 0x2ff41ce87211396 0x33f4011439d8202 0x226c1ce88888047) (w 0x2394066874919c2 0x33647d8b8703ee 0x22f435e84d7123d 0xd0409b80f3003e)) (q (w 0x153421689110686 0x272c3a988090ff6 0x20bc3bc877b0efa 0xc9c1a985c103ce) (w 0xabc32f8688803f 0x1b641ea83cf0e8e 0x4dc3fa88290cea 0x7c44d831106a6))) (q (q (w 0x24940668873170e 0x4de01188fb03e2 0xbfc34684fd10c1 0x197c3c583db057e) (w 0xf3c69182af129a 0x19d436c83a907aa 0x4dc45e843b0a3e 0x226c188832703e2)) (q (w 0x24940668873003e 0x4de5c3802311f6 0x30ec507867712ad 0x226c18881371112) (w 0x249447d8b87003e 0x7e01180cd10e6 0x197c09bc4df0d19 0x19d44eb89ff062a)))) (q (q (q (w 0xa043fa8829104e 0x29c20fbcb870e92 0x225421d8bfb1056 0x249441385a70a2e) (w 0x27fa140cb870e92 0xafc28f8675026e 0x1ae44eb8ca50cbe 0x7dc45e828107ab)) (q (w 0x7c4728ce11a16 0xcfc2a180cd10e6 0x137c347401f8046 0x1fd417a80cd9052) (w 0xd7c3c5845907b6 0x5744b08873129a 0x79c3c883a90cde 0x1ae456483111136))) (q (q (w 0xf441ea415d970e 0x1e440ae81f791ca 0x7e01188fb003e 0x8e39089cb17e9) (w 0xc9c318824f1991 0x153430786ae82bb 0x272c4a38b191066 0x3044bd42818eda)) (q (w 0x251c3a289c486bf 0x2c9c418887f01e6 0x39a21dc6af10f6 0x23b435e847181e6) (w 0x10ec314862f11e6 0xae226bc5c103c6 0x17942fb85fb0b3a 0xfd420884ef11e6))))) (q (q (q (q (w 0x21fc23c847b03ba 0x143c4768c3b0126 0x10cc21686110a0e 0x1fbc2a68549084a) (w 0x20ec49d89471632 0x1b1435788331062 0x1af223dc5c11202 0x18bc47988ed10b6)) (q (w 0x231445944fd8c52 0x13f4357847b1062 0x170414084d710da 0x2e1c47f86d68503) (w 0x19d4050447b8d72 0xf3c2d382af0fbe 0x23fc2ec847b194a 0x23d414088930143))) (q (q (w 0xa065c386b91782 0x162c3658be10bc9 0x169c0f78758879f 0x23cc4bf88ed0822) (w 0x7f4314862f1166 0x78c21d44d78d8a 0x20ac432443b8b82 0x145c44a888d17f6)) (q (w 0xafc09b44fd8b4e 0x32944eb89ff0d96 0x1ae43ef88270cea 0xfd45d488b2826f) (w 0x169c44a84fd12fe 0xf4409b44fd8d8a 0x10ec43684fd104e 0xcfc2a1889309ae)))) (q (q (q (w 0x2f0446988f5170e 0xf4c23d443b8502 0xa045e088d30876 0x21b42778c588503) (w 0x162c0ee8bfd0bca 0x283c65288ed10fe 0x22cc479825f0c6a 0x10940fe8c330c4a)) (q (w 0x1fbc418854d0d5e 0x1df44a687270ff6 0x1e441d4833f12c2 0x2e1c47f88930b72) (w 0x19bc35c8ac919fa 0x169c09b443b8502 0x275c1e8888d026f 0x33f447f843b11a6))) (q (q (w 0x1b8414087911592 0x150c35c8b87003e 0xa0604989ee803f 0x272c4a3895f0685) (w 0x10ee0b187210e3e 0x8241f1447b8202 0x231421688b489af 0x2a9a27ec9470a9a)) (q (w 0x2af4357459d849e 0x342c09b897e8bef 0x234c34e8ce1156e 0x150c36284fd1266) (w 0x224c2e08b87067e 0x355209bc9471166 0x275c2fc89090562 0x234c34d83f907fe)))))))) (q (q (q (q (q (q (q (w 0x345c55b82211032 0x1e440ed83a911e6 0x159c4cc813711ea 0x170447480170d8a) (w 0x24ec41e86fb1126 0x1abc41889471066 0x4de19f88b303fa 0x2adc2d88cd911e5)) (q (w 0x257c43f850701e6 0x78c23d854902c6 0x251c09b886d0ada 0x20f441887290df6) (w 0x150c45981fd0d5e 0x4de44985c1067e 0x17da0edc3770bb5 0x7f647a842d0c5e))) (q (q (w 0x23cc46986351a2d 0x1e4405880750752 0x11bc5e7407583fa 0x19dc33c868f0fbe) (w 0x3cc2d88a0f0612 0x78c23d843b10fe 0x1d44cc88ed10da 0x17045c38017026e)) (q (w 0x1b845c380a11126 0x1d65e086b9003e 0x2861938a27105d 0x22342f781db055d) (w 0x209c2d3851712fa 0x23946708d0b07aa 0x150c492842d0142 0x2c644d88fb067e)))) (q (q (q (w 0x3ec34f89cb116d 0x25841eb84250ef2 0x23ec1a983270142 0x7dc3c883a91136) (w 0xc0a09bc79106ea 0x281c3b288ab0196 0x1439f83db148a 0x1df43c5871f0eda)) (q (w 0x25844338ca3086e 0x193419383af0142 0x258c47282cf123e 0x16c46708a0f12fa) (w 0xe7407b81051112 0x249405889730876 0x23ec4818017026e 0x226c2e081e71136))) (q (q (w 0x329458f40a191f6 0x2d0c28f40b18d72 0x2e1c18885d90162 0x7c5e080750142) (w 0x1d6237868e803f 0x3282050cc171409 0x20f4418877f128e 0x2841d480b18d5e)) (q (w 0x230c44985c10c52 0x19dc62b86868197 0x2e1c2d387df0cae 0x4dc1718688826f) (w 0x32c479897f0cae 0x230c50286770d8a 0x4de31b80b08197 0x18d43c3899912e9))))) (q (q (q (q (w 0x6a446186af02c6 0x1fa441881c10bca 0x1f5c4a387290e82 0x109435384ef0a9a) (w 0x3414310868f0d96 0x23cc09b88b311ae 0x3ec1d482e305ce 0x19dc06588f50f22)) (q (w 0x5c3628387140a 0x21fc0ee85c10732 0x32e44988c30736 0xe64065821711a5) (w 0x1b8400f8bc11186 0xabc2e585d88197 0xe3c1c983830026 0x4e5c383c91846))) (q (q (w 0x4a0d4ccfb0d5d 0x10e2009c0cb003e 0x4c4618b8711fe 0x4e00f86e10196) (w 0xfc05c870f0901 0x7142a6818709b2 0x1cfc3fd82ff0382 0x20dc3c5877d07b6)) (q (w 0xfe1d7824f118a 0x2e64a689471a95 0x2e6c01a8acb0c41 0x4a44ba853f0ace) (w 0x32c35386208197 0x1e4417380fb0cee 0x140c48840cb92c6 0x8340b3802500e2)))) (q (q (q (w 0xbfc43080cb10e6 0xb8c17683db079e 0x19dc01f89250f22 0x17044948a05059e) (w 0x2e1c1cd888903ba 0x1c7c3c583af0732 0x23ec45e80b90fd2 0x233c44d8af111ca)) (q (w 0x14fc2b38b9a804b 0xfe094897512b2 0x14fc29d80750ad9 0x28605088ce80eb) (w 0x159c1a58d531735 0x4a44ba853f007e 0x241403e8bcc8173 0x2e4355851912b2))) (q (q (w 0xe1c3a38a0512c6 0x244205cc8cf133a 0x1fa427d894717c6 0x170428f83cf181a) (w 0x1d1c1cd888903ba 0x1b448840cb870e 0x3344ab41c190c2 0x78407980750a2e)) (q (w 0x2e44398ca30e3e 0xebc5c385430196 0xe1c3a38af111ca 0x9405082e70cee) (w 0x281444d85c111f6 0xd3c14840b9919e 0x1b2c353803f00ea 0x3ec46b84851446)))))) (q (q (q (q (q (w 0x28417380b9124a 0xe1c50287470cee 0x9446783990a86 0x4c00f88cf071e) (w 0x233c5c3870a804b 0x4e012801f0026 0x7e32f82bf0d19 0x1d5c37d88d919fd)) (q (w 0x884433829f1006 0x9612783270c5a 0x33fa01fcb7b0e3d 0x1d608081ed16ae) (w 0x5a2050c6fb156d 0x2c6407140b990d2 0x3363bb84648197 0x29641ad86990b8d))) (q (q (w 0x3ee386869d01c7 0x28320e2cb950691 0x338447241db9816 0x7de1278aec83c3) (w 0x17ea0fec5d30bb1 0x83631c822307fe 0x3ea10bc3c91845 0x10b407d4223849e)) (q (w 0x2fc02c42e3849e 0x2a241d4874280b3 0x4ca05fc8311676 0x298c44342ff81d2) (w 0xe0e2dc854c869f 0x4c3708bc111dd 0x18cc1714387802e 0x4c1c3891485c7)))) (q (q (q (w 0x251c1c14013802e 0x22e205fc831017e 0x7f40e94383915e 0xea452b41d39846) (w 0xe1e0f6816283fb 0xe4e1f383e90a8d 0xe7620885670a71 0x14fa1e7c5671841)) (q (w 0x1bb440c43d58252 0x2c8a1ebc221156e 0x19c53643e780ce 0xfe65a08cfe87d3) (w 0x11ee2a0882b02fd 0x248a27ec5671839 0x2eaa2a3c63f0c26 0x184c576871b05b6))) (q (q (w 0x3dc37842db8a8e 0x104423b4547820a 0x2c64307854c8b8f 0x18a447945d3928e) (w 0x53c1f945db91ea 0x184e2168a028c1f 0x11ca0ccc5170331 0x2c9a31ac47d0096)) (q (w 0x13fc005463f8202 0x10dc2a6466389f6 0x1a7e28c80f08cf3 0xaba365c1d902cd) (w 0x1b043e0861f0556 0x1f1c36a86a10d7e 0x274a376c3c30cde 0x18e41fd8c6d0d3a))))) (q (q (q (q (w 0x4c456d470b8442 0x1c3e3388b008e1b 0x14b238ec64907d9 0x9246a1473f93f6) (w 0x28e25b80a28e8b 0xd6a3a3c14706d5 0xc9c07b81050e8a 0x1d6650e86c88e93)) (q (w 0x1dde0878c0115f9 0xdaa3c3c2e71571 0xb44143478b80ae 0xb46110807114de) (w 0x349a3e0c3fb1401 0x302c1ae47dd80d6 0x6662d481989007 0x1152413c4110c15))) (q (q (w 0x112c30f44558aa6 0x640b145538cf6 0x10dc07d467b82ce 0x15f42db482b84aa) (w 0xa12417c5410a7a 0x299a41bcc3300ae 0x155a428c23f1596 0x447848538d56)) (q (w 0x32e42ba82da90af 0x24ec4a389db1732 0x334390871f099e 0x17a4306893d02ce) (w 0x562267c42d0c56 0x21c2da457581d2 0x20fc1318295196e 0x1c2c34c8d38852b)))) (q (q (q (w 0x11cc61a871c8b6b 0x85622282150aca 0x156a38ec65717b1 0x14540a38795178e) (w 0x10a422f47958ac6 0x3572268c4d110b7 0x10c430c486781fa 0x18c4357461984aa)) (q (w 0x19d4229855e90d3 0x21ee36b86d90d46 0x10122dac1090b69 0x2a0c35a488d8f36) (w 0x22ae11389cb1276 0xc9c3b688b10ee1 0x3e408386ee915f 0x22c619986ac81f3))) (q (q (w 0x24c245ac6950a95 0xf1c1d148b78026 0x14f21d1c375054e 0x35b457748c1824e) (w 0x3dc00248c78666 0x10ee084843a9193 0x265449d89910a51 0x23365b782869197)) (q (w 0x2102387c44b0e1d 0x2992420c24f0bd2 0xc9c1a748d9849e 0x101e01a8406869f) (w 0x237e504876f02cd 0x11f2185c30b1545 0x10b407148e18cc6 0x293c0b348f1849e))))))) (q (q (q (q (q (q (w 0x1d3247fc06304aa 0xce4157490b8766 0xe5c4d7490d9afe 0xd860388360872f) (w 0x243e0388b6f14dd 0x24762d785a90015 0x2d3a31fc1ed0c7d 0x17a4636492380e2)) (q (w 0x25260808348926b 0x21ba4aac51916d1 0x7b413c486f89aa 0x257628c853c92b3) (w 0xba4b6c63b1a65 0x88449a402f858a 0x24d618e8290858b 0x14ea460c4131181))) (q (q (w 0x93c4ee49778b52 0x25ee31685e90f72 0x2adc4bd83ff115d 0x35643f543ff864e) (w 0x3ac1f7497b8fe6 0x19846c5497f8062 0x261e09d855a8cc3 0x2646249849d0b6d)) (q (w 0xa86150843f0015 0x31a08fc11f02f5 0x1c458e499785e2 0xbbe17782ae9333) (w 0xbba4cec0070265 0xdd4348868f0596 0x17944fe8ad285df 0x1d161968744934b)))) (q (q (q (w 0x1b524dcc5d117cd 0x8141f549c18bea 0x271613d85fa87d7 0x274e519830d1545) (w 0xf1c4eec6bf0da9 0x27f612781a893f7 0x3c2501c4ff1771 0x19646cd40f1867a)) (q (w 0x114a503c72d067b 0x157a505cbad18ba 0x13b44cb4a0d82a6 0x1a403186ea89db) (w 0x284611b89f4932f 0x230e3708bc11185 0x114250bc5651779 0x251250ecc33106e))) (q (q (w 0x251627084dd12ae 0x2f12150c2a10ab9 0x1ae46b049578112 0x230e46188ce9447) (w 0x117c233803d0879 0x28ce226855a944f 0x28de19d814d06cd 0x171e04084430b8d)) (q (w 0x104428c811b0a7d 0x290e0938b06947f 0x2916104832101b9 0x30da4cec00d1339) (w 0x2f406c4a5783e6 0x29664d98d0e817b 0x14ea531c54f0db5 0x7fc2b4453b9936))))) (q (q (q (q (w 0x232608288c894e3 0x16161ba82bf0b09 0x101216dc60d05b5 0x138c51e401b8036) (w 0x3b449b440588a2 0xccc2f6837b06ea 0x9a45e882ae81db 0x223a134c0ed0bda)) (q (w 0x17b4076826917a2 0xabc290837a81db 0x1814228865b093a 0xfbc003823f1ade) (w 0x188430f8aab04da 0x19bc07683330bda 0xdd62f68bd084d3 0x8fc3038a6707d9))) (q (q (w 0x188430f826d07de 0x19bc13480ed0bda 0xdee2268d7c84d3 0x106c00586c30c85) (w 0xdd41f7823f0c0e 0x17b41bd80ed0666 0x3b61348c330896 0x226a134c51b1431)) (q (w 0x8ec333437b9912 0x106e396860287db 0x2462226c5090eed 0x2672228c915002e) (w 0x145c29e85390b52 0x190e19c89c88a43 0xf9e1f38b590dd5 0x195c6cd889f0e39)))) (q (q (q (w 0x188412f83848ccf 0x17b411a8ccd108a 0x1a843608484870b 0xd6412b835a890b) (w 0x28e15d80a284af 0x214222ac05508a9 0x14744c346c38262 0x1dde2e689448e3b)) (q (w 0x184a1dfc3bf19d5 0x161417746138c66 0x21160a18cc485df 0x232a1b0c63306c1) (w 0x18b4162485187f6 0xe4e1c98908858b 0x2102200c0f70801 0x18cc47848418c5a))) (q (q (w 0xf5e4e583d6911f 0x227e489862f124d 0x232e49386291241 0x2342478c5b91711) (w 0x24d2484c8750212 0x2f4411a837f07ba 0x103419e43dd8bda 0x24d611a8934867b)) (q (w 0x22fa49bc9d719b5 0x18824a2c9210c6e 0x261e3508a2905c2 0x3302109c213135d) (w 0x27262f6845b046a 0x2866489863b117d 0x181401586810531 0x116c11a89c9070a)))))) (q (q (q (q (q (w 0x1fc21c2c3dd0bda 0xf761f783f1196a 0x26222dc2b30bf1 0x313a340c009001a) (w 0x21bc2a4411b8236 0x21643d947f18a96 0x168439387fb0dd2 0xaba2d0c7790efa)) (q (w 0x1744ea84a5894a 0x1aa419c84a48dd3 0xd9419c86e8894b 0xd6c5a089c48dd3) (w 0x1fc434e869901ca 0x3462072c07100c2 0x22408f47b38c72 0x1f3434d8a5a823f))) (q (q (w 0x42411085b50e16 0x1dfc4ed894a8b6b 0x93c434883d1062 0x7cc43147f18c62) (w 0x16c048816710df 0x234446489ae9297 0x19ec0f6888b071a 0xedc3c08907000a)) (q (w 0x18443db49c587b2 0x14443c0854b0fb6 0x94c1aa89c5076e 0x2e24468435587b2) (w 0x20f42dc877f12c2 0x18461e486af0162 0xd562dd85c106a9 0x162c0c58cd91241)))) (q (q (q (w 0x33cc43c84f50bca 0x2c9c13c867b01e6 0x143c21681e31226 0x15242a689c50a0e) (w 0x241c49683550f32 0x94c4158001122e 0x20cc49d883d0df6 0x20ec3f78831128e)) (q (w 0x33c4359418b8d5e 0x8d449085e90bf2 0x2d3402d8815051e 0x222c0f6838704f2) (w 0x269c50488d1071a 0xdb414e86fb1276 0x1abc0c5883d1066 0x22fc4158907048e))) (q (q (w 0x170419689c48317 0x1bec58c835b19be 0x1abc41e88310efe 0x20ac0c581a905be) (w 0x18445be80b08317 0x93c40240b18316 0x40c19889088317 0x175c52e435582be)) (q (w 0x2cf41aa8509190a 0x172c05d43559262 0x2a8c33b85d9150a 0x7cc4318321042e) (w 0x7b444581f511fa 0xd561aa81e3113a 0x239a1b6c3eb1679 0x8d4465461194ca))))) (q (q (q (q (w 0x32a43f3829904ca 0x18444688125022e 0x84c4684611848e 0xa443f38219022e) (w 0x1dfc3088c391a02 0x222c2cc86e70f9a 0x24c4000850906da 0x239c079835510ea)) (q (w 0xdb618e8b3c8427 0x84c370831d11f9 0x45c3f342139262 0xaf44324611824a) (w 0x1f9c3d88cb7197a 0x5b443246e786a6 0xa6444f8a41062a 0x1c0188033052a))) (q (q (w 0x2cf20b6cca90dce 0x5b409c833b1af2 0x24c400085430426 0x227a0b6c35510ea) (w 0x232a086c295021a 0x8bc11886e7107e 0x2cf4498410d821a 0xa5611b82988427)) (q (w 0x232c65486e7063a 0x434432830f0272 0x9d41f583a4821b 0xa04534831d00a6) (w 0x43444f88cb0126 0x235c3818b12821b 0x21d4109810d063a 0xc3e498800106aa)))) (q (q (q (w 0x19bc04989ed197d 0x43418789c3063a 0xd5443a89310002 0x19bc465410d8426) (w 0xfd427784990d1e 0xc7446885290bca 0x251c08789950fd2 0x166449c8a9d0fa2)) (q (w 0x81444e888b0b82 0x4342b48a7103ae 0x148c2a1816d0426 0x21d449880010a12) (w 0x27ec05d410d86aa 0x19bc376857904de 0x20dc1428c11167a 0x18c4493816d8bda))) (q (q (w 0xc3e45f89451432 0x64988001021a 0x218a086c403115d 0x87442043559476) (w 0x3cc0908a548933 0x1b9e0448d748ad3 0x1c0e62f817f066e 0x1b5a21bc4371309)) (q (w 0x9c23c0c6bf0b96 0x84a35bcbc30d6e 0x30e00089170186 0x239c37b8673124d) (w 0x1141b4891305e6 0x22742e0804900fe 0x1f9c27580968fb7 0x2a7c1f083df0fb6))))))))) (q (q (q (q (q (q (q (q (w 0x448b88250e1a 0x7fc104817f117e 0x33b44d247db82fa 0x162c03f89131432) (w 0x2b0c4ba87e707ea 0x1f6c35583371486 0x7fc431889d0b82 0x5f40bf81d70412)) (q (w 0x1f6e45f8001122e 0x20d441b8c4d1241 0x31ba402c5e50fda 0x162c1ea83f516ce) (w 0x239c37b8927100a 0x448b86ab0666 0xbca1eac89d0b82 0x9ae135862500a2))) (q (q (w 0x1e8c553824f15d1 0x9aa37bc42d08ca 0x17c437b8927089e 0x1e4c54f83e107be) (w 0xcfc2a187e707aa 0x5dc0eb8a1902be 0x824431806f19da 0x1f6c2b38913117e)) (q (w 0x22742e08001122e 0x2b4304426b83fe 0x107411f85ed006e 0xa1c1c982f8815b) (w 0x20c41d88757128e 0x239c6268137107a 0x24b410c82390f6a 0x8e600a806f113a)))) (q (q (q (w 0xd441ef867315fd 0x2b44908239153e 0x82443181771432 0x1f6c2b38913117e) (w 0x170400089170186 0x1eea056c1ff113a 0x11943d189db03ee 0x1a420bbc42d0dee)) (q (w 0x16042828bcf0c02 0x6841f0849d092e 0x1bcc1a8879306f2 0x2b41358519066e) (w 0x1bc2e08177124e 0x7fc4318ced113a 0x22fc0af833f0412 0x1f6c2b38a191226))) (q (q (w 0x24bc0618001122e 0x15fc36b40ad9262 0x245c4ba8b5d0af6 0x12ec23e41778002) (w 0xd4457a882f0a82 0xe2c1ef81770d56 0x30c056817102de 0x17920bbc001122e)) (q (w 0x1ea43f48ad30c8e 0x26920fbc7d3128e 0x2b0c4ba83f50b16 0x33b40fb85490a0e) (w 0x24c40bb89131432 0x7fc431889d0b82 0x245c0eb81710412 0x2b406188bf0002))))) (q (q (q (q (w 0x1aac55740c3925e 0x4ec3f341779486 0xe3406141f7828a 0x8e649886e111fa) (w 0x60c0bb81f71236 0x11d20bbc12902fa 0x2bdc37341838cc6 0x9ae094817f09fa)) (q (w 0x2d7404b857b0945 0x26fc56685150056 0x82410280ad1236 0x84c094817f02ee) (w 0x32a40bf402b84d6 0x9ac0158129093e 0x25e1ef86d68057 0x14545ae857f0af6))) (q (q (w 0x279c061891b137e 0xac0b781290426 0x4a411c402b82ee 0xae01585631236) (w 0xac4e18385113d 0x24c11a8b24815b 0x159408b87e7088e 0xac48b80011236)) (q (w 0x1a0c13f40c3824a 0x49662586490532 0x2b2c09284451895 0x51c0a281f70466) (w 0x448d85651aa2 0x496049802b122e 0x24c4049836d0531 0x2cf2061c1250186)))) (q (q (q (w 0xf7c5c14125925e 0x2b640928b3d153e 0x2b842e48c1e8253 0x8b459e81ff040a) (w 0x1f9c28e81f70de6 0x448d81290466 0x4a6092802b122e 0x24842dc885115e5)) (q (w 0x864116823515c2 0x5dc5968a9e82ef 0xc74676888b0b32 0x75c59e8209040a) (w 0x4a40a2807d02f2 0x245c000891b015a 0x24c406189130056 0x8e62dc899e8253))) (q (q (w 0xc7467681770531 0x222c2cc8b3d0412 0x4a408b8ca90242 0x244c0eb8931015a) (w 0x2b601589170186 0x30e285850d07c9 0x2b408bc1251261 0x14cc061852c815b)) (q (w 0x5142b28c788187 0x331c01487e68243 0x4962ac84a30a3a 0x249c50182f510bd) (w 0x2ec67685790e06 0x16e42e485cd0bca 0x75c0bf805b024a 0x81444585990412)))))) (q (q (q (q (q (w 0x20f43ab80011236 0xc3c357883b0fde 0x84c05688bf1af6 0x24c40158917022e) (w 0x111c67685e4824b 0x141c2ac855b0b72 0x8240eb86110ad2 0x246c102888b0b32)) (q (w 0x1fbc41989950002 0x2b418786af1076 0xac48b81170426 0x33b2092c1251262) (w 0x179405d84ef1176 0x16e42aa85c90b9a 0x10944298ada8253 0x1bc6378465161e))) (q (q (w 0x448d891319da 0x218c056830f117e 0x245c08b82130412 0x25a0bbc9310056) (w 0x249a04bc5570d46 0x25c21284450fe2 0x28c43f7812902ee 0x5bc47386af1076)) (q (w 0x4940a381f702d6 0x75c45f80011236 0x24c410480ad061e 0x245c102888b0b32) (w 0x25e08b82130056 0x157c57086ab15c9 0x11942f284250b72 0x1abc41d8a310fde)))) (q (q (q (w 0x5c44898ced00de 0x246c04b856502ea 0xc3c0eb88bf0002 0x24c41048863015a) (w 0x245c102888b0b32 0xae08b82130056 0x14cc69c84b51001 0x2f0c531409787f6)) (q (w 0xb342648668822f 0x265c2548464824b 0x19b440d881d0e36 0x2d645a081628253) (w 0x5de213876682eb 0x84e4a6894711f1 0x2f92135c4190a81 0xa44fa427f95be))) (q (q (w 0x1f12143c6a71836 0x1b6a1b6c2af1452 0x35221c2c55f0c3a 0x19ec43c43d589ee) (w 0x17040f189410f32 0x2ef4352811687c3 0x161c6bc8c810abe 0x2b5a08bc3c3028e)) (q (w 0xd921f2c3210a06 0xa52227ccbb094a 0x230c46842958116 0x2b3a24bc8cf0dba) (w 0xc744c642cd859a 0x128e0248274893f 0x77e03681df04f1 0x2ba252c4e71a6d))))) (q (q (q (q (w 0xbb458b80db097e 0x2be675838b0b0a 0x125a176ca8f092d 0x2f2c41e44a999d6) (w 0x139e54d8496897f 0x246a27ec37f092d 0xd0a285cbc10dba 0x1436087832712f2)) (q (w 0x15a63578ba70f81 0x212a308c50b1071 0xa6402487e7023a 0xdfc4d386c3126a) (w 0x257230ec013046a 0x1f9c599846d08d6 0x97c339808b0c4a 0xc744f18ceb1926))) (q (q (w 0x218a235c8cb1386 0x16c048827903d2 0x44c147446d9ae2 0x1ca4058894b0432) (w 0x187423586af107a 0x4c056887504ee 0x44e5a388e68163 0x2c600989270162)) (q (w 0x314c26d850f0251 0x2a24518854d0a96 0x94c418883b128e 0x2d1c47380fb0d5e) (w 0x2c4489889f085a 0x21d4483892d124e 0x1aba056c013015a 0x97c67540b188d6)))) (q (q (q (w 0x244c034816481f7 0x1d34198846d01fe 0x153458c87990082 0x21d43068277120e) (w 0x1b6a07fc9470056 0x16e41e3867d090a 0xa9c15682cf01fe 0x20f4418872919d6)) (q (w 0x11ac01088e70162 0x8600980fb126a 0x2c441888f11631 0x2b41738013048e) (w 0x2c6675861d0042 0x2b405884b311cd 0x2faa010c0130042 0x8a2056c9cf0402))) (q (q (w 0x146466c8be91322 0x2b454b81590f26 0xba42a1838d1af6 0x218c038891300b6) (w 0x20f43ab828300d6 0x91c13382e10d5e 0xc3c67582a70226 0xccc07983510432)) (q (w 0x22fc015887511ce 0x5a40eb87868163 0x91c14187550e4e 0x3fe08e8b5a81f7) (w 0xb8417480ad15dd 0x3ec035886300b6 0x99c07f83510432 0xac43a830f0666))))))) (q (q (q (q (q (q (w 0x1da444e40ad917e 0x33ac08980b1015a 0x222c0158875061e 0x2b649888e7071a) (w 0x21d45c6870d016d 0x2bbc48d83330056 0x2b645f88e7015a 0x2c9a058c1ed1245)) (q (w 0xac43a80fb83da 0x44e097888b01e6 0x16c58b802d015d 0x122c3ee816710c6) (w 0x7641ef8a9f071a 0x227401588750662 0x22fc1a88ae50776 0xb61878113061e))) (q (q (w 0xb419283a917e1 0x2da016c0ad061e 0xac43a80af8a86 0x2141a580368253) (w 0x30a420c80a70ada 0x652133c6ab0056 0x6b41b78d5f1282 0x116404280370136)) (q (w 0xde0f6853d0ada 0xdc53584131225 0x39439587a108fe 0x15c437586f104fa) (w 0x7b42db80f504f2 0xcc41c6834b070e 0x241c49685230b16 0x24ec39c8757002a)))) (q (q (q (w 0xd6441889471066 0x1dfc1ad824f16a6 0x1ca451d8863064a 0x246c35586af107a) (w 0x14fa01bc02b10ea 0x99c01b8bfb0e9e 0x24840948a3b10c6 0x1f9c357883d0e52)) (q (w 0x21d407f86ab066e 0xcdc3f386c30056 0x21d4057856c806f 0x12ec2db40858056) (w 0x742072c475015f 0x1b2c13c889d03ae 0x16e4072891300e2 0x251c2a58549084a))) (q (q (w 0x313441e88310e52 0x14d4077891b02b6 0xd4c28385150afa 0x12c40ba40e590ea) (w 0x1cda077c5fb0bf2 0x9e407786990bd2 0x246c1c381ed01ea 0x251c04284590ac2)) (q (w 0x20cc41887291276 0x39429e8c4d107a 0x1c3401480351242 0x21d42918009002a) (w 0xe341bf83310056 0x3fc01b83510432 0x200c3b183b6806b 0x152439b85c1049e))))) (q (q (q (q (w 0x1e142a2808580ce 0x2d343bf89471632 0x2c9c41e883101cb 0x20ac11186af04f2) (w 0x7b40b68927049e 0x241c22c8ccb1236 0xc3c0158875117e 0x364c16a40df81be)) (q (w 0x244c03883510432 0x1e4c06f802b10ea 0xcc41ec80350fce 0xb401b8a9f059e) (w 0x3fc45f80ad061e 0x233464785c2805b 0x227418b80d4806b 0x75c0f481d910c6))) (q (q (w 0x180401780350253 0x14fc489868107ea 0x1c343f3851901be 0xcc4015887507b2) (w 0xd4410c838d06fe 0xc3c01b8a9f059e 0xb407f88bf015a 0x2c440948278805f)) (q (w 0xac43a802f104a 0x2a7c1bf833106a2 0x22fc056830f006e 0x1e14042402f81fe) (w 0x3d45a6877f128e 0x3134593883d1062 0x246c1f8870d1242 0xa6c0f685070a32)))) (q (q (q (w 0x1844898af50a7e 0x241c1ec802f00e2 0x2b941a8802b10ea 0xdc54f82cf0662) (w 0x3fc45f80ad061e 0x2564198402d805a 0x44c665891300e2 0x21d445f8543016e)) (q (w 0x392017c30f0056 0xb7c41e883101ea 0x6a43578279164e 0x241c12782231006) (w 0x3ba01ac1ed16d6 0xc9434c835b04f6 0x24ec4a387930e6e 0x3cc07a877f0e52))) (q (q (w 0x20f4419883100ce 0x24846268279164e 0x244c01a892702da 0xc3c45f81ed16d6) (w 0xf64291802b10ea 0x246c0168039000e 0xb619880ad005e 0x166448b402f9262)) (q (w 0x2a8c18580d4806b 0x2162e68b36806f 0x125a056c1451465 0xcbc3a240d5908e) (w 0x246c000891681bf 0x33fc08682c481cb 0x361c3e640ef864e 0x1792086c10912ca)))))) (q (q (q (q (q (w 0xb9c13a411389ea 0x56e34e8a5c8253 0x3444390869d1335 0x21d20bac109191a) (w 0x6744da41958026 0x31d20cec6bf0b92 0x110c23941a98b92 0x7462598934835b)) (q (w 0x19820ecc4c70cd1 0x2ad424b41e98632 0x124023836884cf 0x9f65c5849684f7) (w 0xf8a156c6dd1225 0xe3424b42c58786 0xb7e502849685ab 0xb2156c79d0559))) (q (q (w 0x8648d80e50042 0x220a016c02b10e9 0xaa170c5970b3e 0x140c34742e98dba) (w 0x2bbc0e482e90416 0x16441c68a8f1716 0x2afc67582eb06fe 0xe3c24b82ad0666)) (q (w 0x12c400d42ad892e 0x34ea00dc8a90d66 0x15dc1b642e9820a 0xcbe0848964862f) (w 0x355a1a5cb2b0ee5 0x1f2c3b887ff0b2e 0x2dc24b436d8ee6 0x22740f18a6a816f)))) (q (q (q (w 0x1a644e6436f9226 0x27ac4d6437f8e16 0x18e4110837e871b 0x24745fd437f87f6) (w 0x19c42258624871f 0x5c0868000876f 0xc9c1108c6c8777 0x110e2dd87828833)) (q (w 0x9aa0dfc38f037d 0xd72135c00b123a 0x37e480835901be 0x173a050c3270141) (w 0x145c4bb438f8282 0x11ae00583f08897 0x11aa236c425158d 0x1dbc35a446b801e))) (q (q (w 0x59223ac06914da 0x11d2242c77d0e4e 0x272c45c4475820a 0x122e0f18a6b0e42) (w 0x144437f81bb0321 0xd3c10f82110726 0x1d743af87490e5e 0x9244b089471202)) (q (w 0x646193894d06b6 0x6420ddc101074d 0x646193896b0e6a 0x52e28e814b0ab1) (w 0x2432108c4131481 0x8041f142499532 0xe4e68a8456869f 0xe9e45e8bc1095d))))) (q (q (q (q (w 0x3182257ccef0185 0x2d3a259c2070642 0x10fc1c744c78212 0x4be0978496871f) (w 0xe9e37083a71165 0x10fe33b8c510da9 0x1ae436a801f073d 0xe9e1d388bc803f)) (q (w 0x282a26dc5d10ee9 0x125a283c49d0b92 0xf4c3c04337866e 0x8b611684968a6b) (w 0x125a1a8c351092d 0xcfc099438b8716 0x4d619f81348267 0x125a08ec11d092d))) (q (q (w 0x8cc24b41318262 0xcce19984968467 0x125a1a6c34d092d 0x8d424b4335866a) (w 0x8ee11d8496846b 0x90211fc23f092d 0xcfc1224241867e 0xe8619f83a0848b)) (q (w 0x125a1cdc39b092d 0x2b0c24b453d95de 0x151657284968a7f 0x125a2b8caf1092d) (w 0xcfc1d2457795b6 0xe661cc8496874b 0x125a2bec843092d 0x10d424b45bb953e)))) (q (q (q (w 0x170e4b48496886b 0x125a198c331092d 0x327424b412b8256 0x17ee19f8c1a8b9f) (w 0x125a300cb51092d 0xcfc685461d9666 0x31606284968c8f 0x125a21cc439092d)) (q (w 0xcfc382464994d2 0x199619f86648cd3 0x125a101c203092d 0xcfc1cf467d9ade) (w 0x1a063618496873f 0x125a17fc33f05fd 0xcfc52346839162 0x1b0e4aa84968d6b))) (q (q (w 0x125a373c8c7092d 0xefc24b40ed81da 0x1bce19f8908877f 0x14821f6c3ed092d) (w 0xcfc4ce4521867e 0x1bfe38684968def 0x125a015c02b092d 0xcfc143470395b2)) (q (w 0x7460e88496850f 0x125a016c02d092d 0x3fc24b40218042 0xbe017849681ff) (w 0x7a1bac375092d 0x1a74526401f867e 0x184448c433f8a5e 0x14be5738aa2892f)))))))) (q (q (q (q (q (q (w 0x196434884b90c15 0x1216242835a8973 0x18863108a85060d 0x1c1636083350d59) (w 0x20a2385c8d51221 0x1c52386c57b0976 0x1ff42984715981e 0x15845a545319402)) (q (w 0x4c66a471b8a2a 0xd5c34d8b488e5f 0x20f4418877f13b6 0xade15b845a8e6b) (w 0xbb2223c447138d 0x1724369445b8412 0x5c00047378d7e 0x5e12787348003))) (q (q (w 0x276c1d487431b1d 0x200bc831002e 0x1bb449247358dba 0x21cc11588888e87) (w 0x26540e8832f15fa 0x24cc5eb87d1123e 0x1d0c00085970a12 0x190419782d483a3)) (q (w 0x2222115c00110e6 0x8ac101810f1316 0x1f444ca896501e6 0x1d0c4408933123e) (w 0x17042cb81d1117a 0x1cd447280010a12 0x80e19d8d7883a3 0x30a115c147120a)))) (q (q (q (w 0x26543d384650852 0x24943f587ed0c66 0x32042dc826d0bca 0x51c45e806f022e) (w 0x218427b81d70072 0x22242cc810f0412 0x9846404117840a 0x320208bc147022e)) (q (w 0x69c09a81790092 0x214209ac00d0a46 0x2acc44441798c72 0x51c1158117026a) (w 0x243458a83a4822f 0x4d415f82c4826b 0x247a09ac1470a5e 0x1fac227899517de))) (q (q (w 0x16e433785e504e2 0xda43528d890daa 0x1c15383df06ca 0x82443084f703ae) (w 0x8144448599021e 0xda41758afe8457 0x8ac1dc890d1afe 0x45e0a38117026a)) (q (w 0x4d64e589950e7d 0x74447281171231 0x196430141179252 0x5140bd41d1881a) (w 0x182a0bdc07f0aca 0x1ffc359422b846a 0x29842c2868884db 0xf7e1de86d8857f))))) (q (q (q (q (w 0x207a1e7c123079d 0x14be27589570ace 0x11e425e84dd08d5 0x1a9c2b384110c06) (w 0x14bc27589570a2e 0x11cc03f83ee897b 0x13ac48244dd88fa 0x14be2b384bd1182)) (q (w 0xc9c12788a317e9 0x83c64088e50e6b 0x1cfc1e28b308e7f 0x249407988bd0302) (w 0xa0459843c59262 0x15402b8931078a 0x3c62284790b4e 0xf3c29f852f00fe))) (q (q (w 0x140c1ce84bb1842 0x12f446084dd09f6 0xf1620884eb0ace 0x3c2d382811679) (w 0x230426e84fb0976 0x15c25e839d09d6 0x10442b3807f08f2 0xe4c2104281878a)) (q (w 0x3204473439383ae 0x249c1878869002e 0x10941d386dd167a 0x169c02a80570502) (w 0x3c62284790af6 0x13ec1ce84bb00fe 0xf1427588c109ba 0xa062088567097a)))) (q (q (q (w 0x11e42db80930cc9 0xa041f784a107e6 0xe7446084dd0976 0x159c25e853f079e) (w 0x106a140c41109d6 0xe762db83070cae 0x237a1e2c67f0da5 0x21cc44488e503da)) (q (w 0x209c10c828b06ce 0xa2e02d8281078a 0x7bc1e7cae11679 0xbfc075828b0822) (w 0x30840138133012a 0x145c2bd85a70afe 0x12ec28184fb073a 0xa04208847908e6))) (q (q (w 0x30844bf8bf2812b 0x16dc075c5170afe 0x264422b8513067a 0xa2e04a85430026) (w 0xee414a82ff089d 0xc7420881ef0502 0x268444a839c87e7 0x90220dc8a70822)) (q (w 0x280c0f48031063a 0x196c683444f9b22 0x15ec0d48ae105fe 0x106c59e844f0b6e) (w 0x184414084111996 0xa1c610428b8516 0xa1e208808b004e 0x11f4305867f0e6d)))))) (q (q (q (q (q (w 0x1044013803111c2 0xbfc2ac44bd9996 0x14546658281097a 0x332c2278b30897b) (w 0x24c420d857b0b6e 0x106e145841b097a 0xcf6249833d08ad 0x254227c99108ad)) (q (w 0x3ac1ce44bd8836 0x25419e84bd0882 0xa2c48c80130836 0xbf422740eb8836) (w 0x25420880eb0a26 0x7442db40958836 0x148461086bd0d4e 0xa0420880950dee))) (q (q (w 0x14642698132812b 0x25429c85410d4e 0x3a04ac2810822 0xfc40e88081187e) (w 0x46c35385170bf6 0x254208853914e6 0xfc427d85c681d7 0x104428c846b0bf6)) (q (w 0x3c27d81ac8237 0x46c0da8c20835b 0x25407585af0b52 0x6d414388e0836b) (w 0x104404a80eb0b52 0x6b433e849a812b 0x308422586a708d6 0x254361812f1356)))) (q (q (q (w 0xe7429c40eb8822 0x1b0c24a849b07e2 0x6d60758411012a 0x6b60d684ff0c69) (w 0xa1e33e86a70b85 0xa1c20881ad0369 0x15fc36941ad812a 0x145c20885390af6)) (q (w 0x276c30d41b5835a 0x23941c3824f0e3e 0x22244398925117a 0xea4584428b8502) (w 0x84e0b1871f0426 0x84c1f8c6dd11cd 0x184400184250726 0x31540da866b0516))) (q (q (w 0x3ac140860b0476 0x30840798895093a 0x1aa431a85030b02 0x128461885ed0bce) (w 0x14e42bd86c3050e 0x6b428b8411012a 0x18d42bf83c5084a 0x15ec36182870942)) (q (w 0x145c20880950a72 0x1a1414b41b5835a 0x12c02b81b50456 0x1b0c14384a10c6a) (w 0x6d62088095035a 0x73e0eb81cf0841 0x19fc305823b079d 0x2cd447d42138da6))))) (q (q (q (q (w 0x179436f85c10dae 0x73c66187290fe6 0x2e4c439893110c2 0x11c02282131232) (w 0xa0461881b508f2 0x3084079889501d6 0x15fc2c0857b0b16 0x140c27785170a72)) (q (w 0xa1c0d684a10c6a 0x3ae20880950d86 0x24c436f83df11f5 0x27d41a686ac836b) (w 0x308429c857f01d6 0x104404a81ad0a2e 0x1b740178b3c812b 0x218c18782a2805f))) (q (q (w 0x3ae1d386dd10ea 0xc0f986dd10c5 0x3ae281828101d6 0x3ac0d6c0130c21) (w 0x21d2075c0950ac2 0x169c1ce41cf90de 0x6c466c42138b62 0xf8c2bd85cb0416)) (q (w 0x2cf418e83bd15c2 0x3ac0f785030502 0x13fc27d80bb0822 0x2542b081ad0dba) (w 0x146428b846a81d7 0x13fc27d80eb0457 0xa1e18e8a0281d7 0xdaa145c5b915c1)))) (q (q (q (w 0xa8e23b8049008e 0x1e2a187c9d70da9 0x8ec305434d80aa 0x4bc43b423b8cb6) (w 0xe760ae89268727 0xe9c36e802f02da 0x13a4109402f8026 0x2e1c4d8897d0d0e)) (q (w 0x18420b6c4110cae 0xbe04a8561005e 0x84e04a85610c21 0x2cf21e2c6751589) (w 0xbc0f783cf877a 0xf1410980130822 0xf3e00983ce878b 0xabc43b847109f9))) (q (w 0x21d433b857b03c6 0x1b7459e86d50dae 0xbc0f783cf0026 0xf1418384110d42) (w 0x13c14082131b22 0x36441e283070f02 0x7bc10983cf0026 0x27c411005e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,138548666638360),(2,1769950938648330244),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,2072663),(11,113949449321478517550407721),(13,59157217612753264864292968906874978313),(15,9335124472370442764341),(16,9298122889581065871412),(17,154485075124244),(18,3984960646211910934569),(21,138548733771828),(22,138546787024920),(23,8449568162991798427703),(26,1135023662652170269),(27,58336574470668106882711688),(29,1035953269896061033),(31,154487692648499),(33,15975195640698048151559),(39,69219378954124216943714359),(44,59848285179029953738506375),(46,124807321936022),(57,824246153117728888),(58,3726481021160122458137),(59,7969714099905612619911),(66,122609976574072),(74,125908578640073),(75,56494400865979539472231711412655800324),(80,1950114167680049193),(81,1207024624592855044),(86,8523368657784918974599),(87,1135028616763678876),(88,36573843294895178854375444),(91,1026867997530464281),(92,1955517018993661739016),(93,1135026966690889852),(94,62870636594538024132509831),(95,13909313462568936325175),(97,841831266642862133021270769670),(98,9335052405979439415348),(101,28412966742131483441569812),(102,31435023117833409923325960),(103,127008492757151),(104,15237573608719084118071),(106,1130509070056456244),(111,93695662009130803884531716),(112,118209782366367),(113,31435871731111196889595942),(114,138552828133500),(115,247727118711201812),(117,1031441426683601017),(118,127008962437172),(119,31133566480215799031472148),(120,7748474768760792842387),(124,14942245541958624911366),(125,544992731462836244),(127,9298118361792853803060),(133,6715155303924767072276),(134,4612077878327904739353),(137,12986931216839199686673),(139,477891101004358469471412068383),(141,567042432309136510279140540469),(142,117107988783156),(143,65289410570969868984828037),(144,968384431541919879),(146,138554371768461),(148,1035932929870848134),(149,1031422181739896884),(151,117108525670452),(152,117107988668468),(153,5756068780064155664437),(154,1878051627853062164),(155,36573732709031619754123305),(158,127008761045158),(165,999917878961758355),(173,3394583743570578186260),(174,544992183452082217),(182,1139536614102008009),(186,4612068853535188713497),(187,12101532534548770398216),(188,126034243351505880654094372),(189,7933005263191407755399),(193,65894427067769522454855813),(197,33249260523575288963399721),(198,1585381974108504096),(199,119860794826872),(200,68627642527023791811712725483641970713),(202,83571205922840),(204,120410818732189),(206,66499000721093323551645828),(210,1004404982089474194),(212,120411020517526),(214,16980295801),(218,1135037962880647288),(221,279253417023741977),(223,564565947767651439914572292244),(224,900799098364567561),(226,196266382622740),(229,122607224676495),(231,1134990678645768225),(232,125909249663177),(233,13892944031),(236,1135037413527888044),(237,4464580474287509905446),(239,4464580480333213016081),(240,139098757988406),(244,112713432309933),(245,309516445693139239664316129348),(247,125907236135081),(251,9298127371192272715900),(252,515043811359123902082040602744),(254,7449862207),(257,106115154231443),(262,13134536697924534214661),(264,569517707961699957207395778693),(265,1031441426146074710),(266,69823399128566814393819289),(267,13893116063),(273,3837386685926659776553),(276,1004424227301474462),(277,117112150016204),(278,95119098552372),(281,92919806599220),(282,125905424130100),(284,67401009027275092402634772),(285,125907236134964),(287,125905155432500),(288,774711505958502453),(290,1026915284114505781),(292,7121298996998079512726),(293,2150190453584585897409895756611588),(296,108203325431501441642864647),(299,93702598165046504173404166),(300,10847144912193109417990),(307,106115154313268),(308,1139534965237276850),(309,65894427121817113412665477),(310,15680200893645992788004),(316,544992731664162824),(317,104465886683271),(318,122058744193076),(319,8818579599613347905704),(320,125908377215129),(322,15504023718),(323,1031437028100153513),(325,12953419871),(329,93997782959210404992327709),(330,1031434827398979717),(333,990910129817288852),(335,13134568225872583925796),(336,67103426741923787264565398),(337,515043812170947292655898738823),(338,1769972931565568044),(341,1071976571437711533),(342,869295341517209652),(343,12483674284),(347,13134550210374361554989),(348,37480722203628425615786021),(351,16980492524),(354,106115154444448),(358,130302598029444),(360,732891939054826197901163962393),(361,12101532538946816909380),(362,12953296948),(363,13208337187768912715823),(365,7261357684284088551168453196193858),(366,906280311418238056168472035369),(367,16979968052),(368,116558702551133),(369,463918595274367017),(370,1139536613766340777),(372,2150158270771006118239077379776518),(374,12953321524),(375,1704127),(380,14610298719827592028177),(381,1035953272043544681),(382,139103590449316),(383,5756068781163868618805),(386,15973490865),(387,124809201172684),(389,106114751635601),(391,137454926880940),(392,122609238007928),(395,8523427210627388989612),(407,12544348967910376906777),(408,106111194005532),(409,12282388532),(410,12550823988),(411,12013690932),(414,8449572668792664285318),(415,841892317138421679822616076308),(421,11400542751698107121737),(422,896320791733747847),(423,869299193499607185),(424,97867541938228),(426,10331311667556605304857),(431,7010555477762455625873),(432,89464311009554755215458329),(438,93394131719678423422541860),(439,84634105432843987057975321),(440,12953575581),(442,127008962355252),(445,6752310062980900257822),(447,3726625148993387438100),(449,3800484176835083935785),(450,619039843300095640392799936662),(451,153933574250516),(453,12953428020),(454,1135037963283333285),(455,7969961827575354613913),(457,8375812718493300924468),(459,4464580470439084851220),(460,16979959860),(461,16979828788),(462,76170812696508422339076137),(463,864796143359590453),(464,138551351279669),(465,138551284326556),(466,138550210428981),(467,1376296),(469,648584319790686217),(470,9335047910077265846336),(474,905332389907144840),(475,127008023109798),(476,106115691372716),(477,391859900516835353),(478,12953575596),(479,106115691372596),(485,3468379716618840866835),(486,127007486189744),(490,12101532526851584761873),(491,8458022326779394266470110325972998),(494,65289927048272686871511094),(495,130856783454380),(496,6937277362911205752382561066410009),(498,7416460400330923974791),(499,983009018435119845220649476114),(500,10330415394599735599109),(501,106114684526745),(502,8449626711987856973876),(503,109411205955716),(504,138550679904310),(505,4645199222448611802180246498877493),(508,419244659253953566905695262797196106547206),(511,31133566426180849974550569),(512,238710573607624723),(514,9224335917139552092294),(515,990910679572848773),(516,15052993570294320373764),(524,257522057164172480027539349524),(527,954875284611965060),(528,86871888756769),(529,1026937276964839556),(535,3468379739159299039239),(538,8412688192242478899252),(539,31435871780660140451348487),(540,139103120384052),(541,3468379745757778149401),(542,12027736550504854511622),(543,137454792868015),(545,22951977047),(547,564565947841447420655591022724),(549,986407079945412756),(550,4612077878327770497053),(552,139102583947384),(553,1035941177416278150),(554,1035947224730230935),(555,1035945575865442438),(557,106113140924468),(566,1071983717659230279),(570,30528070408622418444886021),(573,544758907138963729185699332228),(576,14905446628855839596585),(577,3088743),(578,2029367048981818015752),(579,24093073512),(581,30528070417631267571097625),(582,4575283464424686755886),(583,139102650818719),(584,15053020595190753755202),(587,1753174),(588,32644797613767974040477737),(591,127007553233065),(593,1035927981531652233),(594,126457260597391),(596,12953436212),(597,8523413693230765883526),(599,462801633149624998881082190203459379568646),(601,7674768878700193783944),(604,125907840139428),(607,1697913688058929193),(610,120410953269398),(611,36573843348944971653914632),(613,71334740861516989099909265),(615,2535556246633138598867306583105544),(616,886464203882927368394676707396),(619,869299193499558033),(621,14429814943),(627,16980123700),(630,131402243891334),(638,12953542708),(643,1035948325315731656),(645,117660697174102),(646,210469454010727376716709494813),(649,1040457422299799716),(655,1139532216055480440),(661,881506398985872185223708745764),(664,2535568626940816239306472935686164),(666,14698340511),(669,66498779337617298539855896),(670,106115154231348),(674,97868145918004),(675,15089733919008555704326),(681,127008761372879),(692,36573991008493446672064585),(696,16980041780),(697,1387164214124421140),(698,7895918115861831000198),(699,1031422181135917108),(700,15503827137),(702,139102650622004),(706,1564849),(707,968389931113570457),(712,12953534641),(718,1022569908321486752808014635049),(720,28409332016491339223692379561339399893000701337625),(722,99135754491495030974652441),(729,586846752337617685906125824068),(730,3726625148993387438105),(733,106114550038580),(743,959351393092788276),(745,15237483539476121313335),(748,14899601567),(749,8486529200182671515712),(757,906280312082334367367880622150),(759,15436906723),(761,7674633752569565028488),(762,16040599709),(763,544992735825420358),(768,968391031362986036),(775,8375646055617254277252),(776,14362288214),(777,99135717629532080812924953),(780,108202919607636518232317959),(782,959376132037197876),(784,8781690630460262449318),(799,544992733073481753),(800,702645112807268373),(801,860288146155643045),(802,267426484283635819374929559620),(803,105564861595701),(804,1031430428882436148),(805,36573806527536961952342057),(809,1639370194458083372),(810,1639378441399271468),(816,112713432170669),(817,119860794826885),(819,9335092958719869878472),(820,702645110458195989),(822,201218077605934),(828,1540287703718486023),(829,153933775577093),(832,125908376657972),(833,1126024165750923316),(837,8781681617762845589669),(841,7969961814378463568020),(847,7859114700806403817619),(856,126035128804232467466305562),(857,13134550211474074664996),(858,92370050777141),(859,591804859687790478531419766951),(865,972894630654926900),(867,125357279019165),(869,1261024940040331272),(882,1751936540138848260),(883,106115154108468),(884,1031428780554789014),(885,1787965337157812228),(886,15503728823),(887,1823994134176776196),(888,1842008532686258180),(889,9297843628468399939605),(890,126034501659974905484714052),(891,702645114753835061),(892,3514653),(893,3547445),(894,886396201694690895436865437737),(895,1031441424602669108),(896,269902968788186869195566759980),(897,137999716352052),(898,124258908332084),(899,9924825742699498405954),(901,84632186611108023470596116),(902,1004424226965930104),(903,127008962699471),(904,3481873),(905,122058072907929),(906,544758907139044796178082349176),(907,1751958533056086060),(908,14899667116),(909,118211795869897),(910,972895730300821651),(913,2287643984012358393864),(915,3514649),(916,3547417),(918,1031444175731146949),(919,8053776449),(920,1387155418165714973),(921,3416349),(922,463901001746030612),(923,15973703895),(924,3547421),(925,402911604467305548626650698080924291088388),(928,3547423),(929,106115153985638),(931,7932955736241568268441),(937,3481897),(939,3547433),(940,14020597449495986258012),(941,14942340130748496445506),(942,1783483730447679532),(944,129756332138661),(949,37480722203628425615786028),(955,118761685917903),(959,3547447),(960,14698397855),(964,864771401797632064),(967,3547457),(968,16980435134),(970,69521167687169556727668870),(971,89464348038143194538647559),(972,188022797295635),(975,3252551),(979,3449161),(980,3481929),(981,2941257),(983,15503966398),(984,76167972019532010070442038),(985,89464237222577361335427080),(986,1040437629076996246),(987,1878068121400131634),(988,13134545706772720951337),(990,1639378441399271473),(992,107598382910852910686052425),(995,15503728817),(997,3514709),(999,1126026365042745478),(1002,169330361147428),(1004,262471398990104467995925585926),(1006,1261030437732687889),(1007,981897982156210240),(1008,108312969494662),(1009,1135029716073283614),(1010,11953868506667541897220),(1011,1134987379439861884),(1015,3514721),(1018,1139531116745236680),(1019,968391028141875336),(1021,3514711),(1023,3481957),(1024,32039670540121858879045636),(1028,3481959),(1029,186923084324932),(1032,107598382910851808959569961),(1036,15385052987364913618985),(1044,119860593524856),(1046,824242854582845560),(1051,15504023687),(1058,7969961814378463568007),(1060,3416445),(1062,36573843380487762640928788),(1063,100617260728470),(1064,126034354072506568654004260),(1067,7896071221203576725568),(1068,188022595969055),(1069,99135754595081671299113028),(1074,100616858050710),(1075,14647097636781151133702),(1076,206716307038249),(1077,107598198429891477224464425),(1080,1855597951750733856),(1083,1022438075987951764),(1085,69521425950593788385869958),(1086,1139510765578272796),(1090,93997782959226897801060393),(1091,1261048030589820948),(1094,15052921508301967499268),(1095,3800421132487614677033),(1096,106115690315806),(1099,3991983132392807325053001755908692344842821636),(1100,1071983720075501775),(1103,9298194951023394496617),(1104,623987674226953477861527462021),(1106,13208413752811003355174),(1108,544994935452770340),(1109,126034501659974902866935813),(1110,968391031363002488),(1114,188024743452742),(1115,8322482263),(1116,1387164214258737193),(1122,15237474527328594223145),(1124,14499438108649850052614),(1125,9298194966416557285481),(1131,15839584432),(1132,1396172513025105961),(1133,130857119236286),(1136,8043753304170949574789),(1137,563001636306984980),(1141,9335052405979909374110),(1151,31132533327436932286980103),(1152,67),(1154,80273342496888),(1157,16948995741288587545664319651470950404),(1159,30528070408617471045271577),(1166,995412629462950021),(1173,2150190453584401461496005454520324),(1179,102816619528358),(1180,188022797295701),(1181,3416421),(1182,3468379737510031597576),(1183,391851652568784904),(1184,188022327394335),(1185,1387155418165714969),(1187,3383639),(1188,1387137824704405529),(1190,3383607),(1191,31433842382079912250122248),(1192,2287643992258695602196),(1193,3136225745947647541273),(1195,950370032562618505),(1197,154487692648533),(1199,188022797295667),(1200,170428463505461),(1201,16980476124),(1203,972895731106177177),(1205,1387137825643929625),(1206,89464975092337560468619289),(1207,13208364209916567396422),(1208,977365239832674376),(1209,977347095474798616),(1213,194069506990109),(1214,16980418780),(1216,9298285031266909650974),(1217,137453383458975),(1219,1130534363857297580),(1220,16779108542),(1221,106115154288793),(1222,15503851696),(1223,100616455315606),(1225,100617260621974),(1226,3416405),(1228,3136275292689568866329),(1233,972895730502197383),(1236,16980345037),(1237,7969952819276588228756),(1239,1387138925356941332),(1240,139103590662340),(1241,16040542380),(1242,968384434159108228),(1243,869295345141801113),(1244,118210453299357),(1245,106114684543129),(1246,3088693),(1248,137451907039389),(1249,9298185943824139755625),(1253,3416373),(1256,977365239832690760),(1257,12953313437),(1259,12819292332),(1260,1004424227167240348),(1261,3383655),(1262,15973703870),(1263,7969961814377993674887),(1264,1878047778421514260),(1266,106115624149152),(1268,10478313601414578995212),(1271,106114214838408),(1272,968374535333118072),(1273,7969714102104837128325),(1274,1031448573777617060),(1275,972890232944361608),(1276,972894631259349128),(1278,4464607518978239553577),(1279,16980492510),(1280,13134568226422474448964),(1281,125907840344240),(1283,8523427206229543993549),(1284,169328482099236),(1286,8191322758108935544991),(1287,16979968157),(1288,8449626716386238996613),(1289,1071983720074371111),(1290,89464348029142593159110694),(1291,8191322758109136871577),(1293,1531270608053510173),(1294,1040457422366949576),(1295,107598124629397786098835497),(1296,8412616123095850721344),(1297,16980361436),(1298,1135037963283595468),(1299,6653437518339196800118881595760708),(1300,16845750444),(1301,3468379744108645072934),(1302,3468379737511575330854),(1303,130855776870576),(1304,3514697),(1306,12544240884268099321929),(1307,118209782268051),(1308,32038895686787773401235486),(1309,153934379556881),(1311,8449599694788474675347),(1314,7674714813513627435144),(1316,972894623742074901),(1317,130857723207885),(1318,11363577184513824161817),(1319,154485075099686),(1320,105563585519641),(1321,27808430103891370167140360),(1323,153936527040529),(1324,1126021965117055148),(1327,27808430166941764950327304),(1328,16980492478),(1330,170427993727014),(1331,1031448573777313925),(1333,1261048030589878297),(1335,89464237222577360865640456),(1338,89464237222577360865640473),(1339,959367336615452819),(1340,972865490711134341),(1341,11437274089915827929119),(1343,16979976351),(1344,972895731307806868),(1346,15973589168),(1347,113260906135695),(1348,15237506058024617959494),(1349,12544348967910376710169),(1350,1062975419295621284),(1353,12544348966810663755796),(1354,2150128559605231334346751075393563),(1355,963857191877664901),(1358,423388948346871828),(1360,257515709381291294091886362632),(1361,12953436317),(1362,109413689344135),(1366,3800443658184346378260),(1368,869295345208918173),(1369,106115154313373),(1371,1387164214124494889),(1373,968378385771577497),(1375,106115154460838),(1376,1035937876733272169),(1379,1071983718196297894),(1380,16779108574),(1384,126035128849273411609174061),(1386,1130533264211607716),(1390,16778772591),(1392,14899749036),(1393,13208364209916567396390),(1397,13208364209366676987945),(1401,1873549128207302688),(1405,16980123822),(1407,15973466291),(1409,12654934852911363571720),(1410,37056632180424777868648959363538632844),(1412,14899724460),(1414,122057469034655),(1415,9298185943824139460677),(1418,16980123808),(1420,1860038328989442086),(1421,32038895664264827462058000),(1423,16980361406),(1424,1130522268155822230),(1427,544992731664162836),(1428,89464348029139843910148101),(1431,968380035039117471),(1432,12885926008),(1436,1139528916916486264),(1438,16913006713),(1439,15503769766),(1440,25390246441303524251942918),(1444,108202698242201285109932073),(1445,972895731106570441),(1446,14942159953224739758086),(1447,4464580457792821952520),(1449,1396146124410396679),(1450,62871559003799854209179781),(1451,169876694179860),(1452,1261030437799796743),(1454,76170370389032406965518484),(1455,1076464776828543126),(1457,7969930301278451204229),(1458,1135029716476592284),(1461,4464580480333884162073),(1464,16980304079),(1465,7969961829224622252167),(1466,421967749342159459622661963987299036446724),(1467,1035953266741813289),(1471,869281047799128151),(1472,999917329072046230),(1473,16778772655),(1475,16980287693),(1480,1139532215585316984),(1483,107599010100150317097787460),(1484,107599010100150317097787465),(1485,1067478469435760772),(1486,188022327517215),(1487,15053020596840490975298),(1488,11437445232199360462895),(1489,1396172513025081351),(1490,15089819494550180372486),(1492,4464575992129231691817),(1493,215511728767022),(1494,120411020517574),(1495,15503999174),(1496,1076486768202145926),(1497,3088737),(1498,1035950524204638342),(1499,139105000005852),(1500,125908041703600),(1501,1950087779065298964),(1503,4464580486932766040089),(1504,2072769),(1508,569517707998579934010404946054),(1509,1950115267191676969),(1513,3468402264857574285341),(1514,139101173907484),(1517,972895731307823254),(1519,4219177001118470015299023543566472),(1521,1540287703718486089),(1523,122058743996573),(1524,122058073063596),(1526,188031454339157),(1527,12544240884268099248148),(1530,169328482099220),(1533,990910679573217413),(1534,1261037034802487321),(1539,14899724463),(1543,8117540287063193264261),(1544,127008761307337),(1545,118211795476633),(1548,188022327394323),(1553,13893091487),(1554,972895731106570390),(1555,238048428613685),(1556,972894631594926228),(1557,1040450275608510671),(1559,386275075616503031670912524308),(1561,15504023750),(1562,972895731106242695),(1566,1139528917520195737),(1568,869287647956377735),(1569,206716306792489),(1571,1130525566757953671),(1572,129756332302505),(1574,206716307021865),(1577,1540287703248609299),(1579,14027448510),(1581,1071983719337238694),(1585,7563957791726800871560),(1587,13893181616),(1588,29140413816857),(1589,30240126771225),(1591,12101532526851450544145),(1592,11812053073),(1593,16778797231),(1594,999919528296767638),(1598,79172890533913),(1599,752181411314696312),(1600,106115154362518),(1602,3468379745756368805908),(1605,71637267500358471861739718),(1606,1261054628464951321),(1613,977398225181523992),(1617,1860038328989499447),(1621,12027736547755672788998),(1625,3800421132486674997273),(1631,1135034114992636076),(1633,1261030437329993745),(1638,8449626715836416032917),(1640,10330307299411780313096),(1642,16912416833),(1644,8449599694789079015572),(1646,207261499015204),(1647,170427993604115),(1648,16980041885),(1650,707149264137011320),(1651,869287647956467848),(1654,1135017066924834897),(1657,178283314408939000453610389508),(1658,564564738657337360201624387716),(1659,262470492037476332790507159556),(1663,11363649242107862130708),(1665,139104060407987),(1670,85769960792149),(1671,1126030763625996460),(1673,990909029500002437),(1675,544992733677674549),(1677,130857387704455),(1679,968374537145335961),(1680,972865490711109768),(1681,11437445230550093045801),(1682,1396172513494884393),(1685,7969952794534355320979),(1687,7969961814378463568008),(1690,1035941177416278183),(1694,169328750534692),(1695,2150098845719447346883892655210500),(1698,1837536825003573292),(1702,108211478896886720403791879),(1703,13208337187768711503919),(1709,131406270922872),(1713,1012738319093439253098075930628),(1716,16979845277),(1721,6752269531133741400184),(1723,869278299288141848),(1724,106115154460822),(1727,869295345343234198),(1728,1387137825308483604),(1729,824256599887757462),(1732,137453853221047),(1735,108202919607636518030991401),(1736,125907840344228),(1738,807160482324201356930176049158),(1741,129757876101316),(1742,869295345208909977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c2ff8c491679 0x84c009802f01d6 0x46e28b811a809f 0xf161de857b1611) (w 0x58c35785dd0ba5 0x1dcc4e587271066 0x336407989af0eda 0x319c49380bb078a)) (q (w 0x1b7459e831d093e 0x4c20881ef01d6 0x8d408d82190426 0x7440178a1113ea) (w 0x84c0098003009e 0x2b841d040038502 0x2ec017c5a90af6 0x7bc1438c670dba))) (q (q (w 0x3ac172831d0822 0x2542b081ac809f 0x13e02781ad967a 0xbc36a8675060d) (w 0x196c1f886a113ae 0x364417e89f50c16 0x1c62109c0030822 0xcf4017800b09c6)) (q (w 0x904003802908ee 0x25407585610822 0x1d82027c04f0426 0x84c075804f0cb6) (w 0xfc2027c0eb02da 0x158402788dd0026 0x2cf2027c0950006 0x5b40278459055a)))) (q (q (q (w 0x5b41f8404f81d6 0xc027821381d6 0xe0018212809f 0x1b7461187810175) (w 0xc1e980eb02da 0x16240cf8a5882db 0x183a0cfc6bf0b96 0x5b40e8805d01d2)) (q (w 0x236a0b6c00307a6 0x2c109cbb50cea 0x144c6c889f508ee 0x5b40038031004e) (w 0x3ac2b08411033e 0xf4c04a8537009e 0x1d84305416d8006 0x67e07584110cb6))) (q (q (w 0xd34151416d82da 0xbcc02884768547 0x19dc184825b0102 0xce44fa82af0482) (w 0x3ac20882a30d52 0xb96001819f13ae 0x67c4eb86e90481 0x5b417285750006)) (q (w 0xcf614080950ac2 0x27d2109c21308ad 0xb942ba833d00ba 0x5b404a85610502) (w 0x5b6001819f13ae 0x9c4fa821308ed 0x10440b680070062 0x275c07580950ac2))))) (q (q (q (q (w 0xc5a0b6c003033e 0xc0cf816d0bda 0x343a0b6c0950a6e 0xa423b8bb509ca) (w 0x46c32d8c11000e 0x180c0e886a30456 0x5b443b8cd913ea 0x3ac04a85610822)) (q (w 0x6b2027c003009e 0x1164001804f055a 0x8ec4eb82a28007 0x13e4fa86a90822) (w 0x8ec36f83bd11f5 0x1922075c0030822 0xa2c58c416d8102 0xb320cfca3b0e3e))) (q (q (w 0x14406b80db040e 0x2184190807b08ee 0x5b445e824f033e 0x2464291845912e6) (w 0x1044305823b0ac2 0x23940038513124a 0x13c5988003012a 0xc598404f8006)) (q (w 0x5b608e835080f7 0x1a04482419f8d52 0x27d4001804f033e 0x1a8407586d4809f) (w 0x27d4027860b0cfe 0x16a41c9404f8822 0x82c17688fa81d7 0x3ac38c83110e5e)))) (q (q (q (w 0x2464208823b0502 0x63c27f85030ac2 0x1a0a075c0950006 0x19fc36281b50b06) (w 0x63c11580eb0c06 0x8ec00184ff09f6 0xc1434740eb8822 0x1b7c47d83bf04fe)) (q (w 0x3b4199804f046a 0xa2a075c0eb0006 0x35a0cfc4110476 0x319c22b8051059a) (w 0xc8423b898d0d22 0x28ec0b3886100b6 0x93c1428924835b 0x1c7c58c81b5848e))) (q (q (w 0x24640d381ed035a 0x6b616a8888834f 0x1b7c47d819f034e 0x8d445e8973047e) (w 0x104407588e5009e 0x148c04a80030ac2 0x67c59840eb88b2 0x1fcc0f984ef0bca)) (q (w 0x140c4308a3b0e52 0x13c11a88bd01d6 0x148c22c800312e6 0x4bc444404f812a) (w 0x13c2c5859f19b2 0x3ac27f84fb0456 0xc48c88b70006 0x2462027c0950ac2)))))) (q (q (q (q (q (w 0x158400180eb8026 0x15ec6ad419f812a 0x23ec1de8ae10daa 0x182c350865b0dbe) (w 0x24c42088d9113ea 0x23920d3c003033e 0x362444483a90376 0x63c38685a90dae)) (q (w 0x180c3488c670d42 0x69c208865b057a 0x148c22c8973009e 0x2e20ddc0950006) (w 0x280c45e83210756 0x16dc0f68101050e 0xc1463342139112 0x84c2d788290cea))) (q (q (w 0x11644b981bb005e 0xc0cf804f0a46 0x2cc40d38219012a 0xbe001819f1262) (w 0x336443b81d10455 0x22da0cfc02f0822 0x1584001891900f6 0xbfc432407b812a)) (q (w 0x69e1dc83e30362 0x218444d81b3006d 0x7cc0f1888900b6 0x39c1c3816503ae) (w 0x3cc1a487730e4e 0x46c66c81a711ca 0x11644b982811406 0xc01782190a46)))) (q (q (q (w 0x10440f7804f012a 0x1ad403d831d046e 0x2ed45704037809e 0x67c27d8c1108ee) (w 0xc411e802910ee 0x104403d8037000e 0xa601780950ac2 0x140c1908a3f03f1)) (q (w 0x7b4430889b1112 0x11644b981f303c6 0xbc04a80030a46 0x360c33b86b68063) (w 0x39c47283bd0daa 0x11da01bc0f301d2 0x1bdc09980270f9e 0x9c1de89c0804f))) (q (q (w 0xef436a4027806e 0x25cc01880270cfe 0x144c2b0852308b2 0x182c32d86a90d42) (w 0x104401489f510ee 0x2540278281005e 0xbf44988b310006 0x9e20880290006)) (q (w 0xd8c14a8a3f1ae5 0x13c00183b907e6 0xbc4fa88770d52 0x1044014860b0cb6) (w 0x1ec0858027063a 0x13c291845912e6 0x21dc07980950006 0xbc208802913ea))))) (q (q (q (q (w 0x7d401888fa804f 0x2540018973004e 0x151a013c52308b2 0xf82014c16316b2) (w 0xc560402f90b2 0xf437840038076 0xfd410c833e8063 0xde08486030c0a)) (q (w 0xee1fb84f308bd 0x13fc32e843f141d 0x13e38480a2807b 0x1ee4888be31231) (w 0x223204ac4e11131 0xec44b040e98de2 0x18ac13687c88217 0x1f0208dcbef07f6))) (q (q (w 0x6401841338c56 0x222a018c46708be 0x2e201ac2e1006a 0x118a033c10500ce) (w 0x4d4419419f8082 0x6c62858918834f 0xe9a0d9c04b17b5 0xc741d341bb8532)) (q (w 0x7be11a83a683a3 0xae36e84e70055 0x84e09d81451209 0x2a12115c38b15c1) (w 0x2145c186cf0b22 0x13f425483bd0456 0xae01581b10716 0x27fa03bc20900ed)))) (q (q (q (w 0x137c28241b1810a 0x1a3c62b85048457 0x116c2c88677150a 0x13f41c583bd0952) (w 0x301c4ee85d4846b 0xac2a184a90cee 0xe2c1de8c671376 0xae27e82350b22)) (q (w 0xe9a11ac027123d 0x2e1c473407d80fa 0x3c64088e50dba 0x5140d48c35184a) (w 0xe9a11bc7f707ba 0xe5c10c822119ce 0x8ee01586dd1242 0xffc11ec9ef074d))) (q (q (w 0x2444492802b123e 0x9fe18e8bb884db 0x1c3413f8735074d 0x214136872d0a72) (w 0x5fc079802b0352 0x51411b80ad124a 0x2f6c02b84e3084a 0x9b60a28559028a)) (q (w 0x1562001cc410005 0x258c11d427f828a 0x1734007872d0986 0x2b411b80030352) (w 0x9b40a2817f01e6 0x5fe61a827f0a72 0x33b43578bb30bc9 0x3c00185ad0dba))))))) (q (q (q (q (q (q (w 0x162c2bd85cd186a 0x1dc05685b902fe 0x9b40a2818103ae 0x16b42d3800e8007) (w 0x514001855880ef 0xc4da8bda8007 0xe9a001c7f7028a 0x1f1c517417f93ca)) (q (w 0x8de619866f143a 0x17342a986a11591 0x9b60aa83688477 0x486102812119c9) (w 0x4ca13fc15d016d 0x2f043f34097812e 0x1e2437089048503 0x78c59342818502))) (q (q (w 0xa2e0158d76850f 0x214ac565071d 0x8041f242999516 0xaf619780008547) (w 0x281a135c12d04d5 0x140425942cd8926 0xb4631c82d085c3 0x1672172c41511c1)) (q (w 0x95421b42fd8c66 0xc5e31e870085ff 0x7aa18ec6290bd5 0x7ae1fd80010c56) (w 0xe9a189c313074d 0x8bc1d34315862a 0x8b611683a6845f 0xe9a18dc31b074d)))) (q (q (q (w 0xa241d3431f863e 0xc2618483a68513 0xe9a146c28d074d 0x2441d3408d811a) (w 0x24e04983a68123 0xe9a043c087074d 0x1e41d340838106 0x20604083a680f3)) (q (w 0xe9a119c233074d 0x9741d3425b84b6 0x97e12f83a684bb 0xe9a132c265074d) (w 0x8c41d3426384c6 0x22e04583a68463 0xe9a130c261074d 0xa3c1d342918522))) (q (q (w 0xa5e14b83a6851f 0x9ba139c27704e5 0x9dc138426f84ee 0x90e13b824284e3) (w 0xc8a120c2770481 0x9dc04c432384ee 0x9de36e82808133 0x180c30382c70481)) (q (w 0xcbe13186228503 0x1e2219ec0910769 0x6ea19fc8d304c2 0x2bfc1b1417382e6) (w 0xe3e0e883ea8693 0x34fa173c2e704dd 0x9dc482439380ca 0xa0614081d084ef))))) (q (q (q (q (w 0x21ea0acc1c902b1 0x208a1d0c3c90f5e 0xb6c18e850f1ac6 0x251c629842d13b6) (w 0x192c0fe835c863b 0x99a0fec24f15d6 0x22921d3c16703ae 0xeae49086af0906)) (q (w 0x8411081d10375 0x86407280271242 0x1bc43cd8b3d0036 0x16c00c86790f32) (w 0x78c2e08279164e 0x24ec4908001120e 0x1abc41889471066 0x244c013860d1196))) (q (q (w 0x244a00cc54301ca 0xa3a00dc921004e 0x235a13cc3150462 0x10a404b43b5858e) (w 0x81c18d8ab0812f 0xee613082768637 0x2b2433786a10c3d 0xe6c4a181e0878b)) (q (w 0x19040b141e18df6 0x7860af872903c2 0xe6e18a8309055d 0x18e453783931429) (w 0x1940cf82828727 0xd02032c7a50ea2 0xca44008b9f0696 0x118c24084f3099a)))) (q (q (q (w 0x8841fd87b308ce 0x4443778ba50c72 0x19520cfc37f01fa 0x21ac408843d08fe) (w 0xd043b8836d0ffe 0x8841fd829d0652 0x19cc50742838c72 0x24c450f85e70c4e)) (q (w 0xfec3b8836d0ffe 0xdea14ec6390442 0xc940a382d9038e 0x22e41a088e504b2) (w 0x13640c98925053a 0x2464244842905a6 0x1e9439e810f1112 0x1094002874b0e56))) (q (q (w 0x1e841418393048e 0x1944338813174a 0x1d441fd82210c72 0x24a41bf80fd0222) (w 0x1f5451a40059202 0x1ee43ff87c90ee2 0x11740028b9f144e 0x67c1bf8ba50f42)) (q (w 0xfec110863900ca 0x240449487510f4a 0x1bec3ff852a800b 0x2e7c29487cd0f92) (w 0x117c01d84f11002 0x1e940328ba5000a 0x8841fd89291202 0x161bf81110c72)))))) (q (q (q (q (q (w 0x150c48889d10541 0x84201dc49d0926 0x2afa032c0070ace 0x19ac1ef419384c6) (w 0x10b42a68a890b72 0xc2c05e419f928e 0x6040a18276817b 0x4e469541439a42)) (q (w 0x50c13d8276838f 0x211408a82768287 0x51c102869314f2 0x96603e80028423) (w 0x9da136c26104d9 0x2ca407442838232 0xd12074c63712da 0x303a14ec0f70656))) (q (q (w 0x16a40ce42a1923a 0x67638d82a1175a 0x1502078c19b01e1 0x22920cdc5af082e) (w 0x35e412386a515ba 0x2d72150c3c31902 0x1a9435f8d7902d6 0x9c41b142d38d46)) (q (w 0x1124132862485b3 0xd0628080d68617 0x2ae10783130156 0x2a02107cbc917b5) (w 0x277c0014313883a 0x9621a2c515000e 0xe6a12cc0070a2a 0xd2e68f82970672)))) (q (q (q (w 0x21aa1b6c40d13ed 0x83a1bdc221038a 0x11c0d9420f8a2a 0xd9c32182968367) (w 0x96c157439386d2 0x213c4eb833906d2 0x152c26a8548879f 0xf7e0e889ba87bb)) (q (w 0xc9c357821919b9 0x4e410143e18376 0x80e2e782768273 0xf961b185850521) (w 0xfc632882250bf1 0xfce34a88490d91 0x155a1ffc65d057d 0x11da208c46908de))) (q (q (w 0x106e23e84158a9e 0x196c30584110d21 0x146c2e48ae10462 0x107632d8ae08823) (w 0x1b3416f84bb087d 0x288a21bc6b90cba 0x1cda21ec5c90b56 0x10dc16f87df0cee)) (q (w 0x347a220cbc116e2 0x2fd430a88d3048e 0x1f343e186fb13b6 0xfd45df853310da) (w 0x181430586a90bce 0x113e0d388688893 0x23d408782c30891 0x2b2433588ef073e))))) (q (q (q (q (w 0x172439b85a7163e 0x21fc2c586570d72 0x2f045b8897d075a 0x24dc469445b8882) (w 0x8c4144839b072e 0x113c22486910432 0x7c08788f50cd6 0x130425d88ef1b36)) (q (w 0x195c22d87df170e 0x25f41d6887f0b16 0xa262208bc116e2 0x3644146841506d9) (w 0x276426084bb1406 0x2eb43ef428d804e 0xbbc206846908de 0x23b41468b1f1362))) (q (q (w 0x19bc47a86310c5e 0x2f041d68289057e 0xa2632b897d16e2 0x13043ef85a70845) (w 0x15bc09d84c4851b 0x2c9a177c50708a6 0x15621cdca510206 0xe6c43685650276)) (q (w 0x17242d388ef05de 0x18341d6887f0a3a 0x114c049847c85df 0x8e42af439b8e3a) (w 0x23b42298a2109ee 0x147409d839b0aca 0x8e4593886c8473 0xc7c26d885d0842)))) (q (q (q (w 0x18a43068691062a 0x23bc43f810f11e6 0x2e1c32e84370976 0x23cc31482ef0fbe) (w 0x2dc41d6858b0512 0x1f7c32e8a4a8473 0x8e447a866f0e6e 0x9dc1448b71051a)) (q (w 0x1cdc1ff87de8473 0x288a146cb710cde 0x8e44d487df0b92 0x1664426423996e2) (w 0xbbc511439b821e 0x1ae42e48ac911ea 0xa24479863716e2 0x88431b839a85df))) (q (q (w 0x22e44de8c4c8737 0xe6c43f8ce110fa 0x1f7c5c3843711de 0x2dc4479823905de) (w 0x1daa11cc2770512 0x28c4405822509a2 0x265442886f513b6 0x17a441988311076)) (q (w 0x2f0411c42ef87f6 0x74411781ba8473 0x22c2ed83ff95c2 0x253441886af16ee) (w 0x103658f83a912c2 0x55c20780890305 0x17442aa85510016 0x245b8840d0b92)))))))) (q (q (q (q (q (q (q (w 0x13443ec809682af 0x17a44b7825505de 0x23d447788ed1442 0x2e1c5e088f711e6) (w 0x1724335800b094e 0x29941d48b1f14c2 0x24ec4ed8a3106b2 0x20c441d877f132a)) (q (w 0xbec357883d1066 0x240400a8b7102ae 0x184436e86e1064e 0x22c20d40158026) (w 0x78c0848b26812f 0x224c477886d02af 0x25a0c1cb871782 0x2ddc17d8663081e))) (q (q (w 0x17242e8800b0306 0xa3a04bc28916e2 0x7440458ae1045e 0x60e5bb82fb0bb6) (w 0x2c7c1d481291a2e 0x23d204bc289012e 0xea45e088f30706 0xbbc4764359963e)) (q (w 0x162c47988f511de 0x1abc2538a231782 0x114c5c084c50016 0x198c5b142ef96e2) (w 0x159463a800b0707 0x60c1ac808705de 0x24045b88b1f0252 0x2242b283828307)))) (q (q (q (w 0xbbe5b885c90016 0x4cc35984d10571 0x202c47a81338bd2 0x23cc47788ed1442) (w 0x24ec4ed8a311782 0x20cc418883b132a 0x2e1c17782fb0d5e 0x60c2e4800b094e)) (q (w 0xa245b88015012e 0x1b7400986110472 0x234a00ac9010dc2 0x5637080151782) (w 0x285c0a384530989 0x288a04bc5c90a36 0x21b40ab88ef0b4e 0x36242ed8893012e))) (q (q (w 0x2dc435c85c90a6a 0x60e0d386ae82af 0x21fc2cc81a7821e 0x176c5c388ef19c2) (w 0x2f045b881570016 0x184411c8289002a 0x31200ac6e10026 0x2c2e4826915c2)) (q (w 0x542be8399086e 0x8e41448b710bde 0x5637080130c22 0x54062cbc10519) (w 0x5637080130c22 0x258a0abc07712c5 0x23bc1cd887f075a 0x884454864d02ae))))) (q (q (q (q (w 0x19a42cc818282af 0xcfc6708d1f10fe 0x60e003800d11a6 0x13fc32a8a211401) (w 0x283c007843f094e 0x219c43f8813087a 0x28245fa8731044a 0x20f441986fb1276)) (q (w 0x1ae468181830d5e 0x176c0ab88e90072 0x2dc447980c511ea 0x23ac1be858882af) (w 0x146c2e48b1f0e32 0x197c32e84db001e 0x55e5b886b902ae 0x162c1d681a710fd))) (q (q (w 0xa2406285db02ae 0x172400740c596e2 0x2dc45c380771446 0x23bc062844080ef) (w 0x184400a8bc100ee 0x5636e86e10026 0x31643a86f3164d 0x2b84023865b19e9)) (q (w 0x26d400785c9098a 0x55e33f800d000e 0x196423b827f0101 0x433f81570986) (w 0x148c0728007136a 0x2a140074157801a 0x3940ab87370307 0x1cdc00741578a46)))) (q (q (q (w 0x60a11cc66f0af2 0x19dc60387370b9a 0x2cf4551830d078e 0x1b7400a852301ca) (w 0x15bc0d3802a8307 0xbcc252804d1642 0xf1c33b8c7304ba 0x227c0e8852301ca)) (q (w 0x9a61e1826c809b 0x227c02681a70951 0x136291888b006a 0x99439b83b70c41) (w 0x3940e8804d0cde 0x2dc016404d8a46 0x9fe00089210736 0x2c631d81030161))) (q (q (w 0xa2c144c10f089d 0x9fc41b89270162 0x148c01a8913009a 0x40c07d404d9116) (w 0x249c3188289005a 0xeaa07dc27f106e 0x7bc123866b1196 0x55c0dd82970d12)) (q (w 0x9a44738081005a 0x7446338239124e 0x9e2081c52301ca 0x17242628ae100a6) (w 0x69c4658a03001e 0x20463382390206 0x1344da80fb03a2 0x3940c180351116)))))) (q (q (q (q (q (w 0x5459e86dd0a46 0x2992026c007001a 0x2041f040fb848e 0x40e490862903a2) (w 0x55e04082610479 0x40e0ab810311cd 0x2f6a0c1c66f0615 0xa5c4da856100a6)) (q (w 0x60c49381030042 0x1c00680270102 0x8b40dd408183a2 0x40e12e8049055e) (w 0x40c14b805b02cd 0x1abc382883d0e52 0x40e01685150bde 0x7bc0dd80490521))) (q (q (w 0x8417681d70206 0x239a081c1d1122e 0x77c3f140fb81f6 0x11c43a88631702) (w 0xa5c03e804b00f2 0x1abc41e877f01f6 0x2c62023c62f04d2 0x2fc35740fb8b82)) (q (w 0x98413d8296817f 0x10b405f88e70786 0x18bc48b8047092e 0x18bc30681d10206) (w 0x2cf448b80811226 0x1440ea40478dba 0x5443608b810346 0x1f8c1e489b90f02)))) (q (q (q (w 0x146006889d1302 0x2cfc163804b051d 0x20dc1328cbf0d12 0x74402389270cde) (w 0x125a023cb3d0dba 0x137c18385c9026e 0x1b5456483a90b72 0x1bb454286a111ce)) (q (w 0x1f1c337898d1a36 0x239a025c8371242 0x2061d483c3026e 0x7f205fc8b90515) (w 0x20f4418877f13b6 0x276c1504103989a 0x239c0a788691062 0xfa420441378206))) (q (q (w 0x169430985e30052 0x26dc1244029885a 0x28c4014819503fe 0x20f441d84a70e52) (w 0x14d40a78c43001e 0x85c31886dd0dce 0x16e417e414f8792 0x1abc4188017802e)) (q (w 0x244c216814f11ce 0x125c09b8921004e 0x241c59e889d00a2 0x11c31886dd122e) (w 0x170431885f680a3 0x2daa09bc497085a 0x244c318814f83c6 0x2bc140868c82a3))))) (q (q (q (q (w 0x14e42f3866b0246 0x2d246c786591852 0x239c007872d084a 0x141c612855b13b6) (w 0x158c0a28831068a 0x54414588751886 0x9c48981370a2a 0x18c448b80071242)) (q (w 0x239a057c04b124e 0x21d42b1834502ba 0x205c3de41458516 0xfa414e86f101d2) (w 0x1ca43ab86fb0962 0x21a4110883d1152 0x51405b81e31752 0x245c01c89070a86))) (q (q (w 0x121c15040398be2 0x40c0ca88e70f62 0xe424b81370032 0x249c3188051015e) (w 0x1c02680470096 0x5459e86dd001a 0x1bec4af8ab68073 0x21a44188947107a)) (q (w 0x9c5f18912808f 0x251c2e080471242 0x3202023c8691062 0x12e09f89b704e2) (w 0x5e418842d002d 0x239c00b81030035 0x21a4023889d0096 0x20200bc60d0c62)))) (q (q (q (w 0x1afc36a8ac90b72 0xf342bc89210176 0x6e3e3866f004e 0x239a023c6fb017d) (w 0x248441e80470dda 0x6c48982371886 0x6541458017124e 0x6fc5ae4017922e)) (q (w 0x221c1b780f3042e 0x116436a86a30d7e 0xf241b7401b8cde 0x1abc41e87290036) (w 0x11642b6863b046e 0x5dc18e401b82be 0x20ec49d8a31041a 0x1abc2f488331062))) (q (q (w 0x1c431d89071242 0x28c401483a6808f 0x1c441e883b0e52 0x129c02385f11886) (w 0x224410b87810176 0xb8c65988e7113a 0x241c31d801b124e 0xe424b8017122e)) (q (w 0x6e36e8015167a 0xb5c246832919fd 0x22a414e80e91682 0x2ec1108ba9094e) (w 0x239c10b8535055a 0x640818251113a 0x20f437d8757120e 0x18dc357883113b6))))))) (q (q (q (q (q (q (w 0x245c48980271242 0x289428183548033 0x64493866f0af2 0x18dc357883d0e52) (w 0x6c48980271242 0xe459e8497002e 0x5e36e8015122e 0x19bc2bc87370175)) (q (w 0x1d5c3cb83d68033 0x22a441e88330962 0x2dc11088691752 0x6e49086370a86) (w 0x276c47381470541 0x21d44348831097e 0x64493801b0516 0x244c013871b1242))) (q (q (w 0x2f2c473401b922e 0x21d46218795107a 0xa649384590516 0x11e44e87e30741) (w 0x136a025c1b906dd 0x574025889d0716 0x249c22c883d0e52 0x12e49388690052)) (q (w 0x1362e4855116b9 0xdbc0dc8153008d 0x239c434883d0e52 0x116449380290096) (w 0x11e123890e8053 0x12e44e87e3019d 0x2482028c63b029d 0x2c040c2cd0142)))) (q (q (q (w 0x158c0fb883d1856 0x14414588750d5e 0x286025863b0a2a 0x20f461280810175) (w 0xa2c43a86af0ac6 0x12c05080510a2a 0x19bc39b86ed11ce 0x245c00d863b0052)) (q (w 0x5459e86dd002e 0x19bc13840178072 0x35e43528c730daa 0x6e1e18abb028e) (w 0x1734014ca850175 0x1cdc3e387af0097 0x14629180e50cde 0x1bc42fe84b51a89))) (q (q (w 0x3f4126893b02f2 0xdfc0ed88330222 0x270c4898221189a 0xa1462d8921161e) (w 0xef41e382b104de 0x241c33780510752 0x21d400d88e70516 0x239c1ce852301ca)) (q (w 0x39414588750036 0x18c44fe40518a46 0x206335866f124e 0xc1439b804b0db1) (w 0x12e29180e50102 0x22740f189530951 0x12c1d483c9078e 0x196c2e48ae08097))))) (q (q (q (q (w 0x280c63386910176 0x330c43183210a06 0x249c434883d0e52 0x78c06240818dda) (w 0x9fc44589b9113a 0x116415681090102 0x2060af852301ca 0x78c44589b91139)) (q (w 0x3940848b4f0162 0xcc2050c0710a46 0x20448980a10162 0x18c437689268103) (w 0x14402588e70102 0x5459e86dd002e 0x15bc3bb40178072 0x1cdc54280bb18ce))) (q (q (w 0x3940e8866f131a 0x19d43bb868e8097 0x19642b4892080a3 0x12a2040c9130c9a) (w 0x218c0e7806d098e 0x19dc04086910a02 0x141c02880bb150a 0x744489889f0ade)) (q (w 0x148c025892701ca 0xa1c44e405182be 0x280c33088cb09b6 0x78c4a9406d83a2) (w 0x1b5c4c088e70752 0x3942e486bf1b12 0x1b405d40818a46 0x148c07281090102)))) (q (q (q (w 0xa2036c1d118ce 0x1b425486770e6e 0x3940e8805118ce 0xa60af85230096) (w 0x12e33b825b0691 0x1464658027113d 0x12c551888b0c7e 0x8aa036c3c30dda)) (q (w 0x301c013868f150a 0x2a8c36382070cee 0x75c07381011116 0xed4094408187c6) (w 0x59c02d82970376 0x22743be81e30e4e 0xea41de83c912c2 0x1b447381d10102))) (q (q (w 0xe400b8029122e 0x1b636e8015167a 0x68411985510405 0x31cc2e4870316ba) (w 0xe2c2dd84db15c2 0x8428a84fd05aa 0xa448b806d01fe 0x2cf400b80390dba)) (q (w 0x7dc1074021802a 0x119421686110ac6 0x33b4357883b1462 0x249c02d8087011a) (w 0x144014c6dd1226 0x6ec34480930cde 0x2cf40e886dd0596 0x5bc34f827680db)))))) (q (q (q (q (q (w 0xddc0dd8173010e 0xef415783e306f2 0x7441f583a500da 0x8a42a0406d967a) (w 0x1f8433a817102d6 0x1e54570830f079e 0x7444dd81390dda 0xa413a82968103)) (q (w 0x262402883e30102 0x7441f583a51452 0x21d403682c3077a 0xe400b80210516) (w 0xa636e8015167a 0x101c4fc8b6507fd 0x9c2b38093048a 0xe403682c30052))) (q (q (w 0x5c0e8887507d6 0x2cf436e80210516 0x15941b64029802a 0x1abc67688cb0126) (w 0x4d44bd88330bca 0x17242e682090176 0x2b841f189890b72 0x22740ee83bd1452)) (q (w 0x222c08783a51376 0x9d2028c1d107d6 0x198414b80bb012e 0x7440498c670032) (w 0x74416181ba8033 0xe5c10c829080db 0x9dc09c88e704ea 0x43c44f806d010e)))) (q (q (q (w 0xfac1d280191116 0x17341e2401983a2 0x2a1439b82ab0176 0xd402880190cde) (w 0xfac014891701ca 0x744010828b10ea 0x5459e8039002e 0x97c09e40158dba)) (q (w 0x1a242d9868e802f 0x5c18486250bce 0x30a00cc25f0ce6 0xc54348402184aa) (w 0x1c1c05140298cb6 0x6ac0d78189003a 0xd60858190803b 0x44007800b04ed))) (q (q (w 0x1c19c82d88017 0xf8c0a181d10b22 0x21c13b400f838e 0xb1c0dd401180fa) (w 0x8bc1dc40398582 0x215c47740518726 0x3f4293803080db 0x311c5d885568063)) (q (w 0x20636b86d90d46 0x6ea043c80b0265 0x2a8a028c3cf00a2 0x27ca025c3c30096) (w 0xf400540a1840a 0xf635c8b71087a 0xa540a081a90015 0x104400540a38aca))))) (q (q (q (q (w 0x2be0e88c671406 0x136c3c086610015 0x142058cc670792 0x1460498139028e) (w 0x24406b81250d21 0x2bc063820b0a06 0x2c60e88c670162 0x2c28185cb0415)) (q (w 0x19dc6038a850d1e 0x319c17684a90746 0x2ee16a84e70056 0xcba05fc66712f9) (w 0x12aa061c1930d52 0xf0c1b480c300aa 0x1560c986a904c6 0x19bc39b823b0015))) (q (q (w 0x10dc39b800a8187 0xcd41a840c596e2 0x7bc00b8ccd055e 0x30a00bc5ed06ea) (w 0x3a60e8866f150a 0xa9c1e88b5f1a1d 0x3fe2de84ae81fb 0x1b6c1b582eb04e1)) (q (w 0xe12081c6ab069a 0x54c352898f0d56 0xecc3ae411181c2 0x157206fc0df0762) (w 0x40e0a38a170206 0xd741ad832d1471 0x4f61e184d6826f 0x506142883705cd)))) (q (q (q (w 0x316062867705bd 0xf0c00d858716e5 0x6dc0cb82768287 0x16bc05480790106) (w 0x157a0a2c31f18c6 0x68a029cd3500a6 0x115422981d5001a 0x20c06b400d894a)) (q (w 0x28344dc800c829f 0x362435f8ae10552 0x1b6433a87af0102 0x444138400d8786) (w 0x263c352805701fa 0xf4c0a98a0d01c2 0x206396829a80af 0x9b2070c1231851))) (q (q (w 0x28dc00840fd8782 0x2bea088c2630696 0x884428415184b6 0x201c3ff813282bb) (w 0xd0c4f087710f4a 0x1eac30c413387f6 0x20843368ba50062 0x16542c68b9f0eb6)) (q (w 0x70c1b9848c8063 0x1e3c3a087b707b6 0x117c32287ad0f4a 0x14940188429016a) (w 0x17a41d788610266 0x10fc492889b0a02 0x283c167801914fe 0x244419383fb0cba))))))))) (q (q (q (q (q (q (q (q (w 0x10f4472891f1052 0x33844be8b71007a 0x177c49489030d72 0x1b142c585d70bc2) (w 0x249200cc5950b1a 0x18ac50782bf0ce6 0x20a448880318cba 0x2dc401e843d123e)) (q (w 0xc441440b592fa 0x25f45b8843d123e 0x642c580b48063 0x288c5c380848033) (w 0x24540b5c58b0267 0x4cc48a40198032 0x464056890482df 0x16640b740ad8a2a))) (q (q (w 0x335400c858b1112 0x1c544d588288033 0x15844568b4b033a 0x174402b416f8a2a) (w 0x1c3c166882880af 0x8840e287b882e3 0x1b7c0b5893082e7 0x17b432b803682ef)) (q (w 0x1c8448f89cb132a 0x7d4488870b0b6a 0x64492803d0212 0x166444486df1262) (w 0x247a01bc177122a 0x33844be88e501de 0x16640848889006e 0x642c58177122a)))) (q (q (q (w 0x9da01bc6df1262 0x14ec5fd811900ee 0x150c48a85151936 0x21cc36f89310b16) (w 0x20640024077806e 0xf448f891107f6 0x162c2a180b512fa 0x21cc36f89310032)) (q (w 0x1dc2cc8889006e 0xde2da891e8033 0xba203bc2f50a19 0x2f5205ac4290862) (w 0x5ac48a81778b32 0x2f20b5c01911f6 0x2f60fd85010152 0x2941c081a5036d))) (q (q (w 0x260968009040e 0x2b8404285f51509 0x2b82052c1d10722 0x151c073412d8722) (w 0xb840e041798922 0x13c4066418380b6 0xc9c47f81790852 0x294444419183c6)) (q (w 0x23ec0b589310b3e 0x19ac44b40a58032 0x276c36a85e70686 0xf0c3048ad51396) (w 0x86c10f87210e3e 0x2e40b488e50432 0x20449280f30322 0x24a420b865902e2))))) (q (q (q (q (w 0x1c42c7859b1206 0x165c48a816f1222 0x26e444d81e30b16 0x167c444801911f6) (w 0x2d43a9873a8103 0x243c06687250082 0x414110807114d6 0x88424580b901ee)) (q (w 0x240c4948081123e 0x2444038858f0b36 0x162c2cb891502de 0x23ec4dc889b03c6) (w 0x2062cf88890032 0x2a406c80450131 0x81c190800905c2 0x20427784f710c2))) (q (q (w 0x4b404285c90b9a 0x244400c88fb1372 0x222443980a502de 0x24c42cb89150b3e) (w 0x2a12004c58b02d6 0x11633780c30f8e 0x24440048633124a 0x245444480a502de)) (q (w 0x5ac49885970b3e 0x2600c858b11f6 0xa0a040c4cb10c1 0x326c29d8bfb04b2) (w 0x57c2a189150a2a 0x2662c583951a1a 0x14e439682131849 0x166448a8c9b17f6)))) (q (q (q (w 0xe5435186bb1112 0x57c2c58543176e 0x106447240a591f6 0x24941a285e90c5a) (w 0x464056890507ea 0x14ec5fd853901e6 0x150c48a85151936 0x23ec004815f0b16)) (q (w 0x29448f81770032 0x23ec00489310132 0x48c29d40198032 0x167c48a88890a2a) (w 0x162c2a180190b2e 0x6ea004c00902be 0x31a444440198116 0x5441b44099864e))) (q (q (w 0x2440a8823c814b 0x362e8800c8123 0x2414157822f0032 0x1aac19d833904b6) (w 0x3f41e08b2f06d2 0x53a00cc1d102a6 0x17344828501018e 0x21ec19d82c9010a)) (q (w 0x35a054c365079e 0x2140e58501014e 0x13b41a08828814f 0x1b6435f82c90cea) (w 0x20c0538d8915c2 0x2c410580a913e2 0xb1413483c3074a 0x23945e081d10032)))))) (q (q (q (q (q (w 0x20e07488730132 0x6f42f240999372 0x24440e084f701a6 0x2a053c86103c6) (w 0x5bc38d819d0b5e 0x78c07340a98ac2 0xc041598a08815b 0x1fcc4b080a70766)) (q (w 0x1ca44e5894d0e22 0x295c390871f0e4a 0x5fa053c91110c2 0x1d940538371040e) (w 0x2a448888ff1192 0x240568109122a 0x78c19383d91206 0x26444d80e9124a))) (q (q (w 0x239204cc08310e6 0x12e04180990096 0x20e5b8851f0265 0x23ec04cc6df1262) (w 0x4d43908c8c814f 0x40405380ad922a 0x23ec0fa80091112 0x4ca053c8730096)) (q (w 0x1f345f740b18b62 0x25f4084891f03c2 0x2dc40588b91122a 0x7d400486df1262) (w 0x21cc053891111f6 0x20c05640a78096 0x40405ac6df1262 0x31e47d81f50012)))) (q (q (q (w 0xf636f803d1261 0x21cc05380c71112 0x2452025c04b11f6 0x1c840048083026a) (w 0x4040f6807102d2 0x185c21586e4814f 0x18cc495880f062e 0x226c49286530312)) (q (w 0x145400686ed096e 0x87c48a88e50d92 0x1a5c34d832b0442 0x4d45fa81ab035e) (w 0x29c498896b1292 0x272c42489db1b02 0x5a4390871f0e66 0x24a4004891100e2))) (q (q (w 0x3608081ed1206 0x247c1108b571291 0x1072053c101004e 0x280c34880c7810a) (w 0x3405380ac819b 0x7b4025800911f6 0x2d443988890202 0x222408081ed0012)) (q (w 0x23ec1ca800d90e6 0x2b6096800c814f 0x105c27784f70101 0x2142f285af0cb2) (w 0x244400480ad0b72 0x344dc889b03c6 0x20639487f310e6 0x20448f82210171))))) (q (q (q (q (w 0x12c488807102d2 0x344dc889b03c6 0x20453540ad90e6 0x226c0f189110096) (w 0x206439800d1372 0x13dc375804108c9 0x29d45688b1b0eba 0x1ea469e82d10f66)) (q (w 0x1c8439289cb0ea6 0x29ac31c822100e2 0x41407b8081123e 0x26e444d81e3015a) (w 0x24a400480a71262 0x2444006804b1206 0x1c82020c8fb10e6 0x226c0f1870b026a))) (q (q (w 0x10448a81091372 0x12c006800911f6 0x25f401b404190e6 0x2dc40418b91122a) (w 0x244402086df1262 0xde006804b10e6 0x8646c880c70c15 0x14cc34e83f5149a)) (q (w 0x244e589950a5a 0xc8406640418212 0x1c8466188610a06 0x5d2020c1090082) (w 0x78c020891f0442 0x29c49889b91136 0x21cc47d80a9122a 0xf401b800d0096)))) (q (q (q (w 0x2222006c00d006e 0x2284109403793a6 0x326c28a820f0a0e 0xc4a020c54302be) (w 0x173401d404b824e 0x259c35181028077 0x2062b285d107a6 0x13c43e5802106ad)) (q (w 0x4d42f287730ef2 0x43c193897b0e62 0x185c21488008043 0xff41fb86991746) (w 0x1dcc3e585331436 0x4d43988779100e 0x102053c10f064e 0x57c64d88fb04b2))) (q (q (w 0x2b600680830a86 0x12c02081b30005 0x150c0af8c9b0a2a 0x2362001c00d0106) (w 0x2b4001891f0526 0x239449288fb1112 0x6ec03e82748007 0x6345dc40418522)) (q (w 0x1dcc2dc80850fde 0x864118834715c2 0xc9c00680090082 0x10a020c1d111ca) (w 0x2cc129843100be 0x124454a801d0de2 0x6ac2688189030a 0x1ce44ed87a90c9e))))))) (q (q (q (q (q (q (w 0x1f343e187c90a62 0xfec3158227044a 0x247c08d85e917de 0x2f0449883a50082) (w 0x7444dd889b03ba 0x3448189290012 0x43c47d88e5124a 0x18cc05340419112)) (q (w 0x24540208043849e 0x24a400489250006 0xe47289111112 0xa020c37f123d) (w 0x1e52001c8fb008a 0x57c2a18c9b068a 0x45c00c889a808b 0x161c02b800d06a6))) (q (q (w 0x245408b889b0782 0x341a98911008a 0x326c1a2801a8033 0x64088815f0a86) (w 0x367444d401b801a 0xc6400d8915022e 0xd4c0a380190f6a 0x23ec488800d0006)) (q (w 0xebc2dc80208007 0x136c1cf889b163e 0x24a432b860b0462 0x14cc1fa81f107b2) (w 0x1dcc3e58bef123e 0x43c00489110e62 0x22240018099122a 0x26448a8cd50086)))) (q (q (q (w 0x222448889290012 0xf3a00cc9250006 0x6e0a38d2f0156 0x1412010c0990005) (w 0x8c40dd84bb011a 0xa618a897d0052 0x12dc3b584f110b5 0x6ac0d78a010312)) (q (w 0x1f2439c87a90ffe 0x2fbc1fd862b0f9a 0x123c44d8029123e 0x244448186c516e2) (w 0x33540a383cf0562 0x245408781f1124a 0xc00c88e50042 0xa6004800d1112))) (q (q (w 0x9c400382410c15 0x2ce419c84c10e8e 0x195c00689d7055e 0x107c546404392fa) (w 0x25c2628007154a 0x9c2022c1471052 0x1741b386d100a6 0x182400f86a90d4e)) (q (w 0xb0c02284c10976 0x195c4be86470086 0x23940a383d916e2 0xdec48f800d0032) (w 0xc4888029124a 0x22240108915021e 0x2a1200cc00319aa 0x24540d883a900ee))))) (q (q (q (q (w 0x64041866f0f22 0x3354001888903e2 0x444472401f8006 0x7e00c800d003e) (w 0x245405f810f0081 0x6448888890106 0xe0018cd5003e 0x9d400388ad088d)) (q (w 0x2bc0288bc1074a 0x15940e88093052e 0x1e47d800d0006 0xf5c1d888070df9) (w 0x193c3288d2316a6 0x24c401282930c5a 0x304c041891f1136 0x22240068523004e))) (q (q (w 0x66193800308b2 0x1cc43b6894d11b1 0x50c4728019122a 0x159444488fb000e) (w 0x1e492800d0006 0x1d94375809d0605 0xf6c15a82a50eba 0xebc0c3818504aa)) (q (w 0x661938ba114ca 0x52c27f8b631209 0x15942e889a30146 0x640d7401f8126) (w 0x253437c878d0356 0x1cc43b687731396 0x2404c8915021e 0x22240f889291206)))) (q (q (q (w 0x2a1c00d88288033 0x51c1a5803b0352 0x7c44d801911ca 0xc2b284590126) (w 0x1c1ec8925001a 0x52c4ab836c8033 0x226c2e889670146 0x1db448f894d14f6)) (q (w 0x2454087873101de 0x1594444824f0132 0xc8a00dc00d0006 0x3644501808f0586) (w 0xbdc50a401f86da 0x614407824b0e2e 0x6bc15d8655030e 0x1ffc37c829f0356))) (q (q (w 0x1dc43b984030ea6 0x884316857302e6 0x197421f801f123e 0x24a448186c50d72) (w 0x335408784a707b2 0x63c4148099122a 0x20401d81a91136 0x6400d88e5028e)) (q (w 0x24492800703e2 0xc2b284591112 0x63c10a4007801a 0x2ebc59f8bad0d4e) (w 0x159400384450033 0x42001c00d0006 0x1e0c0817d022a 0x4ec10980110141)))))) (q (q (q (q (q (w 0x340018205000e 0xc1c7800c800f 0x10a407f401191f6 0x11942f283f70862) (w 0x26543d487ef18de 0x18cc3bc877b0efa 0x23640f284f700de 0x218419083ea8037)) (q (w 0x158c00dc9150036 0x226c49489030012 0x81455988e51372 0x4b200fc003001a) (w 0x6c28a80e1010a 0x226c55988e5003e 0x23ec10280111372 0x3449489030012))) (q (q (w 0x6e48889250006 0x21a00fcd6919a9 0x265449d89db0f4e 0x17943f587e90fda) (w 0x10fc47584ef0b72 0x19741fd8a0f0712 0x25f4414891f094e 0x33845c8843d0062)) (q (w 0x240c49886b916e2 0x7c00140218dbe 0x24540588cd4803f 0x79c010801b0006) (w 0xc004801f1136 0x6c1ec8911124a 0x1e00388fa8037 0x7e00681210005)))) (q (q (q (w 0x164454281e91365 0x5ec482851d01e2 0x6a408f8829003e 0x8142b284590076) (w 0x6c00188fb001a 0xb942e4812c803f 0x23640448885123e 0x2a448a801f0426)) (q (w 0x23ec003821111ca 0x6c2b289250006 0xf40014007801a 0x2a12003c0070036) (w 0x19bc3c881b10b0a 0x46003801119aa 0x150c31c815d0009 0x2444008800d0012))) (q (q (w 0x1c3e383ea800b 0x2647d800d0006 0xc0068c3d19a9 0x2fc49840038012) (w 0x2454002891f0dbe 0xe00480070006 0xc22285650031 0x1792001c00d000e)) (q (w 0x128c0dd400598e2 0x70466840078522 0x22dc48c400990c2 0x20a2008c003001b) (w 0x15b43fa8217170e 0x59200cc8fb0006 0x31ac439401b8046 0x24f40a28c7c803f))))) (q (q (q (q (w 0x176400d85b901e6 0x6644148aa30306 0xb8c00f888903f6 0xc48c842d10e6) (w 0x1b2200dc2171222 0x22d404f85bf062e 0x18ac0d7844300f6 0x2a843998849128e)) (q (w 0x2427b87210e3e 0x10b448188610382 0x7b42cf89111232 0x24190834e8013) (w 0x20a425383c90006 0x21cc08082170a6a 0x24f405e8c7c8013 0x60c13585b9120a))) (q (q (w 0x244448a7717ce 0x239429a88290ada 0x6449882170036 0x23ec48c8925085a) (w 0x2643980031222 0x21cc4728c6b006d 0x2447d86ed0033 0x21cc08688e48013)) (q (w 0x6e00189190002 0x4242cb8aad0e85 0xc48c800110e6 0x23ec00489150036) (w 0x6447d40099222 0x96c045823c8033 0x29457d80730037 0x2c1200fc8fb0782)))) (q (q (q (w 0xf3c58684730292 0x1a440f4840b0992 0x1e0422b818f1052 0x5fc00f83a5042e) (w 0x55c0e883c10006 0x7e00c800911f6 0x29dc551801b04ed 0x2447d8157003e)) (q (w 0x280c645401b8032 0x115c0c788290d22 0xc1e082170f02 0x7440ab801b0ad6) (w 0x23ec00c80090006 0xf9c02789e88037 0x1c9c37c806b053e 0x1dcc05c80670ffe))) (q (q (w 0x100408089490ee2 0x240c008822103da 0xdc00d892510e6 0x2447d8027123e) (w 0x1f343948386803f 0x2a8a010c2bd0212 0x1cc0cb81cd0182 0x844448b5503f2)) (q (w 0x218428183210402 0xaf43e687291986 0x6c00f89150212 0x23ec00c83c10012) (w 0x1bb4001891910e6 0x33da004c01911f6 0x6240c284ad09e2 0x167c0d581af0bca)))))))) (q (q (q (q (q (w 0x18c03480131262 0x24a4481810102c2 0x226c2e0887303c6 0x6600189190012) (w 0x16c5048219051d 0x21cc516893f048e 0x10b4004889b0b82 0x23ec0e880031232)) (q (w 0x179452484608037 0x21840e084f702c2 0xc6c472401f9222 0x23ec00c88890036) (w 0xaf448a801f1966 0x1ce44ca87a90fd2 0x1f4c4a387290df6 0x10b403d87d70fa2))) (q (q (w 0x170443981e3124a 0x244448c80091136 0x242a00cc0030ada 0x78c4a880cb0796) (w 0x166c0bc401b8b82 0x250442c85e5084e 0x95c3be87fb0fde 0x11d400d88c90e96)) (q (w 0x8dc4c6891f09de 0x240c4728327085e 0x170443981e31252 0x183448880091136) (w 0xc48c80131262 0x15400c88fb03a2 0x6e001801911f6 0x247a00fc94d0069)))) (q (q (q (w 0x19bc1e18ac7008e 0x272c00f88e5046e 0x24fc390871f084a 0x6400d807114d6) (w 0x78c47d89291222 0x2464004889b10e6 0x41445540198006 0x10cc0bc8b750c9e)) (q (w 0x21643cc825307e2 0x174c08589411a9a 0x25344a389db1632 0x78c390871f1276) (w 0x6e2f483270b82 0x33cc1f984f515e5 0x35342a4859b0c9e 0x251c4ed85d3005e))) (q (q (w 0x3dc33d81670b82 0x7e0f1801b02c6 0x19e42cd811319e5 0x19ec0b385c1005e) (w 0x894504402183c6 0x42c4b083b316ea 0x1fa401087d70efe 0x19ec07b801f0eda)) (q (w 0x247c008801b02c6 0xc9c1dd8915004e 0x21cc0f189291206 0x6422c80091136) (w 0x6e0018919124a 0xe5458a80910415 0x1b2200fc8fb1262 0x2222002c59f000a))))) (q (q (w 0x152434a80050d8e 0x1ca442489470fe6 0x21cc0f187210e3e 0x24640e8889b0b82) (w 0x6c472801f11f6 0x1600180090032 0xb0c19e84130489 0x16c16281bb0416)) (q (w 0x78c444810102c2 0x23ec0e8889b10e6 0x1b1c00c80270012 0x74444d8941084a) (w 0x6c47288fb1232 0x9c00280030012 0x218032 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8322211925),(1,14429388853),(2,695791823725411466400762339368),(3,8486322025807276703784),(4,716155911689207861),(5,14631420108),(6,14362312824),(7,4665489063319276675262625850065049),(8,8322482229),(9,2072663),(10,121),(11,8523427202930135433256),(12,900803496411398197),(13,69518842978506728597266472),(14,25942869597531857995722190437812007971596433260560),(15,497707209978825982407543881768),(16,846820507964825537727168946216),(19,15369674953),(21,12953264180),(22,138546787024920),(28,130303738839080),(31,154487692648499),(38,623989185347334508000576725140),(44,59848285179029953738506375),(50,69521130793681957050974341),(54,7896161332229927927872),(57,824246153117728888),(58,3726481021160122458137),(60,79723788034088),(61,12618536826696807276638),(65,139102651064440),(66,122609976574072),(70,84122371432488),(73,110511187370024),(74,127008761323727),(91,1026867997530464281),(93,110513872044084),(97,15503909068),(98,16980303924),(101,28412966742131483441569812),(103,127008492757151),(104,15237573608719084118071),(106,1130509070056456244),(111,980542206775998777279083962372),(113,31435871731111196889595942),(114,138552828133500),(116,127008022994984),(117,16980295800),(118,127008962437172),(124,14942245541958624911366),(125,1860034478551121951),(141,31133566511757490439618580),(142,117107988783156),(146,138554371768461),(148,1035932929870848134),(149,1031422181739896884),(151,117108525670452),(152,117107988668468),(155,767554863252586522816635256862),(156,106115154256019),(158,869295345208860817),(160,1040457420823248937),(172,67405510375142237202956422),(173,3394583743570578186260),(182,959364588171845684),(184,8523427206229678268536),(197,33249260523575288963399721),(205,8449581680390233628820),(207,124828712093099231600631881),(214,106110925570076),(218,1031390289056833575),(221,96768030212136),(224,900799098364567561),(232,12953460776),(233,13892944031),(236,1135037413527888044),(245,463926292795531337),(247,125905154768936),(267,13893116063),(273,3837386685926659776553),(276,1004424227301474462),(281,90718635196456),(282,117111478222948),(283,1040457422366900417),(286,106114013265960),(287,125905155432500),(289,1026915284114505769),(290,1026915284114505781),(301,100617059360808),(302,96218475716648),(307,106115154313268),(312,1035923583015108649),(313,1035927981061619753),(315,9798992004),(318,122058744193076),(328,96768164659240),(329,93997782959210404992327709),(332,1531271707766267929),(333,990910129817288852),(335,13134568225872583925796),(337,905329638645047431),(338,1769972931565568044),(347,13134550210374361554989),(354,106115154444448),(361,5111788731309795649193426589810841),(362,12953296948),(365,7261357684284088551168453196193858),(366,906280311418238056168472035369),(367,16979968052),(369,463918595274367017),(374,12953321524),(380,14610298719827592028177),(383,31435871780660140451487751),(392,122609238007928),(409,12282388532),(411,12013690932),(424,97867541938228),(431,7010555477762455625873),(432,89464311009554755215458329),(442,127008962355252),(453,12953428020),(454,1135037963283333285),(455,106113409425448),(460,16979959860),(466,138550210428981),(477,391859900516835353),(478,12953575596),(479,106115691372596),(490,12101532526851584761873),(494,188022327492687),(495,106113543643176),(498,824256599485087784),(499,983009018435119845220649476114),(501,106114684526745),(502,8449626711987856973876),(503,109411205955716),(508,419244659253953566905695262797196106547206),(512,238710573607624723),(514,9224335917139552092294),(528,86871888756769),(538,8412688192242478899252),(540,139103120384052),(541,3468379745757778149401),(549,986407079945412756),(550,4612077878327770497053),(552,139102583947384),(566,1071983717659230279),(573,544758907138963729185699332228),(578,2029367048981818015752),(587,1753174),(588,32644797613767974040477737),(596,12953436212),(604,125907840139428),(615,2535556246633138598867306583105544),(616,886464203882927368394676707396),(621,14429814943),(670,106115154231348),(674,97868145918004),(696,16980041780),(699,1031422181135917108),(700,15503827137),(712,12953534641),(720,28409332016491339223692379561339399893000701337625),(761,7674633752569565028488),(768,968391031362986036),(782,959376132037197876),(800,702645112807268373),(828,1540287703718486023),(829,153933775577093),(832,125908376657972),(837,8781681617762845589669),(856,126035128804232467466305562),(865,972894630654926900),(867,125357279019165),(869,1261024940040331272),(883,106115154108468),(885,1787965337157812228),(886,15503728823),(888,1842008532686258180),(895,1031441424602669108),(901,84632186611108023470596116),(905,122058072907929),(913,2287643984012358393864),(918,1031444175731146949),(919,8053776449),(924,3547421),(937,3481897),(940,14020597449495986258012),(960,14698397855),(975,3252551),(980,3481929),(983,15503966398),(988,13134545706772720951337),(995,15503728817),(1006,1261030437732687889),(1010,11953868506667541897220),(1015,3514721),(1021,3514711),(1023,3481957),(1028,3481959),(1044,119860593524856),(1046,824242854582845560),(1051,15504023687),(1060,3416445),(1063,100617260728470),(1080,1855597951750733856),(1095,3800421132487614677033),(1116,1387164214258737193),(1122,15237474527328594223145),(1132,1396172513025105961),(1137,563001636306984980),(1152,67),(1154,80273342496888),(1180,188022797295701),(1181,3416421),(1182,3468379737510031597576),(1183,391851652568784904),(1184,188022327394335),(1187,3383639),(1190,3383607),(1191,31433842382079912250122248),(1197,154487692648533),(1199,188022797295667),(1200,170428463505461),(1208,977365239832674376),(1217,137453383458975),(1219,1130534363857297580),(1220,16779108542),(1221,106115154288793),(1222,15503851696),(1225,100617260621974),(1226,3416405),(1228,3136275292689568866329),(1245,106114684543129),(1253,3416373),(1257,12953313437),(1261,3383655),(1272,968374535333118072),(1280,13134568226422474448964),(1289,1071983720074371111),(1301,3468379744108645072934),(1306,12544240884268099321929),(1309,153934379556881),(1314,7674714813513627435144),(1319,154485075099686),(1321,27808430103891370167140360),(1327,27808430166941764950327304),(1331,1031448573777313925),(1347,113260906135695),(1353,12544348966810663755796),(1355,963857191877664901),(1358,423388948346871828),(1361,12953436317),(1366,3800443658184346378260),(1371,1387164214124494889),(1379,1071983718196297894),(1386,1130533264211607716),(1392,14899749036),(1393,13208364209916567396390),(1409,12654934852911363571720),(1420,1860038328989442086),(1439,15503769766),(1444,108202698242201285109932073),(1446,14942159953224739758086),(1452,1261030437799796743),(1454,76170370389032406965518484),(1471,869281047799128151),(1475,16980287693),(1483,107599010100150317097787460),(1484,107599010100150317097787465),(1485,1067478469435760772),(1486,188022327517215),(1493,215511728767022),(1501,1950087779065298964),(1504,2072769),(1513,3468402264857574285341),(1519,4219177001118470015299023543566472),(1524,122058073063596),(1526,188031454339157),(1527,12544240884268099248148),(1534,1261037034802487321),(1539,14899724463),(1548,188022327394323),(1555,238048428613685),(1559,386275075616503031670912524308),(1561,15504023750),(1587,13893181616),(1589,30240126771225),(1593,16778797231),(1599,752181411314696312),(1600,106115154362518),(1602,3468379745756368805908),(1617,1860038328989499447),(1621,12027736547755672788998),(1631,1135034114992636076),(1647,170427993604115),(1673,990909029500002437),(1682,1396172513494884393),(1703,13208337187768711503919),(1724,106115154460822),(1727,869295345343234198),(1738,807160482324201356930176049158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x13bc11e8a8717bd 0x16c63382c50136 0x167c0b081af0bca 0x21cc0f188890202) (w 0x74448c889b0b82 0x2400c801f11f6 0x1ce43f486c70006 0x1401087d7128e)) (q (w 0x239447d81d1004e 0x238a002c0190036 0x7c00289150212 0x1704439801b11ca) (w 0xc48c80091136 0x9c36340058032 0xeec63589151112 0x74400c887311ca))) (q (q (w 0x1bb4001891911f6 0x2ff2002c8fb000a 0x6e2e08075007e 0x19e44af864f07f1) (w 0x24ec4a387b9053e 0x884390871f1396 0x1a341788aa2803f 0x37406d81250642)) (q (w 0x21842818321040e 0x7c0b387dd00b6 0x6c44483951262 0x9c48f82210802) (w 0x23ec492843b122a 0x226c2e0887303c6 0x116400189190012 0x1b1a002c0050032)))) (q (q (q (w 0x245444480270f8e 0x23ec47283bb18d6 0x2464002801910e6 0x23ec00286ed0006) (w 0x1436f800c800b 0x93c07140058006 0xf7c0024009864e 0x8dc1c681ba801b)) (q (w 0xef200cc1d10cde 0x82452283e30592 0x179427784f710c2 0x249403d89470fd2) (w 0x6648881d10032 0x249434a866f0eb1 0x21244a3807b0a92 0x13dc2f287eb0fd2))) (q (q (w 0x77400c808d10c2 0x74436280050b3e 0x3444d85c11222 0x2222006c0031232) (w 0x36002800d071e 0x19bc65f80390d11 0xb0c122401983a2 0xc013801900ca)) (q (w 0x140e880930376 0x6c5e989148037 0x17041c788890b3e 0x74400689bb1136) (w 0x23ec00280031232 0x2392006c0110d8a 0x16e4067401b8012 0x91c1d4846c803f))))) (q (q (q (q (w 0x251c58c89610a9a 0x247c55b876d129a 0x223c49282370cde 0x24440018919064e) (w 0x18cc389801a8043 0x16e400f8925085a 0x6e00280031232 0x10b43198b0300f5)) (q (w 0x2184492806f09ee 0x6c4dd83210f8e 0xc48c8911000a 0x8e190813c8037) (w 0x1ea401183d510c1 0x1ec00487d311ca 0x2444002842d0c66 0x2392004c0031232))) (q (q (w 0x2449280210dda 0x246400d889b0b82 0x8d448a40098006 0xc9c0c5844d0037) (w 0x26ec44488e505ea 0x249433589d30e26 0x226c1e4801f0db2 0xc48c85b90b82)) (q (w 0x1eba010c009000a 0x8e1e485790622 0x28ac45c85090035 0x2464462824f0eda) (w 0x6a012c3270006 0xc9c46c844d0526 0x213a00dc0031232 0xddc00d88e5027e)))) (q (q (q (w 0x26ec44485910632 0x14011892513a6 0x2eec406401b8012 0x91c23d8ae301e6) (w 0x35e4640807f064a 0x8a4689882d120a 0x1b5436b866b0cea 0x247c16982210c5a)) (q (w 0x24544b88027001e 0xf0c001892508b2 0x2f4c1d280050272 0x246436288890b3e) (w 0x249401288e50006 0x262c00480210036 0x14492802511ca 0x1fca007c0090042))) (q (q (w 0x26242f283a9184e 0x222421086bf0b3e 0x20a447284ef0a06 0x1bb44c68c6707d6) (w 0x6c00787c70af2 0x3400480050042 0x246439788fb0022 0x62435840038006)) (q (w 0x5400140058b8a 0x53419d8d7e8007 0x3600180c48013 0x3600680151261) (w 0x3e00a893101d6 0x23ea008c01510e5 0x1b7c007401b802a 0xac012c8fb0043)))))) (q (q (q (q (q (w 0x8fc53340298006 0x54014402f8006 0x12018c0110053 0x5b2002c50f0b26) (w 0xc16a4035866e 0xd60018034806f 0x1a040dd8c7f0521 0xc0f7803503a2)) (q (w 0xe600a802111f6 0x337c60c83dd1b29 0x24043cf86eb0a22 0xf600181ac8077) (w 0xfe00a802111f6 0x2c39686a107d9 0x85c4c184db0f02 0x2eaa020c0030792))) (q (q (w 0x2d2430a82a50852 0xd6c1b0869b0566 0xec44a689db0ea6 0x253c38f87250766) (w 0x10444d86cb0e46 0x24a400786df11f6 0xc401f81ed00e2 0x9c4888633049e)) (q (w 0x1b6a007c039002a 0x19bc0a086bf0b92 0xd4c007892502e2 0x3e00a89190072) (w 0xd436189870d15 0x50404a83ef080a 0x19c401788371866 0x24942f6835306ea)))) (q (q (q (w 0x2c488803905c6 0x150c2b6819b0896 0x9c018815f001e 0xbe001812f002a) (w 0x50430e80d50809 0xd4c11b88371866 0x3c17189250a86 0x5401389110072)) (q (w 0x27c2007c003005e 0x23ec1c58d7f0dfe 0x239419989190042 0xbe001800f002a) (w 0x226c365819f0e3d 0x222437f853d00e6 0x8447d82d50716 0xe40388633005e))) (q (q (w 0x249419980271222 0x5400788e501da 0x2462007c0030062 0x9e0008931018a) (w 0x245401b88fb0dbe 0xbe00a8003001e 0xc00780271229 0x74405d40278dbe)) (q (w 0x21448c40358006 0x1c0948aad180e 0xa440248017124a 0x7bc0e884b90376) (w 0xc488800f122a 0x58c0ad8a4e800f 0xd40da800f122a 0x9c47d81ed0b32))))) (q (q (q (q (w 0x57c00789150c82 0xc4472802f1112 0x1a742424017802a 0x6d439089951526) (w 0x24c4003870b00e2 0x23ec00b89111782 0x19042cc81ed004e 0xc40af802f1112)) (q (w 0x54472800f122a 0x5e00a8914800f 0xe2a013c00306a1 0xc08e402f8006) (w 0xfe00181308073 0x8fa020c0030665 0xc25440438006 0x11e001853c808b))) (q (q (w 0x1512024c00304cd 0xc16f404b8006 0x1460018570809f 0xe62029c0030aed) (w 0xc21a40558006 0x176001827c80af 0xbb202fc003016d 0xc09540638006)) (q (w 0x19e001860080cb 0x1b9a034c0030871 0xc1df406f8006 0x1de00180ec80eb) (w 0x7ba016c0030059 0xc015407b8006 0xe00182328057 0x1f648c82e31221)))) (q (q (q (w 0xf9203fc45101c9 0x104498804f04b6 0x13e00a800700f6 0x13a040c01500fd) (w 0x96c148404f8dbe 0x1ec00d81d1008a 0x32027c04f000e 0x1b7c040400d8dbe)) (q (w 0x1b2006c00d001e 0x1b647a88fb0c62 0x6c03dc02b0021 0x2b52043c00d0103) (w 0x17463980850cb2 0xd8c027807704e2 0x14c019804300ea 0x24023815504ee))) (q (q (w 0x540038041005e 0x2600684970036 0x226c01b8641185d 0x4284801511f6) (w 0x3400780170012 0x1b2019c08702be 0x13c0038077001e 0x360048543001a)) (q (w 0x168c54e85b917d1 0x1cc03286411112 0x5448a807f1326 0x242a1800d005e) (w 0x3c043815f0066 0x9da003c0070082 0x9a004c039007e 0xb2001c03f0006))))))) (q (q (q (q (q (q (w 0x12c121400d8dbe 0xce00a891e801f 0x19042d183fb14a5 0xe6444815f122a) (w 0x3e003800f004d 0x3e2013c95b02cd 0x9e0138c8500c2 0xae47d802b10e5)) (q (w 0x2462019c0070065 0x4c00a803f8106 0x172c034402d805a 0x2e1c02a81d30016) (w 0x10e2128b3e8017 0x5447d80351221 0xbc26d404b8042 0x1e412e8058809f))) (q (q (w 0x14e4004854f0aa2 0x1a1c5cd81d90536 0x1a9404280030a02 0xbc33b8c7315c2) (w 0xdc027820b008a 0xac0af85150106 0x1c01088fb00c6 0x11640e084ce8007)) (q (w 0xb6a029c007123e 0x1fa45cc85e509e2 0x251c49d80051012 0x17044a087d10fa6) (w 0x10b402982011136 0x75c48f85e90c56 0x32fa002c0070b3e 0x24c40028925005e)))) (q (q (q (w 0x246401b88891782 0x23ec03181d10006 0x240401080150056 0x5c025800708b2) (w 0x5401a88fa8007 0x2e6400e40058042 0x1ea43ff84d11402 0x1f0c3e4873913b6)) (q (w 0x2fbc08d80c90f9a 0xdc32088890416 0x226c2cb85e90c56 0x13c49881d7124a) (w 0x24a45e0806301d2 0xac47d815f1206 0x5448f83fb0042 0x1448880070006))) (q (q (w 0x2dfc01c401d802a 0x644a3805b1272 0x7ac51a89250f86 0x18c0eb80051222) (w 0x8401588fb123e 0x148c00a85970a12 0x1fc22880070006 0x148c00a801d1232)) (q (w 0x353c09b40038006 0x16001824f06ba 0x5c01686df0035 0x17cc022401980f6) (w 0x1c02f401b8402 0x86397801d8006 0x10c492402b8032 0x1c65f402d848e))))) (q (q (q (q (w 0xa7c46287f8805f 0x194410e802f124a 0xc48f86c50562 0x18b45cb402f800e) (w 0x32ac3f284cd09f2 0x15342a485e50d32 0x1df449d87fb0fde 0x170401780df0ef2)) (q (w 0x1efc43083211252 0xbe0038003123e 0x167c017801b1135 0x21543cd87a10dc6) (w 0x16c28183e70de2 0x59c43080f5169a 0x28ec5ac867b02c6 0x23ec01b888903da))) (q (q (w 0x250200dc0030032 0x170407d88c5005a 0x1262016c003128e 0x17a400282b70ca2) (w 0x226c01189250c5a 0x276c0098931005a 0x1c8438f893b129a 0x240401588fb0036)) (q (w 0x247c4948019003a 0x5447280070006 0x1b7c0288930800b 0x2a5a009c005002a) (w 0x240e4800f00ce 0x11c037805d00c6 0x4c001804111f6 0x640af8005002a)))) (q (q (q (w 0x1400a8910800b 0xfc0064005802e 0x82006c0150e5e 0x204006c00d002a) (w 0x91c1d48ac6801f 0x109438f80fb1946 0x170449f866f02ce 0x1f444d892503c6)) (q (w 0x1164001854311ca 0x32a009c00300e2 0x7b4079893d1426 0x222435086a316ba) (w 0x19bc00f89890f02 0x15b449283c9006e 0x57c472807d11f6 0xc005801d0a86))) (q (q (w 0x1c422c801d0026 0x140078003002a 0x24026400b801a 0xdc023806f00ba) (w 0x2602888fb0a2a 0x174024805702b1 0x23ec2b6804700de 0x57c00a80070012)) (q (w 0x1164006800b001e 0x148c002c017000a 0x2600a8024800f 0x88c69284330b41) (w 0x2e00180050c5a 0xecc404882105b9 0x78c00587d3004e 0x88c2198b9d0b82)))))) (q (q (q (w 0x2e00280030c5a 0x34417c81070075 0x253c52f894d128e 0x28ec03581f30e3e) (w 0x3600280030a12 0x3e014801d0021 0xc84139835f0089 0x226c43082a30792)) (q (w 0x24042cb800b001a 0x24a4127860d06a6 0x18b417f8001002a 0x3c01985e90a12) (w 0xc00484590022 0x21c2000c029000a 0x78c016807f0b2e 0x30c00e868f0b82))) (q (q (w 0x15e43e3866f1136 0x400a89250046 0x2400380050022 0x266401e40018052) (w 0x4019891107f6 0x1400480150062 0xdc00440018006 0x251c5f6805c8007)) (q (w 0x239400782990f86 0x1400a80031112 0x80310012 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h28 h44 h48 h58 h59 h64 h81 h92 h94 h112 h116 h120 h122 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u124 := (R (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) u128 128)
  have good : Claims4 f s2755541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3782,(R u1 Z3 1),(R u1 Z3 1)⟩,Z811,Z1729,Z2586⟩,⟨⟨Z177,Z3949,Z177,Z177⟩,(R Z1011 u28 28),(R u37 Z1874 37),(R u120 Z2889 120)⟩,⟨⟨Z471,Z4092,Z471,Z471⟩,(R Z1204 u56 56),(R u120 Z2053 120),Z3349⟩,⟨(R Z616 u92 92),(R u94 Z1529 94),(R u101 Z2311 101),Z3608⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,Z898,Z1761,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z262,Z3985,Z262,Z262⟩,(R u21 Z1050 21),(R u101 Z1898 101),(R u121 Z2939 121)⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,(R u120 Z1228 120),Z2112,Z3433⟩,⟨(R Z668 u69 69),(R u94 Z1549 94),Z2346,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3867,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z930 u81 81),Z1797,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z334,Z4034,Z334,Z334⟩,(R u85 Z1106 85),(R u101 Z1936 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z545,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2169 u122 122),Z3467⟩,⟨(R Z747 u11 11),Z1585,(R u48 Z2389 48),Z3696⟩⟩,⟨⟨⟨Z149,(R Z3915 u124 124),Z149,Z149⟩,Z970,(R Z1840 u44 44),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z411 1),Z4058,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R u64 (R u48 Z3283 48) 64)⟩,⟨(R (R Z587 u11 11) u44 44),Z1384,Z2251,Z3525⟩,⟨Z783,(R u94 Z1646 94),(R u64 (R u48 Z2451 48) 64),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,Z820,Z1737,(R Z2592 u122 122)⟩,⟨⟨Z182,(R Z3958 u124 124),Z182,Z182⟩,Z1016,(R u37 Z1879 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z475,Z4100,Z475,Z475⟩,(R u120 Z1215 120),(R u57 Z2067 57),Z3375⟩,⟨Z622,(R u94 Z1536 94),Z2325,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,Z1771,Z2649⟩,⟨⟨Z288,Z4006,Z288,Z288⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨⟨Z501,(R Z4156 u124 124),Z501,Z501⟩,(R u57 Z1242 57),(R (R Z2138 u44 44) u58 58),Z3439⟩,⟨Z678,Z1553,Z2362,Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,Z941,Z1801,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z353,Z4042,Z353,Z353⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z1941 101),(R (R Z3183 u30 30) u58 58)⟩,⟨Z550,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3495⟩,⟨Z757,(R u127 Z1589 127),(R u127 Z2420 127),Z3712⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,Z980,Z1845,Z2804⟩,⟨⟨(R u65 Z434 65),Z4065,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1167 85),(R u101 Z1998 101),Z3319⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1392 u92 92) u123 123),(R (R Z2270 u112 112) u124 124),Z3548⟩,⟨Z788,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z836 1) 21),Z1752,Z2610⟩,⟨⟨Z186,Z3965,Z186,Z186⟩,(R (R Z1037 u92 92) u116 116),(R u37 (R Z1888 u5 5) 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z479,(R Z4111 u124 124),Z479,Z479⟩,Z1219,(R u57 Z2080 57),Z3395⟩,⟨(R Z642 u5 5),(R u94 Z1540 94),(R u48 Z2333 48),Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,Z1775,Z2656⟩,⟨⟨Z305,Z4018,Z305,Z305⟩,Z1076,(R u37 Z1911 37),(R u57 Z3111 57)⟩,⟨⟨Z505,(R Z4165 u124 124),Z505,Z505⟩,(R u57 Z1254 57),(R Z2142 u58 58),Z3449⟩,⟨(R u94 Z709 94),Z1565,Z2374,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3887,(R u65 Z127 65),(R u65 Z127 65)⟩,Z946,Z1813,Z2771⟩,⟨⟨Z377,Z4048,Z377,Z377⟩,(R u21 Z1130 21),(R u37 Z1961 37),(R u127 Z3257 127)⟩,⟨Z556,(R (R Z1338 u92 92) u122 122),Z2203,Z3509⟩,⟨Z773,(R u127 Z1597 127),(R u127 Z2427 127),Z3718⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,(R Z985 u81 81),Z1857,(R u120 Z2838 120)⟩,⟨⟨Z455,Z4069,Z455,Z455⟩,(R u85 Z1171 85),(R u48 Z2016 48),Z3327⟩,⟨Z598,(R u21 Z1462 21),Z2276,Z3568⟩,⟨(R u48 Z793 48),(R u101 (R u65 Z1703 65) 101),Z2541,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,Z883,Z1756,(R Z2619 u59 59)⟩,⟨⟨Z191,Z3974,Z191,Z191⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨⟨Z489,(R Z4130 u124 124),Z489,Z489⟩,(R u120 Z1223 120),(R u121 Z2100 121),Z3408⟩,⟨Z648,(R u94 Z1544 94),(R u48 Z2342 48),Z3639⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,Z926,Z1787,Z2663⟩,⟨⟨(R Z323 u5 5),Z4027,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1083 21),(R u101 Z1932 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z541,(R u121 Z1274 121),(R Z2164 u122 122),Z3458⟩,⟨Z724,Z1580,Z2382,Z3670⟩⟩,⟨⟨⟨Z139,Z3896,Z139,Z139⟩,Z962,Z1818,(R u120 Z2791 120)⟩,⟨⟨Z403,Z4053,Z403,Z403⟩,(R u21 Z1140 21),(R u37 Z1971 37),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨Z560,(R (R (R Z1364 u11 11) u28 28) u59 59),(R Z2219 u123 123),Z3517⟩,⟨Z778,Z1606,(R u48 Z2439 48),Z3733⟩⟩,⟨⟨⟨Z173,Z3943,Z173,Z173⟩,Z990,(R Z1868 u116 116),(R u120 Z2842 120)⟩,⟨⟨Z463,Z4074,Z463,Z463⟩,Z1188,(R Z2034 u56 56),Z3337⟩,⟨(R Z612 u92 92),(R u94 (R u85 Z1481 85) 94),Z2299,Z3574⟩,⟨Z805,Z1724,(R Z2563 u58 58),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R u1 Z9 1),(R u1 Z9 1)⟩,Z814,Z1732,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z179,Z3950,Z179,Z179⟩,(R Z1013 u28 28),(R u37 Z1875 37),(R u120 Z2895 120)⟩,⟨⟨Z472,(R Z4097 u124 124),Z472,Z472⟩,(R Z1205 u56 56),(R u120 Z2056 120),Z3351⟩,⟨(R Z617 u92 92),(R u94 Z1530 94),(R u101 Z2316 101),Z3609⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,Z1763,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z270 u5 5),Z3987,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1052 21),(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨⟨Z498,Z4148,Z498,Z498⟩,Z1229,Z2117,Z3434⟩,⟨(R Z669 u69 69),(R u94 Z1550 94),Z2348,Z3652⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3868,(R Z113 u11 11),(R Z113 u11 11)⟩,(R Z932 u81 81),Z1798,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z345,Z4035,Z345,Z345⟩,(R u94 (R u85 Z1107 85) 94),(R u101 Z1937 101),(R u121 Z3150 121)⟩,⟨Z546,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2170,Z3488⟩,⟨Z748,(R u127 Z1586 127),(R u48 Z2391 48),Z3707⟩⟩,⟨⟨⟨Z150,Z3916,Z150,Z150⟩,Z971,(R Z1842 u44 44),Z2796⟩,⟨⟨(R u1 Z414 1),Z4059,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1157 85),(R u101 Z1995 101),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),(R (R Z1389 u92 92) u123 123),Z2253,Z3545⟩,⟨(R u48 Z784 48),(R (R Z1657 u92 92) u128 128),(R u64 (R u48 Z2455 48) 64),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z825 u112 112),Z1749,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z183,Z3959,Z183,Z183⟩,Z1018,(R u37 Z1880 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z476,Z4106,Z476,Z476⟩,Z1216,(R u57 Z2070 57),Z3380⟩,⟨Z630,(R u94 Z1537 94),Z2329,Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,(R u65 Z65 65),(R u65 Z65 65)⟩,Z908,Z1772,Z2650⟩,⟨⟨Z289,(R Z4011 u124 124),Z289,Z289⟩,(R u85 Z1064 85),(R u37 Z1908 37),(R u121 Z2944 121)⟩,⟨⟨Z502,(R Z4157 u124 124),Z502,Z502⟩,(R u57 Z1245 57),(R Z2139 u44 44),Z3445⟩,⟨(R Z694 u30 30),Z1554,Z2365,Z3658⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,Z943,Z1808,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z359,Z4043,Z359,Z359⟩,(R u94 (R u85 Z1111 85) 94),Z1957,(R u94 Z3204 94)⟩,⟨Z551,(R u94 Z1319 94),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3500⟩,⟨Z768,Z1591,(R u127 Z2424 127),Z3713⟩⟩,⟨⟨⟨Z158,Z3923,Z158,Z158⟩,Z981,Z1848,Z2806⟩,⟨⟨(R u65 Z440 65),Z4066,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1168 85),(R u101 Z1999 101),Z3321⟩,⟨Z592,(R Z1393 u123 123),(R (R Z2272 u112 112) u124 124),Z3551⟩,⟨Z789,(R u37 (R u1 Z1678 1) 37),Z2511,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3813,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R u1 Z842 1) 21),Z1753,(R Z2615 u59 59)⟩,⟨⟨Z187,Z3966,Z187,Z187⟩,(R Z1038 u116 116),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨Z480,Z4112,Z480,Z480⟩,Z1220,(R u57 Z2083 57),Z3399⟩,⟨(R Z643 u5 5),(R u94 Z1541 94),Z2339,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,Z923,Z1782,Z2657⟩,⟨⟨Z308,Z4019,Z308,Z308⟩,(R u21 Z1077 21),(R u37 Z1912 37),(R u57 Z3112 57)⟩,⟨Z506,(R u121 Z1265 121),(R (R Z2143 u44 44) u58 58),Z3452⟩,⟨(R u94 Z714 94),Z1570,Z2375,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3888,(R u65 Z128 65),(R u65 Z128 65)⟩,Z954,Z1814,(R Z2776 u56 56)⟩,⟨⟨Z378,Z4050,Z378,Z378⟩,(R u21 Z1131 21),(R u37 Z1962 37),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨Z557,Z1341,Z2205,Z3512⟩,⟨Z775,(R u127 Z1598 127),(R u127 Z2428 127),Z3721⟩⟩,⟨⟨⟨Z163,(R Z3937 u124 124),Z163,Z163⟩,(R Z986 u81 81),(R Z1865 u116 116),(R u120 Z2839 120)⟩,⟨⟨Z459,Z4071,Z459,Z459⟩,Z1180,(R u48 Z2022 48),Z3328⟩,⟨Z602,(R u21 Z1467 21),(R u37 Z2278 37),Z3569⟩,⟨(R u48 Z795 48),(R u101 (R u65 Z1704 65) 101),Z2557,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,Z1757,(R Z2620 u59 59)⟩,⟨⟨Z247,(R Z3978 u124 124),Z247,Z247⟩,(R u21 Z1044 21),(R u101 Z1894 101),(R u57 Z2927 57)⟩,⟨⟨Z492,Z4131,Z492,Z492⟩,Z1225,(R u121 Z2102 121),Z3410⟩,⟨Z650,(R u94 Z1545 94),(R u48 Z2343 48),Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,Z927,Z1788,Z2667⟩,⟨⟨(R Z326 u5 5),Z4028,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1086 21),(R u101 Z1933 101),(R u121 Z3137 121)⟩,⟨Z542,(R u121 Z1277 121),(R Z2166 u122 122),Z3460⟩,⟨Z740,Z1582,(R u48 Z2383 48),Z3689⟩⟩,⟨⟨⟨Z141,Z3897,Z141,Z141⟩,Z967,Z1822,(R u120 Z2792 120)⟩,⟨⟨Z404,Z4054,Z404,Z404⟩,(R u21 Z1142 21),(R u37 Z1972 37),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z562,(R (R (R Z1365 u11 11) u28 28) u59 59),(R Z2220 u123 123),Z3519⟩,⟨Z779,(R (R Z1627 u28 28) u30 30),(R u64 (R u48 Z2443 48) 64),Z3735⟩⟩,⟨⟨⟨Z174,Z3944,Z174,Z174⟩,Z992,(R Z1869 u116 116),(R u127 Z2849 127)⟩,⟨⟨Z466,(R Z4076 u124 124),Z466,Z466⟩,Z1193,(R u120 Z2043 120),Z3339⟩,⟨Z613,(R u94 (R u85 Z1482 85) 94),(R u101 Z2304 101),Z3577⟩,⟨Z806,Z1726,(R Z2565 u58 58),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z815,Z1734,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z180,Z3953,Z180,Z180⟩,(R Z1014 u28 28),(R u37 Z1876 37),(R u120 Z2901 120)⟩,⟨⟨Z473,(R Z4098 u124 124),Z473,Z473⟩,(R Z1206 u56 56),(R Z2059 u112 112),Z3359⟩,⟨Z619,(R u94 Z1532 94),(R u101 Z2317 101),Z3611⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,Z901,Z1765,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z284,Z4001,Z284,Z284⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨⟨Z499,(R Z4151 u124 124),Z499,Z499⟩,Z1235,Z2124,Z3436⟩,⟨(R Z670 u69 69),(R u94 Z1551 94),Z2354,Z3653⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3870,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z934 u81 81),Z1799,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4037,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1108 85),(R u101 Z1938 101),Z3158⟩,⟨Z547,(R (R Z1312 u28 28) u58 58),Z2181,Z3489⟩,⟨(R Z749 u11 11),Z1587,Z2395,Z3708⟩⟩,⟨⟨⟨Z151,Z3918,Z151,Z151⟩,Z972,(R Z1843 u44 44),Z2797⟩,⟨⟨(R u1 Z415 1),(R Z4062 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1159 85),(R u101 Z1996 101),Z3317⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R (R Z1390 u92 92) u123 123),Z2258,Z3546⟩,⟨(R u48 Z786 48),(R u37 (R u1 Z1666 1) 37),(R u48 (R Z2457 u44 44) 48),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z826 u112 112),Z1750,Z2594⟩,⟨⟨Z184,Z3963,Z184,Z184⟩,Z1027,(R u37 Z1882 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z477,Z4107,Z477,Z477⟩,(R u120 Z1217 120),(R u57 Z2074 57),Z3384⟩,⟨Z631,(R u94 Z1538 94),(R u48 Z2330 48),Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,Z920,Z1773,Z2651⟩,⟨⟨(R Z297 u69 69),Z4013,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1909 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z503,Z4158,Z503,Z503⟩,(R u57 Z1248 57),(R (R Z2140 u44 44) u58 58),Z3446⟩,⟨(R Z695 u30 30),Z1558,Z2372,Z3660⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,Z944,Z1811,Z2753⟩,⟨⟨Z366,Z4044,Z366,Z366⟩,(R u85 Z1112 85),(R u37 Z1959 37),(R (R Z3205 u122 122) u128 128)⟩,⟨Z554,Z1322,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3505⟩,⟨Z771,(R u127 Z1592 127),(R u127 Z2425 127),Z3715⟩⟩,⟨⟨⟨Z159,Z3925,Z159,Z159⟩,Z982,Z1853,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R u65 Z447 65),Z4067,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1169 85),(R u101 Z2000 101),Z3322⟩,⟨Z595,Z1447,(R (R Z2274 u112 112) u124 124),Z3563⟩,⟨(R u48 Z790 48),(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,(R u21 (R u1 Z847 1) 21),Z1754,(R Z2616 u59 59)⟩,⟨⟨Z188,Z3969,Z188,Z188⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨⟨Z486,(R Z4121 u124 124),Z486,Z486⟩,(R u120 Z1221 120),(R u121 Z2093 121),Z3401⟩,⟨(R Z644 u5 5),(R u94 Z1542 94),(R u48 Z2340 48),Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,Z924,Z1784,Z2661⟩,⟨⟨Z309,Z4022,Z309,Z309⟩,(R u21 Z1079 21),(R u37 Z1913 37),(R u57 Z3124 57)⟩,⟨Z510,(R u121 Z1268 121),Z2144,Z3454⟩,⟨(R u94 Z716 94),(R Z1575 u63 63),(R Z2377 u112 112),Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3891,(R u65 Z129 65),(R u65 Z129 65)⟩,Z956,Z1815,(R Z2777 u56 56)⟩,⟨⟨Z400,Z4051,Z400,Z400⟩,(R u21 Z1132 21),(R u37 Z1969 37),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨Z558,Z1352,Z2214,Z3514⟩,⟨Z776,(R u127 Z1599 127),(R Z2430 u112 112),Z3722⟩⟩,⟨⟨⟨Z164,Z3938,Z164,Z164⟩,(R Z988 u81 81),Z1866,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z460,Z4072,Z460,Z460⟩,Z1182,(R u48 Z2026 48),Z3331⟩,⟨Z604,(R u94 (R u85 Z1475 85) 94),(R u37 Z2287 37),Z3570⟩,⟨(R u48 Z796 48),Z1712,Z2560,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3821,(R u1 Z41 1),(R u1 Z41 1)⟩,Z896,Z1758,Z2639⟩,⟨⟨Z258,Z3979,Z258,Z258⟩,(R u21 Z1046 21),(R u101 Z1895 101),(R u57 Z2928 57)⟩,⟨⟨Z495,Z4141,Z495,Z495⟩,(R u120 Z1226 120),(R u121 Z2106 121),Z3412⟩,⟨Z651,(R u94 Z1546 94),(R u48 Z2344 48),Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,Z928,Z1791,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z331,(R Z4031 u124 124),Z331,Z331⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R u121 Z3138 121)⟩,⟨Z543,(R u121 Z1280 121),(R Z2167 u122 122),Z3462⟩,⟨Z744,(R u127 Z1583 127),(R u48 Z2386 48),Z3690⟩⟩,⟨⟨⟨Z147,Z3903,Z147,Z147⟩,Z968,Z1825,(R u120 Z2793 120)⟩,⟨⟨Z405,Z4055,Z405,Z405⟩,(R u21 Z1143 21),(R u101 Z1985 101),(R u64 (R u48 Z3276 48) 64)⟩,⟨Z564,(R (R (R Z1366 u11 11) u28 28) u59 59),(R Z2221 u123 123),Z3521⟩,⟨(R u48 Z781 48),(R u94 Z1634 94),(R u64 (R u48 Z2445 48) 64),Z3739⟩⟩,⟨⟨⟨Z175,Z3945,Z175,Z175⟩,Z995,(R Z1870 u116 116),(R u127 Z2850 127)⟩,⟨⟨Z469,Z4077,Z469,Z469⟩,Z1194,(R u120 Z2047 120),Z3341⟩,⟨(R Z614 u92 92),(R u85 Z1487 85),(R u101 Z2307 101),Z3578⟩,⟨Z808,Z1727,(R Z2567 u58 58),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,Z817,Z1735,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z181,Z3954,Z181,Z181⟩,(R Z1015 u28 28),(R u37 Z1878 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z474,Z4099,Z474,Z474⟩,Z1213,Z2064,Z3372⟩,⟨Z621,(R u94 Z1533 94),(R u101 Z2320 101),Z3612⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,Z1770,(R Z2646 u123 123)⟩,⟨⟨Z286,Z4003,Z286,Z286⟩,(R u85 Z1060 85),Z1905,(R u121 Z2942 121)⟩,⟨⟨Z500,Z4152,Z500,Z500⟩,(R u57 Z1239 57),Z2135,Z3437⟩,⟨Z671,(R u94 Z1552 94),Z2361,Z3654⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3871,(R u65 Z116 65),(R u65 Z116 65)⟩,Z936,Z1800,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z352 u69 69),Z4038,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R u64 Z3172 64)⟩,⟨Z548,(R (R Z1313 u30 30) u58 58),(R (R Z2191 u44 44) u59 59),Z3491⟩,⟨(R Z750 u11 11),(R u127 Z1588 127),(R Z2408 u63 63),Z3710⟩⟩,⟨⟨⟨Z155,Z3919,Z155,Z155⟩,Z979,(R Z1844 u44 44),Z2798⟩,⟨⟨(R Z429 u11 11),Z4063,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z3318⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),(R (R Z1391 u92 92) u123 123),Z2264,Z3547⟩,⟨(R u48 Z787 48),(R u37 (R u1 Z1672 1) 37),Z2488,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z827 u112 112),Z1751,Z2604⟩,⟨⟨Z185,Z3964,Z185,Z185⟩,(R Z1036 u92 92),(R u37 Z1885 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z478,Z4108,Z478,Z478⟩,(R u120 Z1218 120),(R u57 Z2076 57),Z3388⟩,⟨Z634,(R u94 Z1539 94),(R u48 Z2332 48),Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,Z1774,Z2655⟩,⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1910 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z504,Z4159,Z504,Z504⟩,(R u57 Z1251 57),(R (R Z2141 u44 44) u58 58),Z3447⟩,⟨(R Z697 u30 30),Z1559,Z2373,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,Z945,Z1812,Z2770⟩,⟨⟨Z370,(R Z4047 u124 124),Z370,Z370⟩,Z1129,(R u37 Z1960 37),(R u127 Z3251 127)⟩,⟨Z555,(R u94 Z1331 94),Z2201,Z3508⟩,⟨Z772,(R u127 Z1595 127),Z2426,Z3716⟩⟩,⟨⟨⟨Z160,Z3932,Z160,Z160⟩,(R Z983 u81 81),Z1855,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u65 Z450 65),Z4068,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1170 85),Z2011,Z3325⟩,⟨Z596,(R u21 Z1461 21),(R (R Z2275 u112 112) u124 124),Z3564⟩,⟨(R u48 Z792 48),(R u101 (R u65 Z1698 65) 101),(R Z2537 u81 81),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R u1 Z849 1) 21),Z1755,(R Z2618 u59 59)⟩,⟨⟨Z190,Z3973,Z190,Z190⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨Z488,Z4122,Z488,Z488⟩,Z1222,(R u121 Z2096 121),Z3403⟩,⟨Z645,(R u94 Z1543 94),(R u48 Z2341 48),Z3635⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,Z925,Z1785,Z2662⟩,⟨⟨Z318,Z4026,Z318,Z318⟩,(R u21 Z1080 21),(R u37 Z1915 37),(R Z3129 u63 63)⟩,⟨Z539,(R u121 Z1271 121),Z2147,Z3456⟩,⟨Z719,(R Z1577 u63 63),(R Z2379 u112 112),Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3892,(R u65 Z130 65),(R u65 Z130 65)⟩,Z959,Z1817,(R u120 Z2790 120)⟩,⟨⟨Z402,Z4052,Z402,Z402⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨Z559,(R (R Z1363 u28 28) u59 59),(R Z2217 u123 123),Z3515⟩,⟨Z777,Z1600,(R u64 (R u48 Z2438 48) 64),Z3724⟩⟩,⟨⟨⟨Z172,Z3940,Z172,Z172⟩,Z989,(R Z1867 u116 116),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z462,Z4073,Z462,Z462⟩,Z1187,(R u48 Z2029 48),Z3335⟩,⟨Z609,(R u94 (R u85 Z1478 85) 94),(R u37 Z2291 37),Z3572⟩,⟨Z804,Z1723,(R Z2562 u58 58),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,Z1760,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z261,Z3983,Z261,Z261⟩,(R u21 Z1049 21),(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z496,(R Z4145 u124 124),Z496,Z496⟩,(R u120 Z1227 120),(R u121 Z2109 121),Z3432⟩,⟨Z660,(R u94 Z1547 94),(R u48 Z2345 48),Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,Z929,Z1796,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z332,Z4032,Z332,Z332⟩,(R u94 (R u85 Z1104 85) 94),(R u101 Z1935 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z544,Z1288,(R Z2168 u122 122),Z3465⟩,⟨(R Z746 u11 11),Z1584,(R u48 Z2387 48),Z3691⟩⟩,⟨⟨⟨Z148,Z3906,Z148,Z148⟩,Z969,(R Z1839 u44 44),(R u120 Z2794 120)⟩,⟨⟨Z406,Z4057,Z406,Z406⟩,(R u21 Z1144 21),(R u101 Z1986 101),(R u64 (R u48 Z3280 48) 64)⟩,⟨Z565,(R (R Z1367 u11 11) u59 59),(R Z2222 u123 123),Z3524⟩,⟨Z782,(R u94 Z1635 94),(R u64 (R u48 Z2449 48) 64),Z3745⟩⟩,⟨⟨⟨Z176,Z3946,Z176,Z176⟩,Z1001,(R u37 Z1873 37),(R u120 Z2888 120)⟩,⟨⟨Z470,Z4091,Z470,Z470⟩,Z1199,(R u120 Z2049 120),Z3347⟩,⟨(R Z615 u92 92),(R u94 Z1527 94),(R u101 Z2310 101),Z3579⟩,⟨Z809,Z1728,Z2574,Z3780⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
