import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2689654 : Store4 := (node (node (node (node (node (lf 57349) (lf 12684992677) (lf 12396716465226540220432) (lf 1007707)) (node (lf 11745239183) (lf 12148170899) (lf 8255168603) (lf 3178785)) (node (lf 118209782161559) (lf 9224227824150620029082) (lf 59380406698052) (lf 3244399)) (node (lf 29139809902597) (lf 125908377247941) (lf 7584211047) (lf 136352327729216))) (node (node (lf 10000343173) (lf 12819243183) (lf 14430150867) (lf 8255299679)) (node (lf 1812127763) (lf 30239992635415) (lf 16980386005) (lf 3260715)) (node (lf 17593863929864) (lf 139100906021045) (lf 60480052543526) (lf 131951059927056)) (node (lf 30239724216359) (lf 647245) (lf 62129856716849) (lf 138552693194836))) (node (node (lf 11208302727) (lf 26941055115281) (lf 1761367) (lf 141303419248833)) (node (lf 46732801122309) (lf 12953510041) (lf 6376087639) (lf 3195205)) (node (lf 846764701211852940) (lf 4362592303) (lf 128108608659625) (lf 100066832859176)) (node (lf 819750800968704134) (lf 1679557) (lf 9445818463007429755056) (lf 136355548954736))) (node (node (lf 9740061028098481635332) (lf 132504104607917) (lf 9076798002144061472918) (lf 3178761)) (node (lf 117110136283269) (lf 1116998272919437480) (lf 53332622835744) (lf 3244369)) (node (lf 1319057) (lf 35738289143856) (lf 62129722466349) (lf 105565330604086)) (node (lf 483375) (lf 16040730831) (lf 1859763) (lf 483375)))) (node (node (node (lf 1106053) (lf 15906218125) (lf 132506252353741) (lf 16846119099)) (node (lf 1771031555610981269512) (lf 1482805) (lf 2056411) (lf 3178789)) (node (lf 12282159239) (lf 68723570860085) (lf 128108474179749) (lf 3252619)) (node (lf 10773348923201055662084) (lf 125358017388676) (lf 7449927759) (lf 1835104))) (node (node (lf 13221601413) (lf 11745419407) (lf 14430134419) (lf 8188182622)) (node (lf 12013707411) (lf 30239925518358) (lf 2072801) (lf 3211569)) (node (lf 14563877001) (lf 12953559213) (lf 128108608413863) (lf 100065759117336)) (node (lf 56627600613383) (lf 1695949) (lf 62129789599792) (lf 131955757547606))) (node (node (lf 11208417415) (lf 62126769446953) (lf 47834259308566) (lf 1157563658807279808)) (node (lf 10268876947) (lf 16711606425) (lf 15101321435) (lf 3211591)) (node (lf 999903581619568790) (lf 12953575611) (lf 136905372803301) (lf 123156577386536)) (node (lf 22542605918217) (lf 15906480269) (lf 811091) (lf 22542605918217))) (node (node (lf 84122371432581) (lf 132503030800529) (lf 119311441764505) (lf 3293455)) (node (lf 30238247673863) (lf 1531963) (lf 17248821465) (lf 3277139)) (node (lf 12953329817) (lf 12953575601) (lf 13429788193594314162220) (lf 123157516910646)) (node (lf 1532079) (lf 13893165199) (lf 16712130775) (lf 1532079)))) (node (node (node (lf 1089541) (lf 4228259887) (lf 1008921229322190992) (lf 68727664902204)) (node (lf 7674566190327676371080) (lf 29140413874196) (lf 14698569883) (lf 3326245)) (node (lf 1253401) (lf 68723570810925) (lf 1062975421309026468) (lf 92368640737296)) (node (lf 99517145063557) (lf 1468220762757849094) (lf 132507192058031) (lf 2031736))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 5704925252) (lf 141304224751857)) (node (lf 7748434236364146507923) (lf 12819292311) (lf 2072781) (lf 3178813)) (node (lf 1269907) (lf 139100905971885) (lf 9076870068535266394310) (lf 117657945423896)) (node (lf 10847144907794660253702) (lf 1679437) (lf 141303419347153) (lf 126458870415456))) (node (node (lf 1122313) (lf 91882494649641645491191824) (lf 119311441649815) (lf 3195139)) (node (lf 10268876933) (lf 12148088985) (lf 14967070935) (lf 3162443)) (node (lf 1318945) (lf 12819292335) (lf 1117024664621465768) (lf 105565196386356)) (node (lf 22542538801160) (lf 7449747535) (lf 2056439) (lf 22542538801160))) (node (node (lf 756688309476966532) (lf 3691421747) (lf 136904298930389) (lf 3211543)) (node (lf 47832446984199) (lf 4228341811) (lf 6913040483) (lf 3228003)) (node (lf 15101075617) (lf 17248559265) (lf 132507057823917) (lf 138550679928886)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 16577650871) (lf 4094042157)))) (node (node (node (lf 2483134469) (lf 7449468967) (lf 5704933395) (lf 16980599021)) (node (lf 7674638256168252833928) (lf 12148056213) (lf 1843419) (lf 3326247)) (node (lf 18143619751945) (lf 11658900736126696718380) (lf 61029808365607) (lf 116557896908816)) (node (lf 125906229502117) (lf 127007486173319) (lf 131407076245678) (lf 125358553464916))) (node (node (lf 2617434119) (lf 26941189333009) (lf 119311307530437) (lf 141304224686273)) (node (lf 46732801122323) (lf 12282405033) (lf 6510338139) (lf 3309887)) (node (lf 1269909) (lf 35738356244535) (lf 9076870068535266164902) (lf 131951596797976)) (node (lf 127004935774343) (lf 5167947789) (lf 9445818464107210014896) (lf 138553766936676))) (node (node (lf 22541666164741) (lf 132504104607919) (lf 9076798002144061571270) (lf 3293443)) (node (lf 117110136316053) (lf 16711688361) (lf 53332689952801) (lf 3293515)) (node (lf 53330676293649) (lf 35738356260897) (lf 62129722662989) (lf 125356405981236)) (node (lf 11879653543) (lf 7449862223) (lf 2056419) (lf 11879653543))) (node (node (lf 13758505101) (lf 3691405331) (lf 1117012018962530456) (lf 3326231)) (node (lf 10268893331) (lf 12819325083) (lf 59930162520133) (lf 3195245)) (node (lf 123708011454609) (lf 46734412128261) (lf 130307497500845) (lf 123158187999296)) (node (lf 7315365933) (lf 62128917192781) (lf 2056315) (lf 7315365933))))) (node (node (node (node (lf 155653) (lf 11611185293) (lf 132506252353743) (lf 1007675)) (node (lf 13892722831) (lf 12550856883) (lf 549490837693284378) (lf 3244321)) (node (lf 12282159251) (lf 1548349) (lf 59380406698020) (lf 3285391)) (node (lf 55528894308389) (lf 125907840311429) (lf 62129856897071) (lf 138551351017536))) (node (node (lf 11074084997) (lf 11879702671) (lf 14698586323) (lf 8255299647)) (node (lf 3422740499) (lf 34638307581975) (lf 1843413) (lf 3309867)) (node (lf 10805780631) (lf 16980091067) (lf 56631426072614) (lf 138548129792016)) (node (lf 56628003282983) (lf 745549) (lf 62129789829200) (lf 123159664394326))) (node (node (lf 13355786375) (lf 62125695672361) (lf 52232641372183) (lf 1157563659344281824)) (node (lf 10182836929063844724740) (lf 16711688375) (lf 6376054863) (lf 3227973)) (node (lf 10805764239) (lf 4228341815) (lf 136905372803303) (lf 105564391079976)) (node (lf 1035923583082487942) (lf 15906480325) (lf 1007715) (lf 138554572243056))) (node (node (lf 84122371432583) (lf 132503030833297) (lf 9076798001593970114710) (lf 3326217)) (node (lf 1237015) (lf 1116992775226982552) (lf 6510215200) (lf 3293521)) (node (lf 1581217) (lf 35738289143840) (lf 68726792429645) (lf 1490998)) (node (lf 163831125229612) (lf 14027448463) (lf 1728691) (lf 163831125229612)))) (node (node (node (lf 1204357) (lf 8707709976289488437388) (lf 132505178579089) (lf 138555311210682)) (node (lf 2951695233922430500872) (lf 33538661720085) (lf 1794203) (lf 3195173)) (node (lf 14429642887) (lf 35738221977645) (lf 1062977070778040516) (lf 3187075)) (node (lf 10773348927599370608644) (lf 1630279) (lf 7449927727) (lf 1867876))) (node (node (lf 11074183301) (lf 16040452263) (lf 14698569875) (lf 8188182590)) (node (lf 12013723795) (lf 34088551759894) (lf 16980287693) (lf 3309873)) (node (lf 7969714099905612644488) (lf 139101174472877) (lf 131407143526599) (lf 105563317338136)) (node (lf 30239724199943) (lf 1794253) (lf 62129655382064) (lf 136353804124246))) (node (node (lf 13355901063) (lf 62125695639569) (lf 51682885550102) (lf 1157561459784024256)) (node (lf 12147925139) (lf 12953493673) (lf 123710025162959) (lf 3227975)) (node (lf 999903581619568782) (lf 12953575607) (lf 132506789388457) (lf 126455112319016)) (node (lf 26940786663433) (lf 1695823) (lf 811059) (lf 26940786663433))) (node (node (lf 92918464454789) (lf 132504104607889) (lf 136904298930391) (lf 3178773)) (node (lf 47830433718279) (lf 4228358203) (lf 15101272225) (lf 3211615)) (node (lf 15100813465) (lf 12953559217) (lf 13429788191944442740780) (lf 125356540198966)) (node (lf 12483674284) (lf 16040845519) (lf 16712130743) (lf 12483674284)))) (node (node (node (lf 1409359877) (lf 7449485359) (lf 1728595) (lf 8389607484)) (node (lf 7674638247921714299016) (lf 32988905898004) (lf 16846119067) (lf 3211559)) (node (lf 18143619768341) (lf 11658630518499585720364) (lf 1062977070777794724) (lf 100065222246416)) (node (lf 125906229469349) (lf 1468229558850871302) (lf 132507191861423) (lf 2064508))) (node (node (lf 1543577607) (lf 8781505959783715618958) (lf 5704925204) (lf 141304224751841)) (node (lf 1220629) (lf 12282290327) (lf 1135030266031145164) (lf 3244349)) (node (lf 1532059) (lf 16980091061) (lf 9076870068535266394278) (lf 123155503644696)) (node (lf 10847144912193109417990) (lf 5436448837) (lf 141303419347121) (lf 131956428636256))) (node (node (lf 13745036271623) (lf 97318524493969) (lf 122609976631495) (lf 3227907)) (node (lf 12147957909) (lf 16711590057) (lf 14967038159) (lf 3195211)) (node (lf 35736342700049) (lf 864796144299327662) (lf 1117024664621449384) (lf 1474612)) (node (lf 26391030841352) (lf 6375989319) (lf 2023651) (lf 26391030841352))) (node (node (lf 1207006484530044932) (lf 3959857203) (lf 136903762026649) (lf 3227927)) (node (lf 10256632912558071889926) (lf 3959840795) (lf 194620404039779) (lf 3309923)) (node (lf 10805780625) (lf 9445602264933595480224) (lf 139104396091565) (lf 1572928)) (node (lf 7315267629) (lf 1712209) (lf 2039929) (lf 7315267629)))) (node (node (node (lf 2483200005) (lf 4228243471) (lf 6107619411) (lf 139105067180221)) (node (lf 1543675923) (lf 846776247694688404) (lf 1794261) (lf 3162411)) (node (lf 17593863946260) (lf 12953559227) (lf 56631493189671) (lf 123154966773776)) (node (lf 125906229436549) (lf 127008023044231) (lf 1974385) (lf 126458065109076))) (node (node (lf 4764917767) (lf 62125695688745) (lf 14564368581) (lf 141303956250849)) (node (lf 29138736029701) (lf 12282405017) (lf 53332690001999) (lf 3326271)) (node (lf 12684845197) (lf 4362592315) (lf 9076870067985174806694) (lf 136349643374616)) (node (lf 127005875364007) (lf 14027432133) (lf 8892402629997261095088) (lf 131956831289446))) (node (node (lf 22541666230281) (lf 132503030849681) (lf 8191327264458147414166) (lf 3318163)) (node (lf 12147925125) (lf 16711688345) (lf 6510329936) (lf 3342667)) (node (lf 1297089471455625232) (lf 35738356162593) (lf 62129722662957) (lf 126455917625396)) (node (lf 11342766217) (lf 7449731087) (lf 2056403) (lf 11342766217))) (node (node (lf 918828891648401540) (lf 11289668611578937106450) (lf 1117015867454570648) (lf 3244315)) (node (lf 118207768879251) (lf 16845889723) (lf 59930162520101) (lf 3309933)) (node (lf 1351717) (lf 55531042021381) (lf 1135039063399170220) (lf 125357211287616)) (node (lf 11879686309) (lf 53331750395921) (lf 1024123) (lf 11879686309))))) (node (node (node (node (lf 155655) (lf 15906218149) (lf 123709085573265) (lf 16980599003)) (node (lf 11745222791) (lf 12282388627) (lf 1827035) (lf 3277089)) (node (lf 14429642899) (lf 35738222026805) (lf 55531914428452) (lf 3309935)) (node (lf 55528088969221) (lf 125908377182341) (lf 7584211023) (lf 1736788))) (node (node (lf 13221568645) (lf 16040468655) (lf 14295916691) (lf 8255168575)) (node (lf 5570224147) (lf 34088551858214) (lf 16980385997) (lf 3326251)) (node (lf 14563877015) (lf 12953559221) (lf 60480052314150) (lf 92369177608216)) (node (lf 30239321546759) (lf 745551) (lf 62129789829168) (lf 125358687682646))) (node (node (lf 11208351879) (lf 62126769446957) (lf 51682885648454) (lf 1157563659344281792)) (node (lf 10182981044251920580612) (lf 12282306713) (lf 12913153249393756520526) (lf 3293509)) (node (lf 855771900466610318) (lf 4228309039) (lf 132506789404841) (lf 1376296)) (node (lf 1384489) (lf 13758931085) (lf 1007699) (lf 1384489))) (node (node (lf 92918464454791) (lf 106114751733905) (lf 123709622509781) (lf 3178765)) (node (lf 30238247673875) (lf 1116998272919339160) (lf 15101321433) (lf 3342673)) (node (lf 1843361) (lf 35738289045536) (lf 68726792429613) (lf 116560447045686)) (node (lf 1433773) (lf 14966972615) (lf 1126035161941164210) (lf 1433773)))) (node (node (node (lf 1204359) (lf 1433647) (lf 132506252353681) (lf 2072701)) (node (lf 97316511015053) (lf 32988906012708) (lf 16846151899) (lf 3227941)) (node (lf 14429905047) (lf 68723839311925) (lf 1062977070778040484) (lf 3219847)) (node (lf 95119098552453) (lf 56630687948871) (lf 13503521126143398363182) (lf 1884262))) (node (node (lf 13221666949) (lf 12819226767) (lf 981902380739747986) (lf 8188051518)) (node (lf 12013756563) (lf 12282388647) (lf 1745101) (lf 3326257)) (node (lf 155035032051730) (lf 16980123837) (lf 127008828350631) (lf 1245208)) (node (lf 56628540203047) (lf 1794255) (lf 141303419363565) (lf 138552827412566))) (node (node (lf 13356032135) (lf 62126769446929) (lf 119311441748167) (lf 3162371)) (node (lf 14295408787) (lf 12953493657) (lf 15101321431) (lf 3293511)) (node (lf 999903581619536014) (lf 12953575599) (lf 136904835899561) (lf 138549740404776)) (node (lf 26940786647049) (lf 5436465223) (lf 679987) (lf 26940786647049))) (node (node (lf 92919001325701) (lf 8855301943827497320616) (lf 123709622509721) (lf 3227925)) (node (lf 47832447000599) (lf 4094124083) (lf 9445746397715736690848) (lf 3293535)) (node (lf 12953329809) (lf 17248559293) (lf 139104396091621) (lf 131953610063926)) (node (lf 1417261) (lf 14966972559) (lf 16577781975) (lf 1417261)))) (node (node (node (lf 2483101701) (lf 4228243495) (lf 5839167571) (lf 8389492796)) (node (lf 7674638256168252850316) (lf 12148170917) (lf 15101288661) (lf 3227943)) (node (lf 13745439023113) (lf 11658900736126696767532) (lf 1892455) (lf 105562780467216)) (node (lf 125905424130181) (lf 127008023109831) (lf 131407143362735) (lf 117661971955796))) (node (node (lf 2617319431) (lf 1450033) (lf 46734747664404) (lf 141304224751809)) (node (lf 29138736029715) (lf 9076653868811560468630) (lf 1826911) (lf 3326269)) (node (lf 1794203) (lf 16980091053) (lf 8781695141208057757862) (lf 125354526933016)) (node (lf 127005338443943) (lf 7315529805) (lf 141303419314385) (lf 138553498501216))) (node (node (lf 22541129293831) (lf 132503030849705) (lf 118211661586583) (lf 3252619)) (node (lf 14295441557) (lf 16711590041) (lf 1008928926708973774) (lf 3244363)) (node (lf 53328528744465) (lf 1581121) (lf 1941613) (lf 117659824472116)) (node (lf 26391030824968) (lf 7449731143) (lf 2023635) (lf 26391030824968))) (node (node (lf 9731940485) (lf 3557187603) (lf 136904298930329) (lf 3277079)) (node (lf 10256777027746147745798) (lf 4501284810151336230938) (lf 15504023779) (lf 3342691)) (node (lf 15100813465) (lf 1613893) (lf 139104127590605) (lf 116561118134336)) (node (lf 4094009381) (lf 62128917192783) (lf 17249018073) (lf 4094009381)))) (node (node (node (lf 4630683653) (lf 7449600047) (lf 5839151123) (lf 17249050861)) (node (lf 1812111379) (lf 1499191) (lf 2072795) (lf 3195179)) (node (lf 13745371906056) (lf 139101174472891) (lf 61029808136231) (lf 125353990062096)) (node (lf 810742502202318980) (lf 117661570228358) (lf 62129856946257) (lf 131955623329876))) (node (node (lf 4765048839) (lf 62126769446959) (lf 119311307415701) (lf 141303956250817)) (node (lf 46730922074117) (lf 16711606453) (lf 6510338135) (lf 3350935)) (node (lf 1269901) (lf 35738356211759) (lf 132506789404901) (lf 138548666662936)) (node (lf 127005338427527) (lf 1712333) (lf 9445818464107209818288) (lf 136354877866086))) (node (node (lf 9739988966106397196292) (lf 97318390276241) (lf 9076798002144061571222) (lf 3326211)) (node (lf 14295408773) (lf 16711491737) (lf 53332622835744) (lf 3178833)) (node (lf 1297089473536073744) (lf 35738221944865) (lf 68727060930637) (lf 131953475846196)) (node (lf 8560081976655523119240) (lf 4058707078566841466894) (lf 2056371) (lf 8560081976655523119240))) (node (node (lf 1216014783430647814) (lf 12282405043) (lf 1117015867454554264) (lf 3277083)) (node (lf 14429659287) (lf 12550824091) (lf 55531981545509) (lf 3342701)) (node (lf 29140078370853) (lf 1459212463857246212) (lf 1135037413527748780) (lf 126456722931776)) (node (lf 12685025453) (lf 62128917192721) (lf 8389615707) (lf 12685025453))))) (node (node (node (node (lf 141838207991812) (lf 15906349229) (lf 132505178595473) (lf 16980598971)) (node (lf 44533509398537) (lf 837769598330101906) (lf 1794259) (lf 3293473)) (node (lf 118209782145171) (lf 68723839311931) (lf 59380406452260) (lf 3342703)) (node (lf 55528894275589) (lf 116561924366468) (lf 7584210991) (lf 1753174))) (node (node (lf 11074117765) (lf 12819226791) (lf 14698602707) (lf 7449862207)) (node (lf 10134659219) (lf 34088551858198) (lf 1843405) (lf 3178801)) (node (lf 14563942553) (lf 139101174472885) (lf 131407277777063) (lf 98966247473176)) (node (lf 56628540153895) (lf 181425459019852) (lf 508967238280806448) (lf 126458199326806))) (node (node (lf 13355835527) (lf 35737416572945) (lf 51682885648406) (lf 1157563659344150720)) (node (lf 10182981059645083369476) (lf 16711606441) (lf 123710025195735) (lf 3342661)) (node (lf 999887088542466190) (lf 11732417495893935570990) (lf 136904835915945) (lf 117659019165736)) (node (lf 26940786663461) (lf 1941709) (lf 1007667) (lf 26940786663461))) (node (node (lf 92919001325703) (lf 132504104607913) (lf 136903762043093) (lf 3211535)) (node (lf 47830433718291) (lf 1116998272785121432) (lf 15101272273) (lf 3227987)) (node (lf 10805780625) (lf 35738154827808) (lf 13429734148748914294828) (lf 117659958689846)) (node (lf 1532077) (lf 16040714439) (lf 16712130791) (lf 1532077)))) (node (node (node (lf 9798992004) (lf 3288719399) (lf 1080987069898670284) (lf 8389607532)) (node (lf 6493974569610265067656) (lf 32988906012692) (lf 14967070875) (lf 3309861)) (node (lf 118209782145159) (lf 68723839311917) (lf 1044961022799544484) (lf 83572547584016)) (node (lf 125905692598437) (lf 56630687883271) (lf 132507192058063) (lf 1966192))) (node (node (lf 13221798021) (lf 16040583343) (lf 1744981) (lf 7382745150)) (node (lf 14161240211) (lf 12819292327) (lf 2072789) (lf 3309875)) (node (lf 155037179535378) (lf 12685058221) (lf 131407143297191) (lf 116558433779736)) (node (lf 56628540137479) (lf 14631420108) (lf 132507192107185) (lf 125359358771296))) (node (node (lf 7305658333200028598407) (lf 91882494582086001678942224) (lf 122610110881991) (lf 3187075)) (node (lf 117110136283283) (lf 16711688373) (lf 15101321423) (lf 3342663)) (node (lf 999903581216882830) (lf 12819325111) (lf 136905372803241) (lf 100067638165556)) (node (lf 26391030841380) (lf 6376005711) (lf 67076786634802) (lf 26391030841380))) (node (node (lf 92919001391241) (lf 1466419) (lf 136903762043033) (lf 3277077)) (node (lf 47832446984211) (lf 8254890043) (lf 1859683) (lf 3318163)) (node (lf 15100813457) (lf 17248559281) (lf 132507057823949) (lf 136351656640566)) (node (lf 3288703013) (lf 16040714383) (lf 16577781943) (lf 3288703013)))) (node (node (node (lf 4630585349) (lf 3154436111) (lf 6107603027) (lf 141304224768237)) (node (lf 7674638256168252850312) (lf 12685058213) (lf 16980386011) (lf 3309863)) (node (lf 18143619768329) (lf 11658900734477227950124) (lf 61029808365639) (lf 1179664)) (node (lf 99517413499013) (lf 118211393151111) (lf 131957436039342) (lf 123159530176596))) (node (node (lf 4764803079) (lf 35737416622121) (lf 5704810516) (lf 141304224686305)) (node (lf 46730922074131) (lf 12953510069) (lf 53332690034775) (lf 3211583)) (node (lf 12550627475) (lf 1564735) (lf 9076843046387410583718) (lf 126454038577176)) (node (lf 127005875314855) (lf 7315497029) (lf 9445818464107210014928) (lf 126459138850916))) (node (node (lf 22541666164743) (lf 106114751783057) (lf 122609976533143) (lf 3260675)) (node (lf 99516071190661) (lf 12953395353) (lf 1843297) (lf 3260747)) (node (lf 53330676293657) (lf 35738356260913) (lf 68727060930661) (lf 123157382692916)) (node (lf 11342766245) (lf 5302181903) (lf 2023603) (lf 11342766245))) (node (node (lf 11611021453) (lf 3959873587) (lf 1008925627905638552) (lf 3293463)) (node (lf 10256777044238822162438) (lf 16845873339) (lf 1876069) (lf 3178861)) (node (lf 15101075617) (lf 55531042086981) (lf 139104127590573) (lf 117660629778496)) (node (lf 7315234853) (lf 53331750412305) (lf 1153058410315186392) (lf 7315234853)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 12470404365078758055954) (lf 1153060609606910140)) (node (lf 5570207763) (lf 34638307680295) (lf 15101239501) (lf 3244331)) (node (lf 17593863946248) (lf 12685107381) (lf 60480052543558) (lf 126453501706256)) (node (lf 1368103) (lf 126457663250566) (lf 62129856946225) (lf 136353669906516))) (node (node (lf 10134560903) (lf 35737416605737) (lf 972894631594852500) (lf 141303956119745)) (node (lf 46732801155093) (lf 12953510057) (lf 6510338127) (lf 3178821)) (node (lf 1548443) (lf 4362592311) (lf 136904835916005) (lf 98967321215016)) (node (lf 127005875298439) (lf 15906513101) (lf 9445818464106941382832) (lf 138553901154406))) (node (node (lf 9740061023700435124228) (lf 106114751766673) (lf 9076770979996205891734) (lf 3350935)) (node (lf 14295670933) (lf 864791196094234776) (lf 6510329888) (lf 3211601)) (node (lf 1319065) (lf 292768064666468384) (lf 68727060930605) (lf 138550545711156)) (node (lf 385069) (lf 14027448519) (lf 1859795) (lf 385069))) (node (node (lf 9731956871) (lf 12550840499) (lf 6376087635) (lf 3326235)) (node (lf 118207768879239) (lf 16845856923) (lf 59930162274341) (lf 3211631)) (node (lf 55528357437477) (lf 1459221259950268420) (lf 1957999) (lf 131954281152576)) (node (lf 15906250925) (lf 12396644407632502292496) (lf 8389615675) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18e0318069001d 0x18b2034c0bf0235 0x105422347c58bf6 0x80410181408f8f) (w 0x183c2e284308f93 0x1f362e2862c8f97 0x9c43e7c0bf051d 0x15c02c80068fa3)) (q (w 0xd140d082a48fa7 0x1a2434f818903c6 0x1934329864f0caa 0x3b408d47d5800e) (w 0x1f662c0862a8faf 0x18b43edc5c7054d 0x133c26483ae8fbb 0x1f7e2e684468993))) (q (q (w 0xa9a066c0cd001d 0x105421947e184e2 0x11742f6839e8fc7 0x175423047e588b6) (w 0xb743a1445b88b6 0xb343a144618f02 0xd340f545d585a2 0x11d43c447e78692)) (q (w 0x118223ac72d0f22 0x1c34369446185b6 0x1e2423687868fd3 0x1fb62fd86288fd7) (w 0x18a23f7c0130521 0x1fce22287f18b8a 0x175439282cb0e55 0x1fd620a84348bab)))) (q (q (q (w 0x18b23fbc5fb0c55 0x1fee2fd87f9867e 0x3d23fec15f0289 0x9c414847ff8ce2) (w 0x86c10b82a49003 0x200e19f8364842f 0x1d4a402c15f028d 0x196c33b480781b2)) (q (w 0x19de2ee861e8cb7 0xe9c35186ef0db1 0xf6c3f9480983c6 0x197c35243d787ae) (w 0x181c0f543db83c6 0x19ce38486728d4b 0xeba3f9c5810c5d 0x203624d880b895a))) (q (q (w 0x7aa33cc65f0cf1 0x11bc3c3480f83f6 0x117a409c7911023 0x133422d48158bc6) (w 0x2066300862c902f 0xeba40dc5c70c59 0x173421a481d893a 0x1a8e35181e2903f)) (q (w 0x111a410c3c1075d 0xe543c348238f9a 0x7040f48286904b 0xaaa413c2d9059e) (w 0x60c1494829867e 0x20b619f83629057 0xd92417c271051d 0x20b2418c33f0492))))) (q (q (q (q (w 0x17ec3094833861a 0x20de2fd8610906b 0x7a441cc48d0c15 0x1c9c15e87289077) (w 0xb2416a874e8e4f 0xcfc15247278e4e 0xf9424784d48e9f 0x1792247c14d028a)) (q (w 0x12f422244d58c12 0x20fe2e6828e907b 0x16341d387e90dfd 0x1d3c2e387f89083) (w 0x1c243294843897a 0x143c102857a908b 0x211436a48478a16 0x211a422c3a7000e))) (q (q (w 0x9c41464849870a 0x213638486d49097 0xa92427c5750a19 0xcd40f5485184e2) (w 0x12c440e43238646 0x21560c1850490a7 0x5340a382f906a5 0x197632f865c86a7)) (q (w 0x140232fc2810161 0x3a42bc4310b92 0x1c9a42cc0db0196 0x179242dc29d061a) (w 0x124c305485d8506 0x60c0e7485f8bca 0x218e20a844490c3 0x2196219809d0259)))) (q (q (q (w 0x2142433c5fb0c1d 0x18142f24869867e 0x21b62e6843090d7 0x21be3b585570ed9) (w 0x7fe2df81ff0b6d 0x702438c4670bed 0xd9a439c21f03b2 0x3b42254875861a)) (q (w 0xe2c25e876310ef 0x21ee25e887690f3 0x1d8a43cc2c310f1 0x67c3b9887d9086) (w 0xd9c124874490ff 0x1842440c753061a 0x55c44048838abe 0x4cc0a748818ee6))) (q (q (w 0xf7c1f281ff03d6 0x7fe3bf839d07d2 0x1e3c2df823506cd 0xe74297852907be) (w 0x55c0268753061a 0xacc15e888103fe 0x13443f81bb055e 0x14a4297878710f2)) (q (w 0x21f443b876083ff 0x7fc0db82d9097a 0x7fe0cf838b0f0e 0x179c0ff88710f09) (w 0x13820ffc72d0a52 0x16e43ae487787fa 0x76443385550aae 0x766297852905a6)))))) (q (q (q (q (q (w 0x1d7628685550c1d 0x14a43ac85fb03ae 0x1dca0ecc1d90a5a 0xb4c0ec819f10d2) (w 0x6de0db876305b2 0x19540ecc69f03c5 0x1a34fc0070ca6 0x10ca3acc6550ca6)) (q (w 0x21f614888798b9a 0x2206113821f06e5 0x1cb4442c0bf10f9 0x1e2a444c1ff110f) (w 0x22240bd81830eba 0x1d142fd852d0a52 0x124c0584889836e 0x1794007860b1117))) (q (q (w 0x7a414a82990336 0x182c249814e911b 0x67400588270bca 0x8a4113888d05be) (w 0x18340e081e503d2 0x16fc1df857c829f 0x79c30548278b72 0x17940ce83ab111b)) (q (w 0xbc15682bd070e 0x1554286850b029e 0x53e30685fb0c1e 0x11da447c1330291) (w 0x1e3a448c42f09ae 0x209c449c78b0aae 0xaf40e081e5043e 0x1340db88890ea6)))) (q (q (q (w 0x2226294852f0c1a 0x1e3c44ac1571061 0x183a44bc7730ec6 0x47a444c5fb1112) (w 0x11340a7489980b6 0x2224448844f08a2 0x7fc21781b70bee 0x14b4294804d0bce)) (q (w 0x6de1dd8386829f 0x6720ffc42709a9 0xc34309444d805e 0x1c1a228c753089f) (w 0x1d3c3b1488987b6 0x1c3432848918b9a 0x12fc2c680070dfe 0xaac3fc862b01d2))) (q (q (w 0x2dc05e8763067e 0x70410688910866 0x67c28a8451057a 0x166c39685fb009a) (w 0x135c30683550c92 0xb4c3a94451829e 0x17ec22784511123 0x226e1db860e88a3)) (q (w 0x18aa44ec0b3086d 0x2fc400489f866e 0x228e1bd878a9143 0x183a452c63d0ee5) (w 0x18f43c788a78aae 0x22a60a785fb0ee6 0x1e2a455c2c30ee5 0x211a454c4511152))))) (q (q (q (q (w 0x674017850b078e 0x18f416181c103ca 0x1d743b981d70c1a 0x14a402688a90bf6) (w 0x75e228814f0a5a 0x702454c3c3070d 0x171c14748ad857a 0x113e227830d017e)) (q (w 0x22be21985c50c1d 0xe9a458c5c70c1d 0xb3c32446d58daa 0x135c22881d7114a) (w 0x7aa0a7c14f0c1a 0x184a0ebc32f063e 0x22ce21884518b8a 0xe1a45ac02f070d))) (q (q (w 0x22e601788b78782 0x218245dc39510a5 0x207c14848bd8492 0x23060b0808e917f) (w 0xa1a461c0bf0521 0x1dc10540ad815a 0x231e1fe8716918b 0x1f4a464c26f0535)) (q (w 0x1432329c6550ca6 0x206c3a746558aee 0x193c32680068fa7 0x53c45d87928c9b) (w 0x10541c5883c829f 0x22ee074811e8c9f 0xeba465c6b7068d 0x193c3c348cd826a)))) (q (q (q (w 0x2ec090414f829e 0x233e23387868c9f 0x9c415448d18f0a 0x53e0a7878491a7) (w 0x1dca46ac4bd0f0d 0x12bc0a748d78c6a 0x1d8c421878691b3 0x23761ca880c91b7)) (q (w 0x1e1a46fc3850a1d 0x21fe0dd82cf10fe 0x21fa470c5cd0891 0xbc007487f91ba) (w 0xb4c43f88ac91c7 0x117243fc14f009a 0x23740a748ad896a 0x2094026839c829f))) (q (q (w 0xe2c396814f10f6 0x1dc04a414f8ec6 0xa3c2e3861291cb 0x53e161814e91cf) (w 0x1dca474c2630129 0x23643c9414f829e 0x23ae25e874691b3 0x2364476c30d1069)) (q (w 0x109414285e491b3 0x21fc46c875291df 0x210c3a8414f829e 0x21fe438839c8ea3) (w 0x1d4a46cc555106d 0x23ce0a788f185aa 0xb5416d87510ea9 0x10b42f247278e4e))))))) (q (q (q (q (q (q (w 0x1d56164814e8ea3 0xa242f280ad0289 0x1dcc3fc876291eb 0x1fe625a88f50bf2) (w 0x213c47ac44d0a15 0xe1c287484f8aea 0x1794143800b033a 0x23de42783af0c0a)) (q (w 0x7a422984570ff1 0x1340e082270452 0x23dc21383ae8ff3 0x3f43f2484f909e) (w 0x1f9422a814c8fcb 0x70411482270ff2 0x11bc16e82db009a 0x14b42f3839502be))) (q (q (w 0x11563aa88f3029e 0x11543aa819f11b5 0x49c092814c8fcb 0x70411388d70bee) (w 0xe741f483e5038a 0x17cc3f28461009a 0x1d540a785290bce 0x532092c79308aa)) (q (w 0x704114822702be 0x1ff2093c04d05ba 0x114c41d85e5015a 0x7a41148227024e) (w 0x183402682dd0382 0xf941ce44538512 0x134229812708c3 0x114e444858c824f)))) (q (q (q (w 0x14b42f382c9024d 0x1172093c125029e 0x12f422547558842 0x1dda3f2c0e30716) (w 0x67c3f2876710d2 0x53c16482db11ba 0x182c3a847e5824e 0x3e40a58287026a)) (q (w 0x7a4114822701fa 0xb2416e81230382 0x179207cc2890c1a 0x3e2091c2ff05fa) (w 0x14b402685e70fca 0x3e60938125029e 0x3e4026845708c1 0xc4430840f9824e))) (q (q (w 0x1fa437541258abe 0x67c3934127874e 0x115407c814f0222 0xc6c19481ea81f3) (w 0x5241f488cc829f 0x1432143c4c9029a 0x108421f42ff8786 0xa442e585028637)) (q (w 0x115e1ca847688ab 0x118622485c90a3d 0x14da264c5810c51 0x14b62f3853f09ea) (w 0x1162375c4cb08b1 0x117a393c427098e 0x1d462f881070852 0x183a3f2c107001d))))) (q (q (q (q (w 0x1fe628087e98b86 0x1b023fec05b0e2d 0x165a360c6df0e1a 0x1724291483b87ce) (w 0x235e27a8532919b 0x147a46dc5810b49 0x133427648dd8b86 0x100c26584ec91e7)) (q (w 0x23de2ab86108807 0xc02466c8cd0891 0x11943aa48f98266 0x23ee2b6861e8eab) (w 0x14da407c221101d 0x36421f48fd8086 0x197400340d98842 0x23fe040814c8cbb))) (q (q (w 0x1792480c4f10a41 0x13c4291490385ee 0x15542fc861e920b 0x24260fd826c920f) (w 0x242e3c7824b0e2d 0xc76195831d03d5 0x14c2195c3750061 0x2134361490d89ea)) (q (w 0x1574426c37f074e 0x1764288490f8aae 0x21c62f488709223 0x362056c2fd0159) (w 0x59414340d988d2 0xa1e26183d682cb 0x1a17ec659000d 0x195c00343d78ca2)))) (q (q (q (w 0x194634d81e2800f 0x78a32bc69d03c5 0x1abc13d41e38d42 0x196636883a684f7) (w 0xe9a34dc6d3074d 0x1b641d3469d8dae 0xe9e36d83a68d43 0x107a357c6e7083d)) (q (w 0x1bc4279441f8dd2 0x1b4e37a84f28da3 0x1942279c6f309e5 0x1c2c32c46518e16) (w 0x1a2e386868a8cb3 0xf5a36bc70d0df1 0x1c3432b43d78e1a 0x1a6e386869a8caf))) (q (q (w 0x1a32336c7090cd9 0x1c2434a468d8e12 0x1b0e38486c28d2b 0x1aba365c7090d95) (w 0x1c2436846af8e12 0x1e38180068da3 0x1a720f1c70303c5 0x1bbc334469d8e06)) (q (w 0x1a1e37786868cd3 0x1b32362c6ef0d89 0x1bbc37146cd8dde 0x1b6e37786ec8db3) (w 0x1a8217ec6ef05f9 0x1af435d46a18dde 0x1a4635e86908d77 0x1a6233fc6bd0cfd)))))) (q (q (q (q (q (w 0x1af433146998d7a 0x1ad635e86b48cc7 0x1152356c6bd0d59 0x9cc34f44558306) (w 0xa4c147818104ea 0x1b8e2f785368d7b 0x7cc373c3b71011 0xd92374c5030a0a)) (q (w 0x60c14646ed849a 0x18aa377c8f70b8e 0x9bc15346f18afe 0x884116808e8de7) (w 0x61435f837c8443 0x8b628185010cb2 0x140a37ac24906cd 0x105c42246f98fd2))) (q (q (w 0xfe427147038832 0x68c0d4869e8e13 0x97c12b81ea8347 0x1c2e072875884af) (w 0x13c42c081a70a41 0x73c0bf86a28e1b 0x1fa61a282a30686 0xe9a40cc4b91031)) (q (w 0xe9a489c3f507f2 0x13842d584bf0ab2 0xbf43f488191226 0x16402b80e50cba) (w 0x120a48ac1210236 0x136448989178c02 0x13ec31185ce9233 0x27c48c85ab0b52)))) (q (q (q (w 0xf6c35182fd013a 0xa6c13782a70686 0x5fc0c281a50342 0x44c0ea81d302f6) (w 0x47204ec0b30232 0x136a04fc1d30546 0x28409749198c4e 0x246e30086288143)) (q (w 0x247626c85a11226 0x1a8448fc5590b45 0x136c25f84b90c4e 0xd0c1ed86a3123a) (w 0x18b425f86e8923b 0x171c2e58277038e 0x247440c82a70556 0x1ba6121823b0226))) (q (q (w 0x18ba490c5db08bd 0xaaa491c4d90b42 0xeba0e5c11d0396 0x12e448d49258106) (w 0xe9a48dc5a11226 0x12fc25c8627123e 0xd0c1ed891b09c2 0x18ac30183da9237)) (q (w 0x168640c85a11226 0x23e248fc1a71201 0x249e30388f984fe 0x74a494c37304ae) (w 0x14ca495c11f0546 0x71c28184ef0aa6 0x1a7a496c1c5033e 0xa940c2892f84ee))))) (q (q (q (q (w 0x167c496493183a2 0x18aa496c59b0afe 0x24b2483c5a3120e 0x1e640d3879b0bda) (w 0x24c40e68502925b 0xa9407480e50b96 0x1e642cf892d0556 0x13820e6c2430476)) (q (w 0xc5a496c5a90c4e 0x10ca498c6510d62 0xfd41fc89338e06 0x24de48c85a8926b) (w 0x27c02c8057126a 0x2194241409d813a 0x19f448984170c02 0x24d233ec1e307b6))) (q (q (w 0x219602c80570232 0xbf431184f30b9d 0xa7c05b85a50e06 0x6c0fb81a7034a) (w 0x21940ea81d3013e 0x13641fa83f90cfa 0x24dc14fc343068a 0x2dc34f4623813a)) (q (w 0x27c0bf8185034a 0x2c204fc1d503a6 0xa0449bc429020a 0x1d8a49cc0cb0262) (w 0x1c4a49dc2b70c46 0x12e448b493d84ae 0x1d6433d86d5025a 0x2f405b80570e06)))) (q (q (q (w 0xd0c1a28915013e 0x4b649683f907ea 0x245603a8939001d 0x245e04c809700fe) (w 0xff41f9812d0e3a 0xdbc4958051125a 0x4b40b6871c927f 0x24fe49683fd127e)) (q (w 0x15c07282fd0fd1 0x1fa6495811b00b2 0x19d249fc93b127d 0x250e07b8941800e) (w 0x74c05e80b70072 0x3a4a2c121023e 0x26404b807500fe 0xfcc49c894500a2))) (q (q (w 0xadc3894947925a 0x24b41fe89471293 0x24ec49f836f06e2 0x44c153436f8f0a) (w 0x171c49dc43306e3 0x24fe26c862d0f9a 0x2cc08986f30535 0x6142ac88448de7)) (q (w 0x1a8437d856a928f 0x15ac1db84368ad7 0x1bcc08e80e5128e 0x74c0bd81f7034a) (w 0xa9a2b5c60d03aa 0x15ac08b811910f2 0x24fc2d585a90b0a 0x1c0c21841179032)))))))) (q (q (q (q (q (q (q (w 0x61427f81a50ad7 0x24ca379c1d503a6 0x21e602c80570232 0x2f405b80e90cb9) (w 0x46a499c121023e 0x19724a3c0e5016e 0x251c499805900ae 0x253648984e29297)) (q (w 0x254640c894f9296 0x3944a9c279054d 0x45e08b895092ab 0x19f405e817f06fd) (w 0x10cc21885870d86 0x18bc36a81d50c06 0xfe4432862d0f9a 0x1b0e40c84d907ea))) (q (q (w 0x14097886d05e9 0xf6c0d983190c06 0xe9c33f86990d6a 0x7dc40c855909fe) (w 0x1ad615b876a8633 0xc660ea831903a5 0x161c35a855910f2 0x16ac2d485810b0a)) (q (w 0xd5430682890d86 0x197405b893490db 0x188427c85ce90f3 0x1ad427085ab0b52) (w 0x28c43c80a5086a 0x15c32e80b70236 0x20644a6894500b2 0xdbc310c11710da)))) (q (q (q (w 0x274096436f8f0a 0x4b615b8766813b 0x4b2436c7a5013a 0x1e141b7886d022e) (w 0x1b1c1bf8430825b 0x1644a5809d0e06 0xfe41fa892b00ae 0x24f204ec623125a)) (q (w 0x5541b982b7124e 0x12e426f436f82a2 0x1d6405b843290db 0x251402c80570e06) (w 0x21b41fc83f50daa 0x2741b7892d10f3 0x1e140968621066e 0x4b627e85ce813b))) (q (q (w 0x45a1b7c5cd054d 0x1c0c21a41178c46 0x16a42ac84ff0b0a 0x15c08c88650b56) (w 0x13f60e781d3002a 0xc6434c80570365 0x16042c38559074e 0x136c48385ab097e)) (q (w 0xad419b88190d86 0x9f408684fd033e 0x1dec08b87610be2 0x183414481570eee) (w 0x252c4368912822f 0xc6443c84e28633 0x135c325811709c6 0x27604e87850b36))))) (q (q (q (q (w 0x27208bc0070cdd 0x58438a409d895e 0x24ac32981d88633 0x7e449844fd867a) (w 0x188e0d385228c43 0x117c25a80e30fb9 0x13441d7465388b2 0xccc04e466f89a6)) (q (w 0x1b0e48e8922813b 0x11723eec5c70549 0x1ba40e5486581c6 0x104c25a845d01c6) (w 0x1e3437485ed0866 0x1b0c48e84db08fa 0x8ec26b81110e1a 0xd0c33e46c38486))) (q (q (w 0xaa233ec92309b2 0x17343ac870d834a 0x10c405e80b70226 0x1a842d183b7086e) (w 0x136c25c84bf0c4e 0x21e61a186a303b2 0xa9c05e81a5125d 0x72e4aa81cb0556)) (q (w 0x17b4483c47d08b9 0x104c15281a70f6e 0x38c08984330b9a 0x21e426d84b50396) (w 0x135c08886c30cfa 0x23a361c2430476 0xadc3b1487980ee 0x1dea495c773124f)))) (q (q (q (w 0x92449546b58d6a 0x1c0a361c6c31257 0x10cc21b837706f6 0x72c25f892d81d2) (w 0x19f448e86e909b6 0xadc3b382430476 0x92436187a50eee 0x252233ec785013a)) (q (w 0x21b44a746c382da 0x1e1404e892b0dd3 0x3a4385409d8cfa 0x168a385c2a90cfb) (w 0x12bc04e491d8b02 0x1dc44378866813b 0x12fc089892c90df 0x90c11d84db0396))) (q (q (w 0x167c31549239246 0x248c3dc85fb0c1e 0x1e840e687f69247 0xadc19b886f1246) (w 0x190c11a815106e6 0x21ba491c4d70b36 0x168a437c59b056e 0x155c48d85a1039a)) (q (w 0x21bc37487a10f32 0x736121823b1246 0x1e642d0c5fb11ed 0xc940e6486f8f42) (w 0x23de2ab8866839b 0x9240e687830ef6 0x246e3588312839b 0x24ae17789238ca2)))))) (q (q (q (q (q (w 0x17f417783db1225 0x24b630a860f09c6 0x82a49ac5570df1 0x7ac1d78197078e) (w 0x4d4099800f122a 0x52403f80830102 0x73248ac939029a 0x196448d41cd813a)) (q (w 0xfd41fc85fd05de 0x5fc2d586150c1e 0x241a48dc9350aae 0x173c153841301c6) (w 0x17b435184f304ee 0x12e431387b70d42 0x16042c38585096a 0x1ad426b85a909b6))) (q (q (w 0xa7c49f47b786aa 0x183c2ae855f0f6e 0x246c35a81110bf6 0xa7e3c983550512) (w 0x13823dbc2b70ee1 0x244c1d385a907b2 0x1ba637487b6920f 0x10cc21880bd06fd)) (q (w 0x252c3638907082e 0x138c1fc891b0d6a 0x274144829f0dd2 0x8b214fc355039a) (w 0x1e12116c5c30bfa 0x65c018429f853e 0x7ac059837500ea 0x4cc2198431001e)))) (q (q (q (w 0x524381807f0102 0x14402c8057029a 0x251449c810d02c2 0x12d41fe83f50e46) (w 0x1c243b884df09c6 0x55c1b28337067e 0x246c3bd40318f06 0x87449646b582ae)) (q (w 0x5fc2d283650dd3 0x241e49a85571236 0x242400780b30655 0x88c03f84330862) (w 0x24540a68703011a 0x584028805900ae 0x1dac4a28939021a 0x137c25a859b038a))) (q (q (w 0xfe41fa83fd0e3a 0xcdc1b3830309c6 0x13f2046c77b06ca 0xc1c187808d128e) (w 0x241c3bd836706ca 0xc614480310d6a 0xd942d2830f0dd1 0x1dd42ab815706ce)) (q (w 0xa7c01887a10f32 0x183a018c09d039a 0xa24046c6151256 0x155c121823b0492) (w 0x18aa111c793039b 0xa7e35086a305d6 0x88e04e82230f15 0xfd41fc822d0c1d))))) (q (q (q (q (w 0x116a116c5570b56 0x17fc309432b89a6 0x1e4c116878a89fb 0x274018842f0446) (w 0x7360e687a48063 0x73448381571235 0xa2401887a50f5a 0x42c0074031813a)) (q (w 0x43c3f2409d820a 0x844109862a839b 0x844109862e8447 0x1ad62fc86f0845b) (w 0x47c0e880390c99 0x16c05e80b709fe 0x105c20084330862 0x1bdc37d86590db2))) (q (q (w 0x137c1da83cf0ad2 0x171449d46e989c6 0x15fc2de46f18b8e 0x196238ec5730c56) (w 0x1b7620086dd10da 0x1dae3b6894b074d 0xf6c0f586030e39 0xcdc1a68349074e)) (q (w 0xadc3b5863906e6 0x8e4436833302c6 0xddc11a86dd0482 0x1b7a38ec3cf07e6) (w 0x9f4172476b8d36 0xe40e847e58536 0x245602b811f120f 0x72c2e885db10c9)))) (q (q (q (w 0x7b42b982230c3e 0x1d8c19b87e70de2 0x12d431c82b71252 0x54426d878f0e2e) (w 0x1aa20e5c32702aa 0xed412885690dae 0xcdc49f41ed83e6 0x18e415b89290ec6)) (q (w 0x5540a8878f0e2e 0x11f43b981cb064e 0x55c21784d70222 0x1bdc2b441cb8f26) (w 0x7cc1da86a98cb2 0x138c38e88568daf 0x21b436b46f189be 0x1bc427184df079e))) (q (q (w 0x1ba60f986e88de3 0x1bc43b982470db9 0x138c26f83cf06ee 0x72c3c986e910ae) (w 0x12bc3ce41cb8062 0x3c1cb83ae8dbb 0x176c25881970ca6 0x1dc30f820b0ba2)) (q (w 0x11f419b87e70ae6 0x12bc1b987190eca 0x24e415b849d0c72 0x135c08883270dba) (w 0x194e0aa8151046a 0x55c32984af0ee9 0x83c3ee82228ca7 0x194435346dd8422))))))) (q (q (q (q (q (q (w 0x1e4a374c2510d4f 0x194e0e580310ca6 0x15cc30f86b50b79 0x18e41b983370fce) (w 0x1dac20046b58eda 0x1ba41a182a48de3 0x141c2e581ef038e 0x1c7637883b30a02)) (q (w 0x141c2e581c70549 0x7b438e47dd8a02 0x8d435a81ed8dba 0x1b0a38ec35507e6) (w 0xd5415b871d03da 0x7cc2b441ed864e 0xdf432e86c68ad3 0x614422471d803a))) (q (q (w 0x3a4354871d0a0e 0x1ad2354c4b90136 0x1bc2193c3270d86 0x1b0e25c86b5879e) (w 0x7b625c83cf03d9 0x48408f86a90ec5 0x7b402d824107f6 0x23220f6c3cf056e)) (q (w 0x7b427146a982f6 0xe541d741ed89be 0x13c42f2878d0c0a 0x9f4280846309de) (w 0x4341d883b30be2 0x1bc43b186d70842 0xf3c25a80310f0a 0xecc3ee471d8972)))) (q (q (q (w 0x1dcc37886d7067e 0x12e41e780310e3a 0x1b5c12387728daf 0x137c0e5803103da) (w 0x148a0e5c65309c6 0x72c3c941ed8b96 0x94435683a68397 0x183c11181f10ac6)) (q (w 0x17ec41a84b9097e 0x84410782aa84a3 0x55c0aa82508ca7 0x12e435a84e28d5b) (w 0x1ad62fd860f0ac6 0xa7c27d85230b19 0x3dc48a80390076 0x16c090811f016e))) (q (q (w 0x20d40f882230d6a 0x1a84382869d0cea 0x17ec30785630972 0xe9c4a584e3079e) (w 0x158c25c84e3079e 0x31a27dc5fb0c1e 0x19ac33a80f70002 0x47c04d86590d3a)) (q (w 0xa2435a805b0242 0x158c25c84e3079e 0x196627d85fb0c1e 0x17ec11183071011) (w 0x13c42e746b583e2 0x202414f82770b1a 0x1a7420f86a10e0a 0x16c090811f0136))))) (q (q (q (q (w 0x13ec32c86b504a2 0x183c11181f10ac6 0xc42fd88350972 0x1852128c4e3079e) (w 0x13ee2b2829f83e2 0x19662b1837710ad 0x1fe234ec30709f9 0x100235ac5630766)) (q (w 0x45c06346c18d82 0xc43568250818f 0xbac37441178396 0x8b641a87c5045a) (w 0x8b2128c17b0fc9 0x45c26f815702aa 0x45e01881cb09f6 0x24020e5c03b0a45))) (q (q (w 0x482116c213041e 0x140a27dc059017a 0xddc38146ad89e2 0x147a36bc433086e) (w 0xe40e5471d87b2 0xdf61d9837c8397 0xe8e1d283a30801 0x17c43eec10d0569)) (q (w 0x219619987e48ff3 0xcec464c6030c59 0x246e27881ca922b 0x12fc27083d10c51) (w 0x24ae19d83629253 0x1e2a496c09b018d 0x15c45d4117822e 0x24d600d81d09177)))) (q (q (q (w 0x29605b80a50865 0x75214fc1f3053d 0xd9249dc18500b2 0xe4496493d8682) (w 0x24b60e9811f0242 0x4840ea80b304a1 0x25260ab8772927f 0x24fa4a7c4b508b5)) (q (w 0x195a49fc1c50222 0x12e434d49518682 0x25662f1845c92af 0x100405b87590dc1) (w 0x1b8602b805b0dae 0x24fc4adc3031069 0xecc1da885692bb 0x253e1c5894e90af))) (q (q (w 0x12fc316495f81c6 0x1acc18982eb12c3 0x183c309875903f2 0x1b5c21985c50832) (w 0x55c14480570232 0xbac04f49639276 0x1bcc41a85fb12c2 0xa2449381a1011a)) (q (w 0x7540bf81d30cb2 0xc3c4a8408d92c6 0x1dcc1b383650d3a 0x1ad420086df022e) (w 0xc427184df079e 0x27e08b895d00b6 0xdf61be83b30d81 0x73c28382150c41)))))) (q (q (q (q (q (w 0xd04498462185d6 0xdf4175862102fe 0xd94181893f00b6 0xf3c49d828906ce) (w 0xc43b984e309be 0x1b7a04fc09f022e 0xf3c02d840112ae 0x188627186b509be)) (q (w 0x188435ac2891259 0x4543f446219276 0x172c0e482a9054a 0x1b0c1da85010a0e) (w 0x24ec1e7805b06fa 0x1c4c135832686fb 0xfcc1be87710eda 0x18aa193c2b700b6))) (q (q (w 0x24ec35a437d8c06 0x138c26f8621064e 0x27e08b8031013e 0x68403e80730111) (w 0x16c0ea81d302fe 0x193420086670cca 0x22ec4a386e507ae 0x2512039c4fb1296)) (q (w 0x215c1e780730dc2 0xc427d84e309be 0x7aa039c09f022e 0x2524039408984b6) (w 0x51c09e8094813f 0x1fc1d784d3080e 0x101c04a43278216 0x1d41d785018106)))) (q (q (q (w 0x9ac283c327001e 0x1e3c49c84ad0936 0x18860aa81510e2e 0x2360ab808d0f09) (w 0x12c424e89390a0d 0x1e3c38b879304d6 0x5540a88621011a 0x163c1ca83f0811b)) (q (w 0xfc62698083080e 0xc4039808d013d 0xed43e54031822e 0x1bec2b340738766) (w 0x15cc105408d8d42 0xc43c5409f80ee 0x45e187869e8063 0x24aa018c0310f0d))) (q (q (w 0x8fc3514507860e 0x6ec2994621846e 0xd1449146658b22 0x158c30746678686) (w 0xd9411b823f1012 0xcfc2fd84bf0972 0x245440445638d3a 0x1b0620b84308d6b)) (q (w 0xeba1a7c34f03d5 0x189c48f46c38762 0x9ac0b683728dbf 0xe8c42b86f08dc3) (w 0x24a1d1c94b0dca 0x116a0a1c0990286 0x252372c0e30716 0xf041c446f180ea))))) (q (q (q (q (w 0x2c06786f3887e 0x101c0b080908fd3 0x126c1d748578106 0x181c30f485790ae) (w 0xf040148856923f 0x1fa400780e1087e 0x119c22e84590096 0x1f1242bc5e90842)) (q (w 0x138a2b1c33f0ac6 0xe8e2cd84bf0746 0x215c3c284df00b6 0x1e2c3fe80510062) (w 0x12bc3c948578ec6 0x24b625a84de9257 0x215e01882bd10ae 0x10fa49dc2bd0ec5))) (q (q (w 0x24ec01848219042 0x1174071811e927f 0x251621085e908ce 0x251e25f84b90d41) (w 0x252e25f84b90da9 0x215c01889450f09 0xd9412383a290af 0x171c3a743a3867e)) (q (w 0xcfc1d187d2928b 0x163c41285388747 0x214c2b187928fa7 0x69c3c685430fa6) (w 0xe8e2f483a3033e 0x1e2a2b1c5df08c5 0x215c3b980310746 0x134c42943a3927e)))) (q (q (q (w 0xe8e49683a2904b 0x225a42bc4f10c45 0xe8e1d1893f053a 0xe8a44bc3fb09c5) (w 0x7aa1d1c031059e 0x14da130c26104b2 0x2522496c4630bbe 0xc61d18031059e)) (q (w 0xd9a1d1c5fd0c1d 0x8ac0e0493f861e 0xa6a4a4c5370a62 0x10a400749518666) (w 0x96c040809492af 0xc6018878684b7 0x245a4aec3e10b2d 0x37c14d491782c2))) (q (q (w 0x8b6116836492c7 0x1bea4b2c03d0721 0x1bee2b3837f0d8a 0xaa24b3c1ad0549) (w 0xbf433e8969835e 0x3a4b5c6a303b2 0x10da4b6c06500d6 0x18424b7c37b017a)) (q (w 0x12541d74971861a 0x1bdc2b34973893e 0x19d407949758ca2 0x16043f64007800e) (w 0x19d6021839e81e7 0x144a020c04111f9 0x23ac3a448fd8ade 0x11741f2839e91d7))))))))) (q (q (q (q (q (q (q (q (w 0x193435f837e92ef 0x15c40cc850c8d7f 0x14c407c853292f3 0x25f627a850c92f7) (w 0x25fe29f84f50a15 0x117a4c0c109001d 0x6fc29649838842 0x14fc27a897a930b)) (q (w 0x161431449878bce 0xa1e14383dc9313 0xc3c1eec29f06cd 0x25540d6892e9317) (w 0x10ca497c2ab054e 0x3b4224498d88fe 0x15fc19b87f6931f 0xbe617c880e9323))) (q (q (w 0xa9a407c4f50bc9 0xc343774993867e 0x26560ab811a8ddf 0x6224cbc5ed08bd) (w 0x101427649998d1a 0x11741f2845e9337 0x17a4233845c933b 0x26862f385f6933f)) (q (w 0xd924d1c3c1087d 0x150c2fb49a5848e 0x14fc4d049a78bce 0x1164025845c9353) (w 0x26b61cb845a9357 0x119c4d549af8216 0x118a4d8c5e90842 0x18ec2fb49b38216)))) (q (q (q (w 0x14324dac5e908d6 0x15e40ce49b78ada 0x26ee14b850c9373 0x1fea421c1a71085) (w 0x55443b49bd897a 0x27062c087f6937f 0x26b248fc56d123d 0x4aa4d6c4cb01fe)) (q (w 0xd824e1c0e300a2 0xc3c44149c5867e 0x271e13889929107 0x81c2bd49c981da) (w 0x102c03c80989397 0x2736213845c80f3 0x6724e7c5f10569 0x1f7c15449d18406))) (q (q (w 0x11741cd895693a7 0x165a4abc5ed08b6 0x10542244225844a 0x14d42f6839c93ab) (w 0x17bc42e49d78a66 0xd0c1a2880890bb 0x276e23885f693b3 0x80628582010899)) (q (w 0x113605c80c10cb9 0x277621280cf0cbd 0x1f7e07687df054d 0x187a2bcc5790a21) (w 0x1c340c449df865a 0x76417e868d01e2 0x7dc30a49e18d46 0x11224f1c311051a))))) (q (q (q (q (w 0x279607882a9007a 0x208a4f3c3cd0725 0x235a411c33f097a 0x1fc422348d78376) (w 0x27a602d81208fe3 0x118a4f5c19b070d 0x165a295c5e50a56 0x12f431449ed87de)) (q (w 0xf7c4eb49ef8bf6 0xf9c1ce49d78a6a 0x27ce089844a93e3 0x198e02f86631225) (w 0x173a4fac43b12fd 0x55c26f49f78c02 0x171441e49f9897a 0x235a4fdc929079a))) (q (q (w 0xf842cc48d78bde 0x22d22ccc5b90b82 0x22d6286850b0962 0x267a4fec8fb0bb2) (w 0x179c4bd499f8842 0x203e2f3880e92f7 0x14aa4ffc1531349 0x584193452b8bda)) (q (w 0x14d42e98538864f 0x14e621287e88a6b 0x21522e9c1831001 0x1ff439647e989e2) (w 0x26c0e5869e90ab 0xa44146821105d6 0x9c442882a9039e 0x7c41464a01834e)))) (q (q (q (w 0x69c1388a01039e 0x1fbe0e882710fde 0x7420c3c1870521 0x1702500c1a900ae) (w 0x27f2501c57304c6 0xa924fec6310ada 0xe22502c2eb05da 0x472284c02f0a12)) (q (w 0x39c2234a0781da 0x282e1c688449413 0x28363e3844501ce 0xaa2507c6bf0861) (w 0x10c2508c0ef04f2 0x7408b4a139136 0x45e21984310c26 0x2856326866b0185))) (q (q (w 0x274a50bc1ef0315 0xff43c74a1981da 0x3bc0788a149437 0x17144c44a1d81da) (w 0x107e23f841e9313 0x3d250fc30f0c25 0x288615382a50072 0xfe01f804308b5)) (q (w 0x288e30084c10c51 0xe4a512c7db0c55 0x130c4044a278d9e 0x18c42fb4a298982) (w 0x11a43d54a2b8bd2 0x11cc39847ab8e76 0x1cba3d5c7ab08ce 0x6c2516c79508de)))))) (q (q (q (q (q (w 0x28b2517c2fd0d2e 0x19823d5c5f30f56 0xbf43474a2d8c9a 0x12f43174a318312) (w 0xd9c19c86209467 0x172c2904a3586c6 0x214251cc2a9146f 0x117251dc1ad068a)) (q (w 0x28f621485f1020e 0x4aa51fc1830521 0x28c201fc0ff007e 0x28c6146828f0036) (w 0x161431483cf0b45 0x6e41cd85368b47 0x26c50a4a418bda 0x12ec25b86d49487))) (q (q (w 0x84e109858c8977 0x291613880ed054d 0x14c2523c4bd0f89 0xe4a524c533009a) (w 0x26ca525c6d50d96 0x69c42849b38736 0x21160788844949b 0x20221ffc76b07fd)) (q (w 0x69c50c476b8abe 0x294631382aa949f 0x14d2529c18303a9 0x19745134a558716) (w 0x295e0168386944f 0x296615485cd131d 0x173a47ac8f50a19 0x1b442e74a5b883a)))) (q (q (q (w 0x297e31285ce94bb 0xa92530c0ef088d 0xdbc4c74a639036 0x11ac1ce436f81da) (w 0x299e22182aa94cb 0x7e42814a69920a 0xc2c1ed4a6b83ea 0x69c4304a6d860a)) (q (w 0x9cc13a81a294df 0x69c0f6874e94e3 0x1ffe1eb87fe83db 0x28b402e4a7384f2) (w 0xe3c07888cc80bb 0x28b60ab8364919b 0x293a53ac68d03b1 0x4aa527c1a714d2))) (q (q (w 0x1a33ac45f0cea 0x299c5314a698172 0x299e0d3833f03da 0x270253bc1a710d1) (w 0x35421f4a79867e 0x29f6209843294f7 0x25aa53fc047073d 0x762540c0bb016a)) (q (w 0x9cc1464a838cfa 0x2a1e13b82a4950b 0x2a2625f85890c51 0x2a2e0bf823f03a9) (w 0x1412546c0b70239 0x24120c2c18506f6 0xdf2282c1a9071e 0x16743fb49058676))))) (q (q (q (q (w 0x2a462c285a8951f 0x8540e94a93879e 0x7640d28758952b 0x2a661248360952f) (w 0x2a6e07380eb0cb9 0xe7254ec1f11011 0xd452c4a9f8096 0x1a4a52cc0ed006e)) (q (w 0x15743074aa18cae 0x2a8655081b09547 0x2a961a0833b0d45 0x284a46ec8dd0fb1) (w 0x2c1c34aa7882a 0x1f6630187d89553 0x1492555c24706c1 0x67c1554aad833e))) (q (q (w 0x2ac62e18520955f 0xc52559c5810992 0x1482358c6510d62 0xa3255ac215043a) (w 0x2ade1b08851038e 0x1fba4a0c9411441 0x26923f7c18309e2 0x3ac08e49a582b2)) (q (w 0xf40e94ab980ae 0x2af61c980371577 0x75255fc03b1485 0xbf45524ac1803e) (w 0xbac0fa86a29587 0x74c0ea82fd042a 0x454075836506ce 0x7d41b34ac58226)))) (q (q (q (w 0x74c0e781190316 0x19741c78448958f 0xcc4ea4ac99536 0x6a60d4838f03a6) (w 0x9ec17882ed06c1 0x27561bb843085e3 0x11241e984810daa 0x2f420a8ac50f8e)) (q (w 0x1d6417885cf016e 0x2dc05e841505fa 0x120a0d4c4f10352 0x130448a42f385e6) (w 0x24042c486a3074e 0x1bf42b486ad038e 0x8dc11f8ac905fa 0x1a7435144838a0a))) (q (q (w 0x15a605b80bd05fa 0xe9c506838d0e39 0x1fb238ec4151592 0x130c2228a0d87aa) (w 0x2b361e98a0c9597 0x8fc11b85690905 0x14144ea81a90492 0x2dc05e8289082a)) (q (w 0x15c55d41a98fc6 0x120e54d865d0892 0x78410a831706bd 0x45454581d30366) (w 0xf4c55e41e18226 0x2b1420a87c70892 0x2f420a84830d9e 0x24540ec4317816e))))))) (q (q (q (q (q (q (w 0x2aee109837c86bf 0x764567caa50986 0x1d6417e870706be 0x166c05b80bd0cba) (w 0x7621afc237047e 0xe9a55dc7011576 0x275434d4ad193aa 0xf6c1be858d0dfe)) (q (w 0xd6c2608ad195a2 0x1f1c224811f07a6 0x10541af80eb00ae 0xc5c11b823f0b36) (w 0x8fc075856886bf 0x1a740ec4569846e 0x17f62fe861295a7 0xbf456289150c41))) (q (q (w 0x2f43e3891581d6 0x9245674ad5816e 0x1acc34981e10c42 0x1d641eb82fd0e0e) (w 0x4540758a9b1516 0x744199825083c3 0x92402b803d0f86 0x11241e98317144e)) (q (w 0x44420a85f303c2 0x2dc05e80b306aa 0x1f8c0d4835f15aa 0x15a456241e18512) (w 0x2b42128c0b7017a 0x47c1ad835d0bfa 0x8dc569875900ae 0xf4c18b8249047e)))) (q (q (q (w 0x10540f082510892 0x6a456a80b7017a 0x13041d341a98fc6 0x1842128c4c303c3) (w 0x6a43a243178aca 0xd7e19f8a4e8353 0x2f42b4c3d3144d 0xd6c0e94acf816e)) (q (w 0x22ec0d280570556 0x263c3f1835f159e 0xd7e07687c7082a 0x45c50f833d125d) (w 0x173c25482770e9a 0xe9c25d84810e92 0xe3c56489d50eb2 0x10544c783d309e2))) (q (q (w 0x2dc05e80ed0f8e 0x45e0d4835f0fc6 0x1f1c20a8569131d 0x1f8c05b80bd01da) (w 0x20a208bc1170352 0x3b44c78117007a 0x1e0a08bc4150352 0x9ea0d4c771056e)) (q (w 0xa244fb85c705e6 0x275417e871d082a 0x39c20a84f1030a 0x6ca13dc7c701d6) (w 0x83e0e881d5041e 0x12a43b489e709b9 0x17cc19987e5056e 0x44c05984450222))))) (q (q (q (q (w 0x5ec20a8a9b0d9e 0x2f41eb8693041e 0x9ec3f1811501ce 0xeba179c7c701d6) (w 0x120624c835f894e 0xbcc0d48a0d144d 0x3ac13d87e3017a 0x10543e3844501ce)) (q (w 0x16c0ea427b822e 0x2dc260871c85e7 0x14140c289d50fc6 0x61613d841509e2) (w 0x1124282c03d03a1 0x83a2b4c0eb00ae 0xf5c2248693022a 0x2f420a8569159e))) (q (q (w 0x13fc433471d816e 0x1f8c38e88298862 0x17cc4328783082a 0x1c740bd80b30222) (w 0x9ec0c281170fc6 0x12a425e876890cb 0x1054414492f856e 0x24bc3db871d8e3a)) (q (w 0x9ec0c288650fc6 0x1f1c36f8a4e830b 0x2754514427b81da 0x9dc0e9817f0422) (w 0x279402b85690556 0x1f8c13d8acf034a 0x3b43e38415131e 0x1d020c2c18504f7)))) (q (q (q (w 0x61408b8743056e 0x2b244ea81e0822f 0x1f1c20a898f07a6 0x12a447541e181da) (w 0x29ac18b46df8882 0x172c15584c113b2 0x289c4f2803d0b8e 0x1d3420a898f07a6)) (q (w 0x2f405b81e10dbe 0x196407687c70fc6 0x3b43e386df0e9a 0x1afa08bc185022e) (w 0x786075818581ce 0x219a36fc5ff0c21 0x283c3a0c431076e 0x74c0ef81b28f6f))) (q (q (w 0x6ce1078a170316 0x2f43b980e71229 0x1da2414c7c70fc6 0x1afc1d984dd0952) (w 0x137620a82b70862 0x44c26e87b70351 0x20a41aa87e3017a 0x1f1c07680e701d6)) (q (w 0x173a26ec117082a 0xbb41be85198a32 0x74419d860306c6 0x1afe5628a170c42) (w 0x1afc3bc84a90f05 0x1a3c0d9811310ce 0x4541eb869305fa 0x12f414480ed01d6)))))) (q (q (q (q (q (w 0x105421881e1076e 0x2dc05e84dd022e 0x61421841b38fc6 0x6a20c2c0eb082a) (w 0x10543a08355125e 0x137408b81b3030a 0x6163f180ed017a 0x120c32e8a170ad1)) (q (w 0x66c00741a98d22 0x180c28e862a8367 0x285c310835b03a2 0x18941b041e18d1e) (w 0x146c0c585cf03ea 0x7840e981d505e2 0xf4c17e8a270d1e 0x9243468aba83c3))) (q (q (w 0x7bc11b8a1706b6 0x7841c78569157a 0x1b3c22483d3023e 0xbb42e741e18352) (w 0x180c1be83630a2e 0x120e11f8621154a 0xbc4312851b0b9d 0x1a3c2418365158e)) (q (w 0x15c08c82fd144e 0x69451341e183c2 0xbc619f8a670556 0x782241c33f0c55) (w 0x2f405b844907a6 0xf4c17841e1882a 0x784178c4150892 0x2dc0c284dd0ee6)))) (q (q (q (w 0xa2408b87e3017a 0x27943548568822f 0xaa43138a3683c3 0x78451381a70556) (w 0x11241e98927064a 0x2f405b80b3082a 0x74450b81d283c3 0x6140f081168ad3)) (q (w 0x45e3a284dd0fc6 0x1ac20c2c1330289 0x45c17341e183e2 0x1d7a173c5f30222) (w 0xd1a26ec7570952 0x1fb43e282eb043a 0x2fc26e8355106a 0x3b41eb86b70fc6))) (q (q (w 0x18963e380eb01ce 0x1894348c0bd0865 0xb9e08b841505ce 0x94226ec0bf09b9) (w 0x2b2438e42519536 0x11241e984c1074e 0x12a43af865904a2 0x1d5c05b841504f6)) (q (w 0x2a9c1d34251817e 0x9ee26084c30bf6 0xb9c12881a909ba 0x1f8c05b8117017e) (w 0x6a620a8691082a 0x1f1c3f1811309bd 0xb9e05f843284a3 0x6a60d484bd04a1))))) (q (q (q (q (w 0x45c0d482e70e7d 0xc3c18b4117882a 0xc5e166875284a3 0x1cb226ec3070dbd) (w 0x5c5604625822e 0x1aa60df85368d23 0x75235bc0131269 0x1ca235fc0130036)) (q (w 0x762166c2b7059a 0x7455f42398472 0x10543e38431088a 0x29a236fc7e3022e) (w 0x18041d3471d8182 0x18bc31683d50c03 0xd3e1a8834e8e7f 0x1054222803b14d1))) (q (q (w 0x18ba3a0c0c10f8e 0x1d043f147b78b0e 0x20a61a188c88e83 0x60c138817d0fa9) (w 0xc441a281d88fab 0x1fc02748658f8a 0x180c175862c9193 0xc540f881ce91d7)) (q (w 0x289a18ac33f0546 0xc54526862f07aa 0x20a43ea828d10ca 0x1f8c06087590d66) (w 0x1b7c3a0827101de 0x1054222803b022e 0x8ec0ec43158f8e 0x90411c42438486)))) (q (q (q (w 0x90625487888473 0x200236fc3091509 0x1f23a0c0c10302 0xdc282407d8436) (w 0xe401981d08437 0x90210dc21b0892 0x14163c98315097a 0x274248ac3b70b55)) (q (w 0x24541d34027804e 0x113413d49159226 0xa2c41a49278fc6 0x1f8c20a89270436) (w 0x1492282c3150a0a 0x1b143474927834e 0xcc01c856906fe 0x213400083d30892))) (q (q (w 0x74426468f8002 0x1d8c15d872c8d8b 0x1da431b876c925f 0x24be4978752926b) (w 0x142a4e8c505022e 0x3bc4a949d58a7a 0x283613c8a5f12a7 0x283e12486bf1429)) (q (w 0x15a250bc01d144d 0x293e0d28a37806e 0x3c40d28a370891 0x67251bc68b07ae) (w 0x254c1784a5f8aee 0x8fc32b42f1867e 0x163450a86ff0d7e 0x9dc0d281a1141e)))))))) (q (q (q (q (q (q (q (w 0xcfc15382ab144a 0x1a140ad83628dff 0x173c30181e31262 0x91c1508abb0da2) (w 0x1afc0e88237047e 0x283c50e80130036 0x254c53386ff01e2 0x1f8c20a84c3067e)) (q (w 0x45c18a850513a2 0xa8627a89d4822f 0x194c11c81ef0dd1 0x293c55e82770d1a) (w 0x1b2450b89e50436 0x8e600e8415146e 0x13cc342c6cd0725 0x105411c8005141a))) (q (q (w 0x90a11cc4430986 0x293c55e82770d1a 0x28dc50b86c913ca 0x169237fc01d082a) (w 0x76412186a10ac2 0x189c1a184f30da2 0x28444a98a0d0342 0x130420a82390dfe)) (q (w 0x10c211cc7e30986 0x9dc2e74243882a 0x8e450e844889e7 0x1f8c20a8243003a) (w 0x183408b850513a2 0x285211cc1c5062a 0x69c50888cd0d6e 0x6a428287e30472)))) (q (q (q (w 0xc5425e81c513a2 0x7144e84239838a 0x1e04d80068487 0x28322b0c65d04f5) (w 0xe9c36a865d0da2 0x105426084c30d1e 0x90c0e283150a0a 0x219c3c9468f803a)) (q (w 0x10c411c868f076e 0x17fc279468f882a 0x1d4c166877289e7 0x6a60e285050352) (w 0x284446686b70ac1 0x71418a81a9034e 0x1f8c11c87930d1e 0xb3612485aa8473))) (q (q (w 0x130420a86c50861 0x17ec55383150986 0x141620a8433038a 0x45a2b0c33d0d45) (w 0xc5411c8505097a 0x8543fb4117838a 0x130452542398432 0x284422481a707a6)) (q (w 0x1620a800501de 0xaac0bf83451451 0x27940d2821b04ee 0x130c36a875901e2) (w 0xdec1bb80050982 0xc5420a81a90862 0xbc2002c117038a 0x45c1bd8377108a))))) (q (q (q (q (w 0x254c18a84c30982 0x90c0e28005067e 0xc62002c4150862 0x9c44f2411782c6) (w 0x6a620a844d02ff 0xa3210dc30d0c29 0xae431242438b8e 0x7bc1b042f18576)) (q (w 0x1a8a18ac28d1462 0x3a18cc3050616 0x2fc3ab45058206 0x90c30945ab8e66) (w 0x17fe2bb861e8487 0xd8a312c415131d 0x204047468f860e 0x14e029811e8d8b))) (q (q (w 0x1b4651883050d45 0x16a20adc08b02b5 0x8f41b245838b06 0x143a2433d867a) (w 0x1d4c16587728dff 0xde421847578dfe 0x6c4349869b07ae 0xaac28e8219007a)) (q (w 0x130420a8449144a 0x1419f89530986 0x6c4342869686f3 0x298c1ea851d0432) (w 0xec002833f0c5e 0x1a163e38415088a 0x1a5e05b80bd0cb9 0x1cb2178c2f10ec5)))) (q (q (q (w 0xbc43ab837901da 0x21162c3862a86f3 0xde61bc82d10dfd 0x1d5c1bc868505e1) (w 0x223c0f542f18ea6 0x88c1b04379869e 0x223e16287628eaf 0x1054466c2e70e59)) (q (w 0x143a282f1111e 0x254e0c48290911f 0x1b7410b815b06c9 0xc2c368415b867e) (w 0xb5c3b94217862a 0x1b46254873c862b 0x9c419f815b042d 0xc54368873282b7))) (q (q (w 0xee41d9815b042f 0x9ec1d3806106ee 0x1425e84c10986 0xbf40d4843105ce) (w 0x193433087590d06 0x10cc05c817f0182 0x16178888f082a 0x1f1441a834310c9)) (q (w 0xe9c27889f680c3 0xf341d989e706fe 0x1a14030821709b6 0x1b1c367800510c6) (w 0x2e406081a90eb2 0x9c417384310866 0x223c178841502fe 0x9841b940058dfe)))))) (q (q (q (q (q (w 0x56e41d853280c3 0x1e420bfc1f91245 0x164429941a9800a 0x9ee25e87c6842f) (w 0x22a428642e781da 0x1d6425d42f18a1e 0xdfe0a98716862b 0x143c286802d1151)) (q (w 0xf362ae876a8773 0x18aa25dc2d30351 0xc7c14d46838432 0x1b1e1c388468d0b) (w 0x1d5a25dc4bb0ea5 0x15fc29a46d18682 0x1d5e216880e8dff 0x1dae0aa83fd09c5))) (q (q (w 0xad2204c409070d 0xb1c0d4486386a2 0x1dcc4e4876290cb 0x6a416e84bb0e5a) (w 0xb7439e486590ca 0x22a616e872c911f 0x21960d482d910c9 0x1bfa4e4c38f1415)) (q (w 0xff42d446ff8716 0x1bb60ac86ec87fb 0x15824e8ca750311 0x85c0f545618672) (w 0xd3c15a85e10506 0x7d435849d58bde 0x279631987888d63 0x1d8a4f3c15910ed)))) (q (q (q (w 0xcfc3f949f7858e 0x283616c87729417 0x1cb23eac1810fa9 0xfbc1a94a0f85b6) (w 0x14b2508c59507d6 0x8ac1178231091e 0x283c3b9448f8b2e 0x13c40c18502942b)) (q (w 0x285e16787528a07 0x2522247ca11091d 0x20ec4c24a1d93e2 0x22660aa8898946f) (w 0x22824f4c15513d1 0x72408e4a4f8306 0x3b413882a91142 0x29ae3b18a69817e))) (q (q (w 0x283450b82c30e8a 0x7aa53ac773142a 0x29d40d44085810a 0x2a16078844694eb) (w 0x113451383a10e7d 0x297c28743a18182 0x12429b444d8a16 0x297e0ad85368e7f)) (q (w 0x98247cc34911f1 0x135c1204261923e 0x1104217811108ee 0x10cc1d0883c9537) (w 0x105425e8a85067e 0xb243b1827b01de 0x268454d872d08ea 0x145453a87910ea6))))) (q (q (q (q (w 0xe862a1879081df 0x16e223ac0bf0525 0x3ba0fec57303fa 0x18c43c840ef8742) (w 0xb2439640ef81de 0x105416488cc8b73 0x2a6e53b8762919b 0x29d44668aa78f1a)) (q (w 0x1a077c75301de 0x3bc3c840078396 0x14340fd85c081df 0x7ec28648cd91ea) (w 0x67c37f4abb91ea 0x3be07787448dff 0x17dc55ec2c908ed 0x15244fe45eb8bd6))) (q (q (w 0x2afe1a7814c93fb 0x21824bec53d12f9 0x92441e8a27007a 0x29dc00387c6907b) (w 0x30425e878d09e2 0xb243b44007817e 0x1c3d885ab14ee 0x8240a0400794ea)) (q (w 0x1e003878a8413 0x92441e83f51521 0x14543c5878f0f12 0x2e40608a75082a) (w 0x12a407787e3000e 0xb243b140078e8a 0x4822d5c72d07eb 0xc6241ec05b02a6)))) (q (q (q (w 0x68445e4a9185fa 0x105438e84469583 0x2b0a38ec4bd017e 0x2b0e124836509f6) (w 0x11123e3c0eb0f8d 0x14fc3c6871d071e 0x1104217829d0bd6 0x17ae25e84d7082a)) (q (w 0x2a1417e87b70631 0x10542f58763067e 0x17ae25e80b90182 0x1d8a38ec0bf0b71) (w 0x9242f5871d138a 0x17ae3a28a750f1e 0x902542c4b50c5d 0x1c07787e30bd6))) (q (q (w 0x39c1858ac28bd7 0x55c3e3811b06ce 0x261a073c249097a 0x39c2dc448f891e) (w 0x1e32073ca750f1e 0x29340718151091e 0x1d8c19f827b09be 0x110425e874501ce)) (q (w 0x1e243198a7506aa 0x57c24740e78c66 0x9ec52680e30f1a 0x1c743968763067e) (w 0x18cc53a83550882 0x1e240738745017e 0x3bc00385eb0c66 0x39e02b811e800f))))))) (q (q (q (q (q (q (w 0x2872003c0070ea5 0x6ec43140ef8012 0x11361c3844c891f 0x8f418c45b98012) (w 0x17ae0be828c847b 0x10b2247c5ef091d 0xc04057c0af0922 0x1992180c28310ba)) (q (w 0x17b449644918bde 0x1c7615e80068ccb 0x23ea3e3c199069d 0x9023f1c56d1376) (w 0x9ee3b180ed04f6 0x9ec431c2d50e59 0x1e43280070e3a 0x9ee2e885dd0569))) (q (q (w 0x1c762c28581144d 0xde61a788ff06f1 0x1e420d2c1a51495 0x6041484007800e) (w 0x16c0a9811e91ff 0x26ee31889a6925b 0x25f2003c005000d 0x1e12100c4f50402)) (q (w 0x292e0038a27895e 0x1a8a53ac2750521 0xc141858aa50f6e 0x2b0e16187628f6f) (w 0x27ec2704ac58ee6 0x2b1e003878493f7 0xd92564c1bb03d5 0x8f65528363047a)))) (q (q (q (w 0x532107c181041d 0x2b462678acf8106 0x2b562ba83810a21 0x2b5e15a833706c5) (w 0x2b664ae83df0a75 0xd8c1b382451549 0x2b6c0ef831895b7 0x19446441df847a)) (q (w 0x2b6e139828e847b 0x28942bf8a5506dd 0x28960768aaf01da 0x2a8252ac41d145d) (w 0x85452c81f505d6 0x29141548a07105e 0x2b7607682711002 0x21ec4e986ff0fe1))) (q (q (w 0x56e0ad852c8dff 0x274c223834514a9 0x1bfa3efc0ed0fbe 0x20ba37fc4bd01da) (w 0xf42254a558616 0x2b861ef83ae95bf 0xeba571c381075d 0x12a43cb4ae58962)) (q (w 0x39e07580e695cf 0x1e5a411c0ed1045 0x5f44f04ae9895e 0x2b7c3ef49e18306) (w 0x1e223efc0ed13a6 0x271c5064adf88e2 0xcec3104aeb81da 0x2782576c36706c6))))) (q (q (q (q (w 0x9404849e184e2 0x111a048c3890052 0x2bc62608aef8836 0x316326866b0189) (w 0x312335c41d14c1 0x6844284a618136 0x9343884af3868a 0xfbc02747118492)) (q (w 0x1c32027c3990a76 0x15b44be40f181e2 0x9c40d382a88e1b 0x15b429e820095eb) (w 0x2bde44c87168403 0x142a57cc5d911f5 0x15b44fa4afb8876 0x69c3f749f59376))) (q (q (w 0x2bf61a186a28fdf 0x31606281e10d7d 0x7861a0823706c9 0x1c8257fc0b30525) (w 0x69c5594a1b9436 0x16040d38a389603 0xd8c12285609607 0x1643274b0586ce)) (q (w 0x27ee25e89fa960f 0x1636314821d0b19 0x288a584c5c50f9a 0x2d432e4b0b8b02) (w 0xe2c2924b0d8176 0xefc1dd850a961f 0x42415a4b11881e 0xb2e16587529627)))) (q (q (q (w 0x112a58ac2b70ea5 0x282258bc0eb071e 0xe3c2304a09883a 0xb443a9438f81d6) (w 0x118606f875285a3 0x2892125c24b05e5 0x6fc58942f3867e 0x66c1c28510944b)) (q (w 0x2c6616d87729627 0x1d8a353c6a7049d 0x122c2594b1b9046 0x12ce2c7890c8917) (w 0x2a5a41fc83f0865 0xedc2b3490d8342 0x2ec486870a952f 0x702385c271016a))) (q (q (w 0x2c762998531009a 0x23d258fc0070f0d 0x14ea101c50d0406 0x1d12564c4f51592) (w 0x177c29d4b2190aa 0x266e265899a9647 0x18ba490c5d11241 0x2c9e25f8b258b0a)) (q (w 0x4e08f80130235 0x28a618783071451 0x1b5a569c98b15a5 0x25bc08d81210066) (w 0x143c01281dc8daf 0x14fc2984b29832a 0x17aa595c5e709ea 0x5c38145eb8622)))))) (q (q (q (q (q (w 0x48421b84330066 0xdc29147038236 0x148e48d811f006a 0x10a414281070161) (w 0x194e32983648163 0x47c13b80350d3d 0x194c15382ab0026 0x178c22c465392aa)) (q (w 0x1c3b2491b8bae 0x143bb4b2d8ece 0x2cc629f850e965f 0x1d1a574c00715d1) (w 0x18ec4d34b338062 0xe4436581d8966b 0x56e29f815a966f 0x1442093c1270989))) (q (q (w 0x3044a04b398aea 0x10ca4a0c2710172 0x2cf605c8b3b8832 0xdf259fc3df073d) (w 0x259428f4b418686 0x55c09049658a42 0x2d1632489a09687 0x165a0adc5e702b5)) (q (w 0x4341bc4b478752 0x11b407e88169693 0x2d2e1878560902f 0x2de05b80bd05f9) (w 0x14dc298822b0b2d 0x2d36233843e8457 0x29ea5a7c55708a9 0x131c4d54a7b88e6)))) (q (q (q (w 0x179424983ae9357 0x272a5a8c4f5072a 0xadc3f2850f0a7a 0xae41c2819b1626) (w 0x10940914b5389ea 0x16143f64b5593ba 0x2ad41164b579526 0x142421f422d89e2)) (q (w 0x60c53a45099346 0xe542594b59816a 0x2641f1808e96b7 0x2d762b7850a87c7) (w 0x13444e64b5f8a92 0x2d8e2108b4c96c3 0x1084017802b1699 0x125424f8ae08057))) (q (q (w 0xf945714b4d89da 0x10844ab845f090a 0xfac22c43e58bda 0x116a242c5ed0a62) (w 0x25225b2c3e707d6 0xe54375473f8e7e 0x275c2df46eb8bda 0x2d9e184890c93af)) (q (w 0x138c26f83cf0801 0x131e26389cc8803 0x138a598c4f51661 0x3ec22f407380e6) (w 0x2dae59f845a96d3 0x3a5b6c0d10255 0xad25b7c0ff01f6 0x147c0cf838b102a))))) (q (q (q (q (w 0x102c12d48158a42 0x102e04e895684b7 0x5dc5b8c4030901 0x2dd61e6860e96e7) (w 0x1d562f8810d0ea9 0x2dca53fc3e914fd 0x1ab2232c64108ca 0x156e2ad88db03de)) (q (w 0x48a5b9c14f06e5 0x9dc48640af815e 0xca42c8882696ef 0x1344394329829e) (w 0x2c72026c5310a66 0x48c42f48279076 0x96418e826090bf 0x986099814084b3))) (q (q (w 0x2a422e848d0bc9 0x2ac2f240a9814e 0x2a421f848907ca 0x2a627a85ed0842) (w 0xa8218ec5ed16b5 0x2c05443e58ade 0x4342f88462891b 0x2d6e07e89cc90e7)) (q (w 0x2d6a333c33f0ccd 0x11625adc5e908de 0x11662f484670842 0x25a246ec58111b9) (w 0x18e412c49698396 0x1f6e3ed848284b3 0x57c40282f90299 0xc7629e831c85f3)))) (q (q (q (w 0x2d222c6c58d0c59 0x1504520480582c2 0x2f42b54a4189ea 0x265e1cd89968ad7) (w 0x11725a4c1571059 0x3740664b798bda 0x19ba06ec9b1019b 0x127c1d74b7b8702)) (q (w 0x20241878346893f 0x18b43f6821d11d6 0x1ae635086b90bf6 0x2d24475c1f106c9) (w 0x2df60ab833f0ca6 0x18aa5bfc33f1349 0xcfc558c5811562 0x2e0e11785969703))) (q (q (w 0x2e1601483c5070d 0x2e1e3a980d30e59 0x17aa447c88f0e99 0x2002441c8830b8e) (w 0x193e32780bb002a 0x58412b83490309 0xd26590811c830b 0x178c1c58aad0fb9)) (q (w 0x2ab6086845d08b6 0x197a215c42b09a9 0x8bc15a44d58566 0x17bc0dd88d7045f) (w 0x13d44f886e29643 0xbc24f8c429001a 0x2c27a8301052e 0xbc621484250bb6)))))))))) (q (q (q (q (w 0xbc415789f10a65 0xe72157c4f50bde 0xad41f382f1820e 0xbec00686e30a66) (w 0x13d413e82af0bca 0xa641dc43018bde 0x48c18084d5019e 0x48e27a85ef055e)) (q (w 0x143410380cb0535 0x13d40dd81eb0332 0x2e0a157c12304fa 0x7ac14c850d0ae2) (w 0x9f40538b21056a 0x14cc37183e70246 0x29e2f784f5055e 0x66428682070535))) (q (q (w 0x7ac1788b208533 0x14cc1f380a70532 0x3409182af0dc6 0x29e13e84f50bde) (w 0xa6c0f5842d1205 0xe741dc8571075a 0x48e004819b0a1a 0x165c2b688b70a15)) (q (w 0x14cc02583991642 0x9f42f781bf0dc6 0xabe053800f09ea 0xabc0cd83b912a1) (w 0x7aa157c27d09ea 0xa6414d857b0642 0x143c28683b90706 0x6fc007819b0246)))) (q (q (w 0x17bc299853111ae 0x48e053827d09ea 0x13d40cc83b90531 0x121c216429984fa) (w 0x12c15a82fb0bca 0x13d42f781bf0dc6 0x29c00780a704fa 0xeba178c29903d6)) (q (w 0xbdc2c785e5090e 0xee41c1829b0af6 0xbc40cd850f0a1a 0x9f427a85ef03d6) (w 0xabe14c82af0246 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8120885333),(3,16979255381),(9,17593863946245),(19,98967322140813),(21,1121514519010779269),(24,8412530502476195242009),(31,67103352950413652806238343),(32,9076843046387410083975),(38,74357719601440902302056625),(39,609136323133350497794323972231),(41,144128933447737351),(46,885524789128048197636),(48,77380144655278989490208928),(49,84122438606985),(52,382835107532316694),(57,563003285440143392),(60,8892253978219376681096),(62,1216014784571498502),(66,102266125279367),(68,1085469776657350801),(70,33853944789827131569438764),(72,68916446482411162749247630),(78,14429642884),(79,76473450268042321884119185),(80,155037179535383),(82,46730922090515),(83,8560329707621518319763),(84,571997517233665424539738333316),(86,100067639189659),(87,9076816015442857910427),(88,968374535534575763),(91,1824004580007124998),(98,168794012184966480344120688314136335106054),(99,3099287203109908037636),(102,14295408774),(108,968391031027835033),(110,1121518367436087445),(115,391835709717291015),(119,4990064567963310287404147288637573),(120,391843407506776071),(121,68727060881502),(124,1121523314164293729),(139,10805051408),(145,589329584920805863374569529525),(146,563017031214342189),(147,3542202753600629358668),(150,4501460462632102674469),(161,7674638251220450508936),(167,12953559214),(173,75264487748623469882228902),(178,1013422079700615318),(191,4021678471983831351342),(194,869292044929081486),(195,454892702778163205),(209,31131979875570177766735876),(210,252566971723193293342576549927),(212,16643711061),(217,1031423831544316038),(219,116562259910788),(229,56631425687559),(230,118209782145156),(235,12685058222),(236,217707194990636),(239,1819516376227160096),(240,35737282355232),(241,220455974060076),(246,463909248888660009),(254,77380587593335931865112749),(255,9076816018191838306482),(256,76473450461726243993059496),(257,71335183677961894102368397),(260,8744603462786767601812),(263,727939572700690847966047551493),(265,13503521126143398363185),(267,74357830281905344559308966),(269,68726725025845),(272,7047444454062500708488),(273,8187682863),(274,131957436039345),(277,74357793388417197140459718),(278,463926291318824992),(279,74357756274223527499186326),(284,8388993063),(286,7305671852795540676743),(288,2072672),(289,68723503702052),(293,508929300297359377),(296,563017030409134125),(299,106115355779217),(300,1139543212245393585),(301,8892253977669620867212),(304,846779545021481100),(317,1130507972356915350),(323,4058707082415199346758),(332,70126220964851421128597677),(335,8389009453),(336,1085497268072390852),(343,574474002144071865027779797166),(357,12953395252),(358,508966136890007593),(360,11342651444),(371,436896998315450393),(377,8560329629548272869401),(380,8191151596581063671950),(382,222652312633348),(383,8560320698774472663204),(394,29319956398883712532529156),(395,12953264180),(396,1819489987679658030),(397,972895731307806868),(398,1085494519158989007),(401,16980091054),(403,72845824380583627023589511),(404,5192920853160968421677525697536176),(405,972895730905170070),(414,508942495712141344),(420,6198790635076284760084),(423,12819292332),(425,67102467358087024095707278),(431,15101280462),(439,391851654649405465),(440,2287643990609495269397),(444,8191178622027588354193),(446,7382483003),(447,79169199546393),(455,495452589698260999),(464,132506789404792),(465,8389492827),(467,224306412503116),(476,8560320698774942154901),(486,37783101318059662709833774),(491,216055242866692),(493,224854020571180),(494,562985691576115232),(497,7637744768020833730696),(498,1085494519158907076),(504,1085494518219399313),(506,16711360566),(510,508967237542346769),(511,3542180230654153293840),(512,12396716474022498664464),(513,77380144799408473029337248),(516,8892344070006422151300),(517,1040453574210543748),(527,14757823148216879308818),(533,9076816018189959184531),(550,5132024103121443089840328007811204),(551,562996687028002841),(552,8389287996),(553,33854018585804027250196524),(554,486444288650321940),(555,69823731201487537983512728),(556,1121518367436087494),(557,999917878962077846),(560,14295408692),(562,1085491219684565185),(570,382838957232390169),(576,1843406),(577,67077591801911),(578,574474002033400409435856822470),(581,1135030265628426395),(582,69823915677937673894011027),(583,1040432131183337622),(584,8892375605650314944687),(591,123709689602254),(601,74357830281905344760897734),(605,92914571714612),(611,9076811514592278274198),(612,67077793439838),(622,68726725025851),(633,563003834994483255),(637,382828510462550021),(638,8389099579),(640,8892262985418631422092),(641,486445391383273513),(642,100615448477828),(643,68723839295520),(644,8597155632980245651604),(652,4501505510174120886311),(657,3800484196624749502471),(661,619042261483807790925434208406),(662,1121523316177813670),(666,1071984270166769830),(668,1026939476591943827),(685,62129320009773),(688,1819489987813892140),(689,9076820523440733208726),(692,88255274414892394825711620),(693,25692551701197325405954054),(700,8449626711987856973988),(705,508963388110798895),(710,13503566162689428013134),(716,77380144848956866029813934),(720,68727060865084),(721,67077793480783),(725,16710549528),(732,5132024103121443089840328007811207),(745,454893802491289620),(746,99510097608728),(757,562979093835259945),(766,8389353532),(767,9445872513899338105005),(768,224308627095628),(784,1819489987478298665),(785,463924642386993193),(786,391859901523484697),(806,213856219611140),(807,247727118711201797),(808,213858904293420),(809,19647332212725034982252566),(810,9335097462319832473764),(811,216057927548972),(812,68726255427661),(813,3318039),(814,224851335888900),(815,7748447747163028619411),(817,2292152472784079615701248995540996),(818,70126220933327874010955926),(819,283760315320401964),(820,3318031),(821,51682885427219),(822,3252501),(823,14967038156),(825,3252503),(826,40878426359450087458638480498427609236),(827,1153060608666992819),(828,3350807),(830,1787959290313760772),(831,3350811),(833,67074370428967),(834,842272648067317908),(835,3318049),(837,3219749),(838,3252517),(839,562985691710447648),(840,37936372719621),(842,3252519),(843,1842018978516606982),(844,3350823),(845,216060075294796),(846,8389140539),(847,2140029502323630850052),(848,222657145061452),(849,222105241501740),(850,139105066664108),(851,33852062992223840661471248),(852,74357498236005667501957255),(854,59380540940324),(855,14647120165776485146642),(856,4575080794195117850661),(858,28413077526199610064093228),(859,22542538678277),(860,37782400256209871622873142),(861,3350847),(862,18135842856281025699545094),(863,26391030702085),(864,6107603012),(865,14631419981),(866,6494042131851214160008),(867,623994323909329235074583462020),(869,3252551),(870,3318087),(872,67074571862063),(873,224307217989731),(874,217709342736460),(875,3726625151740757090324),(876,3318097),(877,3318111),(878,3691388975),(879,68723436593188),(880,9445818439365111021713),(881,8560329705973257527462),(882,999917878961037335),(883,32946549349750620708782124),(884,33852284393686771224117264),(885,8523409190731657134287),(886,508960088569397265),(887,4612194980714980483113),(888,7674638256168252850309),(889,8412688192243149996164),(890,508942496047636512),(892,68726725320740),(893,33853944789819434383802372),(895,8560329635047307403289),(897,3136297815085148217364),(900,62128917159968),(901,982941922646356913473246666773),(902,1139543212379906212),(904,756683909819277361),(910,4169464099250867585028),(915,9076811514592278274246),(927,609136625549358428175966994583),(928,382836208453361669),(935,35737819299878),(936,972895730301067411),(938,1013431976379195575),(939,5071218964876397398796687138766994),(940,218254266122244),(942,8560320698771720609914),(949,62128916733969),(981,1121515609998917656),(987,14905478169996619653173),(994,8389378110),(995,1031429330310701221),(996,779213455983067284),(997,68726725189700),(998,6308913214),(999,382838957232504857),(1000,382838957366747161),(1001,74357830281905343284166742),(1002,17531453764973553806098438),(1003,391843406298685460),(1004,62129319690299),(1005,495431697299857430),(1006,9076766462650871070886),(1007,30831076779902308186267652),(1008,34088551882774),(1009,633901773896662857967342469301),(1010,614076294861681134167680811156),(1011,12953575596),(1012,463926291520200745),(1013,119307280056406),(1014,8389509214),(1015,463926290647785513),(1016,60479448473622),(1017,62129319952446),(1018,47834460618772),(1019,8389509182),(1020,968378385771675814),(1021,68725785501751),(1022,79167588868105),(1023,3172948079714691497988),(1024,30240126828564),(1025,35737819283488),(1026,999917327058567313),(1027,117108257234996),(1028,3320765255823988736044),(1029,14631477454),(1030,1745102),(1031,9224493560170953719986),(1032,136903761535062),(1033,119307280253014),(1034,4990007617582055599845310571798626),(1035,123709488152729),(1036,6510305342),(1037,6308741171),(1038,16980230348),(1039,46733808001044),(1040,8043753310768959438996),(1041,436896996973273113),(1042,16980369623),(1043,4990067043843388858156450749726888),(1044,6308716599),(1045,454896551270359060),(1046,35738154885152),(1047,32989040254996),(1048,508942495712092192),(1049,562985691240636448),(1050,1024060),(1051,8389492796),(1052,138555311251642),(1053,131957435981998),(1054,292756517445337105),(1055,46733271146516),(1056,33854018585810625662386222),(1057,3800466176181140906025),(1058,67077793103919),(1059,76171182117838041390874820),(1060,623994323909329235074650570885),(1061,32989040255012),(1062,3689754181594427990020),(1063,23112737947774411899109361344386833404154432815272),(1064,34088551882790),(1065,2072782),(1066,83572547723273),(1067,463926291654434857),(1068,12147925126),(1069,9187302776163004817432),(1070,9224412492627606724791),(1071,9298267022916855414939),(1072,454892702644117542),(1073,16711589912),(1074,11342110805),(1075,1024108),(1076,35737819324454),(1077,9335160511064878760114),(1078,6510305312),(1079,9298185950420471021628),(1080,1153058409375523029),(1081,999917328870719671),(1082,562985691106377760),(1083,508960090515308561),(1084,6494033124651959435400),(1085,436896997308817433),(1086,46732801245204),(1087,633900564823228747904940826758),(1088,9445602263833211363488),(1089,4612194960922965811241),(1090,46732801245209),(1091,83568588398628),(1092,201764276387884),(1093,75868175800576053846638739),(1094,138555311210669),(1095,1135044003616849944),(1096,16711491636),(1097,131956697178221),(1098,4169401045560032829465),(1099,53331481591825),(1100,436871705521209361),(1101,68727664648261),(1102,9999917124),(1103,12818792558),(1104,382836208453320729),(1105,125350030385157),(1106,141303956250688),(1107,68727664943205),(1108,16711491608),(1109,16711606336),(1110,9076770979996205498463),(1111,68726725189652),(1112,8389492787),(1113,68725181546556),(1114,9335115478367811158228),(1116,14228693157),(1117,247720521641435143),(1118,4169419059958408093734),(1119,382843355278901268),(1120,792713258540826760),(1121,382835108740366361),(1122,8707709976289488437393),(1123,79172421296209),(1124,7305658333200229924999),(1125,14462535618802949210158),(1126,5192893616968946859784893688610984),(1127,136903762026582),(1128,136903760986196),(1129,30240126844950),(1130,14362091615),(1132,15905824828),(1133,62129655570480),(1134,62129319755838),(1135,8560320698775009263749),(1136,47833453846550),(1137,108312969494662),(1138,7674638263316085088398),(1139,68723503702036),(1140,72845455256526777146785932),(1141,292768064733552672),(1142,8389140533),(1143,9224480046622218576019),(1144,16711360564),(1145,9445746394417134698656),(1146,71335183677961894102401192),(1147,8389533797),(1148,1126006022332702901),(1149,9445872513900143747260),(1150,8892375604549394137252),(1151,238718270792957957),(1152,60480052568102),(1154,7382507579),(1155,184667377475059719),(1156,8855301943827497287845),(1157,131951059410985),(1158,17531453724441157293981700),(1159,37783101318059662709923844),(1160,1130533264211607716),(1161,1837530776884428881),(1162,123314603001751481291939888),(1163,7933036799935214919816),(1164,61029405556799),(1165,999917878962077875),(1166,62129655570512),(1167,9445872508951535780027),(1168,1130522268155822230),(1169,2361457992901419450412),(1170,119860458823823),(1171,495452588557656105),(1172,67076719501344),(1173,1745020),(1174,292756517445353489),(1175,3624304664),(1176,4575067281746565644332),(1177,15089819488501457166344),(1178,9482765964655509372982),(1179,968371786755506323),(1180,14429888659),(1181,16711589942),(1182,35737349513248),(1183,562985690770808864),(1184,212951378718396210410770571270),(1185,3173083187703512612868),(1186,67624327634982),(1187,222657614962764),(1188,609136625549358428175966994566),(1189,217709812637772),(1190,1837530776884428832),(1191,972895727079120967),(1193,722987208043732522256977526788),(1194,34088551653395),(1195,8523395679932774531204),(1196,9076798002144061317270),(1197,1548413),(1198,131957436063918),(1199,972895723387936791),(1200,67076719501374),(1201,959370086871089316),(1202,12027772588649064611918),(1203,463904850171019311),(1204,463924641380319239),(1205,2089231806845254059076751080964100),(1206,92918531629193),(1207,55531041660933),(1208,563017030878896181),(1209,15101239502),(1210,33853944789819433645621292),(1211,609136020532996765652402487430),(1212,8892375604550803300525),(1213,9187550532977523703905),(1214,1085497268072390820),(1215,1121526065091354820),(1216,100615448576132),(1217,9076770979996407218326),(1218,9187519006128649724039),(1219,1121527164602982497),(1220,62128715882575),(1221,68723839180832),(1222,52232909922324),(1223,391858252256043033),(1224,16040583293),(1225,35737819299862),(1226,436884899660742676),(1227,8523368657784918950023),(1228,14647165178680061501444),(1229,77379554463065167384281233),(1230,9076770979996205965462),(1231,1121518367436087446),(1232,1153058409375654104),(1233,972894631594926228),(1234,436884902143926289),(1235,1153058409979633880),(1236,1153058409308528856),(1237,74357239927539943622721671),(1238,8302007728900203028615),(1239,999917878962151559),(1240,1121518367436087431),(1241,9076838537839242788999),(1242,1121528813937500375),(1243,9335137996365948010660),(1244,71637304344289428509073540),(1245,1139547611097522392),(1246,563003285574262839),(1247,508960090515251217),(1248,68727060881470),(1249,7969714099905477402633),(1250,35738154885168),(1251,35737819324438),(1252,31133160660864922755940356),(1253,1135039063399170237),(1254,9076798003793396162710),(1255,7932955736241568268438),(1256,30225285519868054475153412),(1257,423386197419933718),(1258,72846340961463739788607638),(1259,5192893617573409778599405383106694),(1260,3320765255824324354092),(1261,9445854497302006997205),(1262,959366236768223379),(1263,1153060609606910145),(1264,1764713253186938012756388855562244),(1265,68723033915437),(1266,141304224751712),(1267,508960090515578897),(1268,436871705521192977),(1269,8449563661043385147557),(1270,131957435777167),(1271,68726859505751),(1273,3468379737510098706453),(1274,9335174030110903541973),(1275,16711491638),(1276,53332152950809),(1277,53332153065504),(1278,9335174030110769184956),(1279,292768063391211537),(1280,463893304023654407),(1281,77380587593332631719485585),(1282,33539064520742),(1283,391843405828882440),(1284,51682885181459),(1285,508963389050462263),(1286,16711491648),(1287,16711688216),(1288,72241841050086835198623894),(1289,563017029335531597),(1290,16710631448),(1291,16711688244),(1292,423386197419933721),(1293,1080943082923106385),(1294,4990064567963310287404147288637574),(1295,68727664549933),(1296,84023517582450822507331602),(1297,7382720599),(1298,9076838520244908998791),(1299,2072660),(1300,37782437136186119910039598),(1301,9335174030110970544343),(1302,436884902143983641),(1303,30829305680793252013326340),(1304,247606143699950350403966746630),(1305,60479649800254),(1306,14905261978522136944672),(1307,616566683931880379303698219143),(1308,495452587550883862),(1309,56628540252207),(1310,999917878961954963),(1311,454892702778335252),(1312,1040457422433755271),(1313,1918569482702643314692),(1314,391847256133115929),(1315,68725987008574),(1316,9076870068535266394247),(1317,2072663),(1318,463904850171043881),(1319,3726625139097782788121),(1320,499951789131743254),(1321,454892702644117512),(1322,292764215905984532),(1323,116561924366485),(1324,391843405828792327),(1325,549493036447842323),(1326,14647264289761727758386),(1327,74357793388417197140197542),(1328,3099161103420054618116),(1329,51681207705638),(1330,9187491977934352736390),(1331,463918594737496105),(1332,3210116305033915342873),(1333,6715006702730659307545),(1334,1842007985816510510),(1335,3800484172986658979881),(1336,31131795439656287464644612),(1337,25993934493259411985842180),(1338,29139474219027),(1339,463906499438485545),(1340,563012082741026871),(1341,1121513419298078873),(1342,14160666644),(1343,15436669071),(1344,2089231806845364757556692634509333),(1345,17531453733450004876681220),(1346,14966177854),(1347,34088820334630),(1348,67077122302031),(1349,454899299512557576),(1350,382819713698390024),(1351,563012083143811134),(1352,19647295310230786880356356),(1353,62128782958640),(1354,283753167957860360),(1355,13429734148748914237484),(1356,508942496182009897),(1357,819711761392771113),(1358,27203708975711765798461486),(1359,117661570228375),(1360,30829748429675369062522886),(1361,68727664943181),(1362,222105711403052),(1363,1035927974215852073),(1364,116561924366483),(1365,292768064666411025),(1366,609133602681357525397862727783),(1367,91813382119446),(1368,62129319690278),(1369,62129319952422),(1370,56631426015279),(1371,19647332235249081842548777),(1372,391835709247488007),(1373,71335183677961894102442152),(1374,9187487474335262343351),(1375,8191178622027588354190),(1376,34155880939180379420876841),(1377,16711688246),(1378,16710631478),(1379,16980279383),(1380,609138438938101360918879723692),(1381,68725315878991),(1382,8389255239),(1383,8191286718314249896081),(1384,8301967182756507205777),(1385,1783494176277905440),(1386,9335083949870810767524),(1387,609121814252443034781590454304),(1388,609139043400997663483308130470),(1389,32989308690452),(1390,30830818381368988665061396),(1391,136903762026592),(1392,119860794851527),(1393,1031444175731146949),(1394,16980328654),(1395,139102448779348),(1396,139103254085719),(1397,9187239704876829548569),(1398,1819489987612450848),(1399,51683154124822),(1400,6107619350),(1401,30240126918697),(1402,463901001746030614),(1403,648571675406966806),(1404,9445872508951536099516),(1405,8707908163813708079317),(1406,1819488887765319724),(1407,81917643235364),(1408,508963389050380329),(1409,508963386433019926),(1410,14905478154053365456928),(1411,238713322386694149),(1412,13503521121195059208270),(1413,62129319927895),(1414,1842001386330562566),(1415,109408789782566),(1416,72544109497576526230200526),(1417,8707894651364685815941),(1418,12953509940),(1419,463922444504342535),(1420,16711360576),(1421,819708464334381081),(1422,609138438975003871658447847592),(1423,16980295765),(1424,70126220964835477874401430),(1425,9076870067984168173734),(1426,62128715849790),(1427,62128917176382),(1428,70126147164344535259332741),(1429,1121527164602982598),(1430,1139528367697477686),(1431,963875881494421568),(1432,1121523316177797284),(1433,68916667739741308687400985),(1434,1121528813870391512),(1435,25994783133577488414113798),(1436,9335083949870273822884),(1437,5704417299),(1438,5704687635),(1439,126457864577158),(1440,7382458423),(1441,436884899660726280),(1442,623997044287584786718045962432),(1443,131957436031150),(1444,436884902009823257),(1445,14905532197249095278647),(1446,77379554490087315307290784),(1447,4612194980714175078420),(1448,4990044760015396988735327860834459),(1449,343045836609978962927497184727134756831365),(1450,74357276793990548076806291),(1451,68727060684848),(1452,454892702174224403),(1453,1121518367704539289),(1454,8892375604550803497156),(1455,9187564042126802657476),(1456,1108005919353659542),(1457,1121514519011033236),(1458,1076479072627450006),(1459,2535452245765937192140834678652932),(1460,74356907868128918665109651),(1461,69521425955105635625517190),(1462,7969714099905612546181),(1463,118207768879236),(1464,9445818456959042117792),(1465,9445602264932790157472),(1466,37783433377467387991244846),(1467,16624611785777595736539140),(1468,8523395679932775022742),(1469,1031446924644491461),(1470,436884901674033174),(1471,436884901674164241),(1472,508963387104223270),(1473,131957436039359),(1474,14228693133),(1475,9999646744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689654,get4 s2689654 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689654 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16545908a9f0dc5 0x9f427a82af0376 0x2d741d741238246 0xbec2f2842315c6) (w 0x14bc1ce804b056a 0x12444bc81eb04fa 0x163c2f7812309ea 0xbc60df81b2855f)) (q (w 0xbc417dc8df001d 0xabc29b82f1837e 0x17bc09184f5014e 0x3c0cd82fa855f) (w 0x13d4178853285f7 0xbc62f78123014e 0x1b8c0258b211075 0x9f427a82fb037e))) (q (q (w 0xabc1788123014e 0x29c17d412385e2 0xe6c35442af89ea 0x163c2bd42f18bde) (w 0xa6c28683af0642 0x3c01688e30706 0x6cc287402d89ea 0xa640f581ff005a)) (q (w 0x17bc29b85310376 0xbc415780a704fa 0x15ea016c4f50246 0x17940dd82170c36) (w 0xebc0ff842703d6 0x14341dc83830536 0xa64007819b0a1e 0xabc053827d0bde)))) (q (q (q (w 0xb41ca84f505e2 0x14f43c7402d8246 0x109c43540a7805a 0xebc1c18b388247) (w 0x1b0409341b38336 0x9243168a2d1526 0xdd439687450ee6 0xa643e385108533)) (q (w 0xec42ba83370bf2 0xadc15d89cf0bca 0x3c0838429075e 0x13d42f781230366) (w 0xb4294854104fa 0x29c22083950736 0x179409b860a8533 0x41c21480cb0cbe))) (q (q (w 0x4de13e84f50bde 0xa6c197834f0fb9 0x4dc007819b01b6 0xb4294827d0bde) (w 0x4de14c83ab0736 0x179214cc9cb0a21 0x17bc1d784270912 0x4dc1ca827d09ea)) (q (w 0xabe42c829a826f 0xa6209bc1370f09 0x1e4214cc2970666 0x1e1a17dc02d0a7e) (w 0x1e1417d8301800a 0x12c2824137826e 0x66c0cc834f056a 0xe1414c42fb84fa))))) (q (q (q (q (w 0xe741d48103001e 0x13d41a882b50096 0x14a42f7813704fa 0xa660eb802d0a7a) (w 0x14a413e82fb12c5 0xa6409b85ef005a 0x1424251847a8533 0xf1c1d742fb8536)) (q (w 0x2d421cccb130912 0x3c08389dd095a 0xe5421085e50732 0x17bc09b82990736) (w 0x182a09bc27d09ea 0x27745aa8493095e 0x9f421085e5020e 0x272a083c5ef09ea))) (q (q (w 0x2c4c14d8619078e 0xfac5c142998336 0x6fc231853b139e 0xa62087c5ef021e) (w 0x41c007429981c2 0x10842f2810f0532 0x14f413e84f50bde 0xa6a083c137005a)) (q (w 0x8ba087c1990662 0x17bc0f58ac90376 0x182a117c13704fa 0x2d54249822f021e) (w 0x23bc067827d13ba 0xa6608184f50bde 0xcc630583ad0b2d 0x9f40cc832f0535)))) (q (q (q (w 0xeac5a989808733 0x179414c822f0c16 0x14fc2f784f504fa 0xbdc17d4425805a) (w 0x41c016853f084a 0x17bc27a827d0bca 0xeba17dc2bb0732 0x2b240f585950956)) (q (w 0xbec3028607021e 0x13d413e85e5026e 0x12b44e5410f8bde 0xbec56a83ae85f7) (w 0x108c57182970a22 0xa6c0cd8980852f 0x8bc0f58595052e 0x9f427a85ef1592))) (q (q (w 0xa6409b802d0a7a 0x17bc512410f821e 0x3c0cd8684852f 0xbee14c827d052e) (w 0x15e21ccc1e90b2d 0xd3c17d44238332 0x13d41c08423021e 0xe64084822e85f7)) (q (w 0x38400781bf0a76 0xb429e85ef05f6 0x108c1d48299026e 0x1ed217dc4f50702) (w 0x1eb451983998946 0x15fc19b84af0fee 0x13d42f781bf0a76 0x9f414b8107026e)))))) (q (q (q (q (q (w 0x15dc190810e820f 0x66c5898b530536 0x41c00780e10576 0x14fc13e84f505f6) (w 0x2c2070c299005a 0xad2058c42910be 0x13c083c53b1706 0x73c0078051033e)) (q (w 0x17bc0bd819b03aa 0xb429e827d09ea 0xcbc117404f826e 0x13c14d810f863e) (w 0x1e1c124810d04fa 0x17bc3c380b1000a 0x14053827d09ea 0x13d42f780b0809f))) (q (q (w 0x264415a40a784fa 0x2c600781bf0a76 0x17bc087829b0336 0x1d3409b827d09ea) (w 0x142a08747014e 0x13c3a3810d005a 0x1e140168541000a 0x36c058404f81c2)) (q (w 0x9f42f787930196 0x13e027813709ea 0x14053c10d0f0d 0x13e070804f0f0a) (w 0x1e4402782b70ee5 0xaba027c02d0a7e 0x2c6007819b0666 0x1e12053cac7014d)))) (q (q (q (w 0x38405340cb963e 0xf0421140a7809e 0x181c265822f075e 0x1d442f2846308fa) (w 0xaec06581230852 0x14fc09b80e1014e 0x13d413e804f005a 0x6fc083410f8bde)) (q (w 0x32c09181b3001e 0x14f409b80e1014e 0x13d413e804f005a 0x187a083c10f0bde) (w 0x15dc1a741b389d2 0x149c15a83330366 0x17bc23185db04fa 0x32c08384cb08b6))) (q (q (w 0x4dc070804f014e 0x6fc05841b3805a 0x4dc0d980b18a76 0x17bc27a827d009e) (w 0x2d9405841b3821e 0x32c08381b308fa 0x4dc07080a70576 0x9f4027802d0a7e)) (q (w 0xb608785ef09ea 0x2cc2027cae30a15 0x13d4571804f1372 0xf144bf40a78a7e) (w 0x7a430540b18792 0xed440440cb9076 0xd9c1b186150422 0x5fa070c98b0d3a))))) (q (q (q (q (w 0x5e44cd410785d6 0xa8445c870c821f 0x15ac21b41378ada 0x84c36e888882f3) (w 0xd840f9861082ff 0x8743f641b3861e 0x4cc0a542118f8a 0xa662668754845f)) (q (w 0x2b42157c4d116b5 0x14f425942b582de 0xf1621389aa85f7 0x12121e4c42916d1) (w 0x5841bc4423872a 0x56e27a815a86f3 0xd22212c0b514e9 0x267433a43498222))) (q (q (w 0x12162f8881488f7 0x2c72244c5550541 0x87e2dd8533043e 0x1632249c02d0ea5) (w 0x180438383a70982 0x20dc0fb884a8967 0x17ec5ba44d58622 0x1e94003879889d3)) (q (w 0x132625e84c88a0b 0x1e04288cb2f0ee9 0x14a607f800e8a4f 0xbb617682eb054d) (w 0x18e42b6891111f5 0x15ae0c1884a8a5f 0x66c0c981b7043d 0xa844be84f50bda)))) (q (q (q (w 0x15244da41b78a7a 0xb3c19f87728af3 0x17be16787728b77 0x1d4c07685bb054d) (w 0x16ee002879114d2 0x143c8833f1419 0x3b415385bb0e8a 0x16ec13884ba8b77)) (q (w 0x28d45a583648977 0x39c3eb80b70c42 0x16405e811c8b77 0x1d145348a168c03) (w 0x181e00287910ee6 0x49a308c3bd11e5 0xf3c3f64615931a 0x87429243d187a2))) (q (q (w 0x153c4da421d842a 0x54c12688028c37 0x184457088f28c5b 0x19d60d38b808cbf) (w 0x1fc2342c39d0455 0x2436346a98a3a 0x13d411589490752 0x1d1e56083188dc7)) (q (w 0x8ca3a6c39d1291 0x14f40de8535008e 0x1d463278a908467 0x28bc38082490425) (w 0x118a3aac0e90cfa 0x44007839b1646 0x67c25a857f0eaa 0x2814414890512c2))))))) (q (q (q (q (q (q (w 0x2554498893905de 0x1efc2f681f1067e 0x3a43a8875f01c6 0x25545a487ad16fa) (w 0x55c40186dd067e 0x253410947559046 0x25840d886990e0e 0x24c41778a05120a)) (q (w 0x3a43a881f11032 0x255440186dd16fa 0x14540ab8b49067e 0x25845ba817e8ebf) (w 0x5fe2fd87f7060e 0x206436e85150ebe 0x55c40181f1067e 0x1b740bf475f9692))) (q (q (w 0x5fe0f8833f1032 0x9341cb823d0e3d 0x1c1c1d88213075e 0x1a4c34c800f0d36) (w 0x67c51781b10022 0xbbc502890512c2 0x5fc3aa8931093a 0x1e9c3ad874b1272)) (q (w 0x38c0f888191046 0x1b745be80e90ea2 0x2d2419f89551006 0x28820bfc75f02ae) (w 0x10641d389d90cf2 0x24fa11ec5cd082e 0x12dc4a64397847e 0x12f4108469389be)))) (q (q (q (w 0x1a6e47082a68d33 0x21143e28aa31451 0x2223a5c5fb06c2 0x6543ae408984c6) (w 0x13d4235854d0816 0x1d5605b86a28ea3 0x26a2031c0630255 0x159c1d1475b8c92)) (q (w 0x184a2b3c6fd074e 0x41e2fd8867020e 0x138a37ec07711d1 0xed430740e181c2) (w 0x18e4030475d89b6 0x159e1ed856680c3 0xaaa3afc4b90799 0xcfc0d381ed0dca))) (q (q (w 0xb840368b6c8dcb 0x28623e3c0fd0816 0x147a3ebc0ed14a2 0x251431547dd87a6) (w 0x28e240ac33f034e 0x14f44bc48238fae 0xd0c17a486b89ea 0xb82444c60304ee)) (q (w 0x8ba45bc12b00de 0x97e12b825f0fce 0x2dda07fc0ff132d 0xc943a948b984f2) (w 0x2386018874491af 0x1ba2474c51d10f5 0x2fc47348f380b6 0x2bcc50288f29207))))) (q (q (q (q (w 0x29bc2b581d103e6 0x7ce0d381830a06 0x1f9c1a685710b31 0x12f450c436986d2) (w 0x1e1405f89e88a07 0x1c5c281878710e2 0x1d8c3a2863d0dc2 0x1e1a2b5c5490586)) (q (w 0x240c3c288710a06 0xda42b54599834e 0x1e2c2a485990606 0xd543c681a703e6) (w 0x1e3c16187630c7a 0x21421b4c745142e 0x16440a7856b066e 0x15ae1618763130e))) (q (q (w 0x1e1c52788710f09 0xca2281c63d0a06 0x140c3c5432986d6 0xb0c3b187450ad6) (w 0x1e1a1b5c5f30742 0x22843c28871148e 0xdcc1358af68a07 0xca428183370546)) (q (w 0x183431e84f70306 0x2aea281c5f30742 0x227c1b9456b8b5e 0x15fc2c8814f0ad6) (w 0x140c3c5898709ea 0x17ec1b483a106d6 0x1d8c31e82890be6 0x1d1450b878f0586)))) (q (q (q (w 0x29a4513436985b2 0xcb44fe436b8e8a 0xdac3c3863d10e2 0x140e51f878a8743) (w 0x21c43c280bf0742 0x1e1c3a282710c7a 0xda43c982d906d6 0x285c3c782c30ec6)) (q (w 0x1e340f9878a86d3 0x1d141b485430a92 0xd54161876305b2 0xb6c396878f142e) (w 0x1e1c16c860683e7 0xd54238846b0f0a 0xdae251878486d3 0x1cb43c482d90c0e))) (q (q (w 0xe861aa82db03e6 0xda41d08b710f0d 0xb6c3c7872d0c7a 0x58c56181f30f12) (w 0x1f143ae89d883e7 0x259a1b4c5fb09aa 0x193c33e43a1868a 0x13f618484fc8b33)) (q (w 0xa9c17682150d61 0xedc37d42158552 0x7c27f86fa8b5f 0x13fe40088af086e) (w 0x28fc0c0889b0df5 0x278c307887d086e 0x181e21985cd0b8a 0x5260a483ed0289)))))) (q (q (q (q (q (w 0x39c26f809b0629 0x55444c889713d2 0xfb613a8a5a862b 0x2322bec3c70af9) (w 0x10cc21b889b082e 0x184c43e81f90306 0x1e4c1e585fb115e 0x1d4c25187850952)) (q (w 0x1d4c05f8481056e 0x1cb415f82b70e8a 0xf2e16084a30f0a 0x1c5c37dc32d0dc1) (w 0x117243ec63902aa 0x1e1423e80bf14fa 0x43415b8753095e 0x12d425e87870be2))) (q (q (w 0x1cb41a5887d09be 0xafc3a242b78f12 0x20dc0fb829290fb 0x27a43a241f78622) (w 0xa4e13582670e2e 0x4f403881090291 0x20c28080970de2 0x12b41d78071880e)) (q (w 0x27a43c287170936 0x1cb43c786070526 0x250a149c1630e8a 0x215444c8315120e) (w 0x1c218ac72d0e2e 0x12b41d7831504d6 0x2d414587850936 0x184c14980bf0176)))) (q (q (q (w 0x1e4c1a5829d0bf6 0x1e240f9878f056e 0x1d14160872d0796 0x1c658a82bf02c6) (w 0x1e8a135c55510cd 0x195c465429395d2 0xafe31e8596856f 0x2cc428683810af5)) (q (w 0xc560ce853f09ea 0x1f2428682070411 0x8261e3857a840f 0xe061cd873f132d) (w 0x14062cb81e511e9 0x10222dfc04d0b7d 0x66c47a4409805e 0x211c2bd83870a1a))) (q (q (w 0x7940de839d0752 0x13d458e85330a62 0xafc2e08596837b 0x7941c383a90776) (w 0x142c55d88f5005e 0x181e4fa8136857f 0x18f60f0831915d9 0x10f421c888b11dd)) (q (w 0xeec0818387075e 0x14342e0802f11c6 0xb1c2b5858f0bce 0x14fc27a897b005a) (w 0x10ae21583ae8207 0xe141d781ff08ed 0x15bc0f5842b001e 0x135c2f381030ae2))))) (q (q (q (q (w 0x13d44bd858f0922 0x2b5a081c1110a7e 0x40c0df89850096 0x1d4c0ab830d0bce) (w 0x86a025c5f5005a 0x1d4c025897f0aaa 0x11c460404b805a 0x238c1dd84110082)) (q (w 0x142c28685c10406 0xab40f5852d0ae2 0x17d402582850506 0x163c24884d70bce) (w 0x13d44bd82c70ad6 0x1eaa023c02d0a7e 0x15fc4f7404b93de 0x40e27a853f12f6))) (q (q (w 0x204c3c980470e59 0x11e3c985f30206 0x10a4407883908b9 0xbc40e688e3050a) (w 0xbc0f389ef0f0e 0x16b4285850d11ea 0x1e4c02382c71352 0x25ec2bf802d0bce)) (q (w 0x25fa023c53f09ea 0x13d44248385078e 0x2d451841038a7e 0x40c0074203851e) (w 0x40e27a85e711de 0x11c1aa84d70eb5 0x15fc217804a8777 0xeec29f84f512f6)))) (q (q (q (w 0x1e4c1dd84d7157a 0x179c19888ee8097 0xc540f381e509ea 0x28dc00743c7805a) (w 0x11dc18a81e5078e 0xb4163804b0222 0x14fc27a897b09ae 0x23d2025c3bb008e)) (q (w 0x2d1c36343c78af6 0x73400782851642 0x25ec025846705e2 0xeec023853f09ea) (w 0x1f0c227879c8097 0x1e4c0ab8874839b 0x24c39681cd0e22 0x119c2cb82250462))) (q (q (w 0x2c41dd897b08de 0x14fc26b83a91622 0x654011804709ea 0x1d4c02583831662) (w 0x179c1d48685005a 0x24023853f09ea 0x27b44bd40b18096 0x103a0e6c53f09ea)) (q (w 0x734049423187c2 0x14fc27a897b0462 0x86c3c941cd89ae 0x211c471850d0aaa) (w 0x13d401687530162 0x2400580470a7e 0x231c2d340478096 0x2424025c1cd0e22)))))))) (q (q (q (q (q (q (q (w 0x2cc42aa80270046 0xd544bd857f12fe 0x11c163802d089a 0x12a058c4f50a7e) (w 0x143432a855504da 0x2c447180250052 0xfac231844d0852 0x8ac0dd82b30752)) (q (w 0x25ec2bf85e70a6e 0xb4163804706aa 0xa629f84f505e2 0x79447a85751039) (w 0x25ec01483951076 0xb1c023853f09ea 0x11c5258787005a 0x12e1598b648053))) (q (q (w 0xa63b180290f1d 0x165c0f2861d11e9 0x119c43884210846 0x13d429f802d058e) (w 0x73652587868163 0x25ec01480b1008e 0x1d8c023853f09ea 0xa63b180470c0e)) (q (w 0xb4163820113f9 0xa14214880e808f 0x14fc27a82f111c6 0xb0c01487728163) (w 0xacc22f40298ec6 0xea400486848403 0x2cc44238205033a 0x14fc27a85e712fe)))) (q (q (q (w 0x9b623587888463 0x1dcc3c2830d08e9 0xeee3a98793050b 0xeec395885b106d) (w 0x8140ce802b0f26 0x25fc2aa8b3102f6 0xeee161802d0592 0x15d41d784970f11)) (q (w 0xeee1dd839512fe 0x1e5c38d80bf1079 0x11ac3a487790e66 0x25741f780930096) (w 0x14c40dd89090456 0xac01183bb0a6e 0x2cc40138205033a 0x1d4c27a85e712fe))) (q (q (w 0x14fc16482c3005a 0x48c26386488047 0xae1c183ae804f 0x23d40f389e50c15) (w 0xe1c21483c30bca 0x9c571802b001e 0xb0c17889a9055a 0x14cc0868023005a)) (q (w 0x14fc2f38531072a 0x2482013c26d09ea 0x23d405881e51076 0xb429f84f50a1a) (w 0xf0c5b083ae8097 0x9c1368b650096 0xa42f38023021a 0x2c36340238ec6))))) (q (q (q (q (w 0x9e08185e5085a 0xcc44c282ad075a 0x79c41d815b0b2e 0x179c31983c703ca) (w 0x26a4016853f09ea 0x1e8c52586488097 0x12e1e1804a8127 0x26141d481030d8d)) (q (w 0x79c41d85970662 0x143447a802f03ca 0x13d404986330096 0xb4161853f1352) (w 0x24e05f87f48097 0x1e8a058c02d0461 0x9a081ca4b0c66 0xeb41e381e70c16))) (q (q (w 0x6fc156839d0752 0x2c402585330a62 0x13d42f389a90206 0x1792013c02d0a7e) (w 0x79c216860b055a 0xeb41c383c70016 0x11c453282310752 0x14cc0df8531005a)) (q (w 0x12e27a85e70a7e 0x10e41e3888d101d 0x21fc11883a9075a 0x11dc29f84f50bce) (w 0x9c0258649055a 0x6fc298802d0586 0x13d42f3853f0a66 0x10b4156880e8097)))) (q (q (q (w 0x1b1c0f3800b0662 0x6ec1d483ad078e 0x13d42f385370456 0x2c6238802d0a7e) (w 0x79447a83c3078d 0x13d411880b11076 0x8c2058c02d0a7e 0x79447a83c70786)) (q (w 0x40e29f84f51076 0xcc43cb84390bc9 0xf1c1ba81e70126 0x6ec15683a9108e) (w 0x1ccc08185370456 0x13d42f3804b0162 0xb43a980270a7e 0x1e1c3b180290046))) (q (q (w 0x9e3b182c90046 0x12e3c280070f45 0x8e01181cd004d 0x15b44dd8afb008d) (w 0x25c2013c53f09ea 0x17ec21d897f0aaa 0xb43a984710ef2 0x11e01387930586)) (q (w 0x24e3a9821b0ef1 0x8bc1d783e905f5 0xd3c27584e50932 0x15542b881eb0126) (w 0xb42f3897f16be 0x13d429f84910586 0x2332049c0270f26 0x203a058c50d0812)))))) (q (q (q (q (q (w 0x502081c609090e 0x40c216885d05ee 0xa0c00580af09d6 0x15bc0f58a57070e) (w 0x18ec5c280b10ae2 0x124401685e708d6 0x24c3c484f50a7e 0x23b43bc400b808e)) (q (w 0x1e4c0058b35008f 0x1d4c1618023004e 0xb1c0148763005a 0x251c0ef400b8ec6) (w 0x9e0c186f88047 0x1caa014c4af0ee1 0x1d12016c2c90586 0x27dc3a240938dde))) (q (q (w 0x2c618783da815f 0x27dc56280930f15 0xaf43a940938016 0x24e3b180930247) (w 0x1e4a0adc0bf0f09 0x1e3c049819d8952 0x1e4c377878a8127 0x6fe26984628377)) (q (w 0x252c3db41e7872a 0x2d0c02b82fd0eb2 0x55c415878509f6 0x115451f855904ea) (w 0x1e3c3b182bd0ea6 0x1d14005878b0b56 0xaf43a9815b13ee 0x12bc2d58ac50ec6)))) (q (q (q (w 0x2c0dd877282b7 0x56c15e87530f1e 0x27dc3a287630586 0x6ee018875282b7) (w 0x1e22102c00b0f15 0xa12049c15b0126 0x1e4c3a282050306 0x1d4c2f389db039a)) (q (w 0x150c3c4863b057a 0x26d416382c30126 0x1cb404985430f12 0x8020adc7630592) (w 0x1d8c0ad85e701f2 0xacc2ef81be8403 0x163c1ca87d312f6 0x150c3b184410bce))) (q (q (w 0x7f20dfc15b0126 0x27542b9861f0a56 0x17842ef887301f2 0x56c04985430bb2) (w 0x1c5a0fec763021a 0xcdc1de89ff1406 0x187c302827b075e 0x4344ea85730646)) (q (w 0x3e453e8872840b 0x12d40fe8491040a 0x1cb40ab80bf09be 0x119c3b987850e8a) (w 0xb2416189f7134e 0x150c3b182bd0ea6 0x1e4c0df815b0126 0x7f60e68792837f))))) (q (q (q (q (w 0x113c3c241bf837e 0x269c3c384670ee6 0xaf43a981bf0586 0xb2439680930ec6) (w 0xc3412142058ec6 0x1c9439a802d0306 0x27dc15e87530016 0xb60df87630592)) (q (w 0x94436f892908a5 0x55c0f0818313de 0x1e2c10dc7530bf6 0x166c00585150ee6) (w 0xb0c0df8205005a 0x24c0ad8763057a 0x24c452802d815e 0x81622781ba837f))) (q (q (w 0xfd44fb872d0e8a 0x8be0df815b0016 0x4345b08aff1041 0x1d143e9830d0306) (w 0xaf416382010ea6 0x1e1c3c2842108ce 0x150c00585e70f16 0x8bc0df87630126)) (q (w 0xb431887928403 0x806100802d8126 0x16ac4fb821b0e89 0x2c28a82890f16) (w 0x6fc049815b0b36 0x1d4a005c02d0402 0x1f42005c00b1276 0x1c3c9802d861a)))) (q (q (q (w 0x56e1e089ea8127 0x13d42d6850b0a1a 0x8062458140837f 0x165c4a483a90b71) (w 0x268210dc4f51076 0x33c14d422f8c66 0x12dc57740cf8502 0x90e19c868e8463)) (q (w 0xa9c15280391281 0x67c332427584e2 0x9ee4e3886901c6 0x16fa140ca8512ad) (w 0x2c14e85e709ce 0xa0e4d4853f09ea 0x14340cd84a70d8d 0x209a142c53f09ea))) (q (q (w 0x1b8c142820903ca 0x13d4005829d0bce 0x22e415542098a7e 0x9c455b4285854e) (w 0x255a159c30d055b 0x23b43a942bd8a52 0x12a43c982d505e3 0x283c3b9872d0f12)) (q (w 0xbee1888b6685ef 0x3ec4ab4331851a 0x3f419540fb857a 0x134c22c42bd872a) (w 0x165410d432b872a 0x14fc005829d0bce 0x2e406082fa8673 0xace19f82b2873b))))))) (q (q (q (q (q (q (w 0x1d4a17fc2ff1661 0x22a43a243a981a6 0x285443182f08777 0xef6257879885e3) (w 0x12f4409840b0f0d 0x14fc4a480090c5e 0x179c2f9878b09ea 0x2c19f88a9053a)) (q (w 0x15fc39682f7142a 0x14121e3c3e707d6 0xef21f0c46f08e6 0xaf43d243bd800e) (w 0x261c3dc83e1077a 0x1cb417b82f1078e 0x2b8c2108a7a878f 0xf9e4dd850087c3))) (q (q (w 0xf841d787a10aea 0xbc4454846f05aa 0x14fc27a83c70e5a 0xf8617b878b130e) (w 0x285419f8a330f29 0x2c17b89870afe 0xfa416a80a687d3 0xf843a68009075e)) (q (w 0x22a4005829d0bce 0x14fc27a83c70e5a 0xb541f340a78f16 0x1e4a1f0c53f09ea) (w 0x29c17883e7963e 0xfa62ba83e0814f 0xf941c18b6f0501 0x135c45483e90c92)))) (q (q (q (w 0x2854005833f06aa 0x26a417b89870afe 0x29c1d7872d08de 0xabc053c3c70f16) (w 0xef43d242818e5a 0xa0617887b90502 0x2c19f88d50c5d 0xa044c3857f142a)) (q (w 0x18741f0438385ee 0xbdc4c380a7075a 0xe0c23789a91152 0xe1a1dec2810e5a) (w 0x25fc01788e30152 0xef432485ad0a1a 0x11bc21389a90702 0x13d429f89870706))) (q (q (w 0x1cb405383ab0502 0x22a4005829d0bce 0x28541aa82f709ae 0x2a61788792814f) (w 0xa0605489bb0f1d 0xa043a2824914a5 0xb54095875300a2 0x22a450a80fd02be)) (q (w 0x174c3a94051814e 0x144059800b01a6 0x1464548745014e 0x1443c38ac70151) (w 0x2044028c0a9095e 0x1442398793158e 0x1e4a028c72d05e2 0x2a63b980a7937a))))) (q (q (q (q (w 0x40a069cb330f45 0x25f402781eb052a 0x13d42a185910b5a 0x12d422c404f90d6) (w 0x34c1d7839509be 0x2c02881570dfe 0x1d0c37f80308207 0x2c16980510206)) (q (w 0x1bc400741038a86 0x10fc2ef804d1492 0x1c6c20380830122 0x1de414e815102a6) (w 0x15f410f404d8b1e 0x14c458e83df03ca 0xbc21f40918b1e 0x17842ef829b0de6))) (q (q (w 0x13441683030122 0x14e40818779075e 0xb4c02882cf0946 0x179c2a1800b053a) (w 0x261c2c7804e805f 0x128c4d3802f0f12 0x1e244fc8772805f 0xebc195805101a6)) (q (w 0x126c256802f0eb6 0x128c16784af01be 0x2382017c75305a6 0x1e22026c7890882) (w 0x14fc220875311c2 0x13e028875305a6 0x1e4c048c2430b75 0x1dcc3c28157000e)))) (q (q (q (w 0x13c06987450f12 0x1d4c16980510016 0x2432027c53f005e 0x2a2c0e98a8d09ba) (w 0x1e2a06fc0ed0c02 0x40e0ce878f11ee 0x1b1a027c04f0a7e 0x3be27a81bd01de)) (q (w 0x1e1210fc04f1689 0x87c025878705ce 0x87e017800b00a2 0x1e1c19f82490e95) (w 0x8bc3c987730f1e 0x2c1698745043e 0x1e2210fc753009e 0x1d1402880310206))) (q (q (w 0xac598403185a6 0x8245a241038336 0x87c16984410062 0xc63a9802f009e) (w 0x8264a58b250da9 0x1d143c788950f11 0x87e00580510ee6 0x13c4d080310c66)) (q (w 0x1d4c167875305a6 0x34c37f87888063 0xf64093404f8ea6 0x2cd4026804e81a7) (w 0xc416980510a86 0x102a026c00b0ea6 0x261c2d6897d0336 0x1c6a027c4b5134e)))))) (q (q (q (q (q (w 0x940718143125a 0x27342d885b3170a 0x66c081850d1662 0x12d418e84f50816) (w 0x2cd402787790e92 0x179c2a182cf00a2 0x1de2027c9a705a6 0x26ec59a87930ff6)) (q (w 0x13e027800b059e 0x16b44bf815b12f9 0x13e4d3804f130e 0x150c4d381bf130d) (w 0xc40178753009a 0xe2c0df8b2a8207 0x40c3d187970c4a 0x2cd44d3804d009e))) (q (q (w 0x2c01780310a86 0x1202017c75300a2 0x14408884770b1e 0x18ec1414031805e) (w 0x14408884770062 0x13d417f4031805e 0x32c371404d8a7e 0x10b40268295101e)) (q (w 0x287400680ef0756 0xa7429f84f505a6 0x1d5a027c5e70016 0x25fc14a84970c32) (w 0x13c25283871662 0xa7450e800d0012 0x14fc2f384f50016 0x1c3bb400d85a6)))) (q (q (q (w 0x12a40de404f8eea 0x1440888477001a 0xa7429f82d3005e 0xc42f387530016) (w 0x1a7a006c02f04da 0x7844aa88bb09f6 0xba018c33f0a0e 0x46404840cb84da)) (q (w 0x155c12480df0866 0x2abc29a4091882a 0x120c1c5833f0afe 0x12ec3a240df8c4a) (w 0x2c028878f0122 0x150c2fd80de8123 0x14400580ed0122 0x1e2c1f387870ee6))) (q (q (w 0x363c280cb001a 0x32048c1d70ea5 0x1d4c167802f15be 0x2a625780a8801b) (w 0x2c3c284670f0e 0xbe01781f3001a 0x343a988e100a1 0x1f8c2c886a48197)) (q (w 0x32c27a898710d6 0x1e3c2a1863105a6 0xbc0068753000e 0x3be19f87f681bf) (w 0xbc02882e70015 0x15fc077402f801a 0x1e4c00580cb130e 0xb4c017800d01be))))) (q (q (q (q (w 0xbe0f987730ea6 0xa9c142855f1161 0x37e2f787528197 0x136a077c5850799) (w 0x285c10f4103897e 0xbc2cd800d09ae 0x25ea006c75305a6 0x115c2c784d30ac6)) (q (w 0x38c24e84b1075e 0x7cc3b9815700d2 0x233c2f3859b0a86 0x1440888a4b11a2) (w 0xbe2358789001a 0x233c13d845715c9 0x292c3b9846b093a 0x2c0288111001a))) (q (q (w 0x1d1c27d82fc8233 0x151c29f87450f16 0x2344028800b001a 0x1a407280e90232) (w 0x9c43b981570f9e 0x1440068a4b11a2 0x1e24017878f0016 0x7a4427411988d6)) (q (w 0x261c10d833903ca 0xa742f384f50a7e 0x140c00682890016 0x9c408c82d90e8a) (w 0x292c46880bf119e 0xbc005800d00a2 0x7f4412846b0f12 0x151c16f402f8c1a)))) (q (q (q (w 0x444005829d1342 0xbc006828900a2 0x49e0cf82a88233 0xe545b2852d01c6) (w 0xbc006800b04e2 0x1340bd88a08287 0x2ca4007842f1552 0x50c11580f9044a)) (q (w 0x14fc2f38a27130e 0x18d416f8a4109ea 0xa24005829d1352 0x26ec0288111001a) (w 0x2ac5b0404d805e 0x15d430b83af101e 0x3c214804d12fe 0x8ac11280f91652))) (q (q (w 0x26ec2f38a410286 0xb7c29f898709ea 0x2c14e89a90c6a 0x444017800d0512) (w 0x83452f404d80a2 0x214428a819f1542 0x1f3c034830501d2 0x1ddc0ab833f14aa)) (q (w 0x18d416f81c5009a 0x179c27a853f1352 0x292c0058271053a 0xbc4dd81110512) (w 0x144513800d017e 0xddc33e8208809b 0x1e2c21b88191146 0x55c19f8069017e))))))))) (q (q (q (q (q (q (q (q (w 0x26ec006800b0f1e 0x1340288a27005e 0xb6451f87448157 0x2fc13887730f16) (w 0x3451380ab009a 0xd22026c00b00a2 0x132c087845b01c6 0x125c05f83af072a)) (q (w 0x2ac0b886108157 0xb6431a81cd0f12 0x289c0178051001a 0x279408c402f809a) (w 0x28fa017c04d005e 0xcc4154404d8176 0x7cc3b940ab84e2 0x1084375897281f3))) (q (q (w 0x466195880c821f 0x1dca0a1c02f0f25 0x50c0068051089e 0x56c08c877482b7) (w 0x56c0ab883282b7 0x340a180510016 0x1e1405f88ae82b7 0x14400681f30aae)) (q (w 0xc440ec41718f16 0x4640b88142837b 0xa2415f850c82e3 0x9ac29f84f5001a) (w 0x4640b882d9130e 0x1e2a0adc14302b6 0x26a43a2889308aa 0x11ac31f82d90b36)))) (q (q (q (w 0x1e4c006878903e6 0x14400680bf005e 0x11ac31f89a882e3 0x46608c8796837f) (w 0x4620dfc171037e 0x23dc3ce411982e2 0x128c3cc846b166a 0x1e4c0b881bf0232)) (q (w 0x11ac59a4119805e 0xb4437879c82e3 0x2c0b88773061a 0x34017879300a2) (w 0xc34417402d8232 0x11ac087802c82e3 0x11c3c9402d8f12 0x11e08c800d005e))) (q (q (w 0xa7416f84cd0ea1 0x44400682890016 0xb402385fb00a2 0xbc0ad87930232) (w 0x20cc3b9402d8f0e 0x11e005800d05b2 0x9c40268b590155 0x11c3a2818301da)) (q (w 0xb4028800b001a 0x276c31f82de809b 0x444005829d0bce 0x14fc006828900a2) (w 0xc540f28a5e821f 0x34144802f0012 0xb4220853f143a 0x2c14e85e709ea))))) (q (q (q (q (w 0x1e244c381270233 0x7145348785021e 0xb4076800d04e2 0x1e2c2cd800b00a2) (w 0x11c3a2404d809a 0x9c0064047809a 0x61443c40278aae 0x10403f8049062a)) (q (w 0x1c5c50e81190012 0x55c0aa89870ee6 0x13d429f810f0f12 0x29a43c280270f16) (w 0xa2414e85e7038a 0xbc028800b001a 0x5442cd802d0882 0x2bac0054009808e))) (q (q (w 0x1d14016800d00a2 0x2601787930012 0xb44de877303e6 0x762013c00b0286) (w 0x9c42f5882f0e16 0x276c0498784805f 0x1e243b985430c76 0x179c01381f30f1e)) (q (w 0xb400680510016 0x21943c240098012 0x11ac23887870017 0x67447b878e801b) (w 0x2e00587870c36 0x1e3c3198a790f25 0x1e1c2f485790bee 0x1d8c16c88650ee6)))) (q (q (q (w 0x2c3c5854d058e 0x34004878d0f0a 0x186c52287868017 0x243c68a790f1e) (w 0x1dcc19f82d30ea6 0x36163876305b2 0x2c00684a10f25 0x3614c87628017)) (q (w 0x17da005c00b1151 0x17ec26440278c66 0x1062f48726805b 0x1162023c0890de1) (w 0x23e2024c46b169a 0x4c40a4404d864a 0x6b40d7875480a3 0x43e2ea87528127))) (q (q (w 0x4663e289d90d71 0x13a2081c3d10205 0x1fdc5a084c3068a 0x2cfa093ca230fda) (w 0x1dc472808f0086 0xf74552404394fe 0x50e19f87da811f 0xe9a0adc30d11cd)) (q (w 0x88c2d441af9546 0x168410141bf8b0e 0x17ec092830904e6 0x75e0d38822839b) (w 0x1d4a0f2c32f0ea5 0xa6c3a94197832e 0x36e06d875283d3 0x1d4a06bc0d70ea5)))))) (q (q (q (q (q (w 0xae43a941918322 0x82615d87528407 0x1d4a10dc27d0ea5 0xc7c3a9421f84fe) (w 0x8ae1908752844b 0x1d4a0c9c1930ea5 0x66c3a941998332 0x8be14482e28337)) (q (w 0xb82121c28905bd 0xccc3a942738512 0x2b614480ac84f7 0x1d4a06cc0d90ea5) (w 0x1f943a9427d9272 0xa0648b875284ff 0x1d4a141c8590ea5 0xa243e341b7836e))) (q (q (w 0xa2614488b6852b 0x1d4a067c0cf0ea5 0x1343a9429b90d6 0xdec40f8186809b) (w 0x10d42e688c28573 0x5e00b80150577 0x17ec31580d30f89 0xafe33e811c81a7)) (q (w 0x2a0a167c417121d 0xb4e13882a915e6 0x23fa16ac3430fa9 0xd0c16942df8176) (w 0xb4e0c0817d10a2 0xc645058709128d 0x2d044b542e18f9e 0xbac1118a9c85c7)))) (q (q (q (w 0x20dc2d185a50746 0xb9e2fd8aa30fee 0x89610f822503d1 0x188a058c3070161) (w 0x7a2178c2a50b96 0x14bc1e085dd14ae 0xbde196863911f6 0xa5217fc0070f25)) (q (w 0xa562368009099a 0x17ec21b889b09fd 0xbc60d382f0862b 0x10cc21b83b70479) (w 0xc7e02b81d48633 0xaac01d827901e9 0x19cc0d382f10e9e 0xc8619f81d908a6))) (q (q (w 0x160a192c30d0731 0x1aa43ef432b8476 0x12f40768a1910f6 0x3b40eb432f8176) (w 0xcc646c851283af 0xd8a199c4bd0fe1 0x3b41a3408f811e 0x12cc20d86bb088e)) (q (w 0x6640f443399082 0x16940fc8360868f 0x7bc4254349848a 0xdd40bd82ba83df) (w 0xaee05f850b0a1a 0xe7a13ac0bf04e9 0x17a42358041078a 0xd8647583628083))))) (q (q (q (q (w 0x25921bbc5f11559 0x18ac32b85c30d92 0xeb4020437b86fa 0x6ac49140418012) (w 0x6ae07482ed0556 0xe642880390fc1 0x8065c283c10401 0x2132176c27b13f9)) (q (w 0x10c421983b3017a 0x10dc1d987028703 0xe664de82fe8707 0xae21cfc89d03d1) (w 0xb5c3a242b98182 0xe8e16988a085af 0x1e441d5c0090f19 0x2c5278744875b))) (q (q (w 0x66c1c3400b8f0a 0xd1434188508767 0x2c1c17e863c877b 0xf164b687448783) (w 0xf442c484c3050d 0xf1e002872e850f 0x1d12010c0210635 0x4c449b43d18406)) (q (w 0x394074864c87bb 0xd1426a8afc87bf 0x1d94002876687c3 0xebc01588fc87cb) (w 0xfe401184de8057 0xcf417043e98b52 0x2b3a170c15704e2 0x88c49e43eb82ce)))) (q (q (q (w 0x1a841d3808f0162 0x17ec0ac889710da 0xfbe5098566811f 0x8f20c9c1930e89) (w 0x231c50d41038206 0x19e0338744847b 0xf6a175c2eb06f9 0xd8c1b3833b047e)) (q (w 0x114a1bec1e114da 0x1046241840987b2 0x247220ac5c71036 0x6c53044238aba) (w 0x1c6a216c0390857 0x1cca218c70f02ae 0x1cb221cc15302b2 0xdfe1bf843b8412))) (q (q (w 0xeba180c3010f09 0x51a084c109056a 0x3a0a5c14b0562 0x4c40998109008e) (w 0x20c37e814b069e 0xd643e284b5075e 0x129c3c985fb0c26 0x544254840d0932)) (q (w 0x7ec13f404786fe 0x4e423c8095100a 0x52c276813f027a 0x12042678083080a) (w 0x1914101820902a2 0x48c1aa84a9008e 0x10ec0a987170946 0xd645478866808f))))))) (q (q (q (q (q (q (w 0x11c3c44095906a 0x2cb2023c43b02ae 0xe2c1784109895e 0x24a443686b48263) (w 0x52e26989ae8273 0x27a0a9c4390861 0x1644119409f866a 0x80e0b1825e83f7)) (q (w 0x1b42077c58701dd 0x5cc03142338bf6 0x97e1c6828682e7 0xca213fc18113c1) (w 0x2f400b428786da 0xac62788522802f 0x1d1215ac2dd0e89 0x9743a242dd8a9e))) (q (q (w 0x6360c6874484bb 0x1d12132c2650e89 0x15343a2426784ce 0xd662a587448653) (w 0x1d121b6c5410e89 0xb1c3a2437f8a8a 0xb6616c8744858f 0x1d12165c2cb0e89)) (q (w 0x9543a2426984d2 0x94e129874484ab 0x1d12037c06f0e89 0x1ac3a2406d80da) (w 0x196032874480d7 0x1d120c8c1910e89 0x6d43a242c5858a 0x6e60dc8744836b)))) (q (q (q (w 0x1d120c7c18f0e89 0x76c3a24195832a 0xb46168874483b7 0x1d121c6c8910e89) (w 0x7140e041dd83ba 0x70e0e281c28383 0x154a172c1c505c9 0x7142a84405838a)) (q (w 0x8be0e2822e8863 0x9ca121c1c50485 0x7c432941c5838a 0xc82139c36506c6) (w 0x64c287443984ee 0xada21ec3590877 0x39c1e0443f83ee 0x114e11186a6889b))) (q (q (w 0xaac13b82190829 0x17f40704415854e 0x2b4a070c4e3079e 0x8b6158822d0eb2) (w 0xce2070c0e109bd 0x21ec3ae882907aa 0x26f4523869913de 0x10521e7c5fb097a)) (q (w 0x17ec19f848304a2 0x47400a829087ab 0x2cec17e44158176 0x173451f4455816e) (w 0xb744da44578866 0x100c02083ae88b3 0x100e235863b094e 0x3b44c7851b11a5))))) (q (q (q (q (w 0x143c2445d8b92 0xdc01d811c88bf 0x4764bb8982806f 0xdb427a819511bd) (w 0x26c425a80f2832b 0xc6e1c2831a88e3 0xfaa239c4ad0cdd 0x29fc0a643eb89a6)) (q (w 0x253c46e447588b6 0xe1406c44778fe6 0x4ac0e280d6870b 0x1b9425a8a6288f3) (w 0x108408e4487834e 0x860128020823b 0x2002042c085001d 0x9fa00fc01f003a))) (q (q (w 0x122e400882f0612 0x111a248c30915b5 0x2a1a1e9c44907a6 0x111e11f86210ac2) (w 0xd061a0858b0fed 0x1ba2224c4bd162d 0x14c202ac1d100aa 0x6d410b4499872a)) (q (w 0x2be44db421786fe 0x12961ac819304f6 0x12ce2b68493036d 0x275a25bc17716e5) (w 0xdfc2c881b503f6 0x6d613384b709ea 0x63e2bb818f0a19 0x19e033806d001d)))) (q (q (q (w 0x3c137819103d1 0x38c08582a70506 0xc34070406d84fa 0xc0c059820081c3) (w 0x2ce1ba88b3086e 0x24e08980930555 0x64613889e30629 0x46a0fdc24d07f9)) (q (w 0x17841cf42018b32 0x936289850d06ea 0x246c0f4439f8aaa 0x1146228843287fb) (w 0xcc645983750661 0x27421cfc303073d 0x20bc40084910622 0x82c1df840e896f))) (q (q (w 0x1de03b809907c6 0x143c2aa83750f95 0x26627a81930a1a 0x24cc2b0808706c9) (w 0x55c1fb83a70d42 0xdb404c408787f6 0x19408588c88133 0x70a0dcc39b0372)) (q (w 0x72440041c38452 0x1d6427e81d88417 0x7941a34229967a 0x7fe10f81fe83cb) (w 0xf7c08a86890ad1 0x1140e141158d6e 0x16435f8a06808b 0xc3c02386f48387)))))) (q (q (q (q (q (w 0x1a4445f43479106 0x1ca2060c1810182 0x20da1bac761062e 0x6421cdc8b3152e) (w 0x1d0401987ff017e 0x243446981d3167a 0x9c427e8b3d0bd6 0x26c15443bf8e82)) (q (w 0x16bc21b43df84f2 0x7445943f7915e 0x9c42f5401d88a2 0x184c0fc860e881f) (w 0xd74039840083f3 0x194436c86f70736 0x2652039c69d0d46 0x39617e80b701ca))) (q (q (w 0xa7c123823700e5 0x30c04d828480e7 0xd6c1ae8451003a 0x19b436c82050802) (w 0x76435184f70cb2 0x91c11b80730d3a 0x76200ec29f000a 0x1d41f14073857e)) (q (w 0x107c28c409b80d6 0x81623480fa8187 0x21ca14fc67d11a5 0x201c4d140438086) (w 0x1dca15fc42108d2 0x1e3c011835b85ae 0x1cb43c7870909be 0xf8e43e87628737)))) (q (q (q (w 0x8c4a587730cfa 0x198c27040238f1e 0x5c019802310ee 0x1a4384886d0242) (w 0xe6c3c2878f017e 0x2004358882e802f 0x141c04784528047 0x1e449280968737)) (q (w 0x18e437d409782c2 0x9c419f8a208803 0x252c33982c50ec6 0x25a228c72d0882) (w 0xfec38b806f04d2 0x3843c9849d08a2 0x1cb42718b3d07e6 0x38626f872d06b6))) (q (q (w 0x2fc25f838309c5 0x5c3c280e109be 0x25c20383ae802f 0x245203cc26900f2) (w 0x10dc41f867906ba 0x206413a8b271442 0xb143b18271067e 0x127403c878f167a)) (q (w 0x23b438b879300de 0x1cb40a8844102b2 0x10dc00f83d680df 0xe451082750ce2) (w 0xd6a04bcb3d04e2 0x1be00b872d00de 0x28145a08581145d 0x9c410a802301d2))))) (q (q (q (q (w 0x27c3f3840081c3 0x27e3c783150f26 0x27c07088a7096d 0x10dc2e2801f077a) (w 0x7d40bd8b3d0866 0x21f43b187d11142 0x2fc3b9871704ca 0x5c037815702aa)) (q (w 0x134c40240178f0a 0x236c2aa88b480df 0x10c43c7878d0492 0x17fa04fc5f3002e) (w 0x5340a3834f027e 0xebc269887314fe 0x1db4080815f093a 0x176425885df0e72))) (q (q (w 0x134c1c5887281c3 0x12742c083af0a3e 0x12c407087630f1a 0x192c04f85df09de) (w 0x27e26b85f306aa 0x21b41be894d0f1d 0x27e00b809f02ae 0x15dc24e806f075d)) (q (w 0x8f42d4406f8aea 0xaea070c78f1216 0xd2c242806f09de 0xb04396847d021a) (w 0x1e3c3c6858101c2 0x135c04f87730ec6 0x1e4c2f980170862 0x12d423e8376813f)))) (q (q (q (w 0x3cc2c0834b0582 0x1dcc3b1878f0f1a 0x135c2f9809f11da 0x2e417581a2813f) (w 0x24045388a3f051a 0x16040c1855b0572 0x27c3c7878d0f16 0x89c1a9409f802e)) (q (w 0x187a09fc53b0173 0x26720d1c5db066a 0x85642984330826 0x279c4d2862703f5) (w 0x20140d1846283f7 0x1bc42984d3072a 0x1dcc32581fb0e2e 0x1e3c2f684d70be6))) (q (q (w 0x852037c1010582 0x1cb423e80bf021a 0x5c26b85f300de 0xb3c21b406f8bda) (w 0x2fc5ab80c10866 0xb041b9872d046a 0x1dcc18181630696 0x1e4c476883510ce)) (q (w 0x1d8c3c7806f0c86 0x27c00b84d70be6 0x17659e805c80df 0x17421281570781) (w 0x22f40fd81d5006a 0x17615c81830492 0x1743b982c1110d 0x1d8c3c7878b0306)))))))) (q (q (q (q (q (q (w 0xeba02ec01700de 0x514269813b04b6 0xcd41a88081100a 0x12740b0810d0646) (w 0x1bf42698abe80df 0x58408684070106 0x138c1fd83a68103 0x12e425f815906fa)) (q (w 0x12740408ae4813f 0x56404f84de8183 0x23b43c980c10e2e 0x3061608772813f) (w 0x5c02e8763013e 0x2045728792813f 0x1c5c0868b6107ee 0x27a40be81830302))) (q (q (w 0x1cb423e80bf110a 0x17cc3b185f1013e 0x1742cd801709ae 0x3f41f5885280bb) (w 0xab401c8a90813f 0x40a09dcaf3067e 0x22bc17d83b705a6 0x10dc219802303ee)) (q (w 0x4ec579882f1002 0x382011c741167a 0x2972070c23d1232 0x229c08189471566) (w 0xe740ec855d0bf6 0x20d426a886707c2 0x1cb4070809f0f26 0xcdc1a18023017e)))) (q (q (q (w 0x2bcc3c782710882 0x10dc0e38914813f 0x2064593865d1002 0x27c01c885104ea) (w 0x1d0459e84410f1e 0xebc0998148813f 0xcb424e84b100c2 0x154114406182c6)) (q (w 0x13541df839d0516 0x3f40308793106a 0xd0c01180bf0e5a 0x1dcc5798441066e) (w 0x2cf404f859b0276 0x1c343c540238e82 0x6442e9817b0f26 0x293413a878d1002))) (q (q (w 0x110404f859b0046 0x1e14011c01700ba 0x1761dd879080ab 0x28aa03cc16100f1) (w 0xb2454d409f85ba 0x2e005876281c3 0x109c26880431009 0x166c07c404382c2)) (q (w 0x4ce12986c48207 0xdca09dc44111a1 0x5260b18145869a 0x1e420acc5ed1365) (w 0x251c26f417d856a 0xc240de41818d46 0x196c05280f68347 0x48403481df0066))))) (q (q (q (q (w 0x2032034c0bf02ae 0x273a052c1850106 0x29fc43985e3008a 0x4862668804808b) (w 0x5ca022c0450299 0x26b20c2c47b0852 0x9840f541bd88da 0x1da0e3c1330646)) (q (w 0x71c191825d031a 0x120203ac0750266 0x63640b8077872a 0x1e420e3c2d90ee5) (w 0xb84034413b8276 0x1104396878d00d3 0x1e4409d878f0012 0x71c3c8846b0f12))) (q (q (w 0xc440c0413b8f22 0x6064178a3b0612 0x80a0e3c1c70f21 0x214c1b984d30106) (w 0xb0c3b18a4d066e 0x243c68635065a 0x9241f441d582c2 0x75438b41df82ae)) (q (w 0x77c3b980bf13d2 0x1e14396878d0b02 0x20220eac00908ce 0x108c25f84b90656) (w 0x43402241fb81e6 0x12d43b1834b008b 0x1e3405f84df0302 0x60426c80f28303)))) (q (q (q (w 0xc440c0c1fb07f2 0x7543c989030612 0x1c5c0ef877302da 0x1e3405f858113d2) (w 0x119c3c280090e5a 0x69c1d1416d8f1e 0x11ac0b6878883ab 0x17da09dc7910276)) (q (w 0x52c007416d8652 0xb64034877283f7 0x1cb422084af0f0a 0x1e3c3c880090f1a) (w 0x5b416c864880d3 0x1a43c988f70f16 0x1e4426b813b0bd2 0x7543b140698f1e))) (q (q (w 0x77c3b9816d8586 0x1cb42c084af0f0a 0x24034878f0f1a 0xc6c00741d58f22) (w 0x11c408e80cd020a 0x1e3c004878d0bd2 0x58c0c0411d8f26 0x1e1448183090622)) (q (w 0x1e2c4768773023a 0x1cb4004878d11ee 0x1a40ea87930f1e 0x2ba034c13b0f22) (w 0x1e4c057c77314f2 0x243c684a105b2 0x2c3c5411d8f1e 0x2e0138329058e)))))) (q (q (q (q (q (w 0x243c682d9015d 0x17a408e800b0f26 0x1e443c4878f0e5a 0x127a005c0690276) (w 0xcdc23a40278996 0x5dc02440af899a 0x106020863f004e 0x1043b98a770019)) (q (w 0x36004878d0f12 0x243c6816d0e59 0x12603482408083 0x1dcc024815b0f25) (w 0x343c280bf0082 0x1e4400580690e5a 0x205a006c17d0017 0x1e32020c16b0cbe))) (q (q (w 0xb6c3b9800901c2 0x2e3c8800b001a 0x108a006c0e90721 0x12625c89471226) (w 0x2d8c04e8b7b133d 0x372034c4670636 0x2a034c06908e6 0x1e4204ec7910206)) (q (w 0x23b43c940dd83e6 0x476233809f01c3 0xb1c181882d0ec5 0x1e14227879313fa) (w 0x15e43c4811d02ae 0x27c476888e8277 0x101c429415b88ce 0x20b412a81530b82)))) (q (q (q (w 0x27f42b683030646 0x1524476873d0c62 0xb1c39441538af2 0x4ee09d815b02a6) (w 0x90c0868473133d 0x1c5a0a9c13b06aa 0x27f4121883d00de 0x1e1422780bf0f26)) (q (w 0x1be0a9813b06aa 0x1344021826306f1 0x1be037872c8087 0x2fc26f84bf0dad) (w 0x4740ab878b0f0a 0x9b404f413b80de 0x11643cb409f8276 0x47404f8793089e))) (q (q (w 0x38204fc72d0276 0x47604e80e1895e 0x1e2c3c280bf08ad 0x1e44005809f00de) (w 0x2e396809d023a 0xad458c8009154d 0x18ec020406f8592 0x2a04ec2af08de)) (q (w 0x217a005c79100de 0x84415b406f815a 0x25aa04fc4c10f8a 0x55402940ad87da) (w 0xbfc495878480a7 0x4ee00581fc823b 0x1e1c0a9c2ff0f09 0x5b6005878682b7))))) (q (q (q (q (w 0x21ec20a82311391 0x12f4504827101da 0x4ec01683ac82fb 0x128c3c7878902da) (w 0x29ac0b6402d8f0a 0x1e44455802d038e 0xb20c0c791142a 0xb609d8181089e)) (q (w 0xb41d58a790b55 0x1e3c3c8813b0302 0xccc47489d2805b 0x40c016413b897a) (w 0x8cc35e402d8f22 0xb44fc816c8207 0x71e25187888303 0xb20c0c7850302))) (q (q (w 0x5b40c082ff089e 0x1cb202ec05d02db 0x210c3c3416d82da 0xb41d6805d0016) (w 0x1741fa816c80bb 0x1763c281c70f22 0x1e440b682b30569 0x1e1c02e82ff005a)) (q (w 0x1e440b683f50016 0xb61978adc8017 0x12b403d826506e5 0x1bc10381410fce) (w 0x10842f684af0c86 0x6541b6800b0be6 0x189c093405d89ea 0x764550829e80df)))) (q (q (q (w 0x49e01c8aa080f7 0x1f84097867d0cf5 0x20a41a182f50972 0x2d4425801b0c06) (w 0x3ca00dc271051e 0x12fc31440498092 0x6c017412f8b0a 0x2c011879c805f)) (q (w 0x5b64ad83728283 0x2a5442241818696 0x124403941958476 0x75625487a080e7) (w 0x7520efc4a90f59 0x83c3ac41d58942 0x87415b41f38d2a 0x81e24889c103ee))) (q (w 0x2bc404f80eb0399 0x1fda107c5fb024a 0x85615b87c50812 0x87600580230f35) (w 0x8e00580230f41 0x1abc20f83a51611 0x44f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,16979255381),(4,2040039),(5,983093),(6,98530627489892763070308375),(9,17593863946245),(11,968390474627194920),(13,3578938598716579684377),(14,20771641883029240753533376015639126057),(15,37936842579973),(16,972895731307323525),(17,9298127403626053509173),(19,1013432526336352469),(20,117110203187254),(21,72846340952475784269037701),(22,30831187460366751316115481),(23,309514328486327739447064731673),(24,309510701893336331348498186265),(27,39034340671495),(28,34088551882759),(31,67103352950413652806238343),(32,9445746395516713492633),(33,72846267120461842346066065),(34,69521425950588290358050857),(35,100609676443681),(36,15054367190723140051041),(37,1139533865390080096),(38,137451907014708),(39,1139528367697559616),(40,932349587208978579),(41,436862909226819591),(42,968390476238168117),(46,21925100607769844904735215622549488252222028816424),(48,1139543209829449878),(49,65287897906426778783727761),(50,79723788034088),(51,84122438541352),(52,136904567349461),(53,79723788017704),(54,64986699460135665216684072),(55,4612194977417922076727),(56,12953510000),(57,2535437389880744603344391999913988),(58,5132043908648479122925895566794792),(59,127008694264007),(60,1085487366695616552),(61,16948833462204113462208488191410880516),(62,1216014784571498502),(64,1085485721589309585),(66,837764098489966724),(67,1967616586453945731687391428812817),(68,132503634845841),(70,33853944789827131569438764),(71,563003284970283025),(72,12685000756),(73,2089298657723290842374773225496597),(74,563012081264631841),(75,3173222820734921252888),(76,8523427155093662105640),(77,7637744768020833673256),(78,1121528813467656345),(79,37782289562226932694040620),(80,155037179535383),(82,959372835381493905),(83,1134960438250315831),(84,959372280256454711),(85,309501634506904309066553769988),(86,1360485669730347099899032106072221965416079364),(87,69521536635570074594492479),(88,1842040971433844782),(89,76170591731938093521936469),(91,1824004580007124998),(92,549703412929526327364786765966),(96,12282175552),(97,66463874518071261215460302063141183506),(98,168794012184966480344120688314136335106054),(99,3099287203109908037636),(101,37783101106371236286611460),(102,14295408774),(103,959370085729984564),(105,4612118413475410706494),(107,84122639835188),(108,968391031027605556),(109,10000310324),(110,12952993904),(111,16710631476),(112,14294720565),(114,1002760751408522934170427637764),(115,391835709717291015),(119,4612194986215491715130),(120,391843407506776071),(121,68727060881502),(124,16711024704),(125,8523395679932774555780),(127,8523368657784918974599),(129,309504657079761810266274299910),(131,562985142021685294),(132,139102583701558),(135,35187862077464),(138,247604632505741808273891450901),(139,10805051408),(140,37782400256209871622873132),(142,1015895),(144,1013428125940678801),(145,16711606324),(146,563017031214342189),(147,2068959301668795535373010177687591),(150,4501460462632102674469),(151,67077793390671),(152,896272954856759337),(153,6457081081462711713832),(155,1139543212379906260),(156,302086689505088636999164067872),(157,3800466176180469571606),(159,2743315646618618132391207942965042551909957774),(160,8855405545856218964021),(161,60477502054422),(162,9445602263833278537888),(164,1153027620096835759),(165,118761685901447),(167,12953559214),(169,14228095063),(172,1040453574143393927),(173,14363033724),(178,1013422079700615318),(182,9445602264932790042749),(184,562985691240636436),(185,7969682573058819375249),(188,3136297815087564136454),(190,31133418915281953616207897),(191,3763572675938422685721),(192,9445602261084499345533),(194,4990042280206309279019211041177745),(195,454892702778163205),(198,127008694263961),(199,9335097462319832473640),(200,4612190468318589001748),(201,125905154768936),(202,549501280100622344),(203,95118829854772),(204,125905692565556),(205,125905155432500),(206,1843324),(209,1783494176009527342),(210,252566971723193293342576549927),(212,16643711061),(213,158475065629483205501621837831),(215,15053106181178208763982),(217,563017027993190445),(218,633898146418173692232620032040),(219,4888650045273899197649841059971124),(220,1040449721154461736),(221,8412152194057900466201),(222,1013428127551135879),(223,67077793251375),(224,819750800901324841),(225,3209981193195998093317),(226,1116998272918396969),(227,1744992),(229,56631425687559),(230,37783101092859337825787910),(234,139103321423956),(235,463918594066292761),(236,217707194990636),(237,11208302632),(238,8560081975006121230376),(239,123709420437590),(240,35737282355232),(241,220455974060076),(242,1031422182813761588),(243,9076838533990616522902),(244,846774597487591476),(246,463909248888660009),(247,270246217769164845),(249,982955220793479184595938246662),(251,68723033874452),(252,8389607469),(253,972895730904744068),(254,1753212),(255,9076816018191838306356),(256,14646962521644095184916),(257,999905232027787406),(258,8523395679382884524164),(259,309519165776093748345046474772),(260,12282175540),(261,2029380561430907093001),(263,2535581002411609716897239322132505),(264,8389378095),(265,13503521126143398363185),(266,309518863507718331644034531372),(267,9076883578784056729640),(269,12282388532),(270,8486470664381356843061),(271,12550823988),(272,7047444454062500708488),(273,8187682863),(274,102815344263220),(275,8113946876472705786342697473826834),(277,139100906020916),(278,309516143387735199885002162180),(279,1116992773346992169),(280,53332421566486),(284,8388993063),(293,508929300297359377),(294,71335183677941002307018804),(296,563017030409134125),(299,106115355779217),(300,1139543212245393585),(303,68726389661775),(306,106114751537192),(307,132504104607784),(308,132503030603816),(309,1941629),(313,2398355982997856133142),(314,3173222820734921252885),(317,16980090932),(318,14429610036),(319,215419098289421144135301373970),(320,7933036797184355401780),(321,10000318516),(322,2287643987311497232388),(323,76171219011327288455733437),(324,41210449345230767934855319467030880309),(329,139103255052384),(330,571996308160163752784331743285),(331,1040435979809603719),(332,123709488275639),(333,1085494519158644788),(336,1085497268072390852),(344,463926289104052231),(347,2361467000100808409132),(350,1040450275608486041),(351,968391031631585332),(354,12282175528),(357,12952436776),(358,508966136890007593),(360,10268082216),(361,2029380561430840123417),(362,19042611039491840274481158),(363,12953264168),(367,238718270792998917),(369,2231320088674351436269122761146372),(370,1116998272919207977),(371,68727060938860),(374,9335174030110769184820),(376,463909248687333417),(377,8560329629548272869401),(379,76473450452709699157786676),(380,8191151596581063671950),(382,222652312633348),(383,8322211925),(384,14363033721),(395,12953264180),(396,269896923605632417996346687508),(398,1085494519158989007),(399,216195324518277127),(400,152464945163502311546685179008287045394456),(402,9298118332651164639285),(403,72845824380583627023589511),(408,8560320664684242575420),(409,60479649800214),(412,1248992833438191500789342291469416329482977305),(414,508942495712141344),(416,68726389481519),(419,6752071343057886617641),(420,508967235394977837),(425,67102467358087024095707278),(428,132506789388328),(431,15101280462),(432,35738289020960),(436,37782510954695309593600053),(437,1843284),(438,128108608659496),(439,391851654649405465),(440,2287643990609495269397),(442,819690320177823768),(445,33249260456033939540525100),(447,132506789404712),(448,30226466287150050826633241),(449,3136311326983541956628),(450,8449577176787116400692),(454,16710533160),(455,495452589698260999),(459,562985690569449504),(460,436896998315532343),(461,20771662165438844146949379631884861472),(463,70126146885084519084826676),(464,56628540227631),(467,224306412503116),(468,10268876852),(470,983142),(473,8449563661043385016372),(476,8560320698774942154901),(478,67073900716079),(482,80274080735272),(483,954846692007141400),(484,9076770979995400216723),(485,123708011634800),(486,37783101318059662709833774),(487,37783064393050166793789465),(488,12281348136),(489,47834259382294),(490,37783064393052364340650006),(491,216055242866692),(493,224854020571180),(494,118209446576275),(495,30239120072723),(496,1819522973162725429),(497,12952453160),(498,963886880704634934),(499,14362312789),(502,549493036447866899),(503,20771662165439751099645084773223088172),(504,1085494518219399313),(510,549710667369959799817071919156),(511,3542180230654153293840),(513,1121528813467656352),(514,1117024664621449257),(516,33854018585813373099032620),(517,1040453574210543748),(519,562980193548214313),(520,2474731301045417291216056138186796),(522,238718269719232517),(527,14757823148216879308818),(533,3099219650765100589062),(534,207992666979528472166138044437),(540,152464945163502311546574480529446278602776),(541,8560320698773867495464),(542,8892362092100639424552),(543,309504354959009894547738443796),(547,14905261975772955222054),(548,463924093771784199),(550,26296534892061089178263570),(551,562996687028002841),(553,36876369830154420143587344),(554,1824004580007002116),(557,999917878962077846),(558,3800475183379724541977),(559,14228070487),(560,14295408692),(562,1085491219684565185),(569,14967038165),(570,69521425955105634350530710),(571,7969961796233367183422),(572,41210449345230767934855319466225475625),(573,4990042280206309504203040901742740),(576,1843406),(577,67077591801911),(579,65289926823048170449592361),(580,1085494519158833261),(581,309511305987302251089151295506),(582,69823915677937673894011027),(583,1040432131183337622),(584,68723436593172),(585,127008962437172),(588,74357719601440902302326991),(594,9445872508951534665768),(601,626470506440724837014913581108),(603,309515234996215998633901981700),(618,68723168157741),(622,68726725025851),(633,563003834994483255),(637,382828510462550021),(638,8389091381),(643,68723839295520),(644,8597155632980245651604),(648,963886881375723584),(659,1117010369560707136),(692,88255274414892394825711620),(710,13503566162689428013134),(720,68727060865084),(778,29017724939481407440912404),(784,1819489987478298665),(790,508942495711961105),(807,247727118711201797),(808,213858904293420),(811,216057927548972),(812,68726255427661),(818,70126220933327874010955926),(819,283760315320401964),(820,3318031),(821,51682885427219),(823,14967038156),(826,508963387104223273),(827,1153060608666992819),(828,3350807),(830,1787959290313760772),(831,3350811),(835,3318049),(837,3219749),(838,3252517),(839,562985691710447648),(840,37936372719621),(841,1837530776884404256),(842,3252519),(843,1842018978516606982),(844,68725987008559),(845,391851654649405462),(846,8389140539),(848,222657145061452),(849,222105241501740),(854,59380540940324),(855,14647120165776485146642),(859,22542538678277),(863,26391030702085),(864,6107603012),(865,14631419981),(869,3252551),(870,3318087),(873,224307217989731),(874,217709342736460),(877,3318111),(878,3691388975),(879,68723436593188),(880,9445818439365111021713),(882,67103352950382310818504745),(883,32946549349750620708782124),(886,508960088569397265),(888,7674638256168252850309),(900,62128917159968),(901,982941922646356913473246666773),(910,4169464099250867585028),(928,382836208453361669),(935,35737819299878),(940,218254266122244),(942,563017030140936269),(943,309519165997576291463540981806),(949,62128916733969),(994,8389378110),(998,6308913214),(1003,499947391085232153),(1004,62129319690299),(1006,495452590437032015),(1007,30831076779902308186267652),(1008,34088551882774),(1011,12953575596),(1012,463926291520200745),(1013,119307280056406),(1014,8389509214),(1015,463926290647785513),(1019,8389509182),(1020,968378385771675814),(1021,68725785501751),(1022,79167588868105),(1024,30240126828564),(1025,35737819283488),(1027,117108257234996),(1028,3320765255823988736044),(1029,14631477454),(1030,1745102),(1034,495452588222111785),(1035,123709488152729),(1036,6510305342),(1044,6308716599),(1046,35738154885152),(1047,32989040254996),(1048,508942495712092192),(1050,1024060),(1051,8389492796),(1056,33854018585810625662386222),(1061,32989040255012),(1064,34088551882790),(1065,2072782),(1066,83572547723273),(1067,463926291654434857),(1072,454892702644117542),(1075,1024108),(1076,35737819324454),(1078,6510305312),(1085,436896997308817433),(1086,12953509928),(1088,9445602263833211363488),(1092,32989308706842),(1104,382836208453320729),(1110,9076770979996205498463),(1117,247720521641435143),(1122,8707709976289488437393),(1129,30240126844950),(1131,12953559092),(1142,8389140533),(1144,16711360564),(1147,8389533797),(1161,1837530776884428881),(1167,9445872508951535780027),(1169,2361457992901419450412),(1171,495452588557656105),(1172,67076719501344),(1173,1745020),(1175,3624304664),(1176,4575067281746565644332),(1178,9482765964655509372982),(1187,222657614962764),(1189,217709812637772),(1193,722987208043732522256977526788),(1194,34088551653395),(1196,9076798002144061317270),(1199,972895723387936791),(1200,67076719501374),(1204,463924641380319239),(1207,55531041660933),(1210,33853944789819433645621292),(1214,1085497268072390820),(1220,62128715882575),(1222,52232909922324),(1225,35737819299862),(1226,436884899660742676),(1228,14647165178680061501444),(1230,9076770979996205965462),(1246,563003285574262839),(1247,508960090515251217),(1248,68727060881470),(1249,7969714099905477402633),(1250,35738154885168),(1251,35737819324438),(1263,1153060609606910145),(1271,68726859505751),(1273,3468379737510098706453),(1276,53332152950809),(1277,53332153065504),(1280,463893304023654407),(1282,33539064520742),(1283,391843405828882440),(1284,51682885181459),(1288,72241841050086835198623894),(1289,563017029335531597),(1291,16711688244),(1295,68727664549933),(1302,436884902143983641),(1309,56628540252207),(1310,999917878961954963),(1313,1918569482702643314692),(1314,391847256133115929),(1315,68725987008574),(1316,9076870068535266394247),(1318,463904850171043881),(1324,391843405828792327),(1331,463918594737496105),(1337,25993934493259411985842180),(1340,563012082741026871),(1344,2089231806845364757556692634509333),(1348,67077122302031),(1356,508942496182009897),(1360,30829748429675369062522886),(1361,68727664943181),(1362,222105711403052),(1365,292768064666411025),(1368,62129319690278),(1370,56631426015279),(1372,391835709247488007),(1381,68725315878991),(1382,8389255239),(1383,8191286718314249896081),(1388,609139043400997663483308130470),(1390,30830818381368988665061396),(1393,1031444175731146949),(1394,16980328654),(1395,139102448779348),(1400,6107619350),(1401,30240126918697),(1402,463901001746030614),(1408,508963389050380329),(1409,508963386433019926),(1410,14905478154053365456928),(1413,62129319927895),(1414,1842001386330562566),(1415,109408789782566),(1418,12953509940),(1421,819708464334381081),(1423,16980295765),(1435,25994783133577488414113798),(1440,7382458423),(1444,436884902009823257),(1447,4612194980714175078420),(1451,68727060684848),(1456,1108005919353659542),(1461,69521425955105635625517190),(1468,8523395679932775022742),(1471,436884901674164241),(1474,14228693133),(1475,9999646744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689654 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8a61888565106d 0x8ce380894b0b19 0x1dca11ec31d1019 0x6d4143424188ca) (w 0xebc0828050836b 0x194035849b001e 0x6a028c16303ba 0x9c4540401b8612)) (q (w 0x416084877080d7 0x2712084c33f04e9 0xa9a0eec30b03de 0x9c41a186df085a) (w 0xe4084842a83df 0xcfc4e381711096 0x8e44304109861a 0x10520b8c5fb0446))) (q (q (w 0x167c04540f781ee 0x77c3d1408b8b3a 0x88e25787ac83bf 0x49e19f812710d1) (w 0x1dca07bc00301ed 0x134c567423987c6 0x1e2425780548487 0x7f43c9800b0952)) (q (w 0x234c1058a0683fb 0x2824226420b81da 0x1d8a129c4bd02ae 0x2a038c77300e2) (w 0x140ea405580aa 0x1f720eac29303be 0x120c1bd862f0b86 0x1743c541df867e)))) (q (q (q (w 0x135c2cd88f7019a 0xc0c43e8163002e 0x1e3c1f8880c80bb 0x1c5c0dc805d019b) (w 0x68c00b820102aa 0x21f43b183bd105e 0x1e1c3c685fb0ee6 0x19f401a88d280bb)) (q (w 0x68c248807b00e6 0x3bc43341b9905e 0x7f212ac7f71032 0x190c0b6405d80ba) (w 0x135c30685f30b36 0x1c5c13280cd0016 0xe40748053066e 0x1dcc00b807b02c6))) (q (q (w 0x6c26a87870f1a 0x2ec0fe85fb077a 0x10fa029c23900ba 0x266436f405d8922) (w 0x46415b86d50b42 0x1d74092812f041e 0x1f1402e80bb0bf6 0x27ea03dc699097a)) (q (w 0x33625e8acd13e6 0x1ec06684fd0671 0x27bc3e2875d00ba 0x14c01684bd0d32) (w 0x7f447681fd0bf6 0x25a402f8072805b 0xd643c584f1030e 0x124100878f02aa))))) (q (q (q (q (w 0x1a8c1ed81d900d6 0x9c41d086510cc2 0x142029c4d50036 0x126c256807903b6) (w 0x30c428405184ce 0xcdc3fb87c512aa 0x8040aa871700a2 0x5ec02980490f1e)) (q (w 0xf6c351842f1002 0x5c03581d903c6 0xe842fd87870ee6 0x8e400d84d504e2) (w 0x7f447681fd005a 0x1d640d188348093 0x1d740be805d0176 0x12f44768a090f8a))) (q (q (w 0x1462fd84490d32 0xb60fe802d0092 0x7dc2fd83bd0371 0x8e2029c2390093) (w 0x14e0fe80530c9e 0x1fb403e808b10cd 0x2144357841f074a 0x1a540d885cf02ba)) (q (w 0x6436986690d0e 0x78c0018001002a 0x61c1ed86a303b2 0x9c440083bd0092) (w 0x10dc24881f70bf6 0x7f411c8049003e 0x89a00cc053005a 0x1c1c36985cf0322)))) (q (q (q (w 0xf6c0ec81e30006 0x9c41de8049030e 0x8e424881f70bf6 0x1e12001c1fd0032) (w 0x7e3c380198482 0x1e22024c1c70f09 0x12200fc78f003e 0xe00180bf005a)) (q (w 0xa8c2928acd0721 0xf8400084150d9a 0x613883a1096e 0x1a2c33c80f70311) (w 0x172c36486cf0522 0x2b3401b8ab50722 0x7dc000820700ba 0x160417385571382))) (q (q (w 0xde00c87888003 0x126133864106e5 0x1e3c3c38191006d 0xb8a000c2390002) (w 0x49411c82711476 0x2d405d85fb0b02 0xc0fe802d0002 0xc00080bf003e)) (q (w 0x8e2000c02d03fa 0xf2c3b1400395ba 0x1bc3ef401f8ee6 0xc05d8239148a) (w 0x122001c1fd0002 0x1dcc1bf8641036a 0x47c0a887890f1a 0xcdc4698aa1006a)))))) (q (q (q (q (q (w 0x3b426a8343068a 0x1e2201ac60d148a 0x1e3c01a801f803e 0x401681fd0006) (w 0xd0c20a80ac8007 0x3b422e8a3b09aa 0xd62fd8271148a 0x110c2e5841512a5)) (q (w 0x2c341ed8207156a 0x1b541d381cd0d1a 0xb9c551838f0aae 0x2c2c2c080f3024a) (w 0xd412f85fb1382 0xdc01a801e806f 0xb40fe80010006 0xe58681ae8003))) (q (q (w 0x2bc422280eb0725 0xb61d284c10836 0x60fe88ed0001 0xb4a01ac70b0345) (w 0x131201bc0730392 0x1fdc36d898d0b0a 0x12615b86a30f8a 0x2d5c3f68aa30c29)) (q (w 0x7c024823b0b0e 0x7e24881f70bf6 0x1d0457980371141 0x113c00f80bf03ee) (w 0x135c2518785017e 0x95200fc1fd0002 0x6c01a4049856e 0xdc400401b805e)))) (q (q (q (w 0x9c416f84d515e6 0x1ab440c86e6805f 0x85415b8a890fd2 0x60c0b882290dbe) (w 0x11cc02240358bf6 0x1e3c01a878b047a 0x1dcc3b1834b02c6 0x49427e8048806b)) (q (w 0x2941b940378bf6 0x8340ca814f0ffa 0xd42cd8643006e 0x17cc3b1810d0696) (w 0x58c3c385fb0c1a 0x2c3c488ed0ee6 0x135400d802e806b 0xd402a401b95e6))) (q (q (w 0x7c3c387890036 0x40a00fc00103fa 0x1640f9402f861a 0x270436983ed05fa) (w 0x17435183db03b2 0x49455c802f0922 0x2a8c1ff40358bf6 0x6540df84c300b6)) (q (w 0xbc04f80350422 0x17ec0928ab90922 0x2624565402f969e 0xf2c11740358986) (w 0x2c2f988ed0ee6 0xba01bc1fd0002 0x572017c4d70416 0x20dc073828b0496))))) (q (q (q (q (w 0x7641e686810eb2 0xd42fd81250ca2 0x11647680b50176 0x1140ca80570005) (w 0x17ec09284fd013e 0xe26b88ed006a 0x3c407682d50155 0x2d40018271148a)) (q (w 0x7c01b802f0176 0xb2001c1fd0002 0x1d7411988410d96 0x27bc25e8051019a) (w 0x602016c5fb0d32 0x190c174871704ae 0x166c0928049137e 0x1d8c0b1805d005a))) (q (q (w 0x94c00d87c50ee6 0xc3c48699097a 0x2c2f985fb003e 0x1cb400081fd0c1a) (w 0x2bd44af89268003 0xb1400040039602 0x7e16b80008037 0xb616281750529)) (q (w 0xb43c6402f8002 0xb63c3800106aa 0x1e1c00082d7005d 0xbc00f877c805f) (w 0x1d8a016c789005a 0x23b408e401b8036 0xb5c293402f805a 0x11042f981c7005e)))) (q (q (q (w 0xbe005802d0002 0x1dca01bc0d50001 0x10ac1474045803e 0x1260008111051a) (w 0x146234842116f1 0x86431784b50446 0xe40248305024e 0x1f8407181dd0e9e)) (q (w 0x9c421785150002 0x14e476801b067e 0xbc02984af014d 0x6e022801b0a2a) (w 0x1dda022c9bd0ee5 0x1454017804511da 0xbc00b801b02b6 0x416b801b0a2a))) (q (q (w 0xb144768760808b 0x6c0ad80450002 0x6c00b800105ae 0x1dca00dc515005e) (w 0x12bc3c9802f91da 0x2c22f800105ae 0x14e476877c808b 0x1c4a022c0450f0d)) (q (w 0x3f40af80d50512 0x4240298a89011e 0x44423485f30bf6 0x110400d87730002) (w 0xf72029c00b008a 0x4ac23d80670bae 0x4234803702be 0x1144e380e30842))))))) (q (q (q (q (q (q (w 0x14c01487730036 0x14e2518778806f 0x408881090ec5 0xc9202cc0450882) (w 0x271c01c8049095e 0xa42178271067e 0xa601b805300b2 0x5e01480170089)) (q (w 0xcfc3c9809715cd 0x5c01480010222 0x10201bc0450882 0xcdc23b8935092e) (w 0x3f40b584cd08ea 0xdc3b8876908da 0x5c016801b0002 0x25a016c0450882))) (q (q (w 0x5ac2668475066e 0x1d843bc846d01fa 0x4088802d0eea 0x110400b80290036) (w 0xb1400f802f008a 0x17cc0e240178002 0x203200dc00b002e 0x404210801f933a)) (q (w 0x15400d85f10002 0x11a402a40298f12 0xa43f580290002 0x672014c4410002) (w 0xcdc555402d861a 0x129c41a81650e46 0x440b8101002e 0x28f40b9802d0952)))) (q (q (q (w 0x11b400d8101099a 0x1202016c0010052 0x324068800f037a 0x1dcc0008029005a) (w 0x160400180168053 0x1ed40578a4c8007 0x3f400b80230f7e 0xb6014800102d2)) (q (w 0xbe526833700c1 0x24ac016800101fa 0x1ec201bc029002e 0xb42548037043a) (w 0x8c3da402d9256 0x8e000846908da 0x3f400b802f0439 0x1ec201bc0290002))) (q (q (w 0x11a40118037005e 0x407e802d08da 0x25d2011c0170052 0x13441d788670762) (w 0xcdc1a1847509a6 0x2bcc2078a4d0fde 0x40b480fd002e 0x166c3c6802d8052)) (q (w 0xde02a87ea805f 0x1104000802f08d2 0x12ac0a040238046 0x134c26887b3075e) (w 0xcdc3e184750952 0x3f400b8a4d0006 0xbe014800102d2 0x12a43d884af0439))))) (q (q (q (q (w 0x8e011802f0f7e 0x8c3c680030059 0x11a422080368007 0xe3b180030002) (w 0x11a421080fd003d 0x15400185ed0002 0x4001818d0f12 0xa416080008007)) (q (w 0x31440040038006 0x20a4335827f1096 0x408880f1097a 0x1e1c00b8af304e2) (w 0x414001842f06aa 0x1e4a00dc01b0006 0x6c005800303aa 0x4440f784908037))) (q (q (w 0xc3c3401f8002 0x112c56683688007 0x1d6435b82a30462 0x7c33581d90916) (w 0x103c5798a47097a 0xc00b827101e2 0x1d8c00d81c7085e 0xe22f8002802f)) (q (w 0x4060800b002e 0xc005400181c2 0x12d437240018002 0x2e19f84868007) (w 0x3fc1ca83c9001d 0x447840178bda 0x7e00082d08037 0x8e00088f10f21)))) (q (q (q (w 0x7fa014c0010245 0x2b8c0f5802d8002 0xa6c18e8217087a 0xbe00085ed09ea) (w 0x124c04080431015 0x24c201bc001021a 0xcfc5a4817f0fb2 0xf438e40398002)) (q (w 0x50c1b789550556 0x9240e180ed067e 0x10600082ca807b 0x52437881c115b1) (w 0x9f40ac8203001e 0x10e46b84d30106 0xcfc0a180e308ed 0x41e840458b02))) (q (q (w 0x14e000838c8093 0x1e2202ac5ed03cd 0x8ac48f40599636 0x7c396405b8002) (w 0xfc067800e80bb 0x20d425a830302be 0x423488070f8a 0x16dc0288b6a80bf)) (q (w 0x57c284803f01fa 0x17c25a857f0aaa 0x201c3e287f710ce 0x24ac2108469070a) (w 0x1eea01fc33f0002 0xc1c10286e501de 0x219c41a84b50972 0xe1419f87c50fee)))))) (q (q (q (q (q (w 0x17e000892b08d2 0x17a030c5810905 0x191c02e8787007e 0xfe495860d09ae) (w 0x1dca02fc3370261 0x128c3d8403f807e 0xcfc3e284b50dca 0x123400b8ae280cf)) (q (w 0x11a421080ff001e 0x5e000838501b2 0x1e1c495846900ce 0x11d2033c03f00ba) (w 0x116c02fc16b00be 0x1254013877d01fa 0x1ddc3bc8469002e 0x5e02e803f00ce))) (q (q (w 0x1cb400b80a9038d 0x134042814c802f 0x7a42e887e70336 0x38c137846303ca) (w 0xaac15284b50716 0x24ac21087c505e2 0x9f40b188d708c2 0x41a013c001034e)) (q (w 0xfe000892b068a 0x13600083170e59 0x1fdc2bf826b0b6d 0x291c34c810680cf) (w 0x5a035c00106aa 0x1a3c2294017809a 0x28b40ab81b3011e 0x2a240208773067e)))) (q (q (q (w 0x1e2401785fb0f1a 0xbe3c7892b0f0e 0x1e24173812f0ebd 0x3cc1a183450bf6) (w 0x1be49589c10b02 0x5fc039c0410ee5 0xbe017806f0f12 0x6cc4b0839b1459)) (q (w 0x1be2fd833f02ae 0xf3a017c02f002d 0x24ac3c480ed0276 0x2c1203dc02f002e) (w 0xf4c34986a10162 0x4c52c80c7083a 0x265419e8709023e 0x4076823102ae))) (q (q (w 0xbc495842f00e6 0x128c3c4807b002e 0xaac28e878c805f 0xcfc24182f30d36) (w 0x2cda03dc0ed0bf6 0x7b40f08507159a 0x1f645d83970f1a 0x78428384110ff5)) (q (w 0x14541cb80818bf6 0x71a03ec92b00fa 0x20c403e808582ae 0x22e33a878c80fb) (w 0x5c017808500f9 0x1ec29e878c80fb 0x1e3a03dc92b03ae 0x5c03e807b007a))))) (q (q (q (q (w 0xfc013403d805e 0x1ee1da808c804f 0x9e3b980270f19 0x1f63c78787047a) (w 0x195c15486c90019 0x14842af8acd0b96 0xd0c1a282e70a4a 0x1e9c0d389c10b02)) (q (w 0x36495807d004e 0x15407180130195 0x1f4210880d007e 0x2032009c92b001a) (w 0x55432187170086 0x13d400b829d09ae 0x17b4495860d0842 0x1dcc0e3800102a2))) (q (q (w 0x1f42cd87870026 0x5c017803d001a 0x24ac1e781c6801b 0x1d740d2401383ae) (w 0xccc43d84bd0fae 0xd40e385fb01da 0x75c0768af10026 0x5c006802f1256)) (q (w 0x4e000892e801b 0x1cb400bc0010411 0x4e0068012804f 0x1c5a006c00d0ec5) (w 0x17ec01b8a89011e 0x1e1c3c681c70ee6 0x458a84931256 0x2a945518946805f)))) (q (q (q (w 0x1dcc4e080f3068e 0x24ac2fd878d038e 0x1e3c0008b150926 0x27e40068049005e) (w 0x2c543b981c70026 0x2032006c001001a 0x4e000827d03f6 0xbe3c380690019)) (q (w 0x16201ac01b0e59 0xbc00680350946 0x3b40d382aa805f 0xf60008a16806f) (w 0x401780df0019 0xbc091800c805f 0x4126400d8002 0x4017c56d04f6))) (q (q (w 0xcc41cf8866807f 0x1cbc01f87930087 0xd640c9800d05a2 0x284424c403f8002) (w 0x214c27a836d0bda 0x1b423e80450e6e 0xcfc1aa873904f6 0x40b08729001a)) (q (w 0x2644e08736808b 0x1bb438780450f26 0x1ca43978739067e 0x426b800d05a2) (w 0x10e0008042808b 0xfe3c3803f0089 0xe19f80030f89 0xd0450f8a890641)))))))) (q (q (q (q (q (q (q (w 0x1e4c34e85fb102a 0x6da022c78d0b36 0x17ec241857f04d6 0x11402ac001001a) (w 0x11601f87630f26 0x1b3a02cc00d0f09 0x72c1c880f50cf2 0xaac2c4851704f2)) (q (w 0x69c40a81ed0e9e 0x4a41404069867e 0x175c33b81850b6a 0x89412681e90112) (w 0x3f42b683a904f6 0xbe2036c00102ce 0x12c41d7832709a6 0x1b40cd800f00fe))) (q (q (w 0x1c7c07e849d04fa 0x4dc0008b7f00d2 0x1143b18059001a 0x12244334045807e) (w 0x135c00687930166 0x116022878680db 0x1cdc18e885300d9 0x1c3c0b0847d0016)) (q (w 0x1ca4397873116fe 0xfc26b800d008a 0x1fdc34e80ee808b 0x9543c7406d90ce) (w 0x1e4c19f8835060e 0x284409f824280fb 0x214c04184d3072a 0x1eec042c4f50bda)))) (q (q (q (w 0x57c03e80690e42 0xfc022835516fe 0x214045408981fa 0x57c07e80890e2e) (w 0xd54022807d16fe 0x18340ad872d007e 0x1d8c022800d00fa 0x418b8772807f)) (q (w 0xfe396803f008b 0x1b2435b83df07ad 0xec2e483910866 0x2c0c4938521097e) (w 0xee2c081a71602 0x1f639d83170f01 0x110400689bd02b5 0xfc220800d07ca))) (q (q (w 0x1e7c1cc876e810b 0x21601f800d010a 0x3422083170a21 0xfc00683c70002) (w 0x4042807d010a 0xd640c9802e807f 0x24a4109402f8002 0x111c1778b41034e)) (q (w 0xcfc40183630c42 0x93a03ec70502ae 0x1a5c05b89130d56 0x138c25f8383010e) (w 0x1b740f880e909be 0x200c436827306c6 0x164042c157067e 0x200c124807c810f))))) (q (q (q (q (w 0x22ec27d80e502ae 0x1d8c0ab8059010e 0x12e403d407d807e 0x1ee49484df09c6) (w 0xbc00082cb0f05 0x1640c983590086 0xdc2017c00100fa 0xedc50984370b9a)) (q (w 0x1ec40c8961011a 0x184c0fc88670cce 0x166c27b87930bf6 0x1ee000803f00b2) (w 0xe9a043c07d0ee5 0x16f434b85930d86 0x22ec49483f30706 0x512044c86d09c6))) (q (q (w 0x22431c832d02a2 0x277c0f585f90c0a 0x96431c819900b6 0x1ec2b6808705ee) (w 0x3401f8059005e 0x262017c7630002 0x167c0bc87590d22 0x1fdc0d586d50efa)) (q (w 0x199c4aa88191382 0x17ec2af855d025e 0x1e0c3bf883510ce 0xbc02c80410002) (w 0x1d6203dc03f00fa 0x167c36a81790d22 0x25840d5878f0aba 0x199c4aa88190fee)))) (q (q (q (w 0x17ec41a886703f2 0x1f401780590f26 0x1ee000807b007e 0x52c1418075001d) (w 0x214c13e83c508fa 0x1dfc3b58715022e 0x3408884d7009e 0x13e00082cb0002)) (q (w 0xe540cd80db07f9 0x134c23e878d0816 0x44426b803b10a6 0x13c3c7827b000e) (w 0x3402c807d005e 0x2c7c000807b007e 0x1e3b1805900f6 0x55c416830f0061))) (q (q (w 0x44788006805f 0xbb43c940318e5a 0xee0038001001a 0x3e402c802f00a5) (w 0x1d8c00380310076 0xe34003402f8f1e 0xbc0ab88310002 0x235a017c7630062)) (q (w 0xf43b940318002 0x1e01780070077 0x299c3ca846d0005 0x1dd425482d10f26) (w 0x4006872f062e 0xbe00680070f2e 0x7ac2c884b302b5 0x343c9863700b6)))))) (q (q (q (q (q (w 0xa8201ec0010536 0x219c2aa897d0766 0x1e6c0038797094e 0xf4000800d0f3a) (w 0x1e743cb802f0f36 0x1292017c007001a 0x1c00f87330c6e 0x40cb403f8002)) (q (w 0x16e0008b14809f 0x35a03ac00103d1 0x4189407b8002 0x21e000821a80fb) (w 0x62a044c001043d 0x40cd408d8002 0x266000827a812f 0x24204fc001021d))) (q (q (w 0x406c40918002 0x29e000827c814b 0x290a054c0010375 0x42b440ab8002) (w 0x2be0008922815b 0x2e1a059c0010ccd 0x40db40b58002 0x2fe00081068177)) (q (w 0xea2060c0010535 0x440340c38002 0x31e000843a818b 0xc5a064c0010325) (w 0x402340cb8002 0x3360008374808f 0xafa067c0010229 0x400e40d18002)))) (q (q (q (w 0xfc00f87388003 0x1fac005401d8f26 0x12c39980cb0ef2 0x1e4c003800d0952) (w 0x2e00e802f05fe 0x10a00ec01b0f81 0xbc00583590192 0x12e0038788807f)) (q (w 0x17a031c0c300c5 0x145440b80fd099a 0x91c0e9405f88da 0x1d3c0d9843881ab) (w 0xcfc40a858b0b12 0x17cc00285270bf6 0x32c01180d7834e 0xfc025805f001a))) (q (q (w 0xfba005c02f0016 0x2b340d985cd04ee 0x7b419f874f0682 0x74a01fc5fb034e) (w 0x1b841b98855046a 0xcdc32081770062 0x1e3c005872c80bf 0xf601e878c8017)) (q (w 0x1fdc183830f0811 0xaaa06cc8350f8a 0x5d406181d31386 0xcfc06c82370342) (w 0x102c04b802a8187 0x11b407e84cd16c2 0xae2f6831d0a7a 0xf400f846d0185))))) (q (q (q (q (w 0x1df2061c00b0096 0x32c00580c30056 0x5ec03a402b8096 0x8dc0d08303039e) (w 0x30e19f80d9106a 0xbc002802b0f0d 0x22040e040238046 0xd7a015c5331492)) (q (w 0xac2c881eb005a 0x19042f681770062 0xc7402a872b013e 0x14f439d80050e62) (w 0x1cdc00484f50182 0x2c017803d0046 0x12a402540238096 0x30c07189588057))) (q (q (w 0x4403d801f050a 0x1fec0d984b501f6 0x17b401587930bf6 0x1419f87a908da) (w 0x2406587c10efe 0x12c01187bb0e72 0x2ba005c02f0016 0x7441068a0503ea)) (q (w 0x15540cf81c1106e 0x3405d8a490a66 0x462f6853d09ea 0x1e12011c19d0095) (w 0xd64011800d0086 0xfc3c6402b8192 0x3427b878500aa 0xae025802b033a)))) (q (q (q (w 0x1852016c00d0601 0x1734089802f9426 0xb2018c74f0556 0x14c3c8403d8056) (w 0x15c056403f807a 0x2c01b87868087 0x1e44004878d067e 0xae015803d007e)) (q (w 0x1734017403d80e6 0xaac1528589019e 0x69c2fd87f70f8a 0x69c02c877300be) (w 0xac025800709ee 0x2c01e81110882 0x1ff4008402f8046 0x1fdc033857f081a))) (q (q (w 0xd1405f40118a7a 0x1dcc3c686410022 0xac01e8023005e 0x1d2005c00b0096) (w 0x3e42934011812e 0x2c01680dd001a 0x2e3b1878f0056 0x160429085c90865)) (q (w 0xae0d38b03019e 0xbe20988ad0f99 0x2ac41a481ad03bd 0x1cc0058581067e) (w 0x264a01ec78d0882 0xc1c444867f0142 0xfe40483a704ee 0x2640f5808900e9))))))) (q (q (q (q (q (q (w 0x18b438b816f0266 0x2c3b98793031e 0x945c283b90096 0x32428683c3070e) (w 0x10402e800d018e 0x219c01e84f506da 0x13d41b6850d0aaa 0x2a012c0c9007a)) (q (w 0xb9201ec0250116 0x243c840558222 0x11b400880fa80bf 0x1e3402a872d016a) (w 0x9bc18184b506aa 0xb34077847f0b9e 0xc1c05880950da6 0x1f142c38a9906ca))) (q (q (w 0x12c27b85f30fee 0x940308249067e 0x4600580230bf6 0x46008805f0079) (w 0x69c2c08b0f102d 0x185201ec0cb0efa 0x1563fb87c50b0a 0x1e14396802b0f19)) (q (w 0x4401e800d09ee 0xae005804b004a 0x17340678a1300a9 0xf62fd82a50556) (w 0xf40cf80770a75 0x110400387f70afe 0x32c39685ed09ea 0x343c280110ee6)))) (q (q (q (w 0xac27b80250046 0x8a003c00b0096 0x1c1a28011017e 0xeb2008c02d000f) (w 0x1641f385fb00c2 0x1e00580070022 0x44003803b0f21 0x2e02480078ec6)) (q (w 0x463968017000d 0x76422a868d0085 0x2c27b823f0c42 0x1154552402380b2) (w 0x74c0e7805703ea 0x1fe40cf802306ce 0x78404383370676 0x1c023805909f6))) (q (q (w 0x12fc1c040238016 0x13dc01784e309be 0x1c023886d0be2 0x3423e802300b2) (w 0x1c008810d0222 0x362006c19d0f12 0x1154500831f06ae 0x764346808d0d46)) (q (w 0x17ec27b861309f6 0x440f08507072e 0x2c003804700b2 0x92418f84548047) (w 0x1a8c346808d0046 0x141c0f084fb03b2 0x11c27b8011072e 0x34005800700b2))))) (q (q (q (q (w 0x6a43c380070052 0x1dcc003802900b2 0x1e2003c00700b6 0x1fc0328147026a) (w 0x2032005c1610216 0x584005800f0136 0x12d4047870f04d2 0x1ce405387fb12c2)) (q (w 0x1e4c2fd833f003e 0x1e3415e880c8017 0x57c23c400d88d2 0x11a407e83890042) (w 0x2c17280a501a2 0x4aa005c4af000e 0x3f40af80130042 0x2c39480c508d2))) (q (q (w 0x1df2005c7870f0a 0x7c028838b10ae 0x11a407e866f08b6 0x1dd43bb872b01a2) (w 0x1c005877b019a 0x2a403787928017 0x1c3c54011800e 0x1d8c25780108027)) (q (w 0x1e243b987850016 0x9c05480488017 0x2c010c0070023 0x137412a400b8f12) (w 0x9649580238aae 0x1c3948735067e 0x1e4c53c800c804f 0x2c0138763095e)))) (q (q (q (w 0x160412281de801b 0xcfc0bf833d145a 0x1d8c00381570152 0xe453c817e804f) (w 0x2c013800c8057 0x51c09e8220801b 0x90c041812906a6 0x214c053806309a6)) (q (w 0x3f40b380230f42 0x1d9419f86ed0e32 0xaa011c0070f32 0x2a40ab8361067a) (w 0x1d9419f80230e5e 0x36003800b001a 0x1c19f80250f49 0x2c00687670f2a))) (q (q (w 0x12bc47b87b4801b 0x2c00687af0f2e 0x1e22005c773000e 0x2aa005c00b0042) (w 0x1afc15581d30066 0x3644b083190342 0x17ec50f860f0002 0x2b92000c069067e)) (q (w 0x127438b878d07e2 0x43c78b7f0f26 0x1d8c02e800b00d2 0x2e433240018f12) (w 0x134c1ca80830486 0x10143c6871710a6 0xd943c9815101fa 0x7c124867500da)))))) (q (q (q (q (q (w 0x206400086ed0b36 0x1d8c3968007067e 0x2143b140018f12 0x43c480070152) (w 0x443b987910016 0x4b421a4001800e 0x1d6408d84190146 0x74c0e78057016e)) (q (w 0x1e1c00087888017 0x132006c0410003 0x3400380010152 0x13cc03e40018f12) (w 0x1b0433e84f90d66 0x1f14069828508fe 0x25bc30781f90166 0x3632c85fb106a))) (q (q (w 0xd2008c0530001 0x1c00080110152 0x5c3b740018f12 0x1dcc4fc80008023) (w 0x474000402180ba 0x1a641cb81388047 0x9625e85fb0eba 0x26f401280470ec5)) (q (w 0x8c01087730002 0x24ac000806b0043 0x8c0a980008047 0x1e24000802100d6) (w 0xd92010c4a30003 0x135c36e82190062 0x1fec1ec833f0002 0x2011c5fb0906)))) (q (q (q (w 0xcc5394025833a 0x74c0e7874f002a 0xf5411b80158342 0x9419f800301b2) (w 0x5c3b140038026 0x7c000846d0006 0xf541ae80148007 0x35c41a80d90102)) (q (w 0x17ec1288355067e 0x1e54009801f004a 0xf9200ac0210006 0x840018015002e) (w 0xaf424040038e5a 0x27423688570f7a 0x4c00088170716 0x4200ac01d003e))) (q (q (w 0x352008c0150036 0x100c0b7870f10aa 0x1ca40048737034e 0x1ce439d80530052) (w 0x400187870022 0x8b2001c72d008a 0x13c405e84f30126 0xfc06c8615082e)) (q (w 0x426b80230cb2 0x6cc3fb87c507b2 0xc00989550bf6 0x94000836b067e) (w 0x425187648023 0x440248762802b 0x6e1588454802f 0x400a82990f09))))) (q (q (q (w 0x24402788c4802b 0xa5c2478121001e 0x15543c68717014e 0x8d41238357106e) (w 0xcdc3fc819f0016 0x76400d810d01b2 0x141c0f084fb0d46 0x543b18087008e)) (q (w 0xc0008251002e 0x942fd80110026 0x3e00080190017 0xc00084d70019) (w 0x9400780730026 0x2c03840018016 0x63c787870002 0x400280210f09))) (q (q (w 0x1601a80038f22 0x1e32005c0530005 0x2c0018009006e 0x1d8c002833f0002) (w 0x407c80028003 0x401480028003 0x1c3c5802511ee 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h92 h100 h110 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u79 := (R (R (R Z3969 u15 15) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2689654 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1107 85),(R Z2034 u36 36),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u79 Z334 79),(R u121 Z1271 121),(R u37 Z2290 37),Z3469⟩,⟨Z548,Z1496,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3821⟩,⟨Z897,Z1755,(R u63 Z2811 63),Z4076⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1157 85),(R u121 Z2093 121),(R u63 Z3225 63)⟩,⟨(R u1 Z417 1),Z1355,(R u110 Z2367 110),Z3522⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1533,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3914⟩,⟨Z941,(R u37 Z1873 37),Z2869,Z4122⟩⟩,⟨⟨(R u65 Z117 65),Z1194,Z2170,Z3310⟩,⟨Z479,(R u92 Z1426 92),(R u63 Z2394 63),Z3633⟩,⟨(R u78 Z718 78),(R u63 Z1562 63),Z2677,Z4018⟩,⟨(R Z983 u81 81),(R u110 (R u101 Z1936 101) 110),Z2911,Z4162⟩⟩,⟨⟨(R Z165 u36 36),Z1223,Z2221,Z3351⟩,⟨Z505,(R u92 Z1442 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3691⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2769,Z4050⟩,⟨(R u21 Z1050 21),(R u101 Z1987 101),(R u121 Z2943 121),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),Z2051,(R u121 Z3150 121)⟩,⟨(R Z374 u136 136),Z1288,(R u110 (R u101 Z2310 101) 110),Z3488⟩,⟨(R u79 Z555 79),Z1507,Z2583,Z3854⟩,⟨(R Z906 u17 17),(R (R Z1761 u97 97) u100 100),(R u63 Z2823 63),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1167 85),(R u121 Z2106 121),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u65 Z440 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u110 (R u78 Z2371 78) 110),Z3546⟩,⟨(R u92 Z611 92),(R u78 Z1540 78),Z2630,Z3924⟩,⟨Z946,(R u101 Z1889 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4129⟩⟩,⟨⟨(R u65 Z128 65),Z1200,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3314 u127 127)⟩,⟨(R u78 Z486 78),(R u92 Z1430 92),(R u79 Z2412 79),Z3644⟩,⟨(R u79 Z773 79),(R u79 Z1582 79),Z2684,Z4025⟩,⟨Z992,(R u101 Z1941 101),(R u57 Z2926 57),Z992⟩⟩,⟨⟨Z178,Z1227,Z2253,Z3388⟩,⟨Z520,Z1447,(R u110 Z2473 110),Z3703⟩,⟨(R u79 Z809 79),(R u92 Z1637 92),(R Z2777 u53 53),Z4056⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),(R u121 Z3028 121),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1131 21),(R Z2059 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z401,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3496⟩,⟨Z565,Z1518,(R Z2592 u122 122),Z3900⟩,⟨Z923,(R (R Z1787 u33 33) u36 36),Z2839,(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨Z87,(R u85 Z1171 85),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3301⟩,⟨Z455,(R u92 Z1373 92),(R u110 (R u78 Z2375 78) 110),Z3598⟩,⟨(R u79 (R u78 Z645 78) 79),Z1544,Z2641,Z3930⟩,⟨(R Z959 u17 17),Z1905,Z2899,Z4134⟩⟩,⟨⟨Z141,Z1206,Z2205,Z3319⟩,⟨(R u78 Z496 78),(R u92 Z1434 92),(R u79 Z2421 79),Z3661⟩,⟨Z777,(R u79 Z1596 79),(R Z2698 u100 100),Z4035⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R u121 Z2935 121),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z191 u100 100),(R u57 Z1239 57),Z2261,Z3424⟩,⟨Z532,(R u21 Z1458 21),(R u57 Z2490 57),Z3769⟩,⟨(R u79 Z813 79),(R u92 Z1651 92),Z2792,Z4063⟩,⟨(R u21 Z1078 21),Z2009,(R u121 Z3041 121),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1142 21),(R u57 Z2074 57),(R u110 Z3192 110)⟩,⟨Z405,(R u92 Z1328 92),(R u110 (R u78 Z2359 78) 110),Z3506⟩,⟨Z576,(R Z1526 u14 14),Z2607,Z3907⟩,⟨Z927,Z1810,(R (R Z2858 u117 117) u127 127),Z4116⟩⟩,⟨⟨(R u1 Z102 1),Z1188,Z2145,Z3305⟩,⟨Z469,(R u92 Z1422 92),(R u63 Z2385 63),Z3611⟩,⟨(R u110 (R u78 Z704 78) 110),Z1554,Z2645,Z3936⟩,⟨Z972,(R u37 Z1912 37),Z2907,Z4146⟩⟩,⟨⟨Z155,Z1217,Z2217,Z3325⟩,⟨Z501,(R u92 Z1438 92),Z2444,Z3668⟩,⟨Z797,Z1609,Z2765,Z4042⟩,⟨(R u92 Z1020 92),(R u37 Z1972 37),(R u121 Z2939 121),(R u92 Z1020 92)⟩⟩,⟨⟨(R u78 Z288 78),(R u57 Z1251 57),(R Z2273 u100 100),Z3430⟩,⟨(R u79 Z539 79),(R u85 Z1487 85),Z2547,Z3811⟩,⟨Z823,Z1730,Z2798,Z4070⟩,⟨(R u21 Z1085 21),Z2025,Z3105,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1108 85),Z2045,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u79 Z335 79),(R u121 Z1274 121),(R (R Z2299 u46 46) u173 173),Z3471⟩,⟨(R u79 Z550 79),Z1500,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3823⟩,⟨Z898,Z1757,Z2813,Z4077⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1158 85),(R u121 Z2096 121),(R u63 Z3226 63)⟩,⟨(R u1 Z420 1),Z1358,(R u110 (R u78 Z2368 78) 110),Z3524⟩,⟨(R u92 Z597 92),(R u78 Z1536 78),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3916⟩,⟨Z943,(R u37 Z1875 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4124⟩⟩,⟨⟨(R u65 Z118 65),Z1195,Z2188,(R Z3311 u127 127)⟩,⟨(R Z480 u14 14),(R u92 Z1427 92),(R u63 Z2399 63),Z3635⟩,⟨(R u79 Z755 79),(R u63 Z1566 63),Z2678,Z4019⟩,⟨(R Z985 u81 81),(R u101 Z1937 101),(R u57 Z2923 57),Z4163⟩⟩,⟨⟨Z172,Z1224,Z2222,Z3359⟩,⟨Z512,(R u92 Z1444 92),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3694⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2770,(R (R Z4053 u36 36) u100 100)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1988 101),(R u121 Z2944 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1128,Z2053,(R (R Z3155 u117 117) u127 127)⟩,⟨(R Z376 u136 136),Z1305,(R u110 (R u101 Z2311 101) 110),Z3489⟩,⟨(R u79 Z556 79),Z1511,(R Z2588 u122 122),Z3866⟩,⟨(R Z908 u17 17),Z1765,(R u63 Z2824 63),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1168 85),(R u121 Z2109 121),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u65 Z446 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u110 Z2372 110),Z3550⟩,⟨Z613,Z1541,Z2632,Z3925⟩,⟨Z953,(R u101 Z1891 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4130⟩⟩,⟨⟨(R u65 Z129 65),Z1201,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3315 u127 127)⟩,⟨(R u78 Z491 78),(R u92 Z1431 92),Z2413,Z3645⟩,⟨(R u79 Z774 79),(R u79 Z1585 79),Z2686,Z4027⟩,⟨Z995,Z1958,(R u57 Z2927 57),Z995⟩⟩,⟨⟨Z179,Z1228,Z2255,Z3412⟩,⟨Z521,(R u21 Z1449 21),(R u110 Z2474 110),Z3752⟩,⟨(R u79 Z810 79),(R u92 Z1643 92),(R Z2778 u53 53),Z4057⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1998 101),(R u121 Z3029 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1133 21),Z2064,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z402,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3500⟩,⟨Z566,(R Z1521 u14 14),(R Z2593 u122 122),Z3902⟩,⟨Z924,(R (R Z1788 u33 33) u36 36),Z2842,(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z90 1),Z1180,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3302⟩,⟨Z459,(R u92 Z1375 92),(R u110 Z2376 110),Z3601⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1545 78),Z2642,Z3931⟩,⟨(R Z962 u17 17),(R u37 Z1906 37),Z2900,Z4137⟩⟩,⟨⟨Z146,Z1214,Z2207,Z3321⟩,⟨(R u78 Z497 78),(R u92 Z1435 92),(R u79 Z2426 79),Z3663⟩,⟨Z794,(R Z1601 u127 127),(R Z2699 u100 100),(R (R Z4038 u36 36) u100 100)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R u121 Z2936 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u57 Z1242 57),Z2265,Z3425⟩,⟨(R Z533 u15 15),(R u21 Z1464 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3773⟩,⟨(R u78 Z814 78),Z1656,Z2794,(R (R Z4067 u36 36) u100 100)⟩,⟨(R u21 Z1080 21),Z2011,Z3052,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1143 21),(R u57 Z2076 57),Z3193⟩,⟨(R u1 Z408 1),(R Z1339 u122 122),(R u110 (R u78 Z2362 78) 110),Z3517⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1529 78),Z2610,Z3909⟩,⟨Z929,Z1811,Z2859,Z4117⟩⟩,⟨⟨(R u1 Z103 1),Z1189,(R u110 Z2154 110),Z3307⟩,⟨Z473,(R u92 Z1423 92),Z2387,Z3612⟩,⟨(R u78 Z705 78),(R u63 Z1557 63),Z2646,Z3937⟩,⟨Z980,(R u101 Z1932 101),Z2908,Z4150⟩⟩,⟨⟨Z158,Z1218,Z2218,Z3326⟩,⟨(R u78 Z502 78),(R u92 Z1439 92),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3670⟩,⟨(R (R Z799 u14 14) u15 15),Z1614,Z2766,Z4043⟩,⟨(R u92 Z1023 92),(R u37 Z1974 37),(R u121 Z2940 121),(R u92 Z1023 92)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1256 u17 17),(R Z2274 u100 100),Z3445⟩,⟨Z542,(R u85 Z1488 85),Z2548,Z3816⟩,⟨Z883,Z1732,(R Z2803 u117 117),Z4071⟩,⟨(R u85 Z1103 85),Z2026,(R u63 (R u57 Z3106 57) 63),(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1109 85),Z2046,(R u121 Z3137 121)⟩,⟨(R u79 Z343 79),(R u121 Z1277 121),(R u110 (R u101 Z2304 101) 110),Z3472⟩,⟨(R u79 Z551 79),Z1501,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3824⟩,⟨Z899,Z1758,(R u63 Z2814 63),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1159 85),(R u121 Z2100 121),(R u63 Z3227 63)⟩,⟨(R u1 Z421 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u110 Z2369 110),Z3525⟩,⟨(R u92 Z601 92),(R u78 Z1538 78),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3922⟩,⟨Z944,(R u37 Z1879 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4125⟩⟩,⟨⟨(R u65 Z126 65),Z1197,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3312 u127 127)⟩,⟨(R Z481 u14 14),(R u92 Z1428 92),(R Z2404 u15 15),Z3639⟩,⟨(R u79 Z771 79),(R u63 Z1571 63),Z2680,(R (R Z4022 u36 36) u100 100)⟩,⟨Z989,(R u101 Z1938 101),(R u57 Z2924 57),Z989⟩⟩,⟨⟨Z173,Z1225,Z2250,Z3372⟩,⟨Z515,(R u92 Z1445 92),(R u110 Z2462 110),Z3696⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2771,Z4054⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),(R (R u121 Z2945 121) u122 122),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,Z2057,Z3158⟩,⟨Z382,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3491⟩,⟨(R u79 Z557 79),Z1513,(R Z2589 u122 122),Z3868⟩,⟨Z921,Z1782,(R Z2829 u53 53),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1169 85),(R Z2112 u97 97),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u65 Z449 65),(R u92 Z1369 92),(R u110 (R u78 Z2373 78) 110),Z3551⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1542 78),Z2636,(R (R Z3928 u36 36) u100 100)⟩,⟨Z954,(R u101 Z1895 101),Z2887,Z4131⟩⟩,⟨⟨(R u65 Z130 65),Z1202,Z2198,Z3317⟩,⟨(R u78 Z492 78),(R u92 Z1432 92),(R u79 Z2415 79),Z3649⟩,⟨(R u79 Z775 79),(R u79 Z1587 79),Z2688,Z4032⟩,⟨Z1001,(R u37 Z1959 37),(R u57 Z2928 57),Z1001⟩⟩,⟨⟨Z181,Z1230,Z2256,Z3415⟩,⟨Z522,(R u21 Z1452 21),Z2486,Z3755⟩,⟨(R u79 Z811 79),(R u92 Z1645 92),Z2790,Z4061⟩,⟨Z1076,(R u101 Z1999 101),(R u121 Z3039 121),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1140 21),(R u57 Z2067 57),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z403,(R u92 Z1316 92),(R u110 Z2356 110),Z3501⟩,⟨Z567,(R Z1524 u14 14),Z2594,Z3903⟩,⟨Z925,Z1808,Z2851,Z4114⟩⟩,⟨⟨(R u1 Z91 1),Z1182,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3303⟩,⟨Z462,Z1393,Z2382,Z3604⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1546 78),Z2643,Z3932⟩,⟨Z969,(R u37 Z1908 37),Z2902,Z4139⟩⟩,⟨⟨Z147,Z1215,Z2211,Z3322⟩,⟨(R u78 Z498 78),(R u92 Z1436 92),(R Z2429 u127 127),Z3665⟩,⟨Z795,Z1606,Z2753,Z4040⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R u121 Z2937 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1245 57),Z2268,Z3427⟩,⟨(R Z534 u15 15),(R Z1470 u157 157),(R u121 Z2516 121),Z3774⟩,⟨(R u78 Z816 78),Z1712,Z2796,Z4068⟩,⟨(R u21 Z1081 21),Z2019,(R u92 Z3097 92),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1144 21),(R u57 Z2080 57),(R u110 Z3198 110)⟩,⟨(R u1 Z411 1),Z1341,(R u110 (R u78 Z2365 78) 110),Z3519⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1530,Z2613,Z3910⟩,⟨(R Z930 u81 81),(R (R Z1813 u97 97) u100 100),Z2862,Z4120⟩⟩,⟨⟨(R u1 Z104 1),Z1191,Z2158,Z3308⟩,⟨Z474,(R u92 Z1424 92),(R u63 Z2388 63),Z3613⟩,⟨(R u110 (R u78 Z706 78) 110),Z1558,Z2674,Z3938⟩,⟨Z981,(R u110 (R u101 Z1933 101) 110),Z2909,Z4151⟩⟩,⟨⟨(R Z163 u36 36),Z1220,Z2219,Z3327⟩,⟨(R u78 Z503 78),(R u92 Z1440 92),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3689⟩,⟨(R (R Z801 u14 14) u15 15),Z1620,Z2767,Z4046⟩,⟨Z1038,(R Z1983 u167 167),(R u121 Z2941 121),Z1038⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u121 Z1265 121),(R Z2275 u100 100),Z3446⟩,⟨(R u79 Z545 79),(R u85 Z1490 85),Z2551,Z3817⟩,⟨Z894,(R (R Z1734 u33 33) u36 36),(R Z2804 u117 117),Z4072⟩,⟨(R u85 Z1104 85),Z2031,(R u57 Z3111 57),(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1111 85),Z2047,(R u121 Z3138 121)⟩,⟨Z372,(R Z1282 u81 81),(R u110 (R u101 Z2307 101) 110),Z3473⟩,⟨Z554,Z1504,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3825⟩,⟨Z903,(R (R Z1760 u97 97) u100 100),(R u63 Z2815 63),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1166 85),(R u121 Z2102 121),(R u63 Z3231 63)⟩,⟨(R u65 Z434 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u110 (R u78 Z2370 78) 110),Z3545⟩,⟨(R u92 Z610 92),Z1539,Z2627,Z3923⟩,⟨Z945,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2883 u64 64) u184 184),Z4126⟩⟩,⟨⟨(R u65 Z127 65),Z1199,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3313 u127 127)⟩,⟨(R Z484 u14 14),(R u92 Z1429 92),Z2409,Z3641⟩,⟨(R u79 Z772 79),(R Z1574 u15 15),Z2682,Z4024⟩,⟨Z990,(R u110 (R u101 Z1939 101) 110),(R u57 Z2925 57),Z990⟩⟩,⟨⟨Z175,Z1226,Z2252,Z3384⟩,⟨Z516,(R u92 Z1446 92),(R u110 Z2472 110),Z3701⟩,⟨(R u79 Z808 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2776 u53 53),Z4055⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),(R u121 Z3027 121),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1130 21),(R Z2058 u100 100),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z400,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3495⟩,⟨Z558,Z1515,(R Z2591 u122 122),Z3895⟩,⟨Z922,Z1785,Z2838,(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),Z2117,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u65 Z450 65),(R u92 Z1372 92),(R u110 (R u78 Z2374 78) 110),Z3560⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1543 78),Z2639,Z3929⟩,⟨Z956,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2889,Z4133⟩⟩,⟨⟨Z139,Z1205,Z2201,Z3318⟩,⟨Z495,(R u92 Z1433 92),(R u79 Z2417 79),Z3651⟩,⟨(R u79 Z776 79),(R u79 Z1591 79),Z2691,Z4034⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z184,Z1235,Z2259,Z3417⟩,⟨Z528,(R u21 Z1456 21),Z2488,Z3756⟩,⟨(R u79 Z812 79),(R u92 Z1650 92),Z2791,Z4062⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),(R u121 Z3040 121),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1141 21),(R u57 Z2070 57),Z3186⟩,⟨Z404,(R u92 Z1325 92),(R u110 Z2358 110),Z3505⟩,⟨Z570,(R Z1525 u14 14),Z2606,(R (R Z3906 u36 36) u100 100)⟩,⟨Z926,Z1809,(R (R Z2856 u117 117) u127 127),Z4115⟩⟩,⟨⟨(R u1 Z92 1),Z1187,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3304⟩,⟨Z463,(R u92 Z1421 92),Z2383,Z3608⟩,⟨(R u78 Z650 78),Z1553,Z2644,Z3933⟩,⟨Z971,(R u37 Z1911 37),Z2906,Z4141⟩⟩,⟨⟨Z149,Z1216,Z2214,Z3323⟩,⟨Z499,(R u92 Z1437 92),Z2435,Z3666⟩,⟨Z796,Z1608,Z2764,Z4041⟩,⟨(R u92 Z1017 92),(R u37 Z1971 37),(R u121 Z2938 121),(R u92 Z1017 92)⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1248 57),(R Z2271 u100 100),Z3428⟩,⟨(R Z538 u15 15),(R u85 Z1482 85),Z2541,Z3810⟩,⟨(R u78 Z819 78),Z1729,Z2797,Z4069⟩,⟨(R u21 Z1083 21),Z2020,(R Z3099 u122 122),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1156 85),(R Z2086 u33 33),(R Z3206 u122 122)⟩,⟨(R u1 Z415 1),Z1352,(R u110 Z2366 110),Z3521⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1532 78),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3911⟩,⟨Z936,(R (R Z1814 u97 97) u100 100),Z2863,Z4121⟩⟩,⟨⟨(R u65 Z116 65),Z1193,(R Z2167 u122 122),Z3309⟩,⟨Z475,(R u92 Z1425 92),(R u63 Z2390 63),Z3632⟩,⟨(R u110 (R u78 Z707 78) 110),(R u63 Z1560 63),Z2675,Z4017⟩,⟨Z982,(R u101 Z1934 101),Z2910,Z4152⟩⟩,⟨⟨(R Z164 u36 36),Z1222,Z2220,Z3328⟩,⟨(R u78 Z504 78),(R u92 Z1441 92),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3690⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z1627 u28 28) u160 160),Z2768,Z4048⟩,⟨(R u21 Z1044 21),(R u101 Z1985 101),(R u121 Z2942 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u121 Z1268 121),(R u37 Z2287 37),Z3449⟩,⟨Z547,(R u85 Z1493 85),Z2560,Z3820⟩,⟨Z896,(R (R Z1735 u33 33) u36 36),Z2806,Z4075⟩,⟨(R u85 Z1106 85),(R Z2033 u36 36),(R u57 Z3112 57),(R u85 Z1106 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
