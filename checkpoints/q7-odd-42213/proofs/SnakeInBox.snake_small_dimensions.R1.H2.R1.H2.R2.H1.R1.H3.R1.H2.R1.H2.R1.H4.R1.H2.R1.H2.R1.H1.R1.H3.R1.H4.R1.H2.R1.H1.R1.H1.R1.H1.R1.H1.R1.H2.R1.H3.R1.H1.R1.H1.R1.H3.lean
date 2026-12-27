import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (lf 7315267629) (lf 14966989007) (lf 62129856897071)) (node (node (lf 9961593105864873598982) (lf 123154966773776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3959857203) (lf 1540282755446358038) (lf 136904768684216)) (node (node (lf 47832446984211) (lf 2031736) (lf 47832446984211) (lf 47832446984211)) (lf 499771) (lf 6510338139) (lf 3482023)) (node (lf 125906229469349) (lf 1153027620096901280) (lf 1062977070778040484) (lf 3506485))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 12396644407632502292496) (lf 62129722499121)) (node (node (lf 7674638256168252850312) (lf 136350046027806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363464594523139899412) (lf 123159866687700) (lf 1711436586065690716)) (node (node (lf 153933104447496) (lf 126458870415456) (lf 153933104447496) (lf 153933104447496)) (lf 8389107771) (lf 123710025195679) (lf 3522835)) (node (lf 56628540137479) (lf 1630279) (lf 131407143297191) (lf 3473729))) (node (node (node (lf 4764803079) (lf 3506547) (lf 4764803079) (lf 4764803079)) (lf 62126769446959) (lf 6107586579) (lf 9445818464107210014896)) (node (node (lf 7748434236364146507923) (lf 117659824472116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828761849185206420) (lf 14698569883) (lf 1139548160517701820)) (node (lf 6241296397) (lf 139101174472885) (lf 123710025212065) (lf 3440925)) (node (lf 1035927981531652230) (lf 1794255) (lf 1080992019110461608) (lf 3244363))) (node (node (node (lf 2751537159) (lf 3473789) (lf 2751537159) (lf 2751537159)) (lf 106114751783057) (lf 1531274456545656852) (lf 1859763)) (node (node (lf 117110136283269) (lf 138550679928886) (lf 117110136283269) (lf 117110136283269)) (lf 100617260679318) (lf 68725718556749) (lf 1157563659344281824)) (node (lf 123708011454609) (lf 483359) (lf 15504023779) (lf 3522857)) (node (lf 101716168319113) (lf 13758931085) (lf 139104396091621) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (lf 7315234829) (lf 16040714439) (lf 7449927727)) (node (node (lf 113811198713999) (lf 138548129792016) (lf 113811198713999) (lf 113811198713999)) (lf 12282405043) (lf 119311441748119) (lf 8389615707)) (node (node (lf 118208171532435) (lf 125358553464916) (lf 118208171532435) (lf 118208171532435)) (lf 1007675) (lf 53332690001951) (lf 3178761)) (node (lf 125906229436549) (lf 1613893) (lf 1892455) (lf 3473719))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (lf 909359) (lf 123709085573265) (lf 1657386792661942320)) (node (node (lf 1812127763) (lf 105564391079976) (lf 1812127763) (lf 1812127763)) (lf 11363464594523139899412) (lf 6376104027) (lf 14020088513050138345532)) (node (node (lf 2080595987) (lf 126459138850916) (lf 2080595987) (lf 2080595987)) (lf 4362575917) (lf 122610245099679) (lf 3277079)) (node (lf 100617059377319) (lf 1468229558850871302) (lf 1071984270166769830) (lf 3178821))) (node (node (node (lf 4765048839) (lf 3408249) (lf 4765048839) (lf 4765048839)) (lf 62125695672361) (lf 14295916691) (lf 9445818463007429755056)) (node (node (lf 5704425491) (lf 131953475846196) (lf 5704425491) (lf 5704425491)) (lf 3691405351) (lf 53332555817045) (lf 909407)) (node (lf 1279072875734794252) (lf 1135012671898730676) (lf 123709890961617) (lf 3227941)) (node (lf 26940786663433) (lf 6241787981) (lf 1941613) (lf 3359055))) (node (node (node (lf 9740061023700435124228) (lf 3383707) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132503030833321) (lf 121510599237781) (lf 3080313)) (node (node (lf 116560313360516) (lf 123158187999296) (lf 116560313360516) (lf 116560313360516)) (lf 106115288719529) (lf 123709890978005) (lf 3162371)) (node (lf 29140078370853) (lf 11732417493144888000542) (lf 55531981545509) (lf 3260715)) (node (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 139104396091565) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 16040714383) (lf 132507191861423)) (node (node (lf 927837191354310790) (lf 105563719991326) (lf 927837191354310790) (lf 927837191354310790)) (lf 12282388627) (lf 999917878962176150) (lf 8255135803)) (node (node (lf 118209782210711) (lf 138552693194836) (lf 118209782210711) (lf 118209782210711)) (lf 16845856923) (lf 6376087639) (lf 3326217)) (node (lf 1026919682631049348) (lf 1459221259950268420) (lf 1612349146651181126) (lf 3211583))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 1080987069898670284) (lf 132507192107217)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 103915996995749) (lf 6376087579) (lf 141304224768189)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 68723570810925) (lf 53332690051153) (lf 3408153)) (node (lf 127005875314855) (lf 127007486173319) (lf 128108608659625) (lf 3342661))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (lf 62126769446953) (lf 981902380739747986) (lf 811091)) (node (node (lf 696341) (lf 1490998) (lf 696341) (lf 696341)) (lf 101717107957927) (lf 6241869909) (lf 141304224751809)) (node (lf 88521357582479) (lf 4362559543) (lf 9445746397716005191888) (lf 3227943)) (node (lf 1333088032240467976) (lf 7315497029) (lf 68727060930637) (lf 3293521))) (node (node (node (lf 92368641532038) (lf 3539327) (lf 92368641532038) (lf 92368641532038)) (lf 106114751733905) (lf 972894631594852500) (lf 3080313)) (node (node (lf 5838659603) (lf 136352327729216) (lf 5838659603) (lf 5838659603)) (lf 136902151184565) (lf 139103322218709) (lf 3252619)) (node (lf 55528088969221) (lf 106115557171377) (lf 1603336999258325028) (lf 3211569)) (node (lf 163831125229612) (lf 7449747535) (lf 130307497500845) (lf 3375457)))) (node (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 53331750412305) (lf 1974385)) (node (node (lf 10035389073414974177288) (lf 123155906297886) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 33538661834789) (lf 123709622509781) (lf 138555311210682)) (node (node (lf 1543675913) (lf 131955757547606) (lf 1543675913) (lf 1543675913)) (lf 4362575931) (lf 6376054815) (lf 3326221)) (node (lf 30239321546759) (lf 125908377182341) (lf 131407277777095) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3539313) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450033) (lf 6107603027) (lf 132507057856689)) (node (node (lf 12013723795) (lf 100067638165556) (lf 12013723795) (lf 12013723795)) (lf 101716973625493) (lf 16846135515) (lf 141304224653501)) (node (lf 119857371898002) (lf 106115557187765) (lf 1585320401457348688) (lf 3522841)) (node (lf 127005338427527) (lf 745551) (lf 136905372803301) (lf 3293511))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (lf 91882494582086001678942224) (lf 1531274456545771588) (lf 2056419)) (node (node (lf 3556941829) (lf 125356540198966) (lf 3556941829) (lf 3556941829)) (lf 101167352135846) (lf 6510321749) (lf 141303956250849)) (node (lf 999886538786652302) (lf 4362461215) (lf 9445746396616225063072) (lf 3375401)) (node (lf 101716168335525) (lf 14832771277) (lf 68726792429613) (lf 3424597))) (node (node (node (lf 112709673787525) (lf 105562780467216) (lf 112709673787525) (lf 112709673787525)) (lf 8855301943827497320616) (lf 52232641470535) (lf 136904835801273)) (node (node (lf 3691175943) (lf 1835104) (lf 3691175943) (lf 3691175943)) (lf 1116998273120780468) (lf 1135030266232520908) (lf 3326211)) (node (lf 10773348927599370608644) (lf 141300197728417) (lf 130307766132901) (lf 3375413)) (node (lf 12483674284) (lf 7449862223) (lf 1135037413527748780) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 155653) (lf 155653)) (lf 4094009381) (lf 16040730831) (lf 7584211023)) (node (node (lf 87420906365063) (lf 125353990062096) (lf 87420906365063) (lf 87420906365063)) (lf 3557187603) (lf 1540278906820018198) (lf 1153058409375531192)) (node (node (lf 47832446984199) (lf 2064508) (lf 47832446984199) (lf 47832446984199)) (lf 8254890043) (lf 53332690034719) (lf 3514795)) (node (lf 125905424130181) (lf 1153027620096835744) (lf 1044961022799544484) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 12396716465226540220432) (lf 1657386792662171728)) (node (node (lf 7674638256168252833928) (lf 138549069316126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125476) (lf 136354006221012) (lf 1711436586065690684)) (node (node (lf 18790662152) (lf 131956428636256) (lf 18790662152) (lf 18790662152)) (lf 35738221977645) (lf 123710025162959) (lf 3162391)) (node (lf 10846928735012546469894) (lf 56630687948871) (lf 1071984270166999238) (lf 3506497))) (node (node (node (lf 1543626759) (lf 3539315) (lf 1543626759) (lf 1543626759)) (lf 62125695688721) (lf 12470404365078758055954) (lf 8892402629997261095088)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 16846119067) (lf 1153060608667254972)) (node (lf 1279055281267048460) (lf 139101174472877) (lf 141302345490649) (lf 3490077)) (node (lf 1384489) (lf 14631420108) (lf 1117020816129425576) (lf 3260747))) (node (node (node (lf 1140924421) (lf 3506557) (lf 1140924421) (lf 1140924421)) (lf 132504104607919) (lf 121510599237843) (lf 1728691)) (node (node (lf 98966046916740) (lf 1572928) (lf 98966046916740) (lf 98966046916740)) (lf 106115288719541) (lf 6241820749) (lf 1157563659344150720)) (node (lf 105563922088080) (lf 450607) (lf 15436906723) (lf 3162411)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 132507057823949) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 13893165199) (lf 13503521126143398363182)) (node (node (lf 96217938911367) (lf 92369580261406) (lf 96217938911367) (lf 96217938911367)) (lf 12550840499) (lf 122610110881991) (lf 8389615675)) (node (node (lf 118209782145171) (lf 126458065109076) (lf 118209782145171) (lf 118209782145171)) (lf 12685107355) (lf 6510338127) (lf 3211529)) (node (lf 810742502202318980) (lf 55531042086981) (lf 61029808365639) (lf 3506487))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 132506252353741) (lf 1657386792527724592)) (node (node (lf 3422740499) (lf 1376296) (lf 3422740499) (lf 3422740499)) (lf 1387141674136010772) (lf 6241869907) (lf 1711436585126035516)) (node (node (lf 3959676955) (lf 136354743648356) (lf 3959676955) (lf 3959676955)) (lf 68723839311917) (lf 122609976598687) (lf 3293463)) (node (lf 96218610196615) (lf 1468229559387742214) (lf 1071983720075411622) (lf 3195205))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (lf 35737416605713) (lf 14698602707) (lf 1007715)) (node (node (lf 46732801122323) (lf 136351522422836) (lf 46732801122323) (lf 46732801122323)) (lf 3691405335) (lf 68725987057755) (lf 210014909087838)) (node (lf 1302559) (lf 1135012671898730668) (lf 141302345474265) (lf 3309861)) (node (lf 26940786647049) (lf 7315529805) (lf 68727060930661) (lf 3178833))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (lf 106114751766673) (lf 119311307415701) (lf 3080313)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 136902151184567) (lf 139103322218715) (lf 3187075)) (node (lf 55528357437477) (lf 1581121) (lf 59930162274341) (lf 3309867)) (node (lf 8560118009301034107016) (lf 1695823) (lf 132507057627309) (lf 3539287)))) (node (node (node (node (lf 872488965) (lf 3424615) (lf 872488965) (lf 872488965)) (lf 12684992677) (lf 8781650092566125265038) (lf 131407143362735)) (node (node (lf 1187857) (lf 1294366) (lf 1187857) (lf 1187857)) (lf 12550824083) (lf 972895731106496662) (lf 16980599003)) (node (node (lf 118209782145159) (lf 123159664394326) (lf 118209782145159) (lf 118209782145159)) (lf 1126003273486450842) (lf 52232909938719) (lf 3178765)) (node (lf 1368103) (lf 125908377247941) (lf 1612349146651181094) (lf 3277119))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 1080978823360118928) (lf 132507192107185)) (node (node (lf 10403094675) (lf 125355600674856) (lf 10403094675) (lf 10403094675)) (lf 99517816152213) (lf 6107586587) (lf 139105067180253)) (node (node (lf 120409073901723) (lf 136355548954736) (lf 120409073901723) (lf 120409073901723)) (lf 8389107765) (lf 1585320401457348688) (lf 3424537)) (node (lf 127004935774343) (lf 127008023044231) (lf 136905372803303) (lf 3162439))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (lf 62125695639569) (lf 1744981) (lf 811059)) (node (node (lf 3556941829) (lf 116560447045686) (lf 3556941829) (lf 3556941829)) (lf 101717107957911) (lf 8389369947) (lf 141304224686305)) (node (lf 8191075032088930599054) (lf 532539) (lf 9445746397716005191840) (lf 3260711)) (node (lf 1333091880732508168) (lf 5167947789) (lf 68727060930605) (lf 3162451))) (node (node (node (lf 92368641532036) (lf 86871082516496) (lf 92368641532036) (lf 92368641532036)) (lf 132504104607913) (lf 990909030104334484) (lf 3080313)) (node (node (lf 2080563207) (lf 138551351017536) (lf 2080563207) (lf 2080563207)) (lf 136901614280873) (lf 139103322218701) (lf 3260675)) (node (lf 55528894341157) (lf 106115557171361) (lf 1603340847750348836) (lf 3326257)) (node (lf 1433773) (lf 6375989319) (lf 139104127393965) (lf 3408225)))) (node (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (lf 15906349229) (lf 62128917192781) (lf 62129856946257)) (node (node (lf 7674566190327676371080) (lf 125354929586206) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661834773) (lf 136903762043093) (lf 2072701)) (node (node (lf 153933104447496) (lf 136353804124246) (lf 153933104447496) (lf 153933104447496)) (lf 68723839311931) (lf 6375989279) (lf 3211535)) (node (lf 56628540153895) (lf 116561924366468) (lf 131407277777063) (lf 3375425))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (lf 35737416622121) (lf 5704933395) (lf 141303419347121)) (node (node (lf 14161207443) (lf 105565196386356) (lf 14161207443) (lf 14161207443)) (lf 103915996881045) (lf 14832853147) (lf 1153060609606910172)) (node (lf 119859250970779) (lf 139101174472891) (lf 193520556818512) (lf 3244315)) (node (lf 127005875298439) (lf 181425459019852) (lf 132506789388457) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 91882494649641645491191824) (lf 1531274456545771540) (lf 2056403)) (node (node (lf 5704687637) (lf 126456051843126) (lf 5704687637) (lf 5704687637)) (lf 101167352135830) (lf 68725987057741) (lf 141303956250817)) (node (lf 106113677910161) (lf 532527) (lf 1859683) (lf 3408169)) (node (lf 101716705222823) (lf 15906513101) (lf 13429734148748914294828) (lf 3473749))) (node (node (node (lf 112161729937549) (lf 1179664) (lf 112161729937549) (lf 112161729937549)) (lf 8855234388183685070992) (lf 47834326425623) (lf 140754200363224)) (node (node (lf 5838659591) (lf 1867876) (lf 5838659591) (lf 5838659591)) (lf 1116994424628740264) (lf 1135028616763703500) (lf 3350935)) (node (lf 99517413531813) (lf 106115288670369) (lf 128108474179749) (lf 3391797)) (node (lf 1417261) (lf 7449731087) (lf 1957999) (lf 3514795))))) (node (node (node (node (node (lf 155655) (lf 3375461) (lf 155655) (lf 155655)) (lf 7315234853) (lf 14027448463) (lf 7584210991)) (node (node (lf 96217938927759) (lf 131951059927056) (lf 96217938927759) (lf 96217938927759)) (lf 3691405331) (lf 1540282755446259734) (lf 2056315)) (node (node (lf 84023517546408279781031942) (lf 117661971955796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 483379) (lf 53332690001999) (lf 3547567)) (node (lf 125906229502117) (lf 1153027619828400288) (lf 1062975421309026468) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (lf 401455) (lf 12396716473473078755344) (lf 1657386792662171696)) (node (node (lf 1543675923) (lf 98967321215016) (lf 1543675923) (lf 1543675923)) (lf 1387141674136125460) (lf 136354476007638) (lf 1711436586065559612)) (node (node (lf 18790645768) (lf 136354475212896) (lf 18790645768) (lf 18790645768)) (lf 4362575925) (lf 123710025162911) (lf 3211543)) (node (lf 10847144907794660253702) (lf 56630687883271) (lf 1071984270166999206) (lf 3522881))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (lf 35737416605737) (lf 14430150867) (lf 9445818464107209818288)) (node (node (lf 172051) (lf 125356405981236) (lf 172051) (lf 172051)) (lf 846777897163456660) (lf 9224371956933029675162) (lf 1007727)) (node (lf 1279072873453092876) (lf 139100905971885) (lf 123710025179297) (lf 3522845)) (node (lf 26940786663461) (lf 1679437) (lf 1117024664621465768) (lf 3293515))) (node (node (node (lf 2751537157) (lf 3539325) (lf 2751537157) (lf 2751537157)) (lf 132503030849681) (lf 119311307530437) (lf 137454121795762)) (node (node (lf 116558232961156) (lf 116561118134336) (lf 116558232961156) (lf 116558232961156)) (lf 101717107974313) (lf 8389369941) (lf 1157563658807279808)) (node (lf 123158188531856) (lf 450591) (lf 1876069) (lf 3195179)) (node (lf 8560118009301034123428) (lf 14832738445) (lf 132507057823917) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 16040845519) (lf 132507192058063)) (node (node (lf 113811198828687) (lf 98966650126366) (lf 113811198828687) (lf 113811198828687)) (lf 12148170899) (lf 119311441649815) (lf 1007707)) (node (node (lf 100615985488007) (lf 131955623329876) (lf 100615985488007) (lf 100615985488007)) (lf 16845873339) (lf 53332689936415) (lf 3227913)) (node (lf 1026919682631073957) (lf 55531042021381) (lf 56631493189671) (lf 3522871))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (lf 11879702671) (lf 123709085556881) (lf 132507192107241)) (node (node (lf 5570224147) (lf 116559507521576) (lf 5570224147) (lf 5570224147)) (lf 101716973740197) (lf 8255152219) (lf 141304224768237)) (node (node (lf 6107160603) (lf 138553766936676) (lf 6107160603) (lf 6107160603)) (lf 8389140541) (lf 1008928926708908190) (lf 3326231)) (node (lf 127005338443943) (lf 127008023109831) (lf 132506789404901) (lf 3227973))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 62126769446957) (lf 14430134419) (lf 1007699)) (node (node (lf 172037) (lf 138550545711156) (lf 172037) (lf 172037)) (lf 3691307031) (lf 6510321755) (lf 141304224751857)) (node (lf 6375596055) (lf 1135011022429913260) (lf 123709890961569) (lf 3326245)) (node (lf 10920688686960707141640) (lf 5436448781) (lf 62129722662989) (lf 3211601))) (node (node (node (lf 79174032212100) (lf 3441023) (lf 79174032212100) (lf 79174032212100)) (lf 132504104607917) (lf 990910679573217476) (lf 3080313)) (node (node (lf 2080563219) (lf 126456722931776) (lf 2080563219) (lf 2080563219)) (lf 136901614297257) (lf 139103053766869) (lf 3195139)) (node (lf 29139809902597) (lf 4362575921) (lf 1603340847750594628) (lf 3326251)) (node (lf 385069) (lf 5436465223) (lf 139104127590605) (lf 3211615)))) (node (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 1712209) (lf 131957436039342)) (node (node (lf 44533509398537) (lf 116558836432926) (lf 44533509398537) (lf 44533509398537)) (lf 837769598330101906) (lf 999917878962077846) (lf 16980598971)) (node (node (lf 819742003734659206) (lf 125358687682646) (lf 819742003734659206) (lf 819742003734659206)) (lf 1548349) (lf 6376087583) (lf 3195149)) (node (lf 30239724216359) (lf 117111747289221) (lf 1612345298024710182) (lf 3309887))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (lf 16040452239) (lf 1728595) (lf 141303419363537)) (node (node (lf 12013707411) (lf 131952670539816) (lf 12013707411) (lf 12013707411)) (lf 103916265447589) (lf 14967087323) (lf 139105067180221)) (node (node (lf 120409073868947) (lf 138554572243056) (lf 120409073868947) (lf 120409073868947)) (lf 8389107757) (lf 1585320401457348688) (lf 3473689)) (node (lf 100617059360903) (lf 117661570228358) (lf 132506789404841) (lf 3211591))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (lf 62126769446929) (lf 51132995624981) (lf 679987)) (node (node (lf 5704425477) (lf 117659958689846) (lf 5704425477) (lf 5704425477)) (lf 101717107859607) (lf 53332555767885) (lf 141304224686273)) (node (lf 999887088878043278) (lf 4362526767) (lf 9445746397716005126304) (lf 3309863)) (node (lf 1333091880732491784) (lf 7315628109) (lf 62129722466349) (lf 3375445))) (node (node (node (lf 1140957189) (lf 92368640737296) (lf 1140957189) (lf 1140957189)) (lf 132504104607889) (lf 990910679573102740) (lf 141303956185305)) (node (node (lf 3691241495) (lf 1736788) (lf 3691241495) (lf 3691241495)) (lf 136902151184553) (lf 139103053717709) (lf 3293443)) (node (lf 55528894275589) (lf 106115557105825) (lf 130307497681061) (lf 3227955)) (node (lf 1532077) (lf 7449731143) (lf 1080994217999302828) (lf 3440993)))) (node (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (lf 15906218125) (lf 53331750395921) (lf 62129856946225)) (node (node (lf 7674638247921714299016) (lf 126454441230366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 29140480991253) (lf 136904298930391) (lf 68727732019293)) (node (node (lf 153933104447496) (lf 138552827412566) (lf 153933104447496) (lf 153933104447496)) (lf 4094124085) (lf 105784551419033653416149022) (lf 3293455)) (node (lf 56627600613383) (lf 125358017388676) (lf 128108608413863) (lf 3408193))) (node (node (node (lf 1543577607) (lf 3391859) (lf 1543577607) (lf 1543577607)) (lf 62125695688745) (lf 6107619411) (lf 132507057660081)) (node (node (lf 12013756563) (lf 1474612) (lf 12013756563) (lf 12013756563)) (lf 846777897163571364) (lf 14967070931) (lf 1153060609606910140)) (node (lf 119859250946194) (lf 139100906021045) (lf 193520556802128) (lf 3277083)) (node (lf 819750800968704134) (lf 1695949) (lf 136904835899561) (lf 3162443))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 1531270608053633044) (lf 2056371)) (node (node (lf 46732801122309) (lf 131953610063926) (lf 46732801122309) (lf 46732801122309)) (lf 828762948696850582) (lf 6510321741) (lf 141303956119745)) (node (lf 123705863954577) (lf 532511) (lf 6913040483) (lf 3424553)) (node (lf 128104984289447) (lf 14832738501) (lf 13429788193594314162220) (lf 3490133))) (node (node (node (lf 112161729912964) (lf 116557896908816) (lf 112161729912964) (lf 112161729912964)) (lf 1466419) (lf 52232641372183) (lf 140754200363192)) (node (node (lf 5838921751) (lf 1884262) (lf 5838921751) (lf 5838921751)) (lf 1116998273120780456) (lf 1826911) (lf 3416479)) (node (lf 125905692598437) (lf 869298094524989600) (lf 130307497435301) (lf 3424565)) (node (lf 3288703013) (lf 100949364644900102929432590) (lf 7584211047) (lf 3539297))))) (node (node (node (node (node (lf 141838207991812) (lf 3391845) (lf 141838207991812) (lf 141838207991812)) (lf 7315365933) (lf 14966972615) (lf 7449927759)) (node (node (lf 113810124972175) (lf 136349106503696) (lf 113810124972175) (lf 113810124972175)) (lf 11289668611578937106450) (lf 119311441748167) (lf 1024123)) (node (node (lf 100615985488019) (lf 123159530176596) (lf 100615985488019) (lf 100615985488019)) (lf 483355) (lf 6510338135) (lf 3383707)) (node (lf 125905692565637) (lf 9445602263833815416992) (lf 1062977070777794724) (lf 3408183))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (lf 385063) (lf 132506252353743) (lf 13577312605488510795824)) (node (node (lf 5570207763) (lf 100066832859176) (lf 5570207763) (lf 5570207763)) (lf 1387137825643986964) (lf 136354476007636) (lf 14020088513050138345532)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 68723839311925) (lf 123710025097375) (lf 3227927)) (node (lf 10847144912193109417990) (lf 1468220762757849094) (lf 1044962122311188646) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3375481) (lf 4764917767) (lf 4764917767)) (lf 26941055115281) (lf 14698586323) (lf 9445818464106941382832)) (node (node (lf 3556941843) (lf 126455917625396) (lf 3556941843) (lf 3556941843)) (lf 1499191) (lf 1810525) (lf 1007711)) (node (lf 1279072875734843412) (lf 864795044787683500) (lf 141302345490593) (lf 3178789)) (node (lf 22542605918217) (lf 5436448837) (lf 1117024664621449384) (lf 3342667))) (node (node (node (lf 2751602697) (lf 3359103) (lf 2751602697) (lf 2751602697)) (lf 106114751766697) (lf 121510599237829) (lf 2039929)) (node (node (lf 116560313360530) (lf 117660629778496) (lf 116560313360530) (lf 116560313360530)) (lf 136901614297269) (lf 8389369933) (lf 1157561459784024256)) (node (lf 1351717) (lf 385055) (lf 59930162520133) (lf 3244331)) (node (lf 8560118005452542083208) (lf 15906480269) (lf 139104396091597) (lf 3473751)))) (node (node (node (node (lf 9798992004) (lf 3359079) (lf 9798992004) (lf 9798992004)) (lf 11879686285) (lf 14966972559) (lf 132507192058031)) (node (node (lf 927837190414786694) (lf 100066161770526) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550856883) (lf 999917878962176198) (lf 1007675)) (node (node (lf 118208171532423) (lf 136353669906516) (lf 118208171532423) (lf 118208171532423)) (lf 12550824091) (lf 6510338079) (lf 3293449)) (node (lf 1026915284316102788) (lf 1459212463857246212) (lf 61029808136231) (lf 3326269))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 132506252353681) (lf 141303419363565)) (node (node (lf 82814444134824463330082835) (lf 117659019165736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101716973740181) (lf 6376087635) (lf 141304224768221)) (node (node (lf 10404369013426501148690) (lf 136354877866086) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094074925) (lf 1843297) (lf 3375385)) (node (lf 100616656707719) (lf 118211393151111) (lf 136904835916005) (lf 3293509))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 14698569875) (lf 1007667)) (node (node (lf 434197) (lf 105565330604086) (lf 434197) (lf 434197)) (lf 1396146124410372118) (lf 68725718605909) (lf 141304224751841)) (node (lf 88521357615255) (lf 1135012671898681516) (lf 123709622460577) (lf 3211559)) (node (lf 1333091880732508196) (lf 6241755205) (lf 62129722662957) (lf 3244369))) (node (node (node (lf 92368171745412) (lf 3506559) (lf 92368171745412) (lf 92368171745412)) (lf 132503030833297) (lf 990910679573217428) (lf 3080313)) (node (node (lf 3691175955) (lf 131954281152576) (lf 3691175955) (lf 3691175955)) (lf 106115288703145) (lf 123709890928845) (lf 3227907)) (node (lf 55528894308389) (lf 175926223011888) (lf 1603340847750594596) (lf 3178801)) (node (lf 483373) (lf 6376005711) (lf 139104127590573) (lf 3318163)))) (node (node (node (node (lf 2483101701) (lf 3539303) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 62128917192783) (lf 131407076245678)) (node (node (lf 10035244958226898321416) (lf 117658348077086) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1482805) (lf 999917328870719638) (lf 16846119099)) (node (node (lf 963857191810515078) (lf 126458199326806) (lf 963857191810515078) (lf 963857191810515078)) (lf 35738222026805) (lf 6376054863) (lf 3293453)) (node (lf 56628003282983) (lf 125907840311429) (lf 1612349146650951718) (lf 3326271))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (lf 1071953480082833550) (lf 5839167571) (lf 132507057856721)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 103916265447573) (lf 14832853203) (lf 141304224653533)) (node (node (lf 102265185853586) (lf 138555109113976) (lf 102265185853586) (lf 102265185853586)) (lf 95509714830349899919687724) (lf 193520556818524) (lf 3490073)) (node (lf 127005875364007) (lf 126457663250566) (lf 136904835915945) (lf 3227975))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (lf 91880723694654925561987088) (lf 51132995510293) (lf 1666398938913718322)) (node (node (lf 5704687637) (lf 123157516910646) (lf 5704687637) (lf 5704687637)) (lf 100617327796375) (lf 68725987057749) (lf 141304224555201)) (node (lf 999887088878010510) (lf 532535) (lf 9445746397715736690848) (lf 3326247)) (node (lf 97318121824421) (lf 14027432133) (lf 68726792429645) (lf 3391829))) (node (node (node (lf 9887797121270329483268) (lf 100065222246416) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7084346957107568115856) (lf 1761367) (lf 141303956054201)) (node (node (lf 5838725143) (lf 1753174) (lf 5838725143) (lf 5838725143)) (lf 864792845495992488) (lf 1008927827197329612) (lf 3318163)) (node (lf 10773348923201055662084) (lf 141300197728433) (lf 130307766132933) (lf 3309875)) (node (lf 1532079) (lf 5302181903) (lf 1135039063399170220) (lf 3473761)))) (node (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 62128917192721) (lf 62129856716849)) (node (node (lf 7674638256168252850316) (lf 131951999451166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661720085) (lf 136904298930389) (lf 68726792364093)) (node (node (lf 18790662164) (lf 125359358771296) (lf 18790662164) (lf 18790662164)) (lf 68723570860085) (lf 123710025195735) (lf 3522833)) (node (lf 56628540203047) (lf 125358554259588) (lf 127008828350631) (lf 3440961))) (node (node (node (lf 2617319431) (lf 3424627) (lf 2617319431) (lf 2617319431)) (lf 35737416622097) (lf 5839151123) (lf 9445818464107210014928)) (node (node (lf 14161240211) (lf 116560312827956) (lf 14161240211) (lf 14161240211)) (lf 846777897163571348) (lf 16846151899) (lf 1153060609606779068)) (node (lf 4093812749) (lf 106115557138605) (lf 123710025212121) (lf 3391773)) (node (lf 1035923583082487942) (lf 1794253) (lf 136905372803241) (lf 3195211))) (node (node (node (lf 1140924423) (lf 3441021) (lf 1140924423) (lf 1140924423)) (lf 132503030849705) (lf 12544200348022960848916) (lf 1859795)) (node (node (lf 117110136283283) (lf 136351656640566) (lf 117110136283283) (lf 117110136283283)) (lf 101167352037526) (lf 8389402717) (lf 141303419248833)) (node (lf 123708011454623) (lf 483383) (lf 194620404039779) (lf 3457321)) (node (lf 101716168335497) (lf 15906480325) (lf 13429788191944442740780) (lf 3539285))) (node (node (node (lf 9961448981879765196806) (lf 117657408552976) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 3691421747) (lf 1540282755446358086) (lf 140754200232120)) (node (node (lf 47830836371475) (lf 1966192) (lf 47830836371475) (lf 47830836371475)) (lf 1116998273120764072) (lf 53332690034775) (lf 3449251)) (node (lf 99517145063557) (lf 1153027620096901296) (lf 1062977070778040516) (lf 3473717)) (node (lf 4094042157) (lf 14027448519) (lf 62129856897103) (lf 3162467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24e61d1850508fd 0x1ccc49dc84d0fe9 0x135c08f8537127b 0xa2416d493f81ae) (w 0x250e21b84809283 0x2516350864d08b1 0x12124a3c85d100d 0x252639787070fc2)) (q (w 0x1424242494b8246 0x253e06b82a4929b 0x21a43f0495184fe 0x2556434878492a7) (w 0x1fcc4abc85d10b5 0x256e29b86a112b3 0x1a4aec5d709b6 0x7c24afc06100ca))) (q (q (w 0x1bbc378876706c6 0x8d40474961800e 0x259633085a492c7 0xe724b3c0fd023d) (w 0x11b423785e1006a 0x25a622386930d76 0x1cba4b5c0b3026d 0x25be240896d92a6)) (q (w 0x11ba4b8c6550901 0x116a4b9c6bb0cb6 0x21a44334975886e 0x46a4bcc85912ef) (w 0x255c417497b81a2 0x25fe31186a112fb 0xc944c0c0cf0549 0x3dc4a649838caa)))) (q (q (q (w 0x1d4e4148752929b 0x261636886cf11d1 0x261449386dd11e5 0x23cc0af88a2930b) (w 0x15742c84987924e 0x1cfe42e873e9313 0x19b44338869108d 0x1bfc425866e9317)) (q (w 0x1f524c7c7f5131b 0x23c24c8c7e110d2 0x264e49288a102be 0x26563be884d0e81) (w 0x1e72150c2a10292 0x215c3df499790ba 0x266e43487f09333 0x20ec32b499d90ce))) (q (q (w 0x21343be483b8e0e 0x205441a87e6933f 0x1c1c43386ca9343 0x269642e87d69347) (w 0x266c3f049a78fe6 0x26a63fd87f89337 0x265c3bd49ab8f46 0x21bc4d48538935b)) (q (w 0x26be34386ca8a73 0x1f624d8c015054d 0x117c3a089b3909a 0x1e04153445f8292) (w 0x1b2a4dac7dd0e06 0x26e623f89b78c9a 0x1bf44ddc8490cdd 0x11744dfc7d7137b))))) (q (q (q (q (w 0x1a5418949c1886e 0x26364c6879e9387 0x7e24e2c86910b1 0x99c0fc49c782f6) (w 0xa9c4de877a9393 0x5c00a89bd84fe 0x273613983869397 0x1b024e7c27f054d)) (q (w 0x20b24e8c4c70b92 0x275640789d390d2 0x1caa4ebc5e10d85 0x1c0c3a146f78dee) (w 0x1dac3f787c48e57 0x24023a1c1f10776 0xa3415f49d98cfe 0x37c00749db81be))) (q (q (w 0xfdc1fd89b893bb 0xfee1a086be87ef 0x1db60f886fb0ed9 0x26e63bd885d1091) (w 0x15c24efc1af05bd 0x1a540fc49e18ca6 0x1c9e422872693c7 0x1dea396c6fb0e59)) (q (w 0x179c36149e590ba 0x1f743fd878093cf 0x27ae4da845c93d3 0x117440588350fb5) (w 0x6a416f49ed8ae2 0x26b64d6836e93df 0x19f24f8c7fb0fb9 0x151c35f49f385e6)))) (q (q (q (w 0x27d62e486c28a8f 0x203a4fbc9a51091 0x198c16e49f990d2 0x27f634984c493f7) (w 0x11724ffc4f30aa1 0x1dac0f84a018caa 0x274e4e988668ed7 0x12d4501c3dd0785)) (q (w 0x28162ab8559080e 0x281e133817b03d5 0xa52504c3ad11ed 0xbd417881bd03ee) (w 0x28361ab88e29417 0x12e433280b91416 0x11bc23883dd0786 0x1a62507c2d511a2))) (q (q (w 0x19940fb8a118972 0xbd43688a0b037a 0xd4236835711c6 0x234450780b1001e) (w 0x1a04222849105aa 0x267c42f4a0f8cf6 0xccc35282a51427 0x1a1c50ac0cf09be)) (q (w 0x213442f4a1784fe 0x286e50986a49433 0x5bc3428a1d8556 0xbb416888ab0cca) (w 0x287e1998a1711a2 0x22f4510c0e113b9 0x11c447d80c3143e 0xf8c1ee89030afe)))))) (q (q (q (q (q (w 0x131c25a83c309ea 0x287a511c4450d02 0x26b41554a1f89be 0x7e2512c16f04a2) (w 0x6b40ed81d9043e 0x23fc1928a251156 0x1b3434a86b111c6 0x23ec50f89030da2)) (q (w 0xf0c1c983df07c2 0x2d445e8665097e 0x30c01a800f01be 0x283c511846f08da) (w 0x23d422286810cf6 0x167c2ce8059076a 0x287e26f86a4941f 0xc9448e86d111cd))) (q (q (w 0x1a1c3524a238666 0x28a611c836e944f 0x1a62515c6870d45 0x28be0fb8a2d897e) (w 0x1d6a4cbc99710b5 0x17da518c77b10ba 0x1abc2374a3387be 0x1a5c3324a358cca)) (q (w 0x137c50d82a2946f 0x11fa51cc6870666 0x1c1c3f08a3b8a0e 0x28fe32a82a4947b) (w 0x2092520c0b1001d 0x290e30583bb1332 0x21343f24a4586b6 0x11fc523c86d0fcb)))) (q (q (q (w 0x292e192836e9493 0x17da526c8450ddd 0x293e2bf8583042e 0x17dc108821703d5) (w 0x294e1a281f894a3 0x2956418884d0eb9 0xafc529c33d14a5 0x1c52687c094af)) (q (w 0xa4416d4a4d8776 0x296e4ac86a494b3 0x271c1604a5d8a7a 0x29861cc8a4e94bf) (w 0x1f02531c27f0545 0xa241604a65908a 0x28f651e87d494cf 0x1602534c28b03f1))) (q (q (w 0x5bc2b84a6b8bda 0x1be637d86f894db 0x28ca37dc28d0181 0x7ac2c182110c76) (w 0x28ce17981810b02 0x201c22c86510ad9 0x1992403c6fd0fae 0x1fec3f44a6f851e)) (q (w 0xbda538c78b0fd3 0x14da539c2ad05a2 0x5bc0e74a758a0e 0x29e614781f894ef) (w 0x1f8438387f10a6d 0x10dc53ec47f14f7 0x1a1c3504a7f89ae 0x2a0e328845c9503))))) (q (q (q (q (w 0x116a542c6930cc9 0x2a2626c8a8781b6 0x14f2545c16f0ae5 0x269c29b495992b2) (w 0x23642e588dc951b 0xffc2f583c2951f 0x14da548c6470c82 0x84431f4a5b94b6)) (q (w 0x126c33d4a938c8e 0xdbc4cb86a2952b 0xb3a54cc327152f 0x9fc2428a7194e2) (w 0x141c4688a9b81fa 0xbc454ec8bd0742 0x234254fc19305d6 0x2a8e4718aa186ae))) (q (q (w 0x1b2c351861b0a75 0x1c0c433885b0ff2 0x1e743d187070dfa 0x22aa30dc6870f36) (w 0x186c1b7886784a2 0x238c28388bd064e 0x2a9626f85368c37 0x172454b4aa78fe2)) (q (w 0x23fc323863f0472 0xed42d0859d07fe 0x238c02c88bd064e 0x1a1c55182e70c36) (w 0x1cc230dc8f7153e 0x2a6c45d4a9792ae 0x2a6e2838aa1119e 0x186c0d882f305ea)))) (q (q (q (w 0x186e0c983a111ee 0x285239cc7050e71 0x2a5447a4a9f84fe 0x2a6230dc59d0c36) (w 0x14ea554c2510b96 0x167433e4aab883e 0x26cc42f461b8c36 0xe243508461155b)) (q (w 0x2abe2c085830b92 0x2ac6352864d08b5 0x1bfc381885f0fba 0x7c23bec77d0f02) (w 0x1bbc37887dd8ece 0x1bbc0034ab3800e 0xc544a84ab58de2 0x1bfc3ec845a956f))) (q (q (w 0x1a94152885f0caa 0x28f422d4ab98efa 0x8ac1bf4a3d886e 0x2af632a845a9577) (w 0x1dec3eb8abf854e 0x2b0e11583829583 0x2b1634383331571 0x186c563c0d709ae)) (q (w 0x2b1606b8ac48c37 0x17e2060c4c30181 0x2b26320864707b6 0x29f2565c1f50d31) (w 0x14bc2504a7d8a0e 0x23ec2e588fe959b 0x2b461788aa2959f 0x186c33e88bd05ce))))))) (q (q (q (q (q (q (w 0x19c091461b8b3a 0x141c287889695a7 0x2b5e1eb839a95ab 0xf0c56cc44b146d) (w 0x35c1938ab895b7 0x2b7e26b88bd15bb 0x229a570c76d1055 0xb9c5504ae386ae)) (q (w 0x22f2572c68715be 0xf443504ae785e6 0x2bae0d888aa95d3 0x6dc576ca7905b5) (w 0x2504246868095df 0x2b741ab88bd11a2 0x2bc626b86870b3a 0x3a579caeb11a1))) (q (q (w 0x15fc2c0803714b2 0xe7e01b839e94b3 0x1d7257ac2890579 0x1c143b0493b9276) (w 0x1e36382878c8ec3 0x3a56fc68715bd 0x6b40fc4af7851a 0x2b965728af095f3)) (q (w 0x2966340848d14b1 0x23ea578c23906f9 0x35c4e74afb82de 0x1c16382878295fb) (w 0x22f23c1c38d11f5 0x492562c4d7158a 0xf7c1cd4aff81a2 0x16042c1802b1603)))) (q (q (q (w 0x2962519c1811466 0x1a640fb81bd05ce 0x113414683bf0cca 0x160401b800f0736) (w 0x299a52cc0590afe 0x4240ac4b0385ce 0x1b6c46783651122 0x1a641df84c3149e)) (q (w 0x6f40fb8231145e 0x42c5774a2f8d36 0xa343328a2f05ce 0x6140c4800f089a) (w 0x1b6c4714a2f8b06 0x6f40f985f7160b 0xf7c23080c31606 0x1f6451783890afa))) (q (q (w 0x28cc350885f0dfe 0x167c2ce80590b92 0x186c26b869b08a6 0x28be5628ae50d0e) (w 0x28bc2c0818114b1 0x114c2cf859d158a 0x35c5604a2f8d36 0x59c1c485829467)) (q (w 0x35c3eb8a3308c2 0x29663be82a49467 0xc9c06b8b078c9e 0x2ab422d4add95ba) (w 0x19343504b098d42 0x192c2b64b0b88b6 0x217c56786a0961b 0x135c587c7d90dfe))))) (q (q (q (q (w 0x2c4e3e083ba9623 0x189437786030de2 0x15bc09281cb12be 0x1bfc398882f1012) (w 0x1a8442d885f0dfa 0x23ec47f8acf0716 0x10ec21c865108c2 0x135c3438b1108b6)) (q (w 0xce40fc4b119156 0x174503837d162b 0x1bbc00380f9023a 0x1f04138815b0de2) (w 0x140421d83bb10f6 0x14dc22d8417083e 0x1fcc3ec88930a7a 0x1bf437f83650e62))) (q (q (w 0xe2c350885b10be 0x1e0c47d88ff159e 0x1b94178868709ae 0x11823ecc52f0d36) (w 0x6b446887d9161e 0x2b145828b110362 0x135c2ce868715ca 0x224a30dca2f0c36)) (q (w 0x281e46887d986ca 0x2bda30dc0d10c35 0x28be16282bf02fe 0x297a562c9970d55) (w 0x1a9252fc65d061a 0x20d44194ae58c9a 0x18ac3fbc7f71067 0x1a545374af78a7a)))) (q (q (q (w 0x8ac0ed81f9037a 0x1cc20edc6471526 0x62a549c77b10ba 0x1b0c15a8b0f8426) (w 0x15fc01b839b07ba 0x29ce0ec8a729623 0x63258bc5ed1621 0x6f258cc2b50426)) (q (w 0xbc4175818d03e6 0x2c5054b1b83b2 0xb441568a730316 0x2c6c55142ad83b2) (w 0xf0c0fc8b17036e 0xab433286930d2a 0xab633e81d9042e 0x22f4505c2e71545))) (q (q (w 0x73c3ad86fd1582 0x18fc06888ff04a2 0x1a4c26384f707b2 0x2c6c35e86c311c6) (w 0x22ac1568b111632 0x19ec33e848703b2 0x167402c81930a5e 0xeb4229859f0b42)) (q (w 0x94453b42ad82ce 0x23fc45e88fb1623 0x1bfc3ae8b179156 0x1054471853b0fea) (w 0xe7e229839f07d2 0x1f5c3aeca01054d 0x1e745254b1b8ef6 0x94406b8b1b0dfa)))))) (q (q (q (q (q (w 0xe2445588ff117a 0x85427e839f0afe 0xb9c16a81f90922 0x238c2cf859d036e) (w 0xf0c0c9816703b2 0x1a4c34a8aa1075a 0x19dc2cf86650d5e 0x1b4436688e314e6)) (q (w 0x34422d439f855a 0x1d6c42e87d71637 0x131c4558251039e 0x15fc58c86c111fe) (w 0x196c226800f006e 0x167402c839f086a 0x1b340ec88e30b3e 0x64c0b382ad0da2))) (q (q (w 0x17b4505818c873f 0x85c332844b0786 0x764539839f0d5a 0xab436883ad0b3e) (w 0xa9c5188b16831b 0x3c45e818701ae 0x2a8c57782910512 0x238c0b3819304fa)) (q (w 0x76416d8aa283b3 0xafa0ecc6cd0da2 0xa4037439f8066 0x1a0424681d894e7) (w 0x1642ce82ad031a 0x76610982be831b 0x63458bc1b11545 0xa9a0c6c2ad0da2)))) (q (q (q (w 0xbd433e42ad81ae 0x1ac43324b198da2 0xc3c0ac46b1857a 0xa5258ec6950cca) (w 0x2c6458b4b1f817a 0xd944484b178b3a 0xd744474b1986ae 0x2c6658c8b21919e)) (q (w 0x2bd2591c41f10f5 0x24f429e4b2585ce 0x19c20f84d9024a 0x224c0ab815b10f6) (w 0x234406b823106ca 0xbc417588bd037a 0x19ec33e848b091a 0x2c9e45580590da2))) (q (q (w 0x2ca637886ef12bd 0x1602595c2e71281 0xc945124b2d8bde 0x35c598c8fb165f) (w 0x2cac45e8b2d1667 0x2c7455181b703f2 0x2cba59ac8ab11c6 0x6f459588bd01ae)) (q (w 0x2cbe47d88ab00b2 0x29ac59781f70279 0x2cd4226844b0786 0x6341d6859f02b2) (w 0x167458b8b2711c6 0x1e7442e8a32965f 0xc94512836f11f6 0x2cac45e80d709b2))))) (q (q (q (q (w 0x1645978231037a 0x2c9c47182510b3e 0x2cbe58b88ab0b3a 0x22f259ac1111541) (w 0xf0c5958a6b1666 0x2cd459785291542 0x238c0c683ad0b3e 0x2c5c455859d164e)) (q (w 0x29ae26c8536831b 0x634597c35d1125 0x2c5c2ce8b2711c6 0xd940ac8892831b) (w 0xd5c47182f1163e 0x179c1e186930cca 0x7dc118822b0c82 0x1b3433e81bd11a2))) (q (q (w 0x2a4410686c2963f 0xf0c0fc85e707b2 0xb4433286930d2a 0x121c0ed8b1f036e) (w 0x19ec33e848b091a 0x167402c88ff0d9a 0x6341d6859f0b42 0x2694398418d962e)) (q (w 0x1a58bc45d1523 0x1182374c6eb0dd2 0x6344814b1f89b2 0x1f5c22d418d8c36) (w 0x116a30dc7310dfa 0xe8451e4b2789b2 0x2474599c0d109b2 0x20d43af4b35831a)))) (q (q (q (w 0x120a59cc735166f 0x10dc07e896712da 0xe842838a7e9677 0x2cf60758b2a94ff) (w 0x2cfe22d8a91023d 0x1a025a0c35711cd 0x3bc4af4b438942 0x2d0a5a2c11f024a)) (q (w 0x14bc46a8b4105e2 0x2b1c46084530b3a 0x2d1e0c68b3514fe 0x14bc5a382e71685) (w 0x2b1c46084530b3a 0x29fe0c68b3514fe 0xdf2563c0f90245 0x1fc45354b3582b6))) (q (q (w 0x141c51d87e10e0e 0xe844738b43886e 0x2d1e53f86d1031a 0x28cc560816f1229) (w 0x288c1b74a3381ae 0x94451986fd0f3a 0x167c2ce81b1115e 0x2352511c6cd1232)) (q (w 0x28f45118a3386ae 0x1cca511c0d70742 0x2b063cf8a3d909a 0x13645114b49823e) (w 0xe845a188c09447 0x2d2e061811e9687 0x2d363978b3d023d 0x2d1c5118b2b1685)))))))) (q (q (q (q (q (q (q (w 0x2d1c5198a7f031a 0x7325a7c18d1666 0x1ac4128895f02ce 0x6c414482e7115e) (w 0x195421d82cf11aa 0x1b3448c8193086a 0x1f0437886ef08b6 0x142c280841b0776)) (q (w 0x1fd43af85370a7a 0x1bf437f87010fae 0x47c39887330e6a 0x167c3c28b4f01d6) (w 0x24645a38a231686 0x29fc366818d1666 0x23420e6c0d109b2 0x1bbc0348b45169a))) (q (q (w 0x1f0437586f10e12 0x106c20f83bb0f7a 0xf400c850b0a02 0x49423085370a7a) (w 0x1cbc3ea87f1023e 0x136406881cd0e0e 0x24645a38a231686 0x29fc366818d1666)) (q (w 0x734250867a839b 0x14bc229818d0b3a 0x239c17588d4831b 0x1ac607b888e839b) (w 0xd1a375c1b71545 0x1aec18586ff8436 0x118e33284630d7e 0x8a4305835315c1)))) (q (q (q (w 0x33c09247018d96 0x22ac1288a4a8e13 0xb9c3cd88bd0e67 0x167433e8059037a) (w 0x49454982a68ebf 0x257c069816d0f83 0x1d9c37886ef000e 0x22ac377c8bd03e2)) (q (w 0xd6c34a81f903f6 0x10fc07d866506a6 0x11fc24284350caa 0x141c3af87070fc2) (w 0xb44173859f0742 0x167433e8059037a 0x2cba378c6eb11c6 0x76c32d846302b2))) (q (q (w 0x6f416882d511fe 0xed420583ff080e 0x16423b852f0942 0x6f4173867b0b3e) (w 0x167433e80590dd6 0x76e47186f10b42 0x6c417983a11535 0x167433e819303b6)) (q (w 0x118e24d88f683b7 0x6340ed86f191ea 0xb3a0edc59d0cf6 0x2a7447b475f84fe) (w 0xbac47a867b0936 0x64c33e81db05e2 0x23d20edc18d0b3a 0x2cf42424767831a))))) (q (q (q (q (w 0x239a4afc5070fc2 0xf0a511c5071466 0x11bc1ee8a3389da 0x13d45194a4b88e2) (w 0x3c01a846d1467 0x11142488a4b0162 0x288c02c83ad0936 0x1242511c4fd0da2)) (q (w 0xb5447b8a4b888a 0x118c53fc59d0d02 0x288e27e85071446 0x19541a9835b0ddd) (w 0x3ec07887e11476 0x1cce3cd87329537 0x121454d81fb15dd 0xe8439987070fc2))) (q (q (w 0x2a6e0d888ab117a 0xd4c1ad83230ddd 0xdbc03080c70536 0x1cbc3cd8123023e) (w 0x3ac24287e10e0e 0x22f445582511536 0x238a14dc1b10742 0xa6c47f46ef8da2)) (q (w 0x19dc24d88f70dde 0x76c3b38a230d9a 0x28d4059813c8537 0x224c21a8159163a) (w 0x1c1c3f0894d1476 0xf041d088bd0e66 0x11dc1da84070816 0x283a399c8ff11c6)))) (q (q (q (w 0x1643998a7f080e 0x1b34368818d0b3e 0xb540d881db0ece 0x167414d868105a2) (w 0xa6c3688aa28537 0x294c517429b83b6 0x1a02399c1ad05e6 0xa2452b47e19416)) (q (w 0x19dc375894d837a 0x2884368859d0fc2 0x76c3b3829b00b2 0x1ccc45541db8386) (w 0x1d9c14d8a2103b6 0xac00741db80b2 0x7ac331828d08e6 0x28bc0bd820d0582))) (q (q (w 0x1124007429b9442 0x2884160866502fe 0xf0427c829b14d2 0x297c24d83b5077a) (w 0x6b41798a2f0d02 0x164510859f0b3a 0x120c32a82ce8537 0x1f861cc85828e67)) (q (w 0x281a505c1b715a1 0x1b941bc813d02aa 0x3c3f085f90c86 0x288429782c1051a) (w 0x101c1ff83c1077a 0x1f62511c67d076a 0x1b941bc813d02aa 0x3c0c485f90c86)))))) (q (q (q (q (q (w 0xf041de86650892 0x19f41da840707fe 0x6dc5058a230562 0x7cc0fb82310456) (w 0x16842cf81db0a5e 0x76c34c80590b3a 0x1641da83c103ee 0xd2a505c1b711a2)) (q (w 0x282c24d868105e2 0x7dc0f981db0b3a 0x283e24d8a0e9417 0x3a511c18d075a) (w 0x13e42394a2f806e 0x198c146800f006e 0x1bac17882bf058a 0x288c1da83bd0782))) (q (q (w 0x76c02c8a211416 0x2b0409146eb8a5e 0x288e1b788e29417 0x23dc4af87070f36) (w 0x6242fc86430472 0x19943728449001e 0xffc0fc8339061a 0x126c18a83b5077a)) (q (w 0x19f434082bf0426 0x6f417382891606 0xe84510829b0dd6 0x16842ce80590a5e) (w 0x29d214dc1db0b3e 0x23d22cfc7030ff2 0x1a8214dc18d0536 0x34c09245f989be)))) (q (q (q (w 0x1c1c3c282ce8dd7 0x1c1e32786a48e07 0x1bf43bd885b054a 0x12144cd853a8dfb) (w 0x1e1607b88928ef7 0x137c50a865514f9 0x9f416d47f98d0e 0x76e0ed890290b7)) (q (w 0xeb41d087f911ed 0x141c45741db83b6 0x112414886648ff3 0xa6c0ed88bc92bf) (w 0xa6e54a83b483b7 0x76c0c68a0f0769 0x29d20c6c0590ece 0x1a9a0edc4df0fe2))) (q (q (w 0x21a43ac46a78d0e 0x266e07582ce8ecf 0x283e19980db14b1 0x296a50ac0b302a5) (w 0x1a1c51ac4df0666 0x29662e586a094af 0xc46188830f0cc9 0x29a62e983310d45)) (q (w 0x1fb61dd89990fd9 0xdba047c231011d 0xcfc58a4999849e 0x7cc0fb834a94fb) (w 0xd240fa834e94ff 0x1b2c4e986248693 0x2a6e173867c869f 0x11d254ec3df0b01))))) (q (q (q (q (w 0x17243124ac18712 0x295652a81d295a3 0xdba570c761039d 0x11142384b159692) (w 0x2cce196836e963b 0x2ae2507c4e5141d 0x15ba59ec33309ca 0x2d161538b438ca6)) (q (w 0x25d45a3caad0d49 0x2d2619980db09ca 0x16425a6c49b0d01 0x29f25a7c4830ca2) (w 0x2d461c2838104c2 0x3444bac4e512e9 0x1af42bc82bc96a7 0x2d5e05880e496ab))) (q (q (w 0xaf25acc49d0cfd 0x84435e865d0416 0x2d764b6811c96b7 0x13945a3cb4708b5) (w 0x2825b0c68716bf 0x17f43654b63810a 0x2d9e272845a96cb 0x19fa5b4c84d10d9)) (q (w 0x1b6433e4b6b893e 0x169a5b7c5b316db 0x45a5b8c5af0ac2 0x2d625b9c00b0012) (w 0x28644044b758dba 0x148c2474b778d46 0xa241cf8b2496f3 0x112c28f848e873f)))) (q (q (q (w 0x42c226849296f7 0x2dfe085800e96fb 0x15b45c0c64b0d41 0x2e160688b609707) (w 0x26464a1899108b5 0x203a5c3c06710f5 0x172c2c986a3138a 0x215c3d549c58aba)) (q (w 0xaf25c4c7cd0f57 0x2e2e0fa828b031e 0xb725c6c85d1021 0x18525c7c05700b2) (w 0x18243a14b918812 0x15842d246098c0e 0x189442688309727 0x20c62e585931026))) (q (q (w 0x271634385fd1389 0x20c62ae85fd1061 0x18925cac5fd0b21 0x192c2c84b978bfa) (w 0x1aa655686a89733 0x204a404c84d1011 0x20d440a4aad96d2 0x16545c687d6902b)) (q (w 0x2e36213855696d3 0x155a5cdc5250aad 0x203a5cec4270a46 0x172c35147678ece) (w 0x17ec1d085aa901f 0x124c2ce82dc973f 0x64c07582dc9743 0x202e41a880a9747))))))) (q (q (q (q (q (q (w 0x1a0a41ac5af0d01 0x8ac1c24ba58b66 0x2ea607582da974f 0xb625d5c65d057d) (w 0x28644254bad836e 0x1a1c425c6690d4a 0x2ebe4a988469433 0x12025d8c4e51431)) (q (w 0x10dc5d7c669175e 0x292e24c8a4a9767 0x10dc33489f708b5 0x2ed62f086bc93ef) (w 0x2ede48685fd1215 0x2ee64858437122d 0x2d9a5ddc04f0b4d 0x19a4424885d0fae))) (q (q (w 0x25f431547d7886e 0xddc5b14bbd8d42 0x2f0628c8bb2977f 0xb025e1c6610579) (w 0xf6c2ac4bc58cc2 0x2f261f3807c978f 0x2ef237cc6f9000d 0xc541c04bbd8d0e)) (q (w 0x2f361318a7c9797 0x164a5e7c1bb05b9 0x13943524bd19022 0x2f560c482c097a7) (w 0x164a5ebc23305b1 0x211c3344bd98aba 0x7660ec82c097b7 0x22125eec19305bd)))) (q (q (q (w 0x19925efc251049e 0x1e9c3d24be1861a 0x2f8e11582de8f4b 0x9e25f2c55d0b29) (w 0x1b7433f4be78416 0x21f4129890c97d3 0x34421b8b6097d7 0x23fc129887a96c3)) (q (w 0x2fbe0af838497db 0xb625f8c00901c9 0x21344094bf380aa 0x2fd6278846e9027) (w 0x2fde1a1833b03f1 0xd325fcc0db16cd 0x168a1a6c1f303ee 0x2f8c1c24bfb8ac2))) (q (q (w 0x264621b899097c7 0x23ba5a4c6871691 0x1aea43cc87904a6 0xcb44704bfd8aee) (w 0x3006196890297ff 0xe441dd8a650f59 0x300e2e585d114cb 0x30161c28bcd0701)) (q (w 0x1aec603c6590b09 0x302e1a083809813 0x63a606c9e30d7d 0x258a607c02f042a) (w 0x14404749638822 0x277e08689de811f 0x2fa21cfc2e7073d 0xd145ad4c1185e2))))) (q (q (q (q (w 0x2cf606d8b3c96b7 0x1a1fbc51707ed 0x1bb400346f58dea 0x1e37980068ddb) (w 0x7c2057c721015d 0x1d940f846f38ec6 0x7c63b481f08e43 0xa1a3b1c775050d)) (q (w 0x1ef41dd42878eee 0x1da63df83ba8ecb 0xeea3bac7c30775 0x1f1c1dd47778f8a) (w 0xff63e483fc8777 0x157a221c7d30885 0x20042af47bd9006 0x157e3ff855e8f7f))) (q (q (w 0x195a3e1c83d0cad 0x210c32b47c5907e 0x195e42086568f8f 0x1f0a1fec86907f9) (w 0x21343e247c390ba 0x1cde3fd87368f8b 0x1c7a3a2c7a70e89 0x1e9c057471f8f4e)) (q (w 0x1c8e42a8722815f 0x208a3d3c8550f65 0x215437947b390aa 0x1d9642a87648de7) (w 0x157a221c8550885 0x215c38a455f90aa 0x1f2642b881a8e2b 0x1c82376c8570dd9)))) (q (q (q (w 0x215c3b4472190ae 0x1c36422870c8ed3 0x1d423a4c8450e91 0x21143d64751908a) (w 0x1ede42287b68f5b 0x1a3b1c8450ec5 0x20a40f840079052 0x1dd6414877483e3)) (q (w 0x1c5a387c7ef0e1d 0x1fbc38e47178fde 0x1ebe3f787ae8e3b 0x1f423dcc7ef0f71) (w 0x1fbc37a47d18fde 0x1dde3f787768deb 0x1d323cbc7990f2d 0x1e643ab474d8f32))) (q (q (w 0x1c463cc87108eaf 0x1c623c7c7990f1d 0x1e643b947198f32 0x1e6617489de8ee7) (w 0x25a23e9caef05bd 0x5bc5a247ef877e 0x1ffe4c6836e8ff7 0x20060b789e10545)) (q (w 0x200e14182811565 0x206e15582a502da 0xb040ec8029031d 0x27944a388009047) (w 0x1e744a3856e9003 0x172c554836f0c96 0x1bf43ce482982de 0x20245a182a2907b)))))) (q (q (q (q (q (w 0x1a8c432885f0e0a 0x169a41fc16f0b96 0x86c35f48418362 0xf7c32d88438bea) (w 0x13c44b9846f08ea 0x19ac4dc82a4908b 0xb0242ac27f109b 0x1d0a42bc181051a)) (q (w 0x15bc2b8820107a2 0x21a60bf82c090bb 0x210c35d49698512 0x26e621385509087) (w 0x1dfc4f0c80b0add 0x20fc151864b1553 0xe12577c5cb02de 0x2d0e1c08bf704c2))) (q (q (w 0x11ca5a2c4c70a6d 0xc9c4144c138712 0x193c577482984a2 0xc541b7483f907e) (w 0x305601982bc95df 0xe3a5c5cb8b0516 0x1d940b88c178f52 0x105c60cc56f0ada)) (q (w 0x192c34484d709b6 0x20cc40786ab0c56 0x1e743d0894712ae 0x306e12885cb06de) (w 0x251c4ab8b810add 0x10ec21c8a4c9703 0x307e1a088e2983b 0x2bda610ca9108c1)))) (q (q (q (w 0x17d257bc5cd0836 0x18460e4c23842e 0x269450082a4984b 0x8444f14a0193ca) (w 0x2ae24f1c6c30d7e 0x126c33f4ab9960e 0x65c0ce8ab2960f 0xcc10b818e984f)) (q (w 0x1afc32e82bd057e 0x2e2c15f4c298d86 0x9840fc4b8b8516 0x3bc55a426b84d6) (w 0xeec1b0876c9857 0x14ec26e84cd082e 0x164a616c50f0a6e 0x30be2ae85fd0336))) (q (q (w 0x1daa618c6150b55 0xb341af81cf02d6 0x106c1dd4c3386c6 0x1bd46194c35882e) (w 0x47c032806101de 0x30d261bc1251867 0x1a343654c398df2 0x30f62e686229877)) (q (w 0x30ea61fc65b0925 0x30ee30f8c350a02 0x14043648c3d0775 0x1db461d853b0a16) (w 0x3340924c3d86be 0x310e0cd8bd89883 0x274629e89d10c55 0x392281c5030a6d))))) (q (q (q (q (w 0xb340e94c45806a 0x3bc5264c478246 0x312e34286be9893 0x313631486c90a75) (w 0x21da627c25106dd 0x1ce46234c5184d6 0x1ce46198c478ec2 0x41400387289867)) (q (w 0x324629c0450e53 0x49409181d301aa 0x309262ac7610e72 0x49422d8c2580ca) (w 0x177a62bc4d901a2 0x116a62cc777103e 0x3e437c4c5b8872 0x49409180d50192))) (q (q (w 0x3bc064811e98bb 0x19403086f898bf 0xeea62ecc5f18ba 0x14f429d84d50a16) (w 0x318662e8c5f986a 0xb8c631c11105b5 0x3cc37c4c658512 0x48c62a80d50192)) (q (w 0x213a62ac739024a 0x19ce3398c67966e 0x1324634c5010a6d 0x73c5d1811e98d7) (w 0x27d25d1c1670186 0x14f43158c6d898e 0x31c62b487c298df 0x47a281c4c90a05)))) (q (q (q (w 0x31d60648c7381da 0x20ea63bc2e315e9 0x31d455a45678ace 0x30d462a806500c2) (w 0x105c39c85031626 0x59c1614c558836 0x31ac62f4c798186 0x2bde26a8af698bf)) (q (w 0x30d4634c4cd18d1 0x30dc06286f918f7 0x1f261bc06100ca 0x30dc47d4c7d87c2) (w 0x21444d487610e72 0x20cc6268853188e 0x19c442889a9109e 0x3140668c52989b))) (q (q (w 0x1ce4092812303a6 0x5c41c74c538ec2 0x224a63fc56d0ade 0x2e8c15f4c818a1e) (w 0x2e8e14482e315ea 0x2342641c64b18fd 0x1ce43b08ba3189a 0x23aa626c67110a6)) (q (w 0x1ce41ab8c47186e 0x3140a24c378ec2 0x21444d48c36990b 0x1db261bc67110a6) (w 0x50c180833706b6 0xcde38c878f00ee 0x7b41b4832906dd 0x47c054833703de))))))))) (q (q (q (q (q (q (q (q (w 0x19403086f9018a 0x1d1439c87a518a6 0xd7447143378f2e 0x107c42983370e33) (w 0x26a46348c350836 0x1a6c14b867110a2 0x26a4427883318de 0x31bc61b867110a2)) (q (w 0x21444d4884f1066 0x186429786e70ce2 0x31408f4337989a 0x2ca43ee478f81de) (w 0xca41a88355188e 0x1ce43c787a506de 0x30de070846e9653 0x1bd219bc3371201))) (q (q (w 0x15745ca4c4d818a 0x315c20b853c972b 0x288a57bcaf709b2 0xc5433888530f4a) (w 0x240419b83411447 0x314e0cc82ce866f 0x1e5c62bc68f06d1 0x321e171837c98df)) (q (w 0x2342644c2e305b5 0x106c6124c8b98ca 0x14f4092845b082e 0x1ce426c8c2581a2) (w 0x269442889a910a6 0x14f2646c6711092 0x324626c8c8f8836 0x324e03080f30245)))) (q (q (q (w 0x32560ad8c6510ed 0x31ac429873918c1 0x325e33888511352 0x2342615c0f91855) (w 0x1db264cc239190e 0x187c61d86cb0612 0x44444843098a76 0x327612888e29937)) (q (w 0x25dc124823d1879 0x26a44278833108e 0x327e47d867110a2 0x326619b8c9d1932) (w 0x51a640cc810a75 0xc0418382bf0186 0x30ec14482e30eda 0xc242878531111e))) (q (q (w 0x94c64e8c951902 0x25dc3a28249047a 0x214c42889a9108e 0x225a184cc9f0ce2) (w 0x239c43f815b185a 0x9441298c990612 0x26a419b8249047a 0x3272184c67110a2)) (q (w 0x240419b83090682 0xcde26b8a808613 0x2a3e46988e1151e 0x2a3c616c2e306fd) (w 0x2422547c2390c32 0x255c5478c97187a 0x21444d4884712ee 0x19c4424884f1066))))) (q (q (q (q (w 0x18643708249047a 0x1a1c40746e18a5e 0x32344888909151f 0x21244ab86e1062a) (w 0x172c19b46e18ce2 0x1b8447988eb11ca 0x944338884912ae 0xc0c3b68c34866f)) (q (w 0x1aac350853d0d12 0xcde18483368607 0x3154370c50f0a75 0x30ee4708c651146) (w 0xeec31483f90a75 0x317462f4c3d986a 0x21444d487391876 0x309261dc67110a6))) (q (q (w 0x1ce461d8c2589ae 0x212442889a9134a 0x19c419b88530612 0x192c3448c189877) (w 0x18ac20b841b0bf2 0x244448485f98b96 0x21244a389571876 0x213c41983370612)) (q (w 0x1ce457b4c198ce2 0x21444d489a5125a 0x309433888531092 0x21444d489a50e72) (w 0x2bde33888531092 0x1db418184cb1879 0xc6c195841b0452 0x172c1b7862b0c4a)))) (q (q (q (w 0x2bdc488890911ca 0x214c3d283371832 0x20cc42889a912ae 0xc243388849109e) (w 0xc0c310853c866f 0x924481830389be 0x21444d48957047a 0x188618486711092)) (q (w 0x7542b98065071d 0x255c4a385f895ef 0x19c442788331092 0x306634586a48bf3) (w 0x17e447d4c258642 0xcdc22986211206 0x92418143378612 0x193458d4303847a))) (q (q (w 0xc0c2fc84d70d42 0xcdc48a891d0b96 0x21444d289571352 0xc0e18486711092) (w 0x2402184c9571501 0x172c54043038606 0x17e60898b7e866f 0x48c0e880450dd1)) (q (w 0x19c06a80c90ad6 0x10e4211845b08b2 0x206440f87650fa2 0x14dc1e583ef0bba) (w 0x1d8439c82010a7a 0x26a442489a510a6 0x1f32310c67110a2 0xa2417e4b1b8ed2)))))) (q (q (q (q (q (w 0x7425bfc2c50586 0x1ce40308123008a 0x19c57f4c3b8ec2 0x30f658d842295ff) (w 0x31ac429873915fe 0x26a429e853707de 0x1884403838b10a2 0x188633888490606)) (q (w 0x96c2ee87c90ee1 0x17723e4c2010796 0xf2c57fc7651032 0x1940e84c558402) (w 0x32061008afe98bf 0x192c2ae860b0d95 0x7bc0fe885d191b 0x1da43b8882504b6))) (q (q (w 0x3266379876e992f 0x842b94c9d84b6 0x237436a8382993f 0x7f41af8c9c9943) (w 0x328e61e83c70ae6 0x8943e48849128e 0x32961b582391942 0x325411287c91945)) (q (w 0x21244a38c65194a 0x1772651c34106d6 0x1be43d84ca58402 0x2932653c021071e) (w 0x2bfc653857302e2 0x294424894701f2 0xa2417182be9953 0x32a62808ca89957)))) (q (q (q (w 0x1e3409181c9059d 0x840924cad8e72 0x223c64a8ca0995f 0x31944494ca18682) (w 0xfbc65188929963 0x328e338850f0a02 0x4940918ca911a1 0x328c0338247083a)) (q (w 0x214c39c850f1962 0x14dc29e83ef0ce2 0x328e33888511352 0x23f434983ad0785) (w 0x125c2ad855d0cca 0xf141e382890ada 0x234462a84450222 0xf1647a8893187a))) (q (q (w 0x30ec082872d0775 0xd4c3b64c5590a6 0xc0c1e24ca98776 0x13f43388849128e) (w 0x2834280850f07de 0x32c612788e2878b 0x1d8e18287630fb9 0xc0c6518cb10789)) (q (w 0x26a429e85370c42 0xf16481867110a2 0x14f41f783210e85 0x89428088511352) (w 0x1a842eb8a1903fe 0x19c442489570d0e 0x328e0ff86aa8c43 0x321218dc31b1831))))) (q (q (q (q (w 0x1f3438a86ed00ee 0x1c5603280610846 0x2e0e2eb83c71705 0xf125c4cb890845) (w 0x21444d485370c42 0x11c2ca43c58ce2 0x19406a81248c43 0x3216405884e9833)) (q (w 0x32ce2ae866f0ade 0x116c230838b1839 0xb8c53e82c4996b 0xfe61fc8590996f) (w 0x1946574cb987e6 0x48c05286f8995f 0x32ee0e58171024a 0x188265ec3411955))) (q (q (w 0x1ce44294621808a 0x33063378123197f 0x72c32987c90add 0x1ce40918cad044a) (w 0x33161e3838e9987 0x15cc663c3cb1949 0x1be440e87b1198a 0x15742b64cc9956a)) (q (w 0x327e0b88c9e9997 0x20843748cbb18bd 0x294c1614c5f9032 0x32de1448cb711e6) (w 0x3336171834115e9 0x32de09280c3196d 0x238446786d511b9 0x1dc426e8768999f)))) (q (q (q (w 0x72c65b822104b6 0x15ca65bc16703fa 0x2ad2668c3cf07aa 0xda2669cb13018a) (w 0x1dcc112825b03de 0x33443ba83bb0f26 0x251c4298739196e 0x142c25486711092)) (q (w 0x2660a080988ee7 0x2940b887290086 0x10c6688c548087 0x19c0918125014a) (w 0x12a4287850b0ee6 0x214c38f87390a62 0x10e3388849128e 0x115425580a70885))) (q (q (w 0x20ec2ae860a814f 0x29c365876307e2 0x1dbc34780a50f66 0x96c64e8123024a) (w 0x89414b81fd0396 0x1eac66240a792ee 0x182c64b88250992 0x192c65786cb07e2)) (q (w 0x29c659856f0ae6 0x251c42987390f92 0x211c4bb82251092 0x21444d4853b0792) (w 0xb8c65840a78ce2 0x19c09180eb1282 0x333c02180a70283 0x19c44298739078a))))))) (q (q (q (q (q (q (w 0x3bc37644558606 0x96c091877101f2 0x96e0fe81cb02e2 0x194c6578c491959) (w 0x3344640856f0ae6 0x2623b1c7391876 0x3bc376871b0102 0x96c091812501f2)) (q (w 0x142c3b181cb02e2 0x1ce429884a90a1e 0xb340e840998e3e 0x209c1f8860a8ec7) (w 0x192c6578ab50d96 0x15bc2b98c3b01de 0x1f2412d8cc31966 0x89442489470e72))) (q (q (w 0x19c4429884712ee 0x31fc22b856c84b7 0x20ac6638c8d0edf 0x71465d8c5f0f62) (w 0x251c42987610e72 0x19c442389771092 0x3bc3b9c7630792 0x1064091812501f2)) (q (w 0x26429d825b00ce 0xf141818455044a 0x251c42987610e72 0x19c442889a91092) (w 0xd0464a838288ab 0x10c47088cf111e 0x2623d5c50f0472 0x59c61d4099844a)))) (q (q (q (w 0x197464f82c30e52 0x1afc06180a50b92 0xd0409181250d86 0x1eac47088cf00ce) (w 0x131c28780990086 0x21244a388530e72 0x96c05340438ce2 0x19c442889a90a76)) (q (w 0x29e32e86be8133 0x1eae1a0825b8586 0x30c0a088e1119e 0x33220a0c067024a) (w 0x1ece64f857308ae 0x1c8c37983610209 0x30ec3d98cc71032 0x91c263814102ce))) (q (q (w 0x19c0918125014a 0x3e43b941418e72 0x48c09280a50282 0x14ec04c80670832) (w 0xf141818043044a 0x251c42987610e72 0x19c442889a91092 0x13743a1404388aa)) (q (w 0x12a4122823b06a6 0x26602183c50a16 0x32940a0c76d1041 0x1dbc32586ca88ab) (w 0x1ec4266874307e2 0x4941a984550eda 0x251c42987390396 0xf24122823b1092))))) (q (q (q (q (w 0x25dc42889a90a76 0x1152391c671108e 0x192c380476f86a6 0x251c3b7856f1966) (w 0x19c442389771092 0x192c22a856e8e03 0x1c041f886cb06a6 0x211c4bb8849128e)) (q (w 0x14ec39183c90ce2 0x26a41e283030132 0x91411d867110a2 0xeac1fe40438086) (w 0xeae1ea856c8133 0x1882380ccbf0ce1 0x111423947238aba 0x1dce2e486ba8edf))) (q (q (w 0x142c29d83f10d95 0x17640ff86a28f67 0x209658686a28f93 0x10a586c2891911) (w 0xb82021c3c509be 0x17a40c743c5836e 0x30ec63c81249893 0x2b1a62ac73900c2)) (q (w 0x10c47d4ac780c2 0x317e00f81d08087 0x116a63cc0650de9 0x14da056c0c9015a) (w 0x21444d48c7f8a1e 0x8046514c818ce2 0x177464187b29913 0x206426684dd0eee)))) (q (q (q (w 0x251c379876b0f52 0x26a442389771092 0x1e941b7830110a2 0x1ec2641c67110a6) (w 0x32cc57b81a70eae 0x81c0e78cd11876 0x21244a38c8302d6 0x214c3b087a506de)) (q (w 0x1940ea47578ce2 0x3146394af782e2 0x1d5a639c76b0dea 0x13641ab84df06b6) (w 0x47a3abc0430606 0x2c344684c838e6e 0x32f44714c8d91c6 0x47a64ac8d11206))) (q (q (w 0x327e0618c978e02 0x323664680eb192a 0x74a64ac67303a5 0x3232651c735166e) (w 0x319c0ea4c8d89be 0x2ce40ea4c678ce2 0x1d5c6464cad824a 0x2c4c62587b2991b)) (q (w 0x240c1a088ff0daa 0x32be32587b29897 0x312a658c3411205 0x13743c788e3156a) (w 0x2b1c57b84df099a 0x1ce43b089771352 0x19bc429884710a2 0x131c0218303191a)))))) (q (q (q (q (q (w 0x6ec17047578eae 0x312e08882e08f1f 0x2ca40c988d10512 0x70c5bf8167039e) (w 0x16424b4c8d8ec2 0x2ca4468828905c2 0x37c08f80eb001e 0x323465bc0c301c2)) (q (w 0x1ce44d4853709fa 0x1114338885310a2 0xd646394c8d91c6 0x2dfc0b388931876) (w 0x13f465b87390386 0x1d844d48af70a6e 0xc6442988510e72 0x11143ff86710652))) (q (q (w 0xd6651188e3191a 0xb8463981111129 0xeea511c193044e 0x14040a2876d079a) (w 0x53439480a906b6 0x59c5bf80c3023e 0xfbc62a8a23039e 0x234c29e85370512)) (q (w 0x1d1459489a915ee 0x214c42887390ec2 0x19c418a83290632 0x70c1ac88e50ffe) (w 0x1ffa0a2c7570086 0x14043b4414d865a 0x288e0b3857286b3 0x201e1e383cb100d)))) (q (q (q (w 0x19c55a87cf0845 0x116c092843b00c2 0x14dc1f7880701a2 0x26944d48c190a7a) (w 0x214c42488510e72 0x1f3e3ab83030ce2 0x224a040c081012d 0x12c438a40979916)) (q (w 0x1d1450c8769066a 0x19c21187cd10a6 0x21244a389571706 0x26a429e853707de) (w 0x2e22258c67110a2 0x20238accc5078e 0x1f340828423032a 0x4fc376871b0e4a))) (q (q (w 0x74c02280a51432 0x1ce42588123024a 0x214c3b08af70e3e 0x14f45c1853707de) (w 0x251c4ab88511352 0x14dc28786711092 0x11633888511352 0xfbc21183590f99)) (q (w 0xb3c08c8c328103 0x15b42b98653038e 0x251c3c680810796 0x2bdc1f780670e2a) (w 0x9d465040818ec2 0x20447088dd10ee 0x1d845d1884900ce 0x32c433888530e72))))) (q (q (q (q (w 0x2e8c62388d08103 0x19c442987610e72 0x11428780811962 0x21444d4853d0a6e) (w 0x10c18181450ce2 0x2512021c7cf0eae 0x176a022c3c70796 0xf2c040c777103e)) (q (w 0x28643508501040e 0x182a09fc53d0a6e 0x10c47d41459056 0x9143b5404391ee) (w 0x6dc2d2423b8476 0x1e9459943038c1e 0x108e18a8a2686b3 0x2402258c32d14b5))) (q (q (w 0x17e424840438086 0x1c6e3b381d08e2b 0x165238fc6930785 0x1be41d381710e36) (w 0x66c2ae80ef01f2 0x27e43648c428e37 0x1c6a392c1230e5e 0x1c6e58983bb0f6e)) (q (w 0x1d5e13a815b0705 0x157462183f50b29 0x1eec1d347cd8336 0x27e462e87cd0b2a) (w 0x15743fe87f10e72 0x1ce456347cf8336 0xdfa40fc7fd0f9e 0x1a1c52d8945862a)))) (q (q (q (w 0x2e0e59788e29653 0xb9c5c181111281 0x11c41ee839c9713 0x2c06f8ba388de) (w 0x13e61e084f89867 0x2a8261dc6950d79 0x2e2647180431712 0xb9c57a839f031d)) (q (w 0x317659c81d098ab 0x324c63a8c191569 0x322e3438a5a98e7 0x280c2384c8d8a1e) (w 0x14043bb4a0388de 0x14045894c938a16 0x28242d44ca18a16 0x31740914a098c1a))) (q (q (w 0x111424d846e98bb 0x26ae4d585369963 0x2ce60e98b390245 0xb644a0819301d6) (w 0x28bc2384cb78512 0x44c00780e11606 0x2d3461985c11742 0xb9c14484450936)) (q (w 0x240c6008c1a9977 0x240c1a08c2c9837 0x234428784d91652 0x1b6c58388f5012e) (w 0x224a594c27505e2 0x30b61b28b5102b6 0x2ca25a8c15b16a1 0xbc436d8b87185a)))))))) (q (q (q (q (q (q (q (w 0x240c26b85369653 0xdfc51e83410fea 0x32dc07582390246 0x234428782f1161a) (w 0x1b6c58388f5012e 0x107429e47f585e2 0x3e438d87cf09aa 0x14dc28585010e4a)) (q (w 0x2d4443d84d9103e 0x2ca43fa83651126 0x2c1c47d88f511fa 0xbc436d867d0b66) (w 0x7e238dc0431712 0x2ef2136c26d04c6 0x28c43d8bed083e 0xb14218837906ee))) (q (q (w 0xe54018802b098e 0x3842388cb1145e 0x23fc481800f159e 0x111461986d10a5e) (w 0xeb41bbc2f10936 0x2d3424785c10766 0xbc40e184450936 0x3184287809686f3)) (q (w 0x1ce44d48c6b0a6e 0x135c350886510c6 0x23d44818687159e 0x24f429d409791fe) (w 0x1b441bc80968e4b 0xde638d80431712 0x2bd462a820b06fd 0x2e1a3e7c2f111a2)))) (q (q (q (w 0x311c3fe47f5985a 0x9ac43d841f0a7a 0x1fd426c837f0472 0x25c60f8b8b0f9e) (w 0xdac0e188ff11ea 0xde43e7c2f1160e 0xde638d80431712 0x43c3fac3b30925)) (q (w 0x224c2958377103f 0x111465d88d106ca 0xbc45a685c10936 0x1f3c36880970386) (w 0x10c5c4871b06f2 0x224c5a8887a8087 0xdde5a88882812f 0xdba1bccac506dd))) (q (q (w 0x8cc0de471b932e 0x116a3e7c5a70b46 0x269e29b8883934e 0x1892562cc15057d) (w 0x2ca62b78bd9038a 0x11340074b519066 0x14dc4ce86ca9713 0x1a1c5dec5fd133b)) (q (w 0x10e02188f6982b 0x2ca2616c0f5112d 0x1852594c55d0bfa 0xb9446c4c478806) (w 0xf7c1ce4c559166 0x32de65c853a98c3 0xb3a65cc049074d 0x1f7437a8c2b0342))))) (q (q (q (q (w 0xfb42c841a18ed6 0x32de65b8cbb87e2 0x14ea661c24b06dd 0x6a416c450d8a1a) (w 0xe3406a8460998f 0x33464c785369993 0xf0a66ac3270d45 0x33662778cd789d2)) (q (w 0x176a66dc9a910a1 0x137c4ad4cdd9032 0x284012807c99bf 0x1a1c4bf4025813e) (w 0x1a1c1a7409f8bfa 0x1b3c33f434f8bfa 0xb41f2807c99c3 0x83e04d80a1041e))) (q (q (w 0x151a1f2c6d71815 0x1b4c35d45478a82 0x3396278847499c7 0xe12673c5e10d75) (w 0x33a61c0833b04da 0x12025ddc04d1775 0x33ae29b87f112a6 0x6fa676c4df19a1)) (q (w 0x33be02c82330b42 0x19fa674c6d519d1 0x1b3433f4cf18da2 0x124420383b699e7) (w 0x33de226849319eb 0x33e631487f70a79 0x63a67dc98f14d5 0x33aa67ec0370af6)))) (q (q (q (w 0xe4267fca5b0c9a 0x1aaa680c6e90f52 0x7640c7495992b2 0x6142c04d038582) (w 0x16cc33e4d058bca 0x168c0c685a49a0f 0x342e2b085809a13 0x15fa686c5b90cf9)) (q (w 0x3a687c5af0ac2 0x344e0838d11821a 0x2dc268ac4450925 0x2fcc5954d178376) (w 0x1b346864d198512 0x15602a81be9a37 0x34762d785611a11 0x2c1a68fc5af0cf9))) (q (q (w 0x180c3654d218da2 0x349631c837e9a47 0x16421fbc3f707f9 0x188a1fec4851342) (w 0x26862fe8b6513a6 0x274e0ad826b06f9 0x2d3a693c13d02b1 0x2f025a7c95313f2)) (q (w 0x13c43614bc181ee 0x34ae0b08b429a53 0x15ba696c1131a29 0x10f46754d2f8aba) (w 0xcac644836e9a63 0x12a4257845a9913 0x34d607e84829a67 0x2732642cc850cd1)))))) (q (q (q (q (q (w 0x255442349cd85de 0x34e62b086649a6f 0x1e0269dc27f0549 0x34fe1528d3d9906) (w 0xd42374d41819e 0x308408f4d4388da 0x35164d284589843 0x2c7a6a3c0cf023d)) (q (w 0x141c5354b1f81a2 0x352e06889669a93 0x27a41524d4d8e72 0x354618a89809a9f) (w 0x354e369842f0aa9 0x11ca6aac2170315 0x33c4264d578afa 0x2b86570880c9ab3))) (q (q (w 0x20326adc4290aad 0x101c2494d5d8e0a 0x126c2484d5f8922 0x20ec3bc82a49ac3) (w 0x359617882be9ac7 0x11c26b3c49f17e9 0x2d4a6b4c46f07ba 0x16cc33d4d6b934a)) (q (w 0x35be2d7867a9adb 0x35c624780570921 0x35ce08783af0929 0x35d6222849b1ae1) (w 0x19ea6bbc10f092d 0x16026bcc49d0db2 0x340714d7b856a 0x15dc33d4d7d8012)))) (q (q (q (w 0xe726bfc97319ca 0x125a6c0c5e10bce 0xc2c35f4d83875e 0x196c6b84d85826e) (w 0x2f1e5e386c29b0f 0x160a61dc5e11875 0x147c4fe4d898ac2 0x362e36b83fa93fb)) (q (w 0xa926c6cd4f08b9 0x196c35d4d8f93ca 0xf5c1ed846d1b23 0x365610d85f69b27) (w 0x1a026cbc32d1709 0x1a1c59e4d998b6e 0x366e1288628967b 0x35626cec2f10cf9))) (q (q (w 0x18443204d5984fe 0x36861db848e9b3f 0x28626d1c44b0921 0x35542bf4da58666) (w 0x275a6aac65f0b06 0x131c3b94da78da6 0x1b3433e4da98ada 0x14b625a852c9b57)) (q (w 0x11b26d6c66305b5 0x6c416e4daf89e2 0x36ce2d98daa9b63 0x270210ac2150315) (w 0x4c418949c181a2 0x36d617282be8263 0x36de172818114cd 0xb3a6dcc46b0b05))))) (q (q (q (q (w 0xecc5c44dbb92e2 0x18525c4c4950922 0xa2c15e422f845e 0x9744e44dbd8302) (w 0x13645468a889393 0xf5425483ba951b 0xd7c1b187429b7f 0x370e24f867a9b83)) (q (w 0x84c6e2c0370315 0x19642c08dc78afe 0x1b342f089d70d76 0x372e2b088409b93) (w 0x373626b86871339 0x373e22480df0df5 0x27f250ac0b11429 0xa524fec4eb0896))) (q (q (w 0x78a157c0b5055e 0xa926e8c033004e 0xccc50f4dd39006 0x3dc5d74a1f8d0e) (w 0x17c42c24baf886e 0x372e2d88dca8be3 0x35226eac3ed0751 0x250c6ebc9530fe2)) (q (w 0x137c2584dd98a0e 0x376e07088688963 0x4926eec0d1192d 0x377e3368cbf997e) (w 0x79e0bf802703cd 0x2e4a6f0c0eb192d 0x17242b74b93836e 0x26de4db84809bc7)))) (q (q (q (w 0xb3a6f2c0670249 0x1af269bc66f1a6e 0x12026f3c4f30bea 0x3f42424a7194e2) (w 0x37ae0c28b2c9bd3 0x2d926f6c4110c29 0x141c3654def89fa 0x137c29e4df18d0e)) (q (w 0xbbc19c8dbc9be7 0x169420483b49b7b 0x20ec42c880e9beb 0xbb43404df78d0e) (w 0x27d618a89f49bf3 0x2b026fdc4671a1d 0x10042ac4ac18186 0xfb43268a3a8803))) (q (q (w 0x105429d4dfd8f66 0x12145cf89b69bff 0x380619282aa973f 0x2e6a701c4d71571) (w 0xdc1cd4e05885e 0x179c21586489c0f 0x2f1e2798bc69c13 0x382e222849917e9)) (q (w 0x358268cc2e71a31 0xb944b44d61888a 0x364e1ec8d9292d3 0x33da3f7c4ed0fdd) (w 0xb8c6024cf7801a 0x34ae36b8d2a9c1b 0x1ca27cc3bd09f1 0x3a2038c0710012))))))) (q (q (q (q (q (q (w 0x30ca039c0e70016 0xf2440340e78892 0x201e2dc8dc881d3 0x3332022c4e10089) (w 0x13541dd4c3382f6 0x15745364dc98992 0x31360668c4c94db 0x1b0c12d865b1aad)) (q (w 0x326c4674d578d7e 0x32166428a6c9937 0x383e3378a011091 0xc0405286211565) (w 0x73c15382a3044a 0x1e343b08705059e 0xa8a559c19b04fe 0x1c1455981cf03fe))) (q (q (w 0x2ace0cd827f0ec2 0x1bd2708c2291885 0xb3c0108621014a 0x251c4aa82a70ae2) (w 0x9fc3ad875913ca 0x18860cd816f0aba 0x9fc38289b11565 0x1a2421d87c69363)) (q (w 0x187465286f5071e 0x15bc42e801907a2 0x1044d8880d0ae2 0x206431081d1039e) (w 0x1f343b586f30f5e 0x38442ae819b0b2a 0x1886621816f04fe 0x110634884410f8d)))) (q (q (q (w 0x1a2c1c78c1d0f8d 0xf445898aff0f5a 0x1ba421c8c169033 0x206434884410f8e) (w 0xf4430e82010c42 0x26c440685710ade 0x1040e78c430f9a 0x15740cd859503a2)) (q (w 0x18763de883a8883 0x742348c175054d 0x19f23dec19d00c2 0x27a415547c785da) (w 0x131c18a845b0f9b 0x36aa40cc6bb0d7a 0xf7c3614ab38b7e 0x305e173867e95ff))) (q (q (w 0x310e4aa89531b75 0x1604708c3dd1c0d 0x10fc07884829c27 0x385e2df87c69c2b) (w 0x38661538d5d0ae1 0x25b608f896d1285 0x1b2c37a86050ed5 0xa9c32782830502)) (q (w 0x2d1a70dc5cf0ad6 0xe725a3c64f0caa 0x38766b480370af6 0x120270fc0fd0241) (w 0xd143614e218a0e 0x2946534e238bd2 0x1202052c1250246 0x336c29e4e2581e2))))) (q (q (q (q (w 0xe8c5264cdb8cd2 0x250c23f80f11c4f 0x40414282ce9c53 0x138457484588203) (w 0x5e2715c957134a 0x107c47f4e2d83fa 0x100620085529c5f 0x14ca718c2e905bd)) (q (w 0x348a257c4ab095e 0x12646d74d238c9a 0x38d64a387fa9c67 0x19bc42988490e0a) (w 0x316271cc0d71c6f 0x38ee31186290402 0x39a6dac2891b69 0x1d0a42bc0df10ae))) (q (q (w 0x15c42b783d10b9e 0x1a3428886ca9c7b 0x54e0ae81529c7f 0x390607b8519136d) (w 0x144e07b85130901 0x1d0a721c7bb0751 0x253a722c5110a2e 0x10a41e14e478502)) (q (w 0x17bc35d442d885a 0x197c2394e499086 0x14ec1e485369c97 0x393e366867a9c9b) (w 0x385a728c5bd1bf1 0x1d540d24e538d9a 0x92c3a14e558dea 0x259416e424b987a)))) (q (q (q (w 0x24540b788ae9caf 0x190e30b86429cb3 0x29b42b783d10bb9 0x7e272dc16f0aba) (w 0x1a5416e8e5d8352 0x17843734e5f8cba 0x5dc37a874a9cc3 0x1f743a881a29cc7)) (q (w 0x399e24e8ce09ccb 0x164a734c0fd12d9 0x27e41678e6b8ca6 0x214c423878d1cdb) (w 0x113408584909cdf 0x2bfe1ee8afe9ce3 0x29b2739c16f054d 0xa40f24e759016))) (q (q (w 0x197435d4e7783d2 0x2e241db84949cf3 0xa9400f8e629cf7 0xfbc3114e7d8546) (w 0x25dc30186cb1cff 0x3a064278833108e 0xd1a741c0f712d9 0x2bd2742c1f303ee)) (q (w 0xecc2d34e8785ca 0x13fc5894e898366 0x6a453c4e8b8a0a 0x29e617682df05b6) (w 0x376a4a7c325129d 0x3dc2404ddb85ca 0x269455f4e8d8a32 0x2afe42988490e0a)))))) (q (q (q (q (q (w 0xed2747c16f0cd2 0x3f464b404f809e 0x2c4c3db83a89d23 0x35de1d98d769d27) (w 0x10dc42489a5150d 0x2e1c0924e958cde 0x2c6e58d84209d2f 0x3a666ba84451b41)) (q (w 0x1d0a74dc5071b99 0x81c3104e9d8ba6 0x279413f82a306be 0x251c2b7875913f2) (w 0x18862ae816f0eb6 0x15616c805505b5 0x73a570cae10add 0x28c40ea4e9f8c42))) (q (q (w 0x3a8e0b085589d43 0x74a752c0fd1885 0x2dc09e4ea780ce 0x1be47214ea982aa) (w 0x3aae18a8a8e9c87 0x37162c08dc50afd 0x2932756c43f0f85 0x11147194eaf87de)) (q (w 0x13c42228d429c67 0x3ace2638a749d63 0x15ba75ac28905b1 0x1d0a75bc203040e) (w 0x5bc74f4eb98452 0xa0c6134e9f8336 0x135c56e4ebb8502 0x3afe07582e09d7b)))) (q (q (q (w 0x1d0a760c059076d 0x1d9c5ec4ec38c02 0x1cbc08f476794ee 0x1d52763cb4f1d8b) (w 0x59c1554ec98dea 0x3b36199883e9d97 0x204c69781c50b25 0x20245a84813928e)) (q (w 0x216442f886113f2 0xdb43124b518aba 0x27e44ab882d101e 0x1a1c2fe85cb1022) (w 0x26ae4d5836e9d9f 0x3b462e785cd0e85 0x2e52524ca4916c9 0x5bc1514ed39d9e))) (q (q (w 0x3b5e21a845a9dab 0x62a76cc053076d 0xc541524edb8066 0x37a276fc3831dbb) (w 0x255c50f4de98a0e 0x2582770c6691092 0x3b9607c8ee381de 0x3b9e28586070d95)) (q (w 0x752774c0650dd5 0x15c2775c16b048a 0x2f92776c171071a 0x2c4a0cec19d074a) (w 0x30ac08f4eef8a2e 0x383e06b8e0e9de3 0x3a62e680e90c55 0x3bce1f68d2308fd))))) (q (q (q (q (w 0x1ca277ac19305b1 0x180c3144ef7815a 0x31e40924ef987de 0x3bee11381d298f3) (w 0x1a824e8c41b13a1 0x1be277ec6890952 0x1d0a77fc0f101f6 0x15c1da4f0183fe)) (q (w 0x3c163438b649e07 0xe12783cc350a75 0x35344294f0985d2 0xfc3994d4d8ce2) (w 0x2122399c0fd0082 0x3bba6b5c6711ad6 0x3c407d8019156a 0x3c2e390874e9ddf))) (q (q (w 0x188a786ccc300d1 0x255c2e886a10792 0xf2642788331092 0x1daa785cf0b0349) (w 0x38aa787c35b06a6 0x5a440d4e2b886e 0x64c2cb4f118556 0x2d9432585929e27)) (q (w 0x31ec29d4f158bfa 0x89c11485929e2f 0x3c6e015839a9e33 0x5bc2ae89b103a1) (w 0x3c76263853c9363 0xea478fc3f50c51 0x3ec37687b51baa 0x10dc4a1847f01e2)))) (q (q (q (w 0x18407d81209e43 0x10402481d29e47 0x13443b44f258752 0x10dc23f8f250f6a) (w 0x3bfc79284829e4f 0x3c963b483bb0f6a 0x11fc79383ed1e3d 0x3be47924f1f886e)) (q (w 0xf3c1288f1f1a66 0x3c9621b845b08ba 0x1ffc793c3291e1d 0x3cae07b8c969e53) (w 0x3c3a5e9c32d17a5 0xe942414f2d8dea 0x1162797ceff0df2 0x20ea1d5c38b0756))) (q (q (w 0xe8c1fc4f31895a 0x3bfc1dd83f99c52 0x15740ce84d1192e 0xf3c42389f912a6) (w 0x10dc22e838d08b6 0x3cce3378849134a 0x11fc79ac3f5135d 0xfe45894f378a2e)) (q (w 0x27e44a98437156a 0x3ce61f98f3487f3 0x2e1c217815d0ab1 0x131c4818cbf0da6) (w 0x21244d2843708b6 0x11dc25187d711f2 0x3cac44984530cce 0x3c9447f47d78cde)))))))))) (q (q (q (w 0x214c3b08f330fae 0x213c419884712a6 0x269421b845d071a 0x2c9a3ebc66f1092) (w 0x19bc42489a5086e 0xfe23ebc7d71e4b 0x134464b80f101f6 0x116c22e83cf108e)) (q (w 0x19bc42489a5086e 0x1f5c4554f338aba 0xfb42648b128faf 0x14ec23f8e4d0a6e) (w 0x3443eb44c9886e 0x3cee2ec86a28faf 0x3a4c0cd81011499 0x34cc1e7838d0e66))) (q (w 0x1e3422d845d1c3e 0x21244d288530e72 0x250c21b8d3507e6 0x19bc423895301fa) (w 0x1e7b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(18,62871669684270893737582734),(33,1026920227353051177),(34,14021056788617746849869),(39,117661570228361),(42,8486331036855090659496),(56,11275468937),(57,14228553877),(64,33853944789827131569438764),(71,113260906021007),(75,9445602261634589638672),(76,68628007620304712102776319223770759174),(79,4612194984565821636688),(82,10330555025432120459270),(83,1153060607593250995),(86,1531274456545288211),(87,130869245464505973024653331),(96,75868175800576053846638739),(115,1026939476591943827),(116,126044094007425630628061232),(128,1396163716931960851),(152,9224218816401005338771),(159,63145469517485875874379903688447328334),(160,200664764760108),(162,15053047628335000698926),(166,68727597441072),(169,68010268423848631332905102),(198,1121523314164293729),(206,13208332683068834127879),(208,6287802010311564371225781291073540),(230,9187442420738211446838),(236,828761849185280148),(237,226507784724567),(243,70124486754712069675851909),(248,220455974060076),(263,66800826099900788803485832),(266,810740302977540228),(279,131957436039345),(285,1819489987478298665),(293,2271852729299684337512623165022254),(301,77380587498732848476881044),(309,106115355779217),(310,132504104681649),(323,14905230450026009223186),(333,77380439978837199902269574),(336,27807507699143586621849612),(342,1387155418031472676),(343,837771247731761301),(385,8892375605650314944687),(388,229256563884124),(392,124258908332187),(397,1711436584052072507),(411,1711436585461653596),(420,138551351550132),(422,138551150149807),(423,4612194984565821653040),(428,238052656554032),(443,633894216007104708911106392080),(444,4612172457769041362992),(463,1121499673590669445),(469,107606942186589563183054925),(477,224306412503116),(482,1040432131183337622),(484,13909408048608216727629),(498,9335065917328413073568),(507,8377581055865370199753447348756550),(508,68623484613248909801704885666952822788),(509,9445872513898734166197),(510,33249260510085932839911446),(512,9445746396616225054880),(529,208919893876828),(534,123709689569425),(544,59488956659663841706005026728650768388),(545,14351972260597132320786),(554,307042983687456031321362907180),(559,27808430166961558508437516),(561,136903762026582),(599,1585320401255948368),(600,563017030140936257),(612,119696644189960585003851861),(636,138553499295951),(641,1585320401255964703),(646,1585320400517718047),(649,1540281106178916383),(662,1008928926910234782),(668,1724931989905834064),(675,9335178524913900683425),(687,213861857525859),(691,124826092371712337643085874),(719,235851754471511),(760,8449626711987856973988),(764,118209782145156),(772,4095641104608263618604),(781,1265562078530912276),(782,124836643967869845626306610),(784,10957829906074121445417),(801,596758434119235748101247860910),(811,1927607717301207090),(825,2433145),(840,11363649242107861958661),(851,1711436585126035516),(852,12581242475300793319484),(856,819741999438938135),(880,193520556703775),(884,213856219611140),(885,153935184723973),(886,216055242866692),(887,141304224751680),(888,136903760986196),(889,213858904293420),(890,222652312633348),(891,3318039),(892,224851335888900),(893,7748447747163028619411),(894,15385147558008749203476),(895,1067458677488173236),(896,2302073),(897,1860016886029533206),(898,3547445),(899,1711436584052031539),(900,18790916104),(902,3252489),(903,3318025),(904,3350793),(906,8191327264458147291268),(907,3318029),(908,1572895),(909,209461327659056),(910,3318031),(911,139105066926284),(912,216057927548972),(913,1612345298225651719),(914,154487894032464),(915,3252503),(916,25993897505195122300600324),(917,3514653),(918,3350807),(921,12618969110134265028615),(923,3514649),(924,3547417),(927,3416349),(929,3320765255823988736044),(930,3547421),(932,3252517),(934,3350821),(936,3252519),(937,3285287),(939,9445818439364976566417),(942,102770058244436240212721684),(943,1396146124611698710),(944,3547433),(945,10920720212157964410888),(946,213861052039244),(947,33249260523574189116170278),(948,216060075294796),(949,222105241501740),(950,224854020571180),(951,990910129817288852),(953,1153060609606778989),(954,220458121805900),(955,222657145061452),(957,3579091736498750930966),(958,11400650838089163833364),(961,125350030385157),(962,10603913239),(966,3547447),(967,1040432131183132807),(971,3350847),(972,869295344739147911),(978,3547457),(979,3187015),(981,77380587498735597255950484),(982,3252549),(983,3318085),(985,1720568579890094159),(987,3252551),(988,3318087),(990,1333122117302255623),(991,222108194734179),(992,238718270457413640),(993,1878068121400131634),(994,1896082519909613618),(995,1153058409375260841),(996,14020088513049668231213),(998,1535760461839237140),(999,70126220951332925597876358),(1000,3318097),(1001,1040432681274671254),(1003,6198650999852497543233),(1004,1294391),(1006,217707194990636),(1008,8560320698775009263749),(1010,3449175),(1012,3514711),(1014,192970331111500),(1015,9445872508950864920789),(1018,8523368657784918950023),(1019,3023201),(1020,963862685744357416),(1021,107605761626495690282967060),(1023,66524816048176),(1024,15385039458423552778281),(1025,1955584580685928644612),(1027,76473745654667421699965096),(1028,3449189),(1029,3481957),(1031,14020088513050473963580),(1033,8539926918379562255679575762018345),(1034,3481959),(1036,5192923331761277002917761473871892),(1037,762589200042650530363560067078),(1039,8523368657784919023751),(1041,68915560935102388437680265),(1042,114861087508179586625601596),(1044,4612194980714980483113),(1048,4612194981816907989030),(1049,3481969),(1050,1121523316177961144),(1053,1860053722890649650),(1054,11843372695856515293204),(1055,4612194980714644938793),(1056,8560329705973257527465),(1057,77380587633869427754893516),(1058,633901773527669425848832401556),(1061,563017031751532604),(1062,544968543817842708),(1066,544968543952085012),(1067,7969952807730374058131),(1069,101167351906355),(1070,7220787912409933663545093641322532),(1075,92366560567345),(1076,6789217068525546537093),(1084,8855301925678172479529),(1089,1589821251701587988),(1180,12618036870511105556559),(1181,2892073),(1182,2892057),(1183,4612122919273994035222),(1184,101167352160406),(1185,1540282755446382614),(1186,1153027619828400189),(1187,3416421),(1188,1265563178176659478),(1189,423386198426435592),(1190,626453277144609765429198618758),(1191,1387155418836803634),(1192,1387155418501275701),(1193,3383639),(1194,3383607),(1195,3416445),(1196,4612172460519632535612),(1197,4612235516962065334364),(1198,4612235513113774637133),(1199,1126024165952250003),(1200,2140070034720277184516),(1201,131401304367238),(1202,1071984270166614182),(1203,153937466810388),(1204,824258248953725061),(1205,102265185853589),(1206,423386199433068564),(1207,1265563178176757782),(1208,1540282755446104086),(1209,77380587570808037050065044),(1210,1531292598621872148),(1211,3383679),(1212,3137917),(1213,153937332322312),(1214,3121521),(1215,37783433377478385121067088),(1216,169328817643570),(1217,169330361245749),(1218,1157562001754161216),(1219,9297884160865784561694),(1220,1612349146651205702),(1221,3137657),(1222,2629753),(1223,2891897),(1224,3468402264857574031380),(1225,9150310206077084893214),(1226,2531613),(1227,3121473),(1228,1441187618913329169),(1229,1396198901304148006),(1230,549499634189058140),(1231,3449141),(1232,4501514520123564343376),(1233,227057339318366),(1234,3416405),(1235,3579091739247865643028),(1236,3514721),(1237,3579091739246523285552),(1238,169878909059120),(1239,210015110414430),(1240,8783169812913612761501533166968870),(1241,3449173),(1242,1535756613347213332),(1243,14094852763866106617878),(1244,77380144799411771899838671),(1245,3407993),(1246,544965795038658580),(1247,2793593),(1248,66526292648004),(1249,1139514072368562330),(1250,4612194981816908087334),(1251,837769048171552933),(1252,106115355779241),(1253,544965795038437381),(1254,77380144655277889508679840),(1255,1387138925356941332),(1256,7464798320405253933127126395494448),(1257,7121289991448763293841),(1258,3023207),(1259,9445872508951536042172),(1260,140751985377400),(1261,959370087072440467),(1262,959366236432547972),(1263,828762948092813447),(1264,1914089222039158820),(1265,9445872497403912134830),(1266,3416373),(1267,9445872508950931939516),(1268,2793781),(1269,25692699239112873404039188),(1270,30528992889958886600376340),(1271,828762948495548566),(1272,3514709),(1273,1153058409375244457),(1274,1153060607592603709),(1275,544986138285875220),(1276,3383655),(1277,950360688727212182),(1278,1139534415481462938),(1279,77380587521269540660576461),(1280,15384967400829514850324),(1281,8043753310768959438996),(1282,77379554463061318557016224),(1283,1491102),(1284,8892375605649039736918),(1285,21542125576),(1286,1572919),(1287,68725181423666),(1288,138555311235258),(1289,3121461),(1290,8191075032088595030158),(1291,68725986746421),(1292,68727597662268),(1293,1391681012522254396),(1294,37783433282875301464145940),(1295,208915598680117),(1296,117110136283270),(1297,1603372184301772868),(1298,34155880939183128199897108),(1299,208915598639164),(1300,175933739245628),(1301,208915598770236),(1302,138555311251642),(1303,108312969494662),(1304,2531625),(1305,139103053717710),(1306,563017030140936245),(1307,1017933926403367090),(1308,563003283292438564),(1309,1540284404713799750),(1310,3449113),(1311,1387154318989631508),(1312,83023128215684),(1313,33854018585810625662386222),(1314,33854018585810625662386241),(1315,3137879),(1316,36876406926329292692013126),(1317,1013431976379195542),(1318,3320765255821304053764),(1319,76171182117838041390874820),(1320,623994324093810174514053849224),(1321,139100905971886),(1322,1661854653530554376),(1323,68725987065909),(1324,14020088513050473963612),(1325,4612235510914550038588),(1326,4612235510914415722556),(1327,75867068878839691840135316),(1328,623994323909329235074650570885),(1329,1387141674270367780),(1330,3689754181594427990020),(1331,828762948898160788),(1332,14020088513050473570349),(1333,193520556818517),(1334,13134545706772720951337),(1335,1126024165750956215),(1336,28412966863738020437475350),(1337,92370050818182),(1338,193520556802135),(1339,10920927384338698674214),(1340,1121496924073304214),(1341,188572754493532),(1342,106115557138606),(1343,138551351550127),(1344,208915598770268),(1345,1531278304836354068),(1346,1139534965237235890),(1347,1531274456545771573),(1348,1531277205324841013),(1349,13134568224770857803817),(1350,436900846606368821),(1351,1711436585461653564),(1352,2793753),(1353,2531609),(1354,1153058409375523029),(1355,3121433),(1356,4612235516959917514800),(1357,1153058409375260853),(1358,8560320698774472663204),(1359,563017030140616757),(1360,1491009),(1361,1573046),(1362,193522435891294),(1363,226507784724574),(1364,1391671665264181284),(1365,1585329197751713809),(1366,3137895),(1367,4706086072895540145821421006397460),(1368,114860497212360430753120276),(1369,1139547611097137321),(1370,218254266122244),(1371,1387212594783641653),(1372,4612100396326377136148),(1373,9445602263833815408807),(1374,1531274456545517588),(1375,13909259409475521249300),(1376,990910679572062229),(1377,9445602263833211363488),(1378,846777897163571333),(1379,153935319212039),(1380,633901471333153050184327233708),(1381,138555311210669),(1382,119311374647393),(1383,131956697178221),(1384,1657454962584436784),(1385,153934379532305),(1386,117658348167263),(1387,116562259910788),(1388,1017933926738911410),(1389,8338896708499991388338),(1390,563000536660975669),(1391,810716658913681473),(1392,32644723813277031559643172),(1393,100066832949288),(1394,1711436584052219964),(1395,136901614182452),(1396,14020088513049064480837),(1397,127005875298344),(1398,828762948428464278),(1399,175934544551984),(1400,869298094524858417),(1401,127004800630824),(1402,846777897297813668),(1403,1333121018260430853),(1404,1040433780048076967),(1405,125347882672165),(1406,1387155418165714980),(1407,1153060606586691772),(1408,130306356584580),(1409,1121496924677243028),(1410,141303956250688),(1411,1153058408234655928),(1412,37783433354950489835978772),(1413,114860497212369227316109332),(1414,106115154485398),(1415,851279296895164548),(1416,89464680070542517336350758),(1417,217709342736460),(1418,292766964349321236),(1419,1265558230038773780),(1420,12886392990),(1421,3542180230654153293840),(1422,972895731307806868),(1423,186923486978116),(1424,105565331374134),(1425,79172421296209),(1426,1121499673590669476),(1427,1531277205324840980),(1428,911232080909486138256526188585),(1429,136901480063126),(1430,9335097462319832473764),(1431,1294401),(1432,8412224240107133411348),(1433,175930249584688),(1434,7121289990348714795153),(1435,3481897),(1436,216195324652470280),(1437,391859901523484692),(1438,8389304373),(1439,414377900465373204),(1440,117660629778487),(1441,9445872482560236585105),(1442,193528878342238),(1443,4612100396326377119764),(1444,68725315903541),(1445,18791702550),(1446,1121523864994226360),(1447,15237506057473788264470),(1448,115154353777909426801123369),(1449,186925366042709),(1450,5192923331761166971029948466634930),(1451,116558367203460),(1452,1153058408905760952),(1453,9445872477612233072813),(1454,188567720722440),(1455,4612235504316674703380),(1456,68725315903548),(1457,62870636662092569238446216),(1458,1720442135448969310),(1459,1531292598487629844),(1460,1535784104359411750),(1461,1153058408905744568),(1462,1121528813937500344),(1463,1121528813870391480),(1464,1121523316177813670),(1465,117658348609669),(1466,1121520016703365304),(1467,1607853794636169276),(1468,8302007728900404797638),(1469,1013430327178879174),(1470,972895730301067411),(1471,74960485212607560323203220),(1472,15385147566807594008612),(1473,1573022),(1474,68725181661244),(1475,9664012297),(1476,8523395679932774531204),(1477,8412562077158187901096),(1478,77380144799411771631329440),(1479,896317493198864519),(1480,131957435981998),(1481,8781695141208258961583),(1482,1612350795918647366),(1483,1657386792527913008),(1484,1612356293946564678),(1485,77379554463065167451390111),(1486,77380144799408473029337248),(1487,945889561695021247652740915222),(1488,4726373431238916359465472586301590),(1489,8412688192243149996164),(1490,9445854494553160745144),(1491,9445602261634188107936),(1492,101167352135703),(1493,1130506872912519316),(1494,1040432681274720431),(1495,544987237797503007),(1496,68727597604924),(1497,544987237797502998),(1498,9445872513900143747260),(1499,1080990368634101844),(1500,1035945576267300947),(1501,1044962122310688903),(1502,4501514517374382620764),(1503,5213094309532466471032427897823368),(1504,66526292647967),(1505,1022420481855627428),(1506,1022418282630906004),(1507,77380587521266241387331744),(1508,130303671771268),(1509,1153027619828269117),(1510,1085473625753428145),(1511,8523224525002509566087),(1512,1873557925038669862),(1513,1711436586065502273),(1514,8449437547608159715461),(1515,1076461478293684399),(1516,1612349146651205670),(1517,3375225),(1518,101167351906343),(1519,1080943079768596521),(1520,1017928977191755954),(1521,77378373727311667563593878),(1522,1612345298226036774),(1523,8855301943827497287845),(1524,1121520016770474168),(1525,8855391997672062066729),(1526,131951059410985),(1527,9445746381770670342303),(1528,116558232961159),(1529,828762948696727687),(1530,9335065929974743187604),(1531,139101174472878),(1532,1531292598487629877),(1533,1071984270167023814),(1534,77380587633865579531305157),(1535,1135007166018068534),(1536,16911966269),(1537,37783101318059662709923844),(1538,9445818439364708311200),(1539,1130533264211607716),(1540,77380587570812985120686244),(1541,9445872482560236757152),(1542,9445872497403912110252),(1543,125355601207437),(1544,1121520016770474165),(1545,990909030103941189),(1546,4612194981816639930460),(1547,1153058408301519029),(1548,153937332477957),(1549,9297667975439354175529),(1550,3136320334185749331972),(1551,139100905971776),(1552,414377899525849108),(1553,1080994217999302821),(1554,208915598639163),(1555,31131979875570177766735876),(1556,633901773084911518939671339176),(1557,218256749289476),(1558,963857187447693335),(1559,13208377720165559099433),(1560,72544072590566583067590822),(1561,9334921796642577686697),(1562,1837530776884428881),(1563,8117540287063797440645),(1564,34155733477832071730741252),(1565,9445872508951535780027),(1566,4132476041012858945552),(1567,1130522268155822230),(1568,18790547461),(1569,15237433991081509568534),(1570,116561454211218),(1571,131957436063918),(1572,76473450488747290592059524),(1573,968374537145335967),(1574,27179261958),(1575,1441214007528095785),(1576,7121280982050014674960),(1577,11437229051169969717255),(1578,8412548563055132721192),(1579,11732683208821437743134),(1580,37480722248671019093557292),(1581,1531274456948449300),(1582,184668477859217416),(1583,10920657160112907026437),(1584,130307430326404),(1585,968375087236792479),(1586,968380035039142047),(1587,544961945942654984),(1588,23623114843),(1589,193520556793941),(1590,1153060605445120093),(1591,15089990630236576137246),(1592,126035018155287723565793317),(1593,1788082989398564895),(1594,153937332396051),(1595,869298094457921700),(1596,14943123730141731241990),(1597,1837662169597747281),(1598,108313439215748),(1599,193520556802079),(1600,66526963793951),(1601,28789882900),(1602,4464575992129231691817),(1603,7121289989799294664864),(1604,14020966716625669070893),(1605,563003286044246076),(1606,563003285909766175),(1607,1585329197751697485),(1608,1585329197751640141),(1609,222657614962764),(1610,544961945942671368),(1611,8120352788),(1612,167679415926828),(1613,7932964725840985636894),(1614,33852284393686771224117264),(1615,10000211990),(1616,217709812637772),(1617,1265537886321950728),(1618,13429788193594314162225),(1619,3099395315889445421062),(1620,3320765255824458498092),(1621,869298094457921684),(1622,216195324518236168),(1623,1720568578346590287),(1624,1121517267924459668),(1625,544994935452770340),(1626,841829755485587614731245502468),(1627,13209454080476299665487),(1628,1468220762757849127),(1629,1612345298024800335),(1630,1139516820879220884),(1631,25300205576),(1632,8120352776),(1633,1441187618913361937),(1634,1459212464192790532),(1635,828762948696924329),(1636,1531279404817883141),(1637,1603340847884836932),(1638,1139516820879220900),(1639,9482446177196128600118),(1640,66526963810396),(1641,3320765255821505380356),(1642,14020088513050138124341),(1643,1013431426489106636),(1644,123709890928846),(1645,66526963794000),(1646,14315177864286972772396),(1647,563017030879158366),(1648,1139547610023657656),(1649,9335178533710866424028),(1650,9335065929974743072916),(1651,9445872513900143747292),(1652,1139543209829400736),(1653,3579091739247999860758),(1654,68727597703262),(1655,131404995559591),(1656,1139547609419489464),(1657,1139547611097399480),(1658,69521204589670402033369222),(1659,1035946675980648595),(1660,4169459609949858037808),(1661,66526963810389),(1662,1049447026616762533),(1663,37782510954696409709248534),(1664,3689691126247949647876),(1665,68915560935102388437680260),(1666,8892375604550803300525),(1667,1153058409979633848),(1668,9187550532977523703905),(1669,1062977070912282788),(1670,1153058409979617464),(1671,1121526065091354820),(1672,824246153117843588),(1673,100615985488004),(1674,972895731307823254),(1675,9187519006128649724039),(1676,136901480063111),(1677,1139547611097505976),(1678,1121527164602982497),(1679,1153058409308528824),(1680,9335174015816044126392),(1681,1720437186371412047),(1682,77380144853461012930068664),(1683,67103426606785008493543566),(1684,9445872506202488479932),(1685,1139534413736378513),(1686,7969961830873688367239),(1687,1603340847884836900),(1688,3579091739248268337174),(1689,1531276106215890964),(1690,1540278906820018231),(1691,544965794837348374),(1692,1126026915805282482),(1693,1387141674270367764),(1694,20736819220),(1695,270245118055989268),(1696,32988906012694),(1697,990910679573217413),(1698,1878051627853299780),(1699,18790916118),(1700,193520556761173),(1701,153937467056183),(1702,66526292647991),(1703,1535760461839351828),(1704,169337474687026),(1705,76473450434700800018350225),(1706,70126147096801536703266948),(1707,633901773121805020831254225044),(1708,66524480462901),(1709,77379554490087314904318097),(1710,2924853),(1711,972895731106570390),(1712,1121518367436087446),(1713,36875853429412795251048468),(1714,9187347846801680384148),(1715,9335174021313602404500),(1716,972894631594926228),(1717,68727597621333),(1718,1153058409979633880),(1719,1153058409308528856),(1720,999917878962176135),(1721,8191327264457945768071),(1722,1121518367436087431),(1723,8523395679382683246727),(1724,1121528813937500375),(1725,71335183677961894706487477),(1726,12080816263),(1727,5192923331458787924176897320853652),(1728,1139543212782297220),(1729,8191322758109539254407),(1730,77380587633858427940462738),(1731,1130525566757953671),(1732,1044962122512498852),(1733,9335178524913699397813),(1734,25692699239116721896177684),(1735,1878034033519509524),(1736,1153060608667254995),(1737,9445872495206566863053),(1738,1135039063399170237),(1739,68725181661249),(1740,1121523315305283753),(1741,13577312605486631624745),(1742,1153058409375342773),(1743,77380144848956864486310063),(1744,69521425955105635693084806),(1745,999919528296767638),(1746,68727597662261),(1747,9335137994716412084412),(1748,881490688558824548731148017732),(1749,1139547611097530552),(1750,116010826260630),(1751,9335065929974743187652),(1752,8523224525002509721750),(1753,1139547611097522360),(1754,846777347407683732),(1755,1031424932129874068),(1756,70126147164367078200475797),(1757,103374594981762691779313686),(1758,1031430430090764457),(1759,1837528577726980174),(1760,405366852517552172),(1761,1153058409375604949),(1762,71335183677961894102401192),(1763,584377824689863841435209760933),(1764,1837521980522930254),(1765,1040457421293019305),(1766,563010433071169621),(1767,959366236768223379),(1768,6789194545579406041221),(1769,762589200042650530362150666244),(1770,1468229559052197894),(1771,188572754436181),(1772,53332153114646),(1773,7859137233649826865285),(1774,8120868886),(1775,8120336392),(1776,10134429716),(1777,1603411766250586148),(1778,153934379515921),(1779,5192923331761425220963724221186220),(1780,1540284404713701431),(1781,9335097462319832539309),(1782,131957435777167),(1783,1720497661390233703),(1784,1720443784515035223),(1785,193522435891280),(1786,70126220951341722831732870),(1787,37783101282035264005832754),(1788,1121523865061089449),(1789,75264340174670879870623957),(1790,115465403821309382422569039),(1791,193528073035870),(1792,1387144422915080212),(1793,4612122914324513988628),(1794,633898146196754211053176610961),(1795,116561924366501),(1796,77380587593332632860598448),(1797,1139534415213011092),(1798,9445818439364641202336),(1799,544982288719904821),(1800,121510263562405),(1801,71335183677961896854192325),(1802,188022327394323),(1803,1153058409979240617),(1804,30528992813381748808515604),(1805,520002634225213878103191411466286770733060),(1806,70427898945374174525563028),(1807,1261055728110698504),(1808,1540284404713799702),(1809,9445872508950931742893),(1810,1540282755446358035),(1811,255042852133805447216663412740),(1812,56826586140754261115400559110198968324),(1813,15385147574503235821645),(1814,10773348927599706152964),(1815,131947905556497),(1816,869295344739205270),(1817,1139534415213011140),(1818,126041880375618785197236244),(1819,4464598510126361813012),(1820,4464598510128509394985),(1821,7464233777429770628539699872514124),(1822,7220817623877866079342033702862884),(1823,210014103625815),(1824,1720563081526566943),(1825,3763487110841554223108),(1826,3505273228957730586668),(1827,1387155418501308469),(1828,77380587633869427217891501),(1829,1022438075987951764),(1830,193520556818509),(1831,1139547611097530584),(1832,1121522215793647785),(1833,1139547611097129129),(1834,30829305680793252013326340),(1835,71939646596753318401589398),(1836,8412679160296561352741),(1837,7383678546518012167724833513504809),(1838,837770147548962983),(1839,76473819184913245789298838),(1840,77682819079764236593529024),(1841,30224768984008543076139012),(1842,17531416839961858464342022),(1843,1139547610023649464),(1844,423386199433338900),(1845,1612349146650796070),(1846,124833028351988749761298454),(1847,13909340484164552802326),(1848,999917878961954963),(1849,11363649242107862130708),(1850,15680196388944639074345),(1851,8560118009301034123397),(1852,1153060608667254963),(1853,67103352950438941372235908),(1854,6247229764068414440926157362839558),(1855,13577312605488510918735),(1856,1697924137312157775),(1857,423386199433142292),(1858,105565801316527),(1859,846777347407683748),(1860,8560329705974398263431),(1861,1783478785128718412),(1862,188022327492639),(1863,36573732700023320383660052),(1864,66526292402196),(1865,3763541157889266212870),(1866,544986138285875253),(1867,153941291900948),(1868,75264118773202451481403598),(1869,563010433071112277),(1870,309519165997544756920166334510),(1871,3800484172986658979881),(1872,1391638675888308232),(1873,77379554481080115716956305),(1874,1860038328989442086),(1875,1333091880732508177),(1876,67103426606785558853378190),(1877,1711471770639147109),(1878,15385134050510213890067),(1879,28715308994614063085436932),(1880,9335065929974877429893),(1881,193528878342231),(1882,101167352160422),(1883,1603336999258267693),(1884,4095582551216038035500),(1885,31131795439656287464644612),(1886,563003285440045109),(1887,100617260679191),(1888,126457663250599),(1889,279808000370424894123485380652),(1890,27649032212),(1891,4058747614811174125588),(1892,162179173105668),(1893,1387199398966370324),(1894,563012082606710825),(1895,13245325257006199382081),(1896,34156176249234388490338350),(1897,4612194981816908169281),(1898,11363649245956354228265),(1899,1531339877957410836),(1900,126457663250575),(1901,810742502202318997),(1902,1387212592636117012),(1903,762648442573485519555833249812),(1904,68727597703221),(1905,2140070034720612728836),(1906,261239017910231044),(1907,1720442134777831503),(1908,153935184994309),(1909,10920927390935567114248),(1910,13134536697925339521029),(1911,28715309021635664272351241),(1912,1788082987385126916),(1913,115465033855101944296251471),(1914,101167352135719),(1915,6896247072203837765530578852036612),(1916,1657386791655301168),(1917,1333091881135185928),(1918,1711436585126060123),(1919,224855966539780),(1920,27203708975711765798461486),(1921,117661570228375),(1922,1720443784716410974),(1923,15054128493344745832538),(1924,9445602261084499419296),(1925,30829748429675369062522886),(1926,6491024725156535597158810452541444),(1927,27112513580),(1928,93089501958331363368271878),(1929,1612380483202375750),(1930,14094924823110016024614),(1931,1837662169597747294),(1932,196819494387759),(1933,116561924366473),(1934,193528878342224),(1935,4103802671991310510755871197293809922711355433),(1936,7464773519286603879411129841483780),(1937,1261055727171174407),(1938,544988887064944660),(1939,27112513597),(1940,222109469515824),(1941,66526292205588),(1942,292758166242902020),(1943,123625283092460846325055492),(1944,15237452008780970213426),(1945,36573806527533113527140356),(1946,1720443783441145927),(1947,14094852772111974023247),(1948,210015110160455),(1949,14020088513049668321325),(1950,36573732677505322381025300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ec143c305050d 0x3c414b845b095a 0x26942ae88471766 0x34421b866f1092) (w 0x3bb41d586f507f2 0x269442384370aba 0x3c43378849128e 0x23ba79fcbb301f6)) (q (w 0x294c79086bf0da6 0x23a41b48221044a 0x211c4a9884f1066 0x362c58688d69e43) (w 0x268c342868f1e42 0x3dc07587d709b2 0x1bb43c8845b098e 0x11741c68e4307ea))) (q (q (w 0x3c407d8849134a 0x10dc23f8f3f1766 0x268e337884712a6 0x3c864708b0d11e5) (w 0x390c1fa89a3135e 0x26943eb845d071a 0x10dc23f89771092 0x3ac337884712a6)) (q (w 0x3cfc5d980fb01e2 0x75411181a69347 0x3444d14f3f83a2 0x333401980e49347) (w 0x3c464b4f41997a 0x268c69983f91e87 0x3bb442389f9033a 0x26944a3855d0756)))) (q (q (q (w 0x3d1621b866f1092 0xfe27a3c06703a9 0xeac7a280c90a22 0x10dc2ae819d1dda) (w 0x27e44248947134a 0xfe64d1866f108e 0x141464b8eff1b91 0x21244d2843708b6)) (q (w 0x1840904dc98cde 0x3d2677f86f91e8b 0x1ed424180050751 0xeec3b48eff1e92) (w 0x214c39c85171e93 0xf3c699884712a6 0x269421b845b08ba 0x11741c6866f1092))) (q (q (w 0x19bc42489a5086e 0x120c02481d09e97 0x3d2a7a6c0fb00c2 0xfe64d183f901a2) (w 0xfe61fc80d11e79 0x22a45d980eb1619 0x268e1fc88a70fae 0x3cf61a086d71851)) (q (w 0x22c479e8975116d 0x1174263838d1b92 0x26942b2843708b6 0x229c171866f1092) (w 0x268c3eb83f91152 0x214c39c8d4b01a2 0x3c468043f98cde 0x1b0434286ca8faf))))) (q (q (q (q (w 0x268e12287dc92eb 0x321a345c68b0d45 0xb8c16f4d4b8682 0x9440e94dc991c2) (w 0x74471681d29e97 0x49400c8d009c5b 0x2ecc07880fb1e9f 0xf3c429873907f2)) (q (w 0x269421b845b08ba 0x29927a8c66f1092 0x120c09083f30032 0x3d5600c81249ea7) (w 0x34cc7a98eef0249 0x214c39c83f91ea2 0x11741e7884712a6 0x21244d2843708b6))) (q (q (w 0x34cc7a943f98cde 0x116c22e83cf1286 0x3441fc4eef886e 0x3cd679a83ba87f3) (w 0x38027a8c23b1e51 0x38a478f4f5782de 0x17743b584d1047a 0xab415582070502)) (q (w 0x1d8445e8e3902de 0x213c41988530e0a 0x3c437a8eff1042 0x2ecc07d884712a6) (w 0x10dc22d845d079e 0x3d3c3378849134a 0x3ec07888530e72 0x116c22e83cf1766)))) (q (q (q (w 0x19bc42489a5086e 0x133c1e78f349c53 0x269422d845d1c52 0x2ecc77f89771092) (w 0x211c4a9843708fe 0x8a41b44e298cde 0x30640688e289c73 0xfe433788530e72)) (q (w 0x145c7998f4887f3 0x211c4a988530e72 0x117422d83cf1a66 0x19bc42489a5086e) (w 0x254c3eb8f529c53 0x1ce44238e291e46 0x11741e78d3310a6 0x21244d2843708b6))) (q (q (w 0x306406883f90cde 0xfe633788530e72 0x3c9406a8ab50991 0x21444d480f101f6) (w 0x2ecc337884712a6 0x5cc15544c98a0e 0xe3479687d78646 0x3ec07880d71c53)) (q (w 0x3c961fc88aa9e3f 0xe0c4f18ac305c1 0x3bfc64b4ac38dae 0xf3c28b83bb1e67) (w 0x11741c68d3308b6 0x21244d2843701ae 0x643754f358cde 0xcac79d4f499dfe)))))) (q (q (q (q (q (w 0x7160e28bd89e77 0x38fc1d4858b1075 0x12b64bb83b9095a 0xe1e1a086d7070d) (w 0x3d4e1d181970e85 0x169a7accbdd1e29 0x17245114f5b8376 0x317a12dc6c304b6)) (q (w 0xfd43114a23802a 0xc8c1554c5f87da 0x1a341dd4f5d82d2 0xaac10385dc9ebf) (w 0x2b0a2eec16f0ff6 0x5a44b040a7814e 0x3d862f785849587 0x1dda02dc08300b5))) (q (q (w 0x193c365828707ea 0x13842678b12850f 0x11741e78d009ec7 0x3b2c6044f6588b6) (w 0x17844eb83151d97 0x1b4c36a88e89ecf 0xbe01782149ed3 0x20ea10acc270b25)) (q (w 0xcbc15542998532 0x1b1c30e4f6b82d2 0x165a30ec2cf0336 0x33344614f6d8336) (w 0x3dbe49388d711d2 0x15fa7b8c20503a9 0x1b1c41d4f738cb2 0x3dde2d6857e9eeb)))) (q (q (q (w 0x62a142c2851ee9 0x66c1d44f798bde 0x3dde2b08f769ef7 0x38327bec2c91075) (w 0x43416f4f7f8dbe 0x3e0e0cb81ce9f03 0x1daa7c2c2510c55 0x1a742b34f8786aa)) (q (w 0x1a762f486e68acf 0x3c221fcc1c307f1 0x4a40574f8984e6 0x1b7c1398bee815f) (w 0x5f42f285809f17 0x57c1c04f8d8b76 0x3e4619d89c89f1f 0x278c6de86951bcd))) (q (q (w 0x273412e8b5b1392 0x120a4e6c341070e 0x193c1514de78082 0x3e561728f249f27) (w 0x1daa6c4c5b11b11 0x3a7cbc3170646 0x35c4614f99820e 0x3e4e7c986a49f37)) (q (w 0x36227cec55d0ae1 0x9a40fc4d898302 0x3dc6a34f9f84be 0x23cc3cc800e9f43) (w 0x223a7d1c8b71146 0x6047434fa582be 0x3c267c88f089f4f 0x3e467ca82ef119d))))) (q (q (q (q (w 0x3e4445c82e91175 0x3e5607e8bb29f23 0x1afa7d4c2130d85 0x8c7b24fab94a6) (w 0x2be14180ae9f5b 0x3ebe19181730545 0x18a2526c38d1499 0xa246d84fb18c02)) (q (w 0x3bfc1f683ba9b63 0x35429d8c6b1c9a 0x3e9446b4fb38a0e 0x32f47dace911f4b) (w 0x1b5c4e64fb7930e 0x235c65e8926939b 0xb6c0838fa29f73 0xf9445188e10512))) (q (q (w 0x3e8a1f2c2c502fe 0xa246e4810710d2 0x29f445188e10352 0xf967dc83e50682) (w 0x21a6429873912cd 0xfe47db8e9107c9 0x38c41898e5c87cb 0x3d0405880b31cbe)) (q (w 0xd0422982891866 0x270a72ec9871f6a 0x5fc00789c90166 0x1e641448d4b0682) (w 0x226446b89271ede 0x352e4e688e09387 0x3a4c2fe8ef517b1 0x3bfc08e848300be)))) (q (q (q (w 0x1174074838d0776 0x26944a989f91066 0x211c42788890e72 0x8e413888531092) (w 0x24b449a8c870cd2 0x144421b89cd1efe 0x3a67d382890a2e 0x37246e880b11f45)) (q (w 0xce453e89c90352 0x270c6a589cd01d2 0x3441f28e5d07f2 0x3c9426485191ad6) (w 0xb7a074c0d11d22 0x294c444c1a91a26 0x238a4b4c9691b6a 0x3c241c040e981d2))) (q (q (w 0x34474888b9190f 0x233444686d702be 0x3c9407488c31176 0x3a66b585190992) (w 0x3c940748d4d1f21 0x20ec2c587be81d3 0xc0434583050ace 0xc1634389770d96)) (q (w 0x159e41d858b1d25 0x11c1b480ff050e 0xfd43bb87950452 0x254c23f89770d96) (w 0xb2c2b340ff886e 0xfd43bb830501fe 0x117423f86cb008e 0x26944ab895312ee))))))) (q (q (q (q (q (q (w 0x212442384e1099e 0x1a1c33489f71766 0x3ac79040ff886e 0x39744e189cd1766) (w 0x3c9417784c907ca 0xa1e07480d101fe 0xb2e1a08bab07f5 0x3e540748baf050d)) (q (w 0xc4c0fc428781d2 0xb7c00781a90166 0x2b140bd8e5f13be 0xc164b482891d0e) (w 0xc141f2c9ef14a5 0x2242182cbb301d6 0x3fc4798305175e 0x3e547c888cf01a2))) (q (q (w 0xa1e0748f25050e 0xc1636b815f190d 0x23341828bc11119 0x3e4445c80d101fe) (w 0xa1c46188bb1f2a 0x3a679284c901d2 0x3fe19d89c917dd 0x78c0f485bb0321)) (q (w 0x1d543dc83a8850f 0x35437c4567834a 0x3d54799458b8192 0x27dc22e83cf0776) (w 0x214c39c843701a2 0x14443348849134a 0x15741d5468b8a2e 0x32fa1d5c947134a)))) (q (q (q (w 0x3cb438583291e1a 0x11c42987a50dda 0x211c4a9843708fe 0x1d5400c8cbe8eab) (w 0x19a43458bb301a2 0x3c44e083f901d2 0x1552074c68b1766 0x23ca1fcc6d3084e)) (q (w 0x18923aac6df0da6 0x3d2477747bf8c0a 0xeec22b80e91e6a 0x1ce428b8511079e) (w 0x254c42489a510a6 0x22364e0866f108e 0x3dca466cbf70701 0x25a667385bb0bc2))) (q (q (w 0x115c78f80f11e9d 0x1ce40748047079e 0x254c23f88530e0a 0x2ecc21b8669108e) (w 0x317c72149c38d16 0x372c475838d1c36 0x1c1407480f111da 0x213c419897710a6)) (q (w 0x254c23f80470742 0x2ecc21b8669108e 0x261c3aa8f8893ef 0x224a3aac52f126a) (w 0xba407b8755060a 0x89c637475591c6 0xe8c78a8b650776 0xf3c22b89f701ee))))) (q (q (q (q (w 0x25dc4fc8bb31382 0x19a4423895308fe 0xda222bc68b086e 0x1a3c390879101ee) (w 0x18a436582250402 0x3a4c1f683f518be 0x1d5422b82e91eb2 0x11fc02389c309a2)) (q (w 0x254c4fc89771066 0x2ecc423884f01d6 0x35ac34584370cd2 0xa9a023c9c1079e) (w 0x136447c445782ee 0x3a474a88d1008e 0x22347ca40479e4a 0x269421b8a87008e))) (q (q (w 0x11e07486691092 0x1aa2074c26d0705 0x1a2e5fc84e50666 0x1aa62db8df50b4d) (w 0x18a23aacb910b49 0x3ecc23f47f78fee 0x10dc3f489a91286 0x199405d800e911b)) (q (w 0x331c53e49878ac6 0x352426c88829383 0xcb45af4883886e 0x11c48049c38d0e) (w 0x6c452f898693ef 0x5fc68c82d90352 0xa246db8b03057e 0x10dc4e1498793ee)))) (q (q (q (w 0x6a452989031387 0x2c4072839f05b2 0xa240688453130e 0x2fc24c3c94113ee) (w 0x108c6da4a5f8162 0x13945b389f110c6 0x24aa543ccbd126e 0x3e2c7d3893314b2)) (q (w 0x141c43189250846 0x13945b3899113e2 0x2dcc7a089370d0e 0x3ac0588a5f001e) (w 0x23c4543847708a6 0xa2416d8437008e 0xa244e08d648847 0x270614489c094bf))) (q (q (w 0x2c44e0839f01c9 0x108c22988e314be 0x297c595842294bf 0x3c52211c0d1130e) (w 0x1f9c3f4881510de 0x108e21188bc930f 0x2cb252fc5b70cf9 0xb944654a8782fa)) (q (w 0x108e023842305da 0x365a4bec97d101d 0x3445844b5f886e 0x172c5d7c4e51757) (w 0x141c26b8cea9767 0x183c2d24bc1886e 0x24cc2e58baa97e3 0x2f0262fc4e51f16)))))) (q (q (q (q (q (w 0x317c4928bc181fa 0xd944508b5f11e2 0x11c46f84370d0e 0x2a444b34c5f8846) (w 0x31be21b845d1523 0x2d9a643c50919d5 0x2a4621b80d11522 0x155265fc52707f1)) (q (w 0xd5c46f4cc787b6 0x19126a5c0471a93 0x34459f4d4d8c22 0x365e1b289929ad7) (w 0x37644788925139a 0x317c6a580fd126e 0x317e211804711be 0x269439b87e91ddd))) (q (q (w 0x31123c5c7870f16 0x2f0c15e8585051a 0x1a942e48315058a 0x218c34384531612) (w 0x3442728b6713e2 0x11c4958181086e 0x1b4c6734c4598be 0x2e662fe8b989a97)) (q (w 0x1b5c6e4c9c906fd 0xd5c47883411b7a 0x11c49b892b11be 0x36f46ec89249b7b) (w 0xf741cd4dbd808e 0x311407e8dbc87bb 0x108c02388df18be 0x16fc36c8682988b)))) (q (q (q (w 0x36f6580858098bf 0x1e9441c4dd18b06 0x15ce2e785729bb3 0x240a6fac35711d9) (w 0x37d42ae88ff1bee 0xb14160831504fa 0x37de36e8aa29beb 0x37d44e48bef0fb1)) (q (w 0x10dc160828b11a2 0x1a1c2728b089beb 0x37d40618903159e 0x10dc6fb89f30b7e) (w 0x37d647d8c450846 0x19f436e84231545 0x37d66228df50b6e 0x23e25b6c5bf16d9))) (q (q (w 0x2f0646889031782 0x1efa6fac4231bea 0xb242c94e1b844a 0x34bc40289f91076) (w 0x320a164c55d0bfa 0x1b745064c8381fa 0x23f42db867d1cbb 0x2b3c21b86870592)) (q (w 0x108c468890311fe 0x23ec6fa8167188a 0x2f02164cc4516da 0x1a0a164c2c90846) (w 0x31ba5b6c5bf0d9a 0xa1437c4bc181a2 0x145c39783a50776 0x259c59d8b3f0952))))) (q (q (q (q (w 0xe3407e84371cd2 0x23f42ae8bc10716 0x234406886cf14be 0x173c0fe8624850b) (w 0x67c1af8dc11c7a 0x20cc43785931c7e 0xe8c4a383ab102a 0xff43f187e70fd2)) (q (w 0x141c2fe855d1286 0x2db46cc88ff11fa 0x3f414284a111f2 0x10dc23b845311a2) (w 0x23ec1648c450846 0x160401a8b00833f 0x37dc4f942858b06 0x16f434084a10b7a))) (q (q (w 0x108c23b8453033e 0x2234431419f988a 0xb1414589c68593 0x1b4433e43ab857e) (w 0x271e2e88e9c911b 0x22f2580c3151709 0x36a422c419f833e 0x2db61ab88f09677)) (q (w 0x11c21188df05de 0x24ba0cfc19f05e6 0x13946b544238b52 0x22f2622c4371783) (w 0xe6c527419f833e 0x35ae2de89f298df 0x36a627584f30785 0x1f0c22e829d0ae1)))) (q (q (q (w 0x67a6fac9a5128e 0x1047494b499692 0x4844a184830a2e 0x37de21b87310fc6) (w 0x1f5c0ba835b1ba5 0x11743ef87050556 0x397e12087be9c7b 0x16a25a4cb491205)) (q (w 0x6c416f4e958bf6 0x27b414c87d49d3b 0xe8c1fe429988ba 0x27c47774ef58a2e) (w 0x1de43c089530e6e 0x1aa60d886a89ddf 0x23f2784c9e5129d 0x64c5b44f0d8b6e))) (q (q (w 0x3c7e69e82aa96d3 0x220a790cb8f001d 0x2da422e4f2581b6 0x19842ad838905ba) (w 0x21aa5b4c5810b0e 0x8e43144d459a8a 0x133c3a14f33882a 0x16f43404f3589c2)) (q (w 0x5060a085da9e93 0x3d622edc41f0a79 0x1f9c3f4881510de 0x3d3e215839a8fcf) (w 0x15627aac0d71385 0x13944c84f6f8856 0x1a2a7b9c0f70a32 0x3e4621b8f8b8d0e)))))))) (q (q (q (q (q (q (q (w 0x297a7cac5bd0f8d 0x141c4c84fa385da 0x3ed621386169f67 0x389a546c4371519) (w 0x36c0cf4e27874a 0x3a561d08e949f6f 0x3d627dccf251249 0x29327ddc9f912ee)) (q (w 0x1cc408f4a4d8716 0x38f27dec0d71e12 0xa66329864f0532 0x397a71ec283149a) (w 0x2ad41dd87dd0b9a 0xc5c38286910df2 0x11746c687df0646 0x20bc0788a4d949a))) (q (q (w 0x10dc71e8f091f7a 0x4826c6c19f01ae 0x3ec39887e31bce 0x3ef606b896c9bcf) (w 0x20bc5264fbf833e 0xdba526ce3d1e12 0x2794787879d049a 0xe3437a8325129e)) (q (w 0x3c406b843708ba 0xdb43144e3d81f6 0x25dc41982a51de6 0x1f543ed870512a6) (w 0x29343018e3d0fbe 0x35c7df80f101f6 0x3c3a71ec437033e 0x21c437a87050fae)))) (q (q (q (w 0x193c14c86cb071a 0x10dc52686031c7a 0x3ec078819f01ae 0x38a422e4e3d9f7e) (w 0x254c256847e9c53 0x3bfc3dd8e290ef2 0x10dc22e845b071a 0x12b607d80f101ae)) (q (w 0x1c143eb86911e59 0x3c406b84ad0fbe 0x173c55444ad81f6 0x1bd478787d702e6) (w 0x12b43298299071a 0x3efc07880fb1c7a 0xa660cf80d7086e 0x3e1a256c3b50b55))) (q (q (w 0x9744f1435186a2 0x38a628c8e828f77 0x19841478bf103f1 0x10ac1e14e3d85c2) (w 0xaaa784c4271d07 0x27944d28a011f5a 0x3eb61b7879d1f0f 0x39a27dfc0170555)) (q (w 0x17bc5b44e6981ae 0x248448f85bd02fa 0x11f474e8a79149a 0x10dc07580f101f6) (w 0x3e6c17685110a2e 0x1b3c3668923052e 0x2d2434d89f7130a 0x138c7224a4d833e))))) (q (q (q (q (w 0xd4c5b4c35b049a 0x29341928b15167e 0x67c14b84371f36 0x1b34491869b130a) (w 0x29364fb8b490d9e 0x29347e0c35711ad 0x2d24367869b130a 0x198416d4a4d93ee)) (q (w 0x29e40be8b2d1f87 0x247c2de8fbd01d6 0x26140cf82ed0532 0x1b3c36689230d36) (w 0x29e652689f71692 0x293453c8e6911ad 0x2d244fb86cf033e 0x3a7253cc507149b))) (q (q (w 0x29e45464e9d85da 0x2342526c19f149a 0x394c47f47c78f8e 0x27dc1ab88d114f3) (w 0xbb433f4a8d9692 0x1f1e78687c69693 0x3b1e07d83a51d8d 0x2c5459f8e4716d1)) (q (w 0x2da619284371dde 0xd4c1ad824d1cc9 0x1e74408836f0b2e 0x2da4078847d1f0e) (w 0x14441928ec71b1a 0x3edc0e184370a2e 0x29343e385fd033e 0x23ea5b4ca8d13ee)))) (q (q (q (w 0x29344fb8f950532 0xd5c5b488d1151a 0x37d43428b3a8533 0x47a546c9a5128e) (w 0x12845a44b3b81ee 0x1afc3828ab696d3 0x264424084c70fd6 0xe0255bc0d7086e)) (q (w 0x3fe449815f01fe 0x238c526851911f2 0x36360cf8e691e4a 0x2bc54687831c4d) (w 0x138c26887eb0fc6 0x14644c8848107fa 0x17f407f855d01ee 0x3e5453c8b6911f6))) (q (q (w 0x10dc23b845311a2 0x36340cf80d7149a 0x29346c687c711c6 0x2bc17a88e2815f) (w 0x3fe4fc8440815f 0xa9c70c8779071a 0x9fc0b7855d0c42 0x1f1e0b68ac287fb)) (q (w 0x26464908d1f123d 0x15524dac9b508b5 0x3d62526c40707fe 0x27e44bb848101d6) (w 0x2f8c4664a7992a6 0x20143b080fe919b 0x15740b7856f101a 0x153461440ff84fe)))))) (q (q (q (q (q (w 0x2d52546c3411816 0x2d6c0fc86950516 0x2d565c88d169587 0x11740e385691165) (w 0x1c144d2812115fa 0x1f8c3f486570e72 0x250c53886850fd6 0x10dc07e827f156e)) (q (w 0x37922b4c8d101ae 0x19fa32bcaab127a 0x22f41788ab78942 0x1b44297847708a6) (w 0x194c4f64b5b9e4a 0x37dc1c5845c96d3 0x2bf43c089e513e2 0x3f406b843702de))) (q (q (w 0x2f8e468851111f6 0x2bf439c81c70241 0x250c7778a710fd6 0x35c21b80fd04fe) (w 0x250e5ae894294e3 0x15a42b28a7111a1 0x187439745698da2 0x5a40e3876d0242)) (q (w 0xd7c1b182cf15fa 0x3f413f878b1dde 0x234430ec0d7086e 0x16242b48be30aca) (w 0x34ac5c345699156 0xe041a187d296bb 0x3ac07b889302be 0x2bec7a68f3e97c7)))) (q (q (q (w 0x116c1e787690e9e 0x26944a98b3708ba 0x1cbc39a85170a22 0x2f8c09089430e62) (w 0x162406b843716ba 0x16bc25088ab058e 0x15a4175867f0cfa 0x15a6368847708a6)) (q (w 0x23f230ec61d14e1 0x2342538c8d107fa 0x15a406b8a710c3a 0x56c5a1461d9156) (w 0x3dc28c894294e3 0x224c0af8ce895f7 0x23325a1c5650b82 0x3ac466c89302be))) (q (q (w 0x363657d894317c7 0x41c0868011001d 0x1ea444988cd0722 0x117422d83cf0eca) (w 0x10dc0908731134a 0x145c06b8b5d15f6 0x2d0c6c68be30a22 0x114c2508b5d15f6)) (q (w 0x19fc2b480d708ee 0x1b4430e82eb0cfa 0xbc467845699156 0x2a3230ec8c30942) (w 0xbc46ce867f0b5e 0x2b0a3b2c6d1117a 0xd040b0838704c2 0x2fb46518120870f))))) (q (q (q (q (w 0x234447e80fd0336 0x2a3468d8387170e 0x22f41788d9d0cfe 0x114c30e876501a2) (w 0x22ac2b486d108ee 0x18765ab82da870f 0xd041448cbd073e 0xe1c1758453117a)) (q (w 0x2be0578b5b0ad2 0x1f6c382880b0ff5 0x2aec02a43878fbe 0x1c14155456985b2) (w 0xaac4fa87fa8ecb 0x2be05788e28f53 0x4824fac7c7054d 0x3de42c14ac39526))) (q (q (w 0x2fdc1c14afb8afe 0x2d5e12e837e9687 0x3c525adc9c903d1 0x25dc78a4be390e2) (w 0x19c6564ca393f2 0x116c63687fa9b1b 0x1fee4f289a5128e 0x27da636c7550b4d)) (q (w 0x6c416c40af815e 0xc16174830493ef 0x2926325858d1491 0xe0a6fac04b00d9) (w 0x3dc7d247bb8f76 0x13644d34df781fa 0x3b1e54982aa9cd3 0x250a777c2211e21)))) (q (q (q (w 0x30ec136494381a2 0x1f7c3828e009877 0x7e2700c4c708b6 0xc0c3618f0d8bd2) (w 0x3c5635f86590d2a 0x10dc06b82f71c02 0x5bc45e80af06d6 0x3cfe48088bd0cfa)) (q (w 0x2d8a7bcc5b31201 0x14841e14f8784ca 0x179c0ae8d53197e 0x1a540928ce3170e) (w 0x3a5a7dbc36b068e 0x17a41068649085e 0x1e0444987371f6e 0x35c70082ab1c52))) (q (q (w 0x10dc23b84530942 0xc5405788bd0cf6 0x22f447d816f1e7e 0x232a79fcf791202) (w 0x3cfc36686d31f72 0x3ede11586409e7f 0x17727dcc6d31f71 0x1c144058f2f1042)) (q (w 0x26d43ef87db0506 0x27b41c5838d08b6 0x35c21b816f0aba 0x20ec7ae88028bbb) (w 0x203440282210e0a 0x1a1434a856f03f2 0x379c1c685c90bd2 0x1fec4f686c30d7e))))))) (q (q (q (q (q (q (w 0x23f40b7855d1c02 0x1b3421b80d711f6 0x200e45e8f3f015e 0x1dfc2e4880b1a5d) (w 0x20160b782ab1032 0xd1a40cc2331f6d 0x3cbc4108e5b03f6 0x358c4a9880b0506)) (q (w 0x1a543bc877f071a 0x201415589ed0d0a 0x1a6c21b816f0aba 0x35c057831506d6) (w 0x3cfc30c88fd11f6 0x200e45e88030d9a 0x1bd4613823b15c1 0x3d7415683170506))) (q (q (w 0x34bc40687050556 0x177426386c30b92 0x15744f6838d0d36 0x1d6c0b787e31e9a) (w 0x186421b80af0ff6 0x2f740e745dd81b6 0x3ac77f8821194a 0x1a6c17f811f02de)) (q (w 0xe34057861906d6 0x157421b89ed0716 0x1cdc465816f1a5e 0x1dfc3c08b371016) (w 0x177418a816f0556 0x24ac79f892f1f72 0x232c06d88031196 0x2bc4018d491006)))) (q (q (q (w 0x1f8e10586488bbb 0x16e42b08e131a1d 0x3ac0a98b868ff7 0x49c11086170822) (w 0x3c4431f811f024a 0x152429f8325028e 0x2cec79188f91126 0x1ce438287451e4a)) (q (w 0x131c21b845b0fbe 0x114c2f088070ff6 0x2bc2dc86cd0cf6 0x49e45e80d10bba) (w 0x54e6e287e30b01 0x82e6e2820b0b01 0x3a52093c1271201 0x49c45545dd8326))) (q (q (w 0x1a5418181f8824f 0x2bfc703463f8cb2 0x2ed432c857f0b02 0x1f8e2dc85e10d9a) (w 0x1d92401c5ad1a15 0x2cc447f4805862a 0x36c0578127136b 0x2b86293855093db)) (q (w 0x9e24f6c9ed1155 0x2cc6051809b045a 0x2c5407d80f11f59 0x19646e24b3b886e) (w 0xc940574d0b8d76 0x2bc12885651676 0x22ac09389ed11fe 0x1db4783412781b6))))) (q (q (q (q (w 0x2cee1e58c5893db 0x39a26b1c0610245 0x49c45e4e01886e 0x1aec1ed8842824f) (w 0x384e59d8d9a9c0f 0x2457dc39b15f5 0x17bc7d48b2c9cb7 0x84e10985849cd3)) (q (w 0x114274ac5ff1d85 0xc4c05fc0bf0982 0x12b2260c28f14de 0x22e046808b046a) (w 0x376a256c03118f9 0x12647584a6f8512 0x36c61728db098fb 0x22326edc6d31c11))) (q (q (w 0x80422a488d85e2 0x144e21e851288ab 0x2702704c49b1d31 0xbbc4e649c185de) (w 0x22e118808a939b 0x3caa74cc65d05b5 0x1b5c5464eb1819e 0x233636b88cc951b)) (q (w 0x3bca220c16f0881 0x1b3c5b54ec387de 0x3c1e0688e289de7 0xafa792cb8f1a2d) (w 0xa24173839f0c3a 0x2c5407589409e7f 0xb9c55b4f4d862a 0x21ec0438a14956f)))) (q (q (q (w 0x15346c680e50786 0x59c29f84eb09e6 0x2bd41cf82bf1852 0x224c1288bad14a6) (w 0xa2433f8ab711fe 0x250250ac2e71b66 0x2eb4529839f1a26 0xa2450a86cf1132)) (q (w 0x1b3c47c4a1585ce 0x28542d78a9b156f 0x2bc23b84531c52 0x2f6250ac1271106) (w 0x25b439789f90d92 0xb640758193023e 0x23f414488fb1282 0x3d3479f4e2985ce))) (q (q (w 0x38a468d88ff04a2 0x285417380af08a6 0x2a840574127824e 0x168a093c8ab024e) (w 0x2cec3144a1587fe 0x1b0c34a8f0c9677 0xa640574e298d7e 0x2cdc22040af824e)) (q (w 0x1974170412793f2 0x3c3610386248883 0x1cba057c0af1201 0x34405747038e06) (w 0x3d3619e8b8a815f 0xeaa7d4c6cd1ad9 0x14842a943ab94a6 0x11c0574fad89d6)))))) (q (q (q (q (q (w 0x3ede1e38d00815f 0x371e2b08dc71005 0xb827dcc3ed1d25 0xe8407585a70cc2) (w 0x141c4a98a3b0902 0x30365298c0c9f7b 0x390a7e2c6590d7d 0x30f429d4fc78a2e)) (q (w 0x26a43d98de51c9a 0x1de43c089770e6e 0xfb461e4fc9854e 0x3f2e726853b18d2) (w 0x393429d8c691f71 0x254c4d48de71476 0xaac3bc878113ca 0x379e2838589064a))) (q (q (w 0x1954326843d1f91 0x22ac47d816f1bce 0x379e2838619117a 0x393436587b31489) (w 0x291632687fd10e2 0x240447a8dc311f1 0x1f060b787c09f73 0x24927e4c0af1f71)) (q (w 0x379c7e486cd0da6 0x27944a387a89bcf 0x3de46f347a982de 0x25be4b7811e9bcf) (w 0x34f41534f7981d6 0x3d7269ec28301e2 0xd6c7878f97135a 0x1940308d3d0dea)))) (q (q (q (w 0x10fc078896e935b 0x26b40b48f2c92df 0x25bc128806100ca 0xc8c7874fc98a0e) (w 0x1044a4811e9f9b 0x5d46e9494981f6 0x11fa7e7c7d70556 0x1ee43bb8dd50956)) (q (w 0x12ac07d84809bab 0x38d27e8c7771baa 0x105c7e84e3593ca 0x3f4e3678dc29fa3) (w 0x3ee647c86cf1f71 0x379c45e89b51155 0x69e01f81a6936b 0x7546f3c7210e9e))) (q (q (w 0xc8c1138de69fab 0x1a4c4214de7862e 0x3d7471f89ec9faf 0x1ce44f289770ffa) (w 0xd4c1ad87310e5e 0x27b62838fc9024a 0x17844038dfb0941 0x27b447f4dfb9f52)) (q (w 0x14bc68e85fb1bf6 0x370c3fd49ed88ee 0x1b342f088071bf6 0x27b47dc47fb8b5e) (w 0x24044da85af015e 0x27b627a83c2936b 0x26d645e89b51155 0x239436882eb0cf9))))) (q (q (q (q (w 0x1fdc29d4dfb91a6 0x19f417588d08fef 0x33c27e4c8e30da2 0x3e844494fd985d6) (w 0x21ec3fe8a710e72 0x131c28386570a6e 0x3dc53888929fb7 0x1cc46f2811f10f6)) (q (w 0xbac47d8fdb0f52 0x23fc47188d10da2 0x26d47e485b3117a 0x235c17588e89fb7) (w 0x26146fd867d1b86 0xbac7794dfb8d36 0x32b46958bea9fbb 0x2424483816f16ba))) (q (q (w 0x2fae77988f896bb 0x234405782eb16ba 0x3f744614b5d91c6 0x2d7445f88b91176) (w 0x2bc7ed8dfb0b66 0x16bc7e44b5d936a 0x24044da88ab16ba 0x2d760198474936b)) (q (w 0x278a6fdc3990fc2 0xaaa130c38304c2 0x214c38287ff0396 0x3a6435f41cb8cda) (w 0x3acc0e583151f93 0x26a4092811f01d6 0x19b442988510e72 0x1bd47e64fdb917a)))) (q (q (q (w 0x1940e580f11f9b 0x1ce47918125023e 0x3f6c45c866d10a6 0x1afc10d86ba9fb7) (w 0x1f4c53a84c71d32 0x1ce44d4811f01d6 0x229c336885310a2 0x199c1b582ff1fb6)) (q (w 0x167c4284e99936a 0x2d8c5fb459f8cda 0x21ec13a815b04c2 0x14ec20a88ff1126) (w 0x3794092805d0a0e 0x214c42887391352 0x10f461c4b638cda 0x14ec20b8e431476))) (q (q (w 0x1940788fdb8a0e 0x26a47918125023e 0x211c428873912a6 0x16245b1867110a6) (w 0x3a642cf84c711c6 0x167e45589b51e56 0x2d8e18a8eef17ed 0x19b442889a91d65)) (q (w 0x14bc333869c9d33 0xa9479688ba9d67 0x197475986c1062a 0x1f4c0fd82db04fa) (w 0x3c8c382859f1d32 0x3ac078812500ca 0x19b44298739023e 0x3ace4da866705fe))))))))) (q (q (q (q (q (q (q (q (w 0x3ac192885b0549 0x214c39c8705023e 0x3acc45288a90cda 0xbfe4da866705fe) (w 0xeec759cdfd0a75 0x133426e86f90a0e 0x47c03280f114ea 0x25dc4d48f23024a)) (q (w 0x211c428873912a6 0x1b2a777c66d10a6 0xa9c180864f1c72 0x375400b87950556) (w 0x14ec01e84171fb6 0x49408f85371c9a 0x1c144a989771352 0x214c42388510e72))) (q (q (w 0x1fe445a896f0cda 0xdac36a8eef114a 0x167c2c4847705fe 0x72a17fc9b51e56) (w 0x22e445381cb864a 0x1e547ed8cce8f2b 0x49408f806501e2 0x1ce44a989a91e46)) (q (w 0x19b4429884710a2 0x162434d82ff114e 0xb8217fc59f136a 0xfd4721459f84fa) (w 0x37561fa8eb88f2b 0x2fdc15281b70b3d 0x6dc0fc4e39862a 0x3ae61928fce9c87)))) (q (q (q (w 0x1ce409281cb11c5 0x26d4455866d10a6 0x3f1c24141cb917a 0x3bbe32a828312e2) (w 0x149c7e3c08702ad 0x3f7e05788f49fb7 0x3f862f683930b09 0x1afc4f181b70881)) (q (w 0xbfc47c4fe38706 0x3ac71c8fe29fcb 0x3f8e36b84f11c73 0x3f9e36b84f104c1) (w 0x3bbc1528315170e 0x16247f1812100ca 0x47a777c8bd1e46 0x1ce477788a51c72))) (q (q (w 0x211c4a988530e0a 0x229636b84f10cda 0x3dc445806710e5 0x57c0b08125023e) (w 0x1ce47ef8fe5114a 0x72c4da866d10a6 0xe046fb811e90e7 0x235c79186d716c6)) (q (w 0x21cc45388b905f6 0x214c39c87050396 0xbfc4da86670cda 0xc942cf82a48397) (w 0xbfe0d88e9d11e2 0xbfa2cfc7fd14e9 0x1ce42cf42ff81d6 0xbfe26382ff023e))))) (q (q (q (q (w 0x167e0d880eb0881 0x1cbc4a98977173d 0x1afc283859f023e 0x21022cfc1b11f8a) (w 0x1aa62db86a900ae 0x79473b82170321 0x21ce33082d88323 0x22961768e9d0d52)) (q (w 0x24aa453c1b108ee 0x3e5c37a81751cc2 0xa9434e81f90442 0x9f414786c1054e) (w 0x3ec47882e10882 0x167c0d880eb01e2 0x26d621e8a448d3b 0x1b9c28384810c32))) (q (q (w 0x1cbc39c895311e2 0x167c453869d023e 0xbfe0e5858905fe 0x9f432a8f7905c1) (w 0xc540d88507054a 0x39e217fc1cb05fe 0x167c170828f0dfe 0x47c29b80eb098e)) (q (w 0x3ef22cfc1b10a0e 0x1b9c30c85b5136a 0x141c47881b10b12 0x1cdc4d4859f114e) (w 0xbfc3bc87810e0a 0x229449242ff8396 0x72c0d8847705fe 0x3e8a17fc8d1117a)))) (q (q (q (w 0x3f4a2cfc9010d9e 0x237c469869d8b6e 0x72c05782ff0b3e 0x24043688fa285ff) (w 0xbd43688a5e8b3f 0xbfc2cf88df114b 0x3afc08f42ff8396 0xc94152827d0b3f)) (q (w 0x214c39c87050362 0x93478748a78cda 0x15840c187e0936b 0xbfc45381ca948b) (w 0x29d639c859e914f 0x2e7e18c83290ed5 0x22f24dac9b506dd 0xcbc3b548a7914e))) (q (q (w 0xf5c1ce4df7863a 0x229e45388e29c73 0x47c07580f71199 0x3ac71848cd85d2) (w 0x72c45381b1192e 0x642b841cb85fe 0x26d40f68f9685ff 0x72c46848a79e1e)) (q (w 0x398614082a48397 0xe842fd88730b55 0x254c4bb8485136e 0x395275fcbdb10e7) (w 0x21a40e54eef887e 0xc0478548698cda 0x34ec11387330406 0x1c144a982cf1c3e)))))) (q (q (q (q (q (w 0x214c423878d0e72 0x3f413f89bd0cda 0x310c2ee89b69ef3 0x1a7447245dd9bd2) (w 0x1d545b8469d91e2 0x12041b18eee8eab 0x3bbe07e89531886 0xc8c15581fd06dd)) (q (w 0x3f8e1ab81ca9f7b 0x3f44a989770bb9 0x3b1676285dd8a0e 0x23c434e85b711d2) (w 0x2bc43480fd1fc6 0xbd452f469d8396 0x264c76e87ba94bf 0x259c39889e506ca))) (q (q (w 0x13c4297836b04fe 0x2bc36b8a5f121e 0x24ac3488eee8f77 0x310c6f485b10092) (w 0x1cbc4f289530bba 0x249428389670e62 0x9fc0e180fd0b12 0x21a434e88a50f76)) (q (w 0x3b1446145dd8396 0x232c45f85b71fa6 0x21a40e580fd0bba 0x3bcc47a45dd815e) (w 0x1eee7f188e28d3b 0xd7c240843f13e9 0x9fc16781990a0e 0x1cbc4f2895512a6)))) (q (q (q (w 0x232e08f80fd0e62 0xf0a434c8691201 0x3eb42ac84011b26 0x127c27889f582be) (w 0x3b1636888ad1116 0x35bc3d489f51135 0x27d6368849f09e2 0x1694204822f1dbd)) (q (w 0x15842d787fb16e2 0x22540af8e731212 0x11dc1b28ec513ea 0x21a43dd86d1015e) (w 0xb3c0c9873113ca 0x3f42ee872f12aa 0x3f408f81cb04fe 0x3f446547bb8396))) (q (q (w 0x72c2ee88ab11f2 0x25920e5c8bd0f76 0xf0a2eece790c6e 0x3f4445347bb8726) (w 0x211c4a988530f4a 0x21444d485071c9a 0x21444d485370a76 0x15c16f47fb8a0e)) (q (w 0x27d61e5862490d3 0x72e45e80cf0395 0x12144db80610f29 0x3ec6b147958246) (w 0xfd421e8c3c9ac7 0x12145698481136e 0x33c45e4ec58a0e 0x3bbc0248de89dbb))))) (q (q (q (q (w 0x141c07e89531886 0x3bbe79389b49dbf 0x3c9e1b783530475 0x1ac27d6c22915a1) (w 0x10f424046b181fa 0x95443a4fd18a22 0xa3c37f487584a2 0x110417086bf0d76)) (q (w 0x20e041809a8dff 0x304a04dc10318a5 0x40e3d488010186 0x20064008ac10555) (w 0x3a20a2c76d0289 0x36ba560c6bf0d2a 0x28c41554c53873a 0x27947394a3183aa))) (q (q (w 0x342e1a18d0a9fc7 0x11b206cc0d90d21 0x47a7f2c4ed088e 0x3f413f819b0e06) (w 0x47c5498d3a9fd3 0x9fc0cd8d369fd7 0x9fc07e8d409a6f 0x254c4b882a49a83)) (q (w 0x351c398872f13ca 0x3dc7f7c0cf1fdb 0x3fce39b8de49fe3 0x371e2f085ad1b8d) (w 0x3c427fac65108fd 0x33c64b80cf01f6 0x3c4633788530e0a 0x34da7f4c0cf1fd1)))) (q (q (q (w 0xbbc1bf4ff781fa 0x39bc3374ff984e6 0x3fee07e8ad29cdf 0x3ff6177817b0579) (w 0x11ba7ffc3411ff1 0x2c6305001894a 0xabe157829508e6 0x400e2f4820d0c89)) (q (w 0x40166a08ff1111d 0x11b2803c5ed0785 0x349435e500998c2 0x1c145118e729a4b) (w 0x3fc697880d0ec2 0x3fe0cd827f02de 0x33c6a38a931ce5 0x28ee32a8a3a9447))) (q (q (w 0x1cbc511895312e1 0x2b544498fa101ee 0x402e45588fb08ee 0x15fc18a86591769) (w 0x19ec1758467200a 0x201c2f085b91a36 0x401623b8ad52016 0x1a4411381a11dbd)) (q (w 0x1cbc4f289551886 0x3f44b7811f0e62 0x3504067832f063a 0x9fc23b87f91166) (w 0x3f406788ca8ff3 0x1cdc74b47f98ff2 0xaac175878114e2 0x22ce067831511a2))))))) (q (q (q (q (q (q (w 0x19f4692865d0ad1 0x162445988d105d6 0x1fe447d88ab02de 0xbac6d988fc9167) (w 0x1fe63fc88b311a2 0x192432084030785 0x19645da83711167 0x13d433d84670afe)) (q (w 0x17842dc8d1b09da 0x1fe480248cb900e 0x3b1c09247f99196 0x349619280cf1197) (w 0x1eea6a0c4670afd 0x25a667389690d26 0x119c3dd869319cd 0x178468e8d0f0c1a))) (q (q (w 0xbc433f44679f52 0x308e61186bc9d8f 0x3d3476fc26d06fd 0xbc468d834105e2) (w 0x19746114f4d91c6 0x13d42348d65058a 0x3b1c1a082f11852 0x2a2e1c48a8a9847)) (q (w 0x359632d85c908e6 0x196c3298de319c5 0x251c27881031daa 0x359435f410382de) (w 0x30c08183151a52 0x40e4a384f10f52 0x214c424870511f6 0x1fbc7414d658cde)))) (q (q (q (w 0x13c41b985590802 0x3a0e32d846c9bc7 0x222c7f8c5191fe1 0xc5419d826d17de) (w 0x1afc34a8edea00b 0x401627890051dbf 0x214c42487050205 0x35766ae82aaa017)) (q (w 0x226a806d00b0cdd 0x9b45f7900d1fe2 0x13c476f833b062a 0x3d9a76fd0051202) (w 0x19127b3c4730186 0x3b6c2395005881a 0x18445fb4edb8b0a 0xcec13684270c8a))) (q (q (w 0x2fdc1368d4ca01b 0x27940814d4d8676 0xb8c562818e8207 0x403e1a08289199a) (w 0x196c3d58cfd08e5 0x304c12d501187f6 0x96e1fd865b0682 0x3a447958fa51581)) (q (w 0x21244a3825b0186 0x388c80783410cde 0x2fdc7144c1389e2 0x3e7c6cf81f89c53) (w 0x178432c8695150e 0xa543324d9f8b76 0xe742b6800b0ab6 0xa9406184730712))))) (q (q (q (q (w 0x338c35f85c9062a 0x13c41df8693088e 0x10ac3224f9f83ee 0x9cc7cf83c30bce) (w 0x18b415781909f3f 0x1a4c2238ce30cca 0x3544694419189e2 0x158c0c883c30bce)) (q (w 0x251c7cf860f0466 0x19bc42988490e0a 0x38a40fb827304fe 0x34ea0c8c2c709e2) (w 0x158e18a82af819e 0x226c382815f1582 0xd94337819110a6 0xa1a0c8c4f1117a))) (q (q (w 0x6a44f78b731bea 0x9cc17483051a56 0x644468462d83e6 0x11dc2788e290c5a) (w 0x25cc2f383c28323 0x395416747ef8fde 0xe242b686530aba 0x334062873308e6)) (q (w 0x3f464b81230186 0x251c42987390f1a 0x19bc42389531092 0x1d463a888268adb) (w 0x209e2788d4318a5 0x1ea24b4cd9f12d1 0x8847884ac1819e 0x314e754815696e7)))) (q (q (q (w 0x184c0dc83b10b55 0x3ac4182889e8373 0xaf26cfc8c911ba 0xbbc1fd81810cba) (w 0x2c40714df58682 0x3ff42fa8d289cab 0x13c4421865d0682 0x3c461718f3c9d53)) (q (w 0x35ea692c16f1a49 0x346c4eb88070cb2 0x201e2dc85e119ce 0x209a68dc2eb0cfd) (w 0x1afc2f38d7b8cb6 0x378e2788de31a52 0x381c7cfc3730ab1 0x3e7c57f4ffd8d7e))) (q (q (w 0x196c413846d1b26 0x378e2788de31ffa 0x31847cfc65b1b5d 0xadc0708d290d7e) (w 0x1dfc1c48e749ffb 0x3aec0e84e7588da 0x1c145c382a31dd6 0xc54207880d013a)) (q (w 0x34bc008802b0062 0x18e463086bf0aa2 0x339432d84270b92 0x19ec6b387ef12e6) (w 0x1d6c0b7849f09e2 0x20142a341038206 0x15442ac880d0cb6 0x179c31b8d2f104e)))))) (q (q (q (q (q (w 0x151e0b784f10b92 0xc5432d8e750555 0x30c2a38d2919c6 0x19ec455816f0206) (w 0x3ea447e849f09e2 0x2e1c0ea4103893e 0x109c570454797be 0xac207809c900b)) (q (w 0x3184256855102c6 0x109c20088050c72 0x13c43f7897319ca 0x20162788ffc8fdf) (w 0x35ea3f7ce230fdd 0x25ce2788e071b26 0x2b8624f84f11afd 0x2ff63498bfd1fc9))) (q (q (w 0x34a435f85771f3d 0x36446d7457789e2 0x339627887bb200e 0x359e24f85771fa5) (w 0x26c26bfce231819 0x72a4d8c7610336 0x30f26c8c8fd052e 0x31a429d8cb71bca)) (q (w 0x1ce430c8507019e 0x26a442389f910a6 0xf44336855d10a2 0x22ac642816f1966) (w 0x321647d88f91b22 0x19546c8cfaf1cc9 0x9940124d938e46 0x3848044daf83e6)))) (q (q (q (w 0xfec12d86c30cb6 0x238c2528b450682 0x21444a389a9117a 0x199c23b866b1092) (w 0x321647c8c850a0e 0x3a4a703c4dd0a79 0x1ddc7a84e759c9a 0x33477f4f5198d2)) (q (w 0x14ec6fe8f509f3f 0x141c7a8c3531c9a 0x211c4bb89531156 0x321433688511352) (w 0x2e7c3ff4c8591f2 0x321664288fa9fcb 0xeec61e80630df1 0x33c092896f1292))) (q (q (w 0x141c29d8e4d18d2 0x3e7e7cf8de49293 0x26a45698fcb1bd1 0x211c428873912a6) (w 0x3f2e07e850710a6 0x3f3c22a829d1965 0x19b442987050ffe 0x330e1948cc288ab)) (q (w 0x31a46fe8c3d0e86 0x1e944d4853b1c9a 0xd4c4a9885310a2 0x31e27e7c50712ee) (w 0x3f9263ccc4d12de 0x3ec3ca4fe58476 0x31e40028001033a 0x214c39c83531fca))))) (q (q (q (q (w 0x211c4bb89f912a6 0x71442e40018cda 0x251c3ff83530d92 0x19b442389f91092) (w 0x71c5f241c58aba 0x325c0928cb308fa 0x2e7c3618c4d0b92 0x1ce40ce81c5062a)) (q (w 0x19b442389f910a6 0x67600085110a2e 0x1eec4718dff1a99 0x26a442987051ece) (w 0x1a4c32d85e110a2 0x141c3388ce713ae 0x1e561a088bc838b 0x2d140e288e313ae))) (q (q (w 0x141c33888511352 0xd0c1a08dc4838b 0x178467389d70cb2 0x7160e28c8490bb) (w 0xaee60482bb08e5 0x8e44d48dff0c89 0x17ec33887ff10a2 0x19c442389770d96)) (q (w 0xc5467386850bc2 0x71474c850713ae 0x7e20e2c8f9190a 0x344c170426584ca) (w 0x69e0d381ce968b 0x27e442489471651 0x2ca64278833108e 0x223a5f2c0fd11a1)))) (q (q (q (w 0x3f443b4c8592ce 0x31426a6c11f1bca 0x24c0ad838312ce 0x1a547958c851a9a) (w 0x1dda049c2e30d7e 0xdbc4da861f1c7e 0x3bbc63487768c3f 0x83413c49b59c9a)) (q (w 0xc545b98bf698a3 0x315e62b8b6496e7 0xd044558b731179 0x1dce342877296e7) (w 0x29e65b2864d14f1 0x25225b9cb7311c5 0x25dc4d4853b1bfa 0x211c428873912a6))) (q (q (w 0x141c642c66d10a6 0x30f40618de49bff 0x39346348cbd1bfa 0x25dc4d488dd0a76) (w 0x21447e5873912a6 0x19b42838853108e 0x7144558dff1192 0x278c5d68d4c9bff)) (q (w 0x30c049837f04d6 0x2d9447e81cb2002 0x196c32e86850d2a 0x26a429b84c70d7e) (w 0x211c428873912ee 0x22ac6ff867110a6 0x2dcc283866708ee 0x278e0dd82d88127)))))))) (q (q (q (q (q (q (w 0x328a5b9ce830d7d 0x24c4714d4d8336 0x37fe0cd8e6e8127 0x3d42741c2510ffd) (w 0x25dc4a988511352 0x3a662838671108e 0x3bbe04981c5116a 0x26d20f8c1f10f25)) (q (w 0x214c3d2853b082e 0x141c33888511352 0x2e5a049c0931dde 0x211c4bb8b650ee6) (w 0x23e23b9c84f1066 0x17f46ff40938126 0x68c3a987929bff 0xe9411380fd18ae))) (q (q (w 0x2e545ec8e41136e 0x9341a847538bfa 0x3eb4360435186de 0x1e4e3ff8315173e) (w 0x1e4c18a89d10eed 0x106c70347938ffe 0x3b147cf8c3c93a3 0x393429d8dfd0776)) (q (w 0x3bfa6fec50718d2 0x1846694ec580ca 0x3bbe77f8c970246 0x3bbc620c0651881) (w 0x3bbe2668417186a 0x17fe2ff83a31311 0x3ace4bb89531d65 0x3d4642889a9108e)))) (q (q (q (w 0x19b26d7c0851b5d 0xdba7b3c5071ea2 0x315a7cfc329048a 0x315e4bb8ca3044e) (w 0x182e36582290c15 0x3bbc6fe4fad8c9a 0x214c39c85370a76 0x26a4423897712a6)) (q (w 0x22ac283867110a2 0x37f42838e4c9bfb 0x37f633888511352 0x14da777c21903f1) (w 0x25027e5c4ff099a 0x38fa5f9c28917e6 0xd545cf4fe58bfa 0x23421a8c77706a2))) (q (q (w 0x3f46a343559b6e 0x34c06386f89ffb 0xfb42668cd2a003 0x14ec29b8e4d090a) (w 0x3a2c20e8e0699a7 0x1bb4385806919a6 0x107600a80c5156a 0x692385c6d51ffd)) (q (w 0xfd42c78fad0ea2 0x12046fe81c3136e 0x69607e84850092 0x6946918b650acd) (w 0x120411380490c9a 0x37f40e18c43090a 0x211c4bb895301fa 0x3afa0d2c5070ce2))))) (q (q (q (q (w 0x159e6d881b101d6 0x11e632884790b21 0x17f43c88e3f0ed1 0x321420b897718ae) (w 0x26a429d8e4d1d62 0x694337884710a2 0x29e64bb8a788ea3 0x1d4445e4c8597b6)) (q (w 0x1d440e588fc8ea3 0x1214020841c8ea3 0xbfa20ec123023e 0x3ca217fc6eb02ea) (w 0x3f2c7e78777044a 0x21444d48e4d108e 0x1dca669cf670ce2 0x186430f86e706da))) (q (q (w 0x14bc3338f6719a6 0x25dc42987a506d6 0x131c726853b108e 0x19c442889a90a6e) (w 0x1fec4a44e078ea2 0x26a470388c71ece 0x19c442988510e72 0x1d4628381cb0ea2)) (q (w 0x3ffa3fdc3a10b2d 0x1a6c46788dd199e 0x231e3a881a51bfa 0x211c39c89530839) (w 0x238a20ec67110a6 0x25266fe87510e16 0x2fce06f8bf3001d 0xb944a488ef197a)))) (q (q (q (w 0x1d444638dfd14de 0x25dc7208c56918f 0x1e5c334884712a6 0x6944c785fd1e2e) (w 0x29e442348c7918e 0x263e66988c69293 0x1e4a1f2c2e507c9 0x2d9471f836d0d0a)) (q (w 0x263c7b385fd0c3e 0x14ec29b8e4d098e 0x1e944bb89a91066 0x214c4238851109e) (w 0x187e28388c70ce2 0x23423c9c1811999 0x144c73a41a5834a 0x3dc4a989a9090a))) (q (q (w 0x227442388511ea2 0x3c01d87990cd2 0x29bc4768cbd01be 0x159c6fe87510c3e) (w 0x159e3a88dfd05ca 0x107407583e51f91 0x131c66986190dce 0x19c442889a90a6e)) (q (w 0x14bc333856706d6 0x1d440d282e50386 0x15fa0d2c5071bfa 0xf9621883db07ae) (w 0x398a20ec70b11d5 0x3ef4155828301f6 0xc9406782a5023e 0x214c38287390f4a)))))) (q (q (q (q (q (w 0x3efc09245678cda 0x1ce419280cf0ace 0x159e33688530e0a 0x3da40e28edf1179) (w 0x187e33382fb034a 0x22a4475900b1175 0x3da40e286710c3e 0x184438f461f834a)) (q (w 0x196c413854f0c8e 0x98c1c182631bb6 0x238c278834107f6 0x13c430f871f9afe) (w 0x7160d28f69038a 0x235c48f89b11185 0x236230fc9211162 0x2b8c80589291fee))) (q (q (w 0x27e430f86d3117a 0x6943358853108e 0x1d460d288f88c3f 0xd5c46d819d11b1) (w 0x1d4436984f11156 0x13c43698d7f0442 0x7160e2861f0ea2 0x24c7b481a51f81)) (q (w 0x304c4674093834a 0x187e36981a511b2 0x71633385c30389 0x22a64768d371175) (w 0x57c76d8cbf0f75 0x22ac44988a90686 0x1964694836501fa 0x1784671865b0d26)))) (q (q (q (w 0x24c36981c509e2 0x40343dd8eda9153 0x22a446788bb8686 0x1a4c32c86d31a52) (w 0x7142f08ce30cb6 0x34a460f809309e2 0x24c0e285e10da6 0x3c408f40939542)) (q (w 0xd4c11d8c4d0dea 0x214c39c87a506de 0x359445e41c58ce2 0x22a63a888ab0da6) (w 0x369c2f086d31175 0x352c349865b0cb2 0x1d4445488e309e2 0x231e80788e29177))) (q (q (w 0x22ec27886d31c46 0x369a4c7c7510126 0x13c445d898f183e 0x93c43d48bb8ea2) (w 0x224c65f815d06de 0x1a4c6d383150f76 0x3b6a4c7c4f11a96 0xd74455898f0426)) (q (w 0x369c6a586590cb6 0x214c3d288a90bc2 0x22ec3a884f10ce2 0x35fc110819c8427) (w 0x13c445588fd11f6 0x1d4410986d31176 0x18441158644833b 0x222c6898d7f0882))))) (q (q (q (q (w 0xe643dd8427131e 0x196c34982bb06ba 0x6742f08da71a96 0x84c33888530f4a) (w 0x1b4c27880931176 0x2b0447d40938ea2 0x19ac42484f1117a 0x7c20cec8ab0ea2)) (q (w 0x315c0cb868f0492 0x25dc6518b650ee6 0x342c69441f1908e 0x155420a86230b92) (w 0x3fdc0af81f109fa 0x17f472088bd1126 0x254c4bb883311fe 0x13c43388847109e))) (q (q (w 0x17140ce88fd11c6 0x22ac3a886670126 0x7c636b88e2833b 0x3f9a0cec751033a) (w 0x22ac5cb8bed02c2 0xd0469485c911fe 0x674338884f1066 0x67647e80930ea2)) (q (w 0x238a109c15d0aa9 0x6763a881f1033a 0x164c71f83531ea5 0x25dc2e785cd172a) (w 0x19ac4238b2913f2 0x23fc47d855d0bfa 0x7c60ce80931156 0x3b0c62c820706dd)))) (q (q (q (w 0x38fc5cb8d9b0796 0x1e944a989771066 0x19c44298847109e 0x22ac47f85fd04a2) (w 0x24c34d81f10aca 0x31345cf4093833a 0x24e04988fc833b 0xb820f8c7a91375)) (q (w 0x23444942bb821a 0x6440c98611046e 0x3f41b282cf1c52 0xa5c13984f104fe) (w 0x64633788530f1a 0x11dc714862d11a1 0x6460c8829709e2 0x34a432d85c90ad9))) (q (w 0x22f411083411b16 0x64427881c31c52 0x18b445c44418126 0x38a423b84410e16) (w 0x1d4427880930322 0x220c1a51ed2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36573732709031619955376169),(3,220453289377796),(18,62871669684270893737582734),(23,98967322140813),(33,1026920227353051177),(34,14021056788617746849869),(35,8120885333),(39,117661570228361),(42,8486331036855090659496),(45,59847953106111429574983815),(56,11275468937),(57,14228553877),(64,33853944789827131569438764),(65,62870046294216368882516103),(69,8523413693229088104591),(71,113260906021007),(73,9335088446320591970391),(75,9445602261634589638672),(76,68628007620304712102776319223770759174),(77,11437373169107428777991),(79,4612194984565821636688),(82,10330555025432120459270),(83,5192923324204900820963013023760534),(86,1531274456545288211),(87,16979255381),(95,117661972979867),(96,75868175800576053846638739),(108,1387164214124494853),(115,1026939476591943827),(116,9445818439364976787616),(127,3984960646211910934569),(128,1396163716931960851),(129,348491185613324431876251381989897604177973),(147,8621046651157975999391358970568708),(152,9224218816401005338771),(159,63145469517485875874379903688447328334),(160,33853944789819433645621292),(162,33854018585804027250196524),(166,68727597441072),(169,5192893616968946859784893688610984),(198,1121523314164293729),(200,348491185451032967698879422070989857153077),(206,292767513970909190),(207,92914571714612),(208,6287802010311564371225781291073540),(210,1139527811834060887),(211,6004321182253595113821105285267465),(220,1040455772629491847),(226,36573216069578321876271108),(229,139103724535895),(230,9187442420738211446838),(236,828761849185280148),(237,226507784724567),(243,70124486754712069675851909),(248,633901772789317709559660617748),(261,71335183677961894102442152),(263,66800826099900788803485832),(265,77379554490089513994674321),(266,7261375016049396473581712483434500),(279,131957436039345),(285,1819489987478298665),(293,2271852729299684337512623165022254),(301,7221171720672784403016532962213989),(304,77380587498735597725679761),(306,1085469776657350801),(309,106115355779217),(310,132504104681649),(322,8560320698774942154901),(323,4888516330822665503396764843049092),(332,92914571714625),(333,77380439978837199902269574),(336,27807507699143586621849612),(342,1387155418031472676),(343,169328817659957),(349,824256599485046919),(356,14056855885013418942485),(357,77380587498735597457416340),(383,13135342843908778795013),(385,8892375605650314944687),(386,9335065917328345866399),(388,229256563884124),(392,124258908332187),(397,1711436584052072507),(411,1711436585461653596),(420,138551351550132),(422,138551150149807),(423,4612194984565821653040),(424,96718234938697844852793399),(426,1031423831812767798),(428,238052656554032),(443,633894216007104708911106392080),(444,4612172457769041362992),(451,12581165902558564524052),(463,1121499673590669445),(469,9334881263145949929620),(477,224306412503116),(482,1040432131183337622),(484,13909408048608216727629),(494,121510263562372),(498,72544109497576526230200526),(507,8377581055865370199753447348756550),(508,76473450434700800018735264),(509,9445872513898734166197),(510,31133566480215799031472148),(512,9445746396616225054880),(526,76473450448189055489048640),(529,74962182511230070920511590),(534,123709689569425),(544,42041723996933779235330266541064904768),(545,14351972260597132320786),(554,11327987036862624958516339290010679158483007684614),(555,6247705145132758223098010373619716),(559,27808430166961558508437516),(561,136903762026582),(563,633901773859769369270167445601),(572,13208364209366274596947),(598,13221855373),(599,1585320401255948368),(600,563017030140936257),(608,75566202618122521244295351),(612,66526963753045),(636,138553499295951),(641,1585320401255964703),(646,1585320400517718047),(649,188022595969055),(662,1008928926910234782),(668,1724931989905834064),(675,10921553434715823087652),(687,213861857525859),(689,169337474703413),(691,4464562473633566859304),(692,633894820470032532275081920680),(697,13134590742768994590756),(699,633901773269419512416526049468),(709,224855832305670),(719,1261108512924418068),(749,1585329197751697425),(750,5192923329041268353362563037552806),(760,8449626711987856973988),(764,118209782145156),(767,13208377720165559361615),(772,4095641104608263618604),(773,115465919339359775612452942),(781,1265562078530912276),(782,7822248250201546596484),(783,2821372337703397561531440597057959985615994934),(784,10957829906074121445417),(799,76473819441645366543835308),(801,596758434119235748101247860910),(811,4169401061502011736081),(825,2433145),(837,4612235516961259929653),(840,11363649242107861958661),(846,1139547610023395412),(851,1711436585126035516),(852,75264155684703895750516887),(856,100066162040855),(880,193520556703775),(884,213856219611140),(885,153935184723973),(886,216055242866692),(887,141304224751680),(888,136903760986196),(889,213858904293420),(890,222652312633348),(891,3318039),(892,224851335888900),(893,7748447747163028619411),(894,15385147558008749203476),(895,633901772789637510221704511638),(896,2302073),(897,1265541735216627734),(898,3547445),(899,1711436584052031539),(900,18790916104),(901,1139543209829376169),(902,3252489),(903,3318025),(904,3350793),(906,8191327264458147291268),(907,3318029),(908,1572895),(909,209461327659056),(910,3318031),(911,42540427911504256851358754065345847360),(912,216057927548972),(913,1612345298225651719),(914,154487894032464),(915,3252503),(916,25993897505195122300600324),(917,3514653),(918,3350807),(921,12618969110134265028615),(923,3514649),(924,3547417),(927,3416349),(929,3320765255823988736044),(930,3547421),(932,3252517),(934,3350821),(936,1139533865322225751),(937,63477898748152983055256975978950819880),(938,616566683673625962274650177702),(939,9445818439364976566417),(942,102770058244436240212721684),(943,1396146124611698710),(944,3547433),(945,10920720212157964410888),(946,1950091627557322772),(947,33249260523574189116170278),(948,216060075294796),(949,222105241501740),(950,224854020571180),(951,990910129817288852),(954,220458121805900),(955,222657145061452),(957,3579091736498750930966),(958,11400650838089163833364),(961,125350030385157),(962,10603913239),(965,11474325221644538396692),(966,3547447),(967,1040432131183132807),(969,9335083931726855446697),(970,139101174472756),(971,3350847),(972,869295344739147911),(978,3547457),(979,3187015),(980,1032519373351505834276999733268),(981,77380587498735597255950484),(982,3252549),(983,3318085),(985,1720568579890094159),(987,3252551),(988,3318087),(989,1031444175731146949),(990,1333122117302255623),(991,1657386792527462447),(992,3726481021160122384392),(993,1878068121400131634),(994,1896082519909613618),(995,17531453764973553806098438),(996,14020088513049668231213),(998,1535760461839237140),(999,70126220951332925597876358),(1000,3318097),(1001,1040432681274671254),(1003,11363649248705133256724),(1004,1294391),(1006,217707194990636),(1008,8560320698775009263749),(1009,9335174030110769184956),(1010,3449175),(1011,103672178258014779611078750),(1012,3514711),(1014,192970331111500),(1015,2854839791214963490868506493464693930357858452),(1018,8523368657784918950023),(1019,4169459609949992255536),(1020,348491185613324427341598818195532816244789),(1021,1612398075388420134),(1023,66524816048176),(1024,69292256807205571728195901653097193508),(1025,1085497268072390820),(1026,5192923325111779756711257459564693),(1027,77380587629366377950445736),(1028,3449189),(1029,3481957),(1031,14020088513050473963580),(1033,8539926918379562255679575762018345),(1034,3481959),(1036,9445818463007429484711),(1037,762589200042650530363560067078),(1039,8523368657784919023751),(1041,68915560935102388437680265),(1042,114861087508179586625601596),(1043,76472970819351584565772492),(1044,4612194980714980483113),(1048,4612194981816907989030),(1049,3481969),(1050,1121523316177961144),(1053,1860053722890649650),(1054,11843372695856515293204),(1055,4612194980714644938793),(1056,8560329705973257527465),(1057,77380587633869427754893516),(1058,633901773527669425848832401556),(1061,563017031751532604),(1062,544968543817842708),(1066,544968543952085012),(1067,7969952807730374058131),(1069,101167351906355),(1070,633901773564580930594052513960),(1075,92366560567345),(1076,896317493198766215),(1081,1022608294705032921024213737494),(1082,756683909819277361),(1084,8855301925678172479529),(1089,53332153114644),(1092,6789226074075533926532),(1094,1139547610493231285),(1106,1139547610426122409),(1107,1819630178901958709),(1113,77380144848956865224736944),(1123,76472970630181156010917952),(1125,270245117116448776),(1126,693322894859807707752846516244),(1180,12618036870511105556559),(1181,2892073),(1182,2892057),(1183,4612122919273994035222),(1184,101167352160406),(1185,423386199433068552),(1186,1153027619828400189),(1187,3416421),(1188,113948047724718785959805015),(1189,423386198426435592),(1190,626453277144609765429198618758),(1191,1387155418836803634),(1192,1387155418501275701),(1193,3383639),(1194,3383607),(1195,3416445),(1196,4612172460519632535612),(1197,4612235516962065334364),(1198,4612235513113774637133),(1199,1126024165952250003),(1200,2140070034720277184516),(1201,131401304367238),(1202,1071984270166614182),(1203,153937466810388),(1204,633901773933556344464890044585),(1205,102265185853589),(1206,423386199433068564),(1207,51682885140499),(1208,1540282755446104086),(1209,633901773527669425848832401617),(1210,115461750888668854173417566),(1211,3383679),(1212,3137917),(1213,153937332322312),(1214,13614260143428863828028),(1215,37783433377478385121067088),(1216,169328817643570),(1217,169330361245749),(1218,1157562001754161216),(1219,1544796801508032550),(1220,1612349146651205702),(1221,3137657),(1222,2629753),(1224,77380439942792452984569952),(1225,9150310206077084893214),(1226,2531613),(1227,3121473),(1228,1441187618913329169),(1229,1396198901304148006),(1230,549499634189058140),(1231,3449141),(1232,4501514520123564343376),(1233,14610114072242869878825),(1234,3416405),(1235,3579091739247865643028),(1236,3514721),(1237,3579091739246523285552),(1238,215421213835795972694267297801),(1239,210015110414430),(1241,3449173),(1242,106397278551254632002863169),(1243,14094852763866106617878),(1244,77380144799411771899838671),(1245,3407993),(1246,544965795038658580),(1247,2793593),(1248,869298644213735593),(1249,562997787881906196),(1250,4612194981816908087334),(1251,37783101318059662709833774),(1252,106115355779241),(1253,544965795038437381),(1254,9335065917328211648672),(1255,1387138925356941332),(1256,193521630584909),(1257,7121289991448763293841),(1258,3023207),(1259,9445872508951536042172),(1260,140751985377400),(1261,959370087072440467),(1262,959366236432547972),(1263,828762948092813447),(1264,1914089222039158820),(1265,1040432681274720391),(1266,3416373),(1267,9445872508950931939516),(1268,2793781),(1269,25692699239112873404039188),(1270,1139532216391082190),(1271,828762948495548566),(1272,3514709),(1273,1153058409375244457),(1274,13577312605486698831920),(1275,1040432681274720425),(1276,3383655),(1277,950360688727212182),(1278,1139534415481462938),(1279,77380587521269540660576461),(1280,15384967400829514850324),(1281,8043753310768959438996),(1282,77379554463061318557016224),(1283,1491102),(1284,8892375605649039736918),(1285,21542125576),(1286,1572919),(1287,68725181423666),(1288,138555311235258),(1289,3121461),(1290,8781695141208057848015),(1291,68725986746421),(1292,68727597662268),(1293,1391681012522254396),(1294,37783433282875301464145940),(1295,208915598680117),(1296,117110136283270),(1297,454892702778335254),(1298,34155880939183128199897108),(1299,208915598639164),(1300,175933739245628),(1301,208915598770236),(1302,138555311251642),(1303,108312969494662),(1304,18135842865286575351300104),(1305,139103053717710),(1306,563017030140936245),(1307,1017933926403367090),(1308,563003283292438564),(1309,1540284404713701427),(1310,3449113),(1311,1387154318989631508),(1312,83023128215684),(1313,33854018585810625662386222),(1314,8560329707623531487365),(1315,3137879),(1316,34155954879300504348409895),(1317,1013431976379195542),(1318,9445746396615621009568),(1319,76171182117838041390874820),(1320,623994324093810174514053849224),(1321,139100905971886),(1322,1661854653530554376),(1323,68725987065909),(1324,14020088513050473963612),(1325,4612235510914550038588),(1326,4612235510914415722556),(1327,1153058409308233897),(1328,623994323909329235074650570885),(1329,1387141674270367780),(1330,3689754181594427990020),(1331,828762948898160788),(1332,14020088513050473570349),(1333,193520556818517),(1334,13134545706772720951337),(1335,959367338091946117),(1336,9445872482560236576913),(1337,92370050818182),(1338,1950159255912103956),(1339,10920927384338698674214),(1340,124828380101250448532160599),(1341,188572754493532),(1342,106115557138606),(1343,138551351550127),(1344,208915598770268),(1345,1531278304836354068),(1346,1139534965237235890),(1347,9335097462319832473769),(1348,1531277205324841013),(1349,13134969048988199067689),(1350,626466576952132673365574328488),(1351,1711436585461653564),(1352,68725315903543),(1353,2531609),(1354,1153058409375523029),(1355,3121433),(1356,4612235516959917514800),(1357,1153058409375260853),(1358,8560320698774472663204),(1359,563017030140616757),(1360,1491009),(1361,1573046),(1362,193522435891294),(1363,226507784724574),(1364,1391671665264181284),(1365,1585329197751713809),(1366,3137895),(1367,4706086072895540145821421006397460),(1368,114860497212360430753120276),(1369,1139547611097137321),(1370,218254266122244),(1371,141304224751712),(1372,4612100396326377136148),(1373,9445602263833815408807),(1374,1531274456545517588),(1375,13909259409475521249300),(1377,169876023050248),(1378,846777897163571333),(1379,153935319212039),(1380,633901471333153050184327233708),(1381,138555311210669),(1382,119311374647393),(1383,131956697178221),(1384,1657454962584436784),(1385,153934379532305),(1386,117658348167263),(1387,116562259910788),(1388,1017933926738911410),(1389,8338896708499991388338),(1390,563000536660975669),(1391,810716658913681473),(1392,77380587629359780612186260),(1394,1711436584052219964),(1395,136901614182452),(1396,14020088513049064480837),(1397,127005875298344),(1398,828762948428464278),(1399,175934544551984),(1400,869298094524858417),(1401,127004800630824),(1402,846777897297813668),(1403,1333121018260430853),(1404,1040433780048076967),(1405,5132024103121443089840328007811204),(1406,1387155418165714980),(1407,1153060606586691772),(1408,103912238129234),(1409,1121496924677243028),(1410,141303956250688),(1411,1153058408234655928),(1412,37783433354950489835978772),(1413,114860497212369227316109332),(1414,106115154485398),(1415,851279296895164548),(1416,89464680070542517336350758),(1417,217709342736460),(1418,292766964349321236),(1419,1265558230038773780),(1420,12886392990),(1421,3542180230654153293840),(1422,972895731307806868),(1423,186923486978116),(1424,105565331374134),(1425,79172421296209),(1426,1121499673590669476),(1427,1531277205324840980),(1428,13909353997715435724841),(1429,136901480063126),(1430,9335097462319832473764),(1431,1294401),(1432,4868293345967529398097962876371080),(1433,175930249584688),(1434,7121289990348714795153),(1435,3481897),(1436,216195324652470280),(1437,61147003104704681321083656176239247404),(1438,8389304373),(1439,414377900465373204),(1440,117660629778487),(1441,9445872482559699828896),(1442,824256599485046916),(1443,4612100396326377119764),(1444,1153058408301519017),(1445,18791702550),(1446,1121523864994226360),(1447,15237506057473788264470),(1448,115154353777909426801123369),(1449,186925366042709),(1450,616566683931880379303698219143),(1451,9445602263833815408809),(1452,1153058408905760952),(1453,70124818818631641123307656),(1454,8117540287062857785477),(1455,68725315903553),(1456,68725315903548),(1457,762647535879179296554430398470),(1458,1720442135448969310),(1459,1531292598487629844),(1460,30528513261094473547677716),(1461,1153058408905744568),(1462,136352327729207),(1463,1121528813870391480),(1464,1121523316177813670),(1465,77380587498748243787415740),(1466,1121520016703365304),(1467,1607853794636169276),(1468,8302007728900404797638),(1469,1013430327178879174),(1470,972895730301067411),(1471,74960485212607560323203220),(1472,15385147566807594008612),(1473,1573022),(1474,68725181661244),(1475,9664012297),(1476,8523395679932774531204),(1477,8412562077158187901096),(1478,77380144799411771631329440),(1479,896317493198864519),(1480,131957435981998),(1481,8781695141208258961583),(1482,1612350795918647366),(1483,1657386792527913008),(1484,1612356294147891270),(1485,77379554463065167451390111),(1486,77380144799408473029337248),(1487,222105711386670),(1488,4726373431238916359465472586301590),(1489,8412688192243149996164),(1490,9445854494553160745144),(1491,9445602261634188107936),(1492,101167352135703),(1493,4612235516961729716306),(1494,1040432681274720431),(1495,563017030879060050),(1496,68727597604924),(1497,4612235519711112765522),(1498,9445872513900143747260),(1499,1080990368634101844),(1500,1035945576267300947),(1501,1044962122310688903),(1502,4501514517374382620764),(1503,5213094309532466471032427897823368),(1504,68725181661206),(1505,1022420481855627428),(1506,1022418282630906004),(1507,77380587521266241387331744),(1508,130303671771268),(1509,1153027619828269117),(1510,1085473625753428145),(1511,8523224525002509566087),(1512,1873557925038669862),(1513,1711436586065502273),(1514,8449437547608159715461),(1515,1076461478293684399),(1516,1612349146651205670),(1517,3375225),(1518,101167351906343),(1519,1080943079768596521),(1520,1017928977191755954),(1521,15939599230480971186214),(1522,12214525975),(1523,8855301943827497287845),(1524,1121520016770474168),(1525,1139547609218089056),(1526,131951059410985),(1527,9445746381770670342303),(1528,8892375605650314879142),(1529,7859141738349167026308),(1530,9335065929974743187604),(1531,139101174472878),(1532,1531292598487629877),(1533,1071984270167023814),(1534,633901773269419509667948331221),(1535,1135007166018068534),(1536,16911966269),(1537,37783101318059662709923844),(1538,9445818439364708311200),(1539,1130533264211607716),(1540,77380587570812985120686244),(1541,9445872482560236757152),(1542,9445872497403442348204),(1543,125355601207437),(1544,1121520016770474165),(1546,4612194981816639930460),(1547,1153058408301519029),(1548,153937332477957),(1549,9297667975439354175529),(1550,3136320334185749331972),(1552,414377899525849108),(1553,5192923331459193766053467978637480),(1554,208915598639163),(1555,31131979875570177766735876),(1556,633901773084911518939671339176),(1557,218256749289476),(1558,963857187447693335),(1559,13208377720165559099433),(1560,72544072590566583067590822),(1561,9334921796642577686697),(1562,1837530776884428881),(1563,8117540287063797440645),(1564,34155733477832071730741252),(1565,77380587593330981445533873),(1566,4132476041012858945552),(1567,1130522268155822230),(1568,18790817797),(1569,15237433991081509568534),(1570,68725315903510),(1571,131957436063918),(1572,76473450488747290592059524),(1573,968374537145335967),(1574,27179261958),(1575,1441214007528095785),(1576,8855301950424768430248),(1577,8191336255711127789710),(1578,8412548563055132721192),(1580,37480722248671019093557292),(1581,1531274456948449300),(1582,184668477859217416),(1583,9187564039927108141225),(1584,130307430326404),(1585,968375087236792479),(1586,968380035039142047),(1587,544961945942654984),(1588,23623114843),(1589,193520556793941),(1590,8855482117502895767718),(1591,623994323909329235074583462020),(1592,126035018155287723565793317),(1593,1788082989398564895),(1594,153937332396051),(1595,869298094457921700),(1596,14943123759283285860358),(1597,1837662169597747281),(1598,1139534415213011077),(1599,193520556802079),(1600,66526963793951),(1601,235851083079700),(1602,55617339755601603964158039),(1603,3579082729299630088214),(1604,14020966716625669070893),(1605,563003286044246076),(1606,563003285909766175),(1607,1585329197751697485),(1608,1585329197751640141),(1609,222657614962764),(1610,544961945942671368),(1611,8120352788),(1612,167679415926828),(1613,7932964725840985636894),(1614,33852284393686771224117264),(1615,10000211990),(1616,217709812637772),(1617,1860048775423967270),(1618,13429788193594314162225),(1619,3099395315889445421062),(1620,3320765255824458498092),(1621,869298094457921684),(1622,216195324518236168),(1623,1720568578346590287),(1624,1121517267924459668),(1625,544994935452770340),(1626,841829755485587614731245502468),(1627,13209454080476299665487),(1628,1468220762757849127),(1629,1612345298024800335),(1630,1139516820879220884),(1632,8120352776),(1633,175926222888977),(1634,1459212464192790532),(1635,77379997225459182223335584),(1636,1531279404817883141),(1637,1603340847884836932),(1638,1139516820879220900),(1640,66526963810396),(1642,14020088513050138124341),(1643,1013431426489106636),(1644,123709890928846),(1645,66526963794000),(1646,14315177864286972772396),(1647,563017030879158366),(1648,1139547610023657656),(1649,9335178533710866424028),(1650,633901773121827541580049457358),(1651,9445872513900143747292),(1652,1139543209829400736),(1653,3579091739247999860758),(1654,68727597703262),(1655,131404995559591),(1656,1139547609419489464),(1657,1139547611097399480),(1658,69521204589670402033369222),(1659,1035946675980648595),(1660,4169459609949858037808),(1661,66526963810389),(1662,1049447026616762533),(1663,37782510954696409709248534),(1664,3689691126247949647876),(1665,68915560935102388437680260),(1666,8892375604550803300525),(1667,1153058409979633848),(1668,9187550532977523703905),(1670,1153058409979617464),(1671,1121526065091354820),(1672,824246153117843588),(1673,100615985488004),(1674,972895731307823254),(1675,9187519006128649724039),(1676,136901480063111),(1677,1153058408301600951),(1678,1121527164602982497),(1679,1153058409308528824),(1680,9335174015816044126392),(1681,1720437186371412047),(1682,454899300049428488),(1683,67103426606785008493543566),(1684,9445872506202488479932),(1685,1139534413736378513),(1686,7969961830873688367239),(1687,1603340847884836900),(1688,3579091739248268337174),(1689,1531276106215890964),(1690,1540278906820018231),(1691,4464575966839457521686),(1692,1126026915805282482),(1693,1387141674270367764),(1694,391842307055452179),(1695,270245118055989268),(1696,71335183677961896854233301),(1697,990910679573217413),(1698,1724929240522702916),(1699,18790916118),(1700,136351656640577),(1701,9335178533710396661980),(1702,15237519568273140015145),(1703,1535760461839351828),(1704,169337474687026),(1705,76473450434700800018350225),(1706,70126147096801536703266948),(1707,633901773121805020831254225044),(1708,66524480462901),(1709,77379554490087314904318097),(1710,1607818055877165076),(1711,972895731106570390),(1712,1121518367436087446),(1713,153937466695687),(1715,77380587629359780612186300),(1716,972894631594926228),(1717,1153058409173917865),(1718,1153058409979633880),(1719,1153058409308528856),(1720,999917878962176135),(1721,8191327264457945768071),(1722,1121518367436087431),(1723,8523395679382683246727),(1724,1121528813937500375),(1725,76473819383094722090934476),(1726,12080816263),(1727,9445872508950931742894),(1728,1139543212782297220),(1729,8191322758109539254407),(1730,77380587633858427940462738),(1731,1130525566757953671),(1732,1040457421158785193),(1733,9335178524913699397813),(1734,216195324518236177),(1735,1878034033519509524),(1736,419244658868543213154142753463113999507462),(1737,32704533590252644869245622982059185350012064555031),(1738,1135039063399170237),(1739,9150310206077084893239),(1740,1121523315305283753),(1741,13577312605486631624745),(1742,1153058409375342773),(1743,42041703702134195872291216584394596406),(1744,69521425955105635693084806),(1745,999919528296767638),(1746,68727597662261),(1747,9335137994716412084412),(1748,139103322218702),(1749,1139547611097530552),(1750,116010826260630),(1751,72845455396146612939251857),(1752,1040432131384615062),(1753,1139547611097522360),(1754,846777347407683732),(1755,1031424932129874068),(1756,70126147164367078200475797),(1757,103374594981762691779313686),(1758,70126147164364328347664516),(1759,1837528577726980174),(1760,405366852517552172),(1761,1153058409375604949),(1762,71335183677961894102401192),(1763,76473450461726243993059496),(1764,9445602263833949700265),(1765,1040457421293019305),(1766,563010433071169621),(1767,959366236768223379),(1768,8560320698774942154884),(1769,762589200042650530362150666244),(1770,4095582550116190863404),(1771,188572754436181),(1772,3023169),(1773,9335137996365679403184),(1774,8120868886),(1775,8120336392),(1776,10134429716),(1777,633901773084934052332917235897),(1778,153934379515921),(1779,30830006751651893837357065),(1780,1540284404713701431),(1781,9335097462319832539309),(1782,131957435777167),(1783,1720497661390233703),(1784,1720443784515035223),(1785,193522435891280),(1786,77380587539282838114705577),(1787,222105442885678),(1788,1121523865061089449),(1789,70126147164368727669645445),(1791,4464621029224144510998),(1792,436900846740611092),(1793,4612122914324513988628),(1794,633898146196754211053176610961),(1796,9187514498681872752846),(1797,1139534415213011092),(1798,9445818439364641202336),(1799,544982288719904821),(1800,121510263562405),(1801,500916249433740749382317311395753055584297),(1802,188022327394323),(1803,1153058409979240617),(1804,30528992813381748808515604),(1805,202317723697199),(1806,70427898945374174525563028),(1807,1261055728110698504),(1808,1540284404713799702),(1809,9445872508950931742893),(1810,1540282755446358035),(1811,31133160660864922755940356),(1813,15385147574503235821645),(1814,732948758531360015135107252228),(1815,131947905556497),(1816,869295344739205270),(1817,1139534415213011140),(1818,15385071001762416369684),(1819,4464598510126361813012),(1820,125358352932996),(1821,7464233777429770628539699872514124),(1822,72846340961463739788607638),(1823,210014103625815),(1824,1720563081526566943),(1825,1040433780786299047),(1826,3505273228957730586668),(1827,1387155418501308469),(1828,77380587633869427217891501),(1829,1022438075987951764),(1830,193520556818509),(1831,1139547611097530584),(1832,1121522215793647785),(1833,1139547611097129129),(1834,98966181159044),(1835,71939646596753318401589398),(1836,8412679160296561352741),(1837,5132024103121443089840328007811207),(1838,141303956119607),(1839,1657386792527601711),(1840,1387141674538803220),(1842,17531416839961858464342022),(1843,1139547610023649464),(1844,77380587552798587014054061),(1845,1612349146650796070),(1846,124833028351988749761298454),(1847,4464607518425262374934),(1848,999917878961954963),(1849,11363649242107862130708),(1851,8560118009301034123397),(1852,1153060608667254963),(1853,67103352950438941372235908),(1854,6247229764068414440926157362839558),(1855,13577312605488510918735),(1856,1697924137312157775),(1857,544997681681367081),(1858,105565801316527),(1859,846777347407683748),(1860,8560329705974398263431),(1861,1783478785128718412),(1862,188022327492639),(1863,36573732700023320383660052),(1864,66526292402196),(1865,3763541157889266212870),(1866,34156250045217882449068076),(1867,153941291900948),(1868,544988887064780841),(1869,563010433071112277),(1870,1121523313090568342),(1871,3800484172986658979881),(1872,1391638675888308232),(1873,77379554481080115716956305),(1874,1860038328989442086),(1875,1333091880732508177),(1876,42540427909027167736233862451151937705),(1877,1711471770639147109),(1878,15385134050510213890067),(1879,28715308994614063085436932),(1880,66526292385823),(1881,15238595925285546942543),(1882,101167352160422),(1883,1603336999258267693),(1884,93091014645392451706191878),(1885,31131795439656287464644612),(1886,563003285440045109),(1888,126457663250599),(1890,1842020079101992969),(1891,1153058408301600949),(1892,162179173105668),(1893,51180470761046790885784469970549645332),(1894,563012082606710825),(1895,13245325257006199382081),(1896,34156176249234388490338350),(1897,4612194981816908169281),(1898,11363649245956354228265),(1899,1531339877957410836),(1900,126457663250575),(1902,1474581),(1904,68727597703221),(1905,2140070034720612728836),(1906,261239017910231044),(1907,1720442134777831503),(1908,153935184994309),(1909,10920927390935567114248),(1910,13134536697925339521029),(1911,103916332499085),(1912,1788082987385126916),(1913,1139547610023633080),(1914,4058747620859629395990),(1915,6896247072203837765530578852036612),(1916,1657386791655301168),(1917,1333091881135185928),(1918,1711436585126060123),(1919,224855966539780),(1920,27203708975711765798461486),(1921,117661570228375),(1922,1720443784716410974),(1923,5839167519),(1924,132506252427473),(1925,30829748429675369062522886),(1926,13577312605485356417069),(1927,27112513580),(1928,626466576952146184164389331112),(1929,1612380483202375750),(1930,633901773564580931693564100791),(1931,1837662169597747294),(1932,196819494387759),(1933,116561924366473),(1934,193528878342224),(1935,270245117116465172),(1936,7342632904285098229892),(1937,1261055727171174407),(1938,75264155698198201958285447),(1939,1819630175680692265),(1941,66526292205588),(1942,292758166242902020),(1943,123625283092460846325055492),(1944,15237452008780970213426),(1945,1657439573716639854),(1946,37782363340203724858834988),(1947,14094852772111974023247),(1948,210015110160455),(1949,14020088513049668362285),(1950,626466576952146184164456439976),(1951,1121512868065763509),(1952,9335007370533190148242),(1953,66526292115475),(1954,1261030437128667143),(1955,1333091880732491793),(1956,1121522215793655977),(1957,10920981434130827100168),(1958,77380587629366374728794176),(1959,8892344070006422151300),(1962,562997787881906229),(1963,11363649248705133223956),(1964,945894395664112099661947134046),(1965,8560329705973257527431),(1966,11363487112520941248532),(1967,224308627095628),(1968,9335083949869669654692),(1969,1783494178157273166),(1970,841829452995864751357164568580),(1972,1157564208629153856),(1973,1387137825308483604),(1974,13208364209364596613161),(1975,77380144799410672119685280),(1976,10920963410386737242120),(1977,562997787881627668),(1978,1860040528549789746),(1979,1085497268072390852),(1980,36573769570976976991485972),(1981,98530332310453589293457414),(1982,15237560097920201973799),(1983,8892344059559316725920),(1984,828762947891486855),(1985,10920936388789107236900),(1986,13577312604387119996969),(1987,72845455265533977341075592),(1988,9445818439364641104032),(1989,563009332754137141),(1990,1085493419445690537),(1991,9445746381770938843295),(1992,563009332888379445),(1993,114859316620739711664037924),(1994,1153058409173934249),(1995,1819489987679658030),(1996,824246153117745284),(1997,1008905279020638229),(1998,1603338098971279396),(1999,175926222889001),(2000,153937466794015),(2001,1153058409308151977),(2002,7121262956101197283358),(2003,1031427681043259561),(2004,1139547611097522392),(2005,9445872513898734067886),(2007,11363649248705133297709),(2008,13577312601638340788271),(2009,3579082729299831341076),(2010,8892407130297883828398),(2011,3689713644246086500356),(2012,9335174025155651043412),(2013,124828380101270790168436830),(2014,11807303351597028188180),(2016,123157516910657),(2017,124806919282838),(2018,1153060608063275196),(2019,8191286701821508370577),(2021,193520556793943),(2022,2398351478297777455108),(2024,188022595969046),(2025,1139547610493493461),(2026,49183504793438826594587634083144458276),(2027,77380587588826833874542796),(2028,1139547609419489463),(2029,8301967166263765680273),(2030,9335174021313602265271),(2031,16980279383),(2032,9335083949870810767524),(2033,15385039450176544382996),(2034,1720437186975457367),(2036,463918594066391081),(2037,270246217768943636),(2038,3468379732013882720276),(2039,423386197755600918),(2040,47832782774303),(2041,235847995785233),(2042,1540285504695230534),(2044,9445818439364976746665),(2045,1261055728110870545),(2046,153937466810421),(2048,224853684822022),(2049,77380587593335930254500013),(2050,77380144848951916751347888),(2051,1139541013222342862),(2056,42540427891693588891787366936845025428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x644220841d1189 0x1d440d28f690126 0x11e47ba419191c6 0x157447f85fd0ea6) (w 0x211c4bb89f912a6 0x10760e1827f0cd2 0x1ce446880cf1199 0x107620e866910a6)) (q (w 0x3f445e8b4b04b5 0x251c429873909e2 0x96e36b86691092 0xb8c65e8a6f17e5) (w 0x107412d88d1117a 0x3df212dc8fb0ea2 0x1ce46a3441d8d8e 0x1bb2220c66910a6))) (q (q (w 0x68c3e1874f0506 0x24a2b6cf190d8e 0x646471819104b6 0x3994768824d172d) (w 0x17fc5ec8e3f074a 0x27e44bb8833172a 0xd4c2fe8847109e 0x193c6c8425b86b6)) (q (w 0x2f644c486cb074a 0x11fa308c35b06a6 0x1c142c784851b26 0x211c4fc895310a6) (w 0x399406987d688ff 0x262423c83a50ada 0xd4c2ae86c917b2 0x37c1d5456d86b6)))) (q (q (q (w 0x277c689800f13de 0x18b617283ab94de 0x16541d280cf1d71 0x230c2b6861108fe) (w 0x70c1a9835b0c5a 0x27e442987051092 0x22642ae884712ee 0x19c41ab88d706ba)) (q (w 0x6960d2891f034a 0x25c421f8faf1e59 0xf4422a462d8902 0x3e5c0b985711966) (w 0x11ec37a883b1e1e 0x16541d2862d01e2 0x1c1430886c508fe 0x254c424894710a6))) (q (q (w 0xd5c423897713f2 0xd6c1a9855d0ce2 0x1c1439c856d05fe 0x27e4424894710a6) (w 0x15743388357108e 0x303222ac69b0c32 0x224c1728a6f1112 0x22f4711847b91a2)) (q (w 0x70c22a84f10da6 0x6440d2835d06ae 0x12120d2c8fb0126 0x389222ac0fb074a) (w 0x96c47f447f887e 0x96e33883570386 0x15b607d83a5169d 0x96c2b3c1c30acd))))) (q (q (q (q (w 0x18460d281910126 0x18444628c550755 0xd5c12d889b11b2 0x70c0c881a506ba) (w 0x25a46a541918126 0xb342cb41a589e2 0x69212dc9f9169e 0x17545cb41a58da6)) (q (w 0x39943a7824d0ed2 0x1b5c6fa41a38346 0xeae2b28566859b 0x10722b3c1a511fd) (w 0x96c4db858d08f2 0x9fc16785670bfa 0x254c429878d01fa 0x19bc423897713f2))) (q (q (w 0x367c477425b8ea2 0x23441828892883b 0x10742fe8e4111c6 0x211c4a9897704b6) (w 0x1d440d282970cde 0x238c16688bc84b7 0x6443a884f104b6 0x2cec72f425b8126)) (q (w 0x68a20ec1ed0482 0xeac0c8456786b6 0x22f21d5c25b0126 0x277c007435586aa) (w 0x29bc1728db701be 0x175646e889f1192 0x107465183530345 0x17f471f83a308fa)))) (q (q (q (w 0xd4c2b341a392ee 0x16443288a490a2e 0xd545a581a30b2e 0x17542fe856d1c7e) (w 0x20cc1d5835d06ae 0x213c39c89f912ee 0x1a6c3388853108e 0x1d440d285650386)) (q (w 0x23f412d80930322 0x6461298f468127 0x24a0d1c2711669 0x1b4c38f41a58396) (w 0x96e0d2875109e2 0x388c12d901111c5 0x6943a884f10da6 0x9c6463861e84b7))) (q (q (w 0x191a1d5c35704b5 0x241da84271452 0x338c725831518c2 0x18fc1818f150b52) (w 0x183c36984f108ee 0x13f4000441d836e 0x54444940018442 0x23ea0a8c2e1046e)) (q (w 0x22ac0a885550002 0x1b4c67186370c72 0x61ae81b70c1e 0x22c1b78239046d) (w 0x2dfc18a81b71126 0x196432d847319fa 0x183c1ae841d0002 0x1e9433384771afe)))))) (q (q (q (q (q (w 0x24c711867110a6 0xeac1b588d10512 0x1d4427886d304b6 0x259c1384001834a) (w 0x388c33888530e72 0x1d4427881a50da6 0x22e00080c306ae 0x6dc14480c30b3d)) (q (w 0x404588d11afe 0x69427880930da6 0x1d4433888530e72 0x17d457f84728003) (w 0x362c36182170cb6 0x13c436b83410f56 0x43a881a511c6 0x22c0618e908117))) (q (q (w 0x3cf417188d08117 0x694278808b11c6 0x5461ab808b8ea2 0xc5412dcc4f11fd) (w 0x9c633888530f4a 0xc641ad8fd5039d 0x23fc12d82510652 0x19c442987610f4a)) (q (w 0x22ac1388b7f02ce 0x24c2c4866702a2 0x22c1b58001034a 0xa240dd8a748003) (w 0x3844b388d1001e 0x24c00080c301be 0x19c44298739034a 0x22e0dd82ba8003)))) (q (q (q (w 0x35fa0a8c25115dd 0x1a546e4427183ee 0xd041778d8b0577 0x6943a884f10dae) (w 0xc661ab88e30002 0x2be446882e51d69 0x23421d5c345067a 0x24c18c83ab1b6a)) (q (w 0x234218cc001034a 0x1ce408f80eb1b62 0x30c748867110a6 0x40d280930632) (w 0xc6607e8cc08003 0x30321d5c3990b09 0x17bc00783c30372 0x1a4c06f80e10bda))) (q (q (w 0xd046c58d570d86 0x15840d288e30dae 0x1d4427880930002 0x178440c8bf08373) (w 0x107636985610b5a 0x96a1d5c1890755 0xc54529841d131a 0x64c5a2425b9156)) (q (w 0xa240b38189039e 0x3c075878e883b 0x30c06f80e1023e 0x1ce43b0841d16fe) (w 0x9441ae88531126 0x96c6d388ff0ce2 0x22ac1ab88d10512 0x199c0dc836b034a))))) (q (q (q (q (w 0x1d4427880010126 0x238c1ab83548373 0x1d4427882cd052e 0x96e00081b9034a) (w 0x79407e82391629 0xc5435c82b708f6 0x3e9c55043558186 0x37c00781b306aa)) (q (w 0x1604471835d04b6 0x2a1c0d28181059a 0x13c40dc85b1148a 0x24c00085610ea2) (w 0x24e37789008003 0x22f44558fe911f9 0x19f43fc85c0834b 0x23e447188d105d6))) (q (q (w 0x69400080931202 0x326412c41a5917a 0x96e1228f2c8373 0x19406789ad1a7a) (w 0x252a166c16f1a4a 0xd5607d8061074a 0x23f447c8507059a 0x22f40d288fb1156)) (q (w 0x238c08185c0834b 0x127c7798de31fa6 0x448088fb0d9e 0x32a2081c8bd034a) (w 0xb3663481a59c9a 0x2cdc3fe8eeb06b6 0x48c1d187350e72 0x3c9a20ec5071296)))) (q (q (q (w 0x1ce41ad8c79173e 0x3bd223dc7fd0f4a 0x14ec7268c3d07e2 0x184033847b18d2) (w 0xb9c4a080eb083a 0x3d34283835711a2 0x22ac47d855d0c32 0x107647c80011202)) (q (w 0x17046118a9b1545 0x44808103083a 0x1fc44da441d91fa 0xb9c20b8a790f36) (w 0x9441ab88d10fee 0x1b3447f85070bfa 0x23e4455841d0126 0x40c000890111fa))) (q (q (w 0x107600089008127 0x201442287ef1fa5 0x107424f8ef31d8e 0x40e04984f10206) (w 0x24c08186cf1201 0xe7c4ee40938002 0xb640db8a53129a 0x72c17382891a32)) (q (w 0x3c5a081c0931542 0x40c20e447b8df2 0x40c377841c8207 0x72c61188e28acf) (w 0x24c20e85670206 0x1b347a681ca8acf 0x24c20e81030ace 0x40e76082de8127))))))) (q (q (q (q (q (q (w 0x123a2b3c0e117a9 0x12422d4c4450932 0x102c69345d59b5a 0x18345fd45f58782) (w 0x187e36e8d1a8c23 0x26ba0ebc1d706fd 0xbac16d462d9316 0x1ae651f845a8c73)) (q (w 0x47a233c6cd08cd 0x14b46a146ed81ae 0x1c7e2838a568ddf 0x1cd665d83ef1fe9) (w 0xeda3a7c6df1f11 0x1d4624884930a56 0x18342468b8f0769 0x1d4e2d285a705ba))) (q (q (w 0x16942d180590379 0xe045e68bee837b 0x36c6a78bf88ee7 0x2dc18581368f57) (w 0x1fbe35f87d7829e 0xf0421986371c9d 0x1a4c27586bb077e 0x1fde6ec86268c6f)) (q (w 0x5742a886371201 0x23d231bc4eb0aa6 0x201605787f98002 0x20140a78da311ed) (w 0x53e27585530c6e 0x20140a789fd11ed 0x3d464b414f8c6e 0x206634986be8c6f)))) (q (q (q (w 0x23da41dc2d50b49 0x1fbc6d14889815e 0x154c349888913fa 0x447347ef89d6) (w 0xc2c4b548a991ca 0x1a4c2238bf5098a 0x1a4c35f88f509d6 0x53e3f7814f09d6)) (q (w 0x23d2262c80511ed 0x13160a784c50932 0x37723f7c0eb0881 0x19c6ef480581d6) (w 0x2fdc3eb89ee9173 0xb823ebc2e90d7e 0x1a4c6c248bb80b2 0x23161e281f89187))) (q (q (w 0x22e643d88b91155 0x240426288c781a2 0x27f427581610fae 0x147c0a7849d0d26) (w 0xd0c36147d78dae 0x23142f4c5e91193 0x4d405e8497076e 0x10cc461800d016e)) (q (w 0x2de22583bf0782 0x4d405e88c5076d 0x29a05ec3c1001a 0x392405e81370616) (w 0x354c34983bf091a 0x27f40a78555016e 0x29e28f84eb0dae 0x29c24b810b1b09))))) (q (q (q (q (w 0x13ac22589fd0d26 0x2d0a053c6d70a3e 0xb82042c08504d6 0x10cc04789630bba) (w 0x125c02983b7010a 0xf04099811102ae 0x27f4053844b077e 0x147c27586d70aaa)) (q (w 0x2bc46040538fae 0x3ac444a4085917e 0x2160578001010a 0x2402047c05311ed) (w 0x2de7ef80a79de6 0x23c05b82eb1201 0x13142908084816f 0xfec04780af016e))) (q (q (w 0x1b5c349805309d6 0x2161718c0a80a7 0x1072047c49f1201 0xb6205bc8f51fba) (w 0xdfc61d827b1576 0xa241a086d7030a 0x2f61718d2b199a 0x2414099ce711e81)) (q (w 0x3cf454684f10a82 0x1b5c17180bd010a 0x42c16d4085816e 0x2f7209bc291026b) (w 0x1d6c08d81d101d6 0x19c06787a90e62 0x245472c84f10617 0x230448288af10fe)))) (q (q (q (w 0x21405b86d7026e 0x2f740e844339a56 0x5bc48787ef0ce6 0x242445f8b5900ce) (w 0x1b5c482887d115a 0x15066958085016e 0x126463e80e317e9 0x396418545dd888a)) (q (w 0x2304457887f122a 0x10cc2a084f10bba 0x21405b86d71a56 0x1b5c24c8de28617) (w 0x246c06781f08867 0x10cc46088af122a 0x7c617586d709e2 0x23d21fcc52307f1))) (q (q (w 0x2dc042830b03e2 0x7c61758b58810b 0x31f438a852319c9 0x246c185c4450932) (w 0x14c18588f68867 0x2dc04288f50dae 0x2fdc3f789ee810b 0x1e4c46082e90a83)) (q (w 0x1c5615d86be8ce7 0x1b5c219830b0ce6 0x21417480b700a6 0x1c52185cfdd09e2) (w 0x21436b84f105d2 0x21417488c10a82 0x2de05b8fdd1236 0xd046198b571819)))))) (q (q (q (q (q (w 0x21417486d7016e 0x2bfc75440b789e2 0x10ce36b83410e16 0x38cc21981370bb9) (w 0x214174830b016e 0x2de2f686c2810b 0x4d614481351e81 0x4d2042c08511e9)) (q (w 0x27bc5fb413585d2 0xa3c6e4430b85d2 0xc4c4e4443385d2 0xc1409c82e906fe) (w 0xc1636b843300a6 0xc12219c66f1201 0x4dc36b82e90576 0x213445e42bb85d2))) (q (q (w 0xc160688e671202 0x150673b806d03d1 0x6a416c827d0609 0x4d415d831517ee) (w 0x4d6174808508a6 0x21215dc4090c89 0x4d609a83059112 0x2402339caa91ce5)) (q (w 0x1c5618286d703e2 0x74a3c9c6d703e1 0x2a3409947d7984e 0x4d4042845305c6) (w 0x3a3c45e4133860a 0x4cc45588fb01a2 0xc1409a80850a46 0x13cc1e184c70e2a)))) (q (q (q (w 0x1ea445e413380a6 0x4cc78880d11092 0x19a436b8135010a 0x4d445588fb0e2a) (w 0x21fe6f084968267 0x16aa45fc6bf0cb6 0x21fa460c5611c86 0xe240b380391aaa)) (q (w 0x21243828a010556 0x23042e2866f10a6 0xc5419d834300f6 0x100c1ff8071117e) (w 0x1b5c1fc85550852 0x114c03987150f26 0x4d409980bd01a2 0xc1429183bd010a))) (q (q (w 0x1ce5c388aa80e3 0x1c403dc1611171 0x21409a80d10e2a 0xe243828eca80e3) (w 0xc543378e0f10a6 0x1b5c03890070d86 0x4cc068871500a6 0x4cc05e88bd010a)) (q (w 0x2f445e4071826a 0x224a05ec1350266 0xf0c7ed8df706ce 0x377c0308b870dea) (w 0x116c32a843b109a 0x212455f89a502da 0x2f44558de10cde 0x344263805309e6))))) (q (q (q (q (w 0x21438a813500e2 0x1c5409a80d100f6 0x197c2d54053810a 0xffc1e14071891e) (w 0x2f62918d5a810b 0x1aea099c51f029d 0x2408a4135987e 0x49400c8460822b)) (q (w 0x26943fe873901aa 0xccc15743058fe6 0x49401e8cb4855f 0x2821a1ccc9023e) (w 0x16bc2d140a182c2 0x204c43643f98ac2 0x3c142fe834f10d6 0x4c22e2c5cb0aba))) (q (q (w 0x9ea098c6950676 0x11b232fc1f503ee 0x1c561e187bb09de 0x1f823c9c6631ad1) (w 0x3072409c189178a 0x118422d803d0032 0x165243fc11f024a 0x1c8c091803f0082)) (q (w 0x8fc1208c3c8083 0x1c8e331848e847f 0x234a45fc15d1c09 0x239a461c8d5015e) (w 0x148426248cd808e 0x1db441085de898b 0x20862d785828bbf 0x9b246ec1f30fa5)))) (q (q (q (w 0x15602a8385051e 0x346a4a5c0b1022d 0x57c3a7494d8db6 0x258e24e8c5e8e9f) (w 0x190a4b4c02b14a1 0x241a321c3bd07ae 0x22ba4b5c0af0002 0x1b646b649718086)) (q (w 0x1d562d787549317 0x1472401c5e11005 0x255c515451d8fda 0x16123f6c6691092) (w 0x10ec22d498f8bda 0xeda065c0cb135b 0x326412b49b187fe 0x277e1b189c693bb))) (q (q (w 0x27be2c98cb90b21 0xc2633883091091 0x21244d289571615 0x192c4f049fd8cda) (w 0x27861288cac8c97 0x9fc3bc81270efd 0x28060af8b9a824f 0x1892514c3d90aa5)) (q (w 0x172c2fe868712fa 0x38e071884492fb 0x154a524c3bd0c29 0x29d628f8a5189d2) (w 0x482526ca4d0769 0x35437a403f807e 0x8cc30a40c98192 0x11c2554c5a70b46)))))))) (q (q (q (q (q (q (q (w 0xbc45ba4abb8936 0xb640eb8e869583 0x75e17782891382 0x1e243c6881517c5) (w 0x2c2432587da95c7 0x386c3a1464b88b6 0x139c2698321066a 0x148c6b847db901e)) (q (w 0x2be628f8d7095df 0x2dfc2c185ad1b29 0xe640c483ab05c6 0x15846db828917aa) (w 0x373c22483109613 0x3be430189ae9617 0x271c19a86a2962b 0x10bc7514b358eda))) (q (q (w 0x3dc43514b3b8dbe 0x1f6a123c335048e 0x172c3438a811d02 0x213c419884912ae) (w 0x2d162ae8f188fb7 0x1a9c4cbc997189d 0x2d1c1544b4b865a 0x1c1c76a42a98efa)) (q (w 0x3e4a383c9e512ae 0x1eaa3bec9e512ae 0x5bc69e47ab8666 0x2b844224b47818e) (w 0xeb43084845893e 0x2d5e70e8470969f 0x2d725bfc19b0ebd 0x1b6c6864b5d806e)))) (q (q (q (w 0x178c2bf4b8f85d6 0x14a46d14bc58b72 0xa8c327880e979b 0x2034405870510c2) (w 0x2aea406c5cb1a5e 0xce22280370066 0x21255dc1f30c29 0x154c2ab84e909de)) (q (w 0x12d420387ba89d3 0x12d62228b890926 0x2f8e2d1840d091d 0x2fce204840d0929) (w 0x2d725bcc3ad16f1 0x157470c4b5d99b2 0x124c02581e897f7 0x12e2da83b30366))) (q (q (w 0xaaa605c4ef1edd 0x3a4a606c0cf0666 0x5bc5fd4c1387e6 0x16dc67b80e297f7) (w 0xbdc3678a950b7e 0x378a071cc7d05f2 0x77c03742f98dae 0x34048809d05c2)) (q (w 0x17747428163041a 0x39e45028695068e 0x318427886bb0d86 0xf841eb83bd18fa) (w 0x14942498e33104e 0x111417c80e30922 0x58e28f8da281c7 0x77e21386d90aa1))))) (q (q (q (q (w 0x1eea1a3c5611041 0x37c23745dd8a52 0xd046ca46bb8892 0x1841e98d009043) (w 0x4940a48461015a 0x1cac4f8811f1882 0x321a502c0d10e6e 0x336a60fc0f7086e)) (q (w 0x322a022c4d7008a 0x2f2c4be4c238a0e 0x2f2c11c83849797 0x24611a8090870b) (w 0x2d925e5c6031e69 0x1edc3b48ca10d1a 0x2b8c6dd468d8f6a 0x33c23b4c19b130e))) (q (q (w 0x2e4472b498785ea 0x3a46ec48d11ba 0x2e240878ae38212 0x38c72a88449713) (w 0x399c24e86cf18fa 0x5c406a8cac81c7 0x2d2e2728b4a82e3 0x147c7844c278b96)) (q (w 0x15a2619c5530ab2 0xd8459a4569862a 0x1a1c1dd851d06ce 0x292e0888a4a98ab) (w 0x335a62bc40b1db1 0x12646198b9d1816 0x2e5c0fe8d2e9867 0xf7c4b44c798b9e)))) (q (q (q (w 0x25a60c185810b06 0x1c92643c3b31a59 0xc42392cad3083e 0x66438140bf817e) (w 0x66632a8ac701f2 0x19ea569c2531d4d 0x3db2645c6db0b72 0x1b6c5d24c998742)) (q (w 0x175608885d4974b 0x307a654c1110c71 0x1a344f74c1f89ae 0x333e4fc8977197f) (w 0xfe42d280591499 0x30ea02cc5af0ac2 0x1992131c26317ee 0x2c405a8491097e))) (q (q (w 0x12d405c8664816b 0x2d423784710972 0x3dda05ac561088a 0x125a05cc7bb0bc6) (w 0x104404843f98222 0x126c222848e8123 0x12d649c874288e3 0x1364535850b0685)) (q (w 0x1b0431786be897f 0x98e36a82629273 0x116c1e3802114c9 0x143c535402188b2) (w 0x198c16b8496949b 0x30ee0b38f8285af 0x194424783a10b21 0x17c6604cd3886a)))))) (q (q (q (q (q (w 0x2d3e2d68b4e80bf 0x335e2b085b11d11 0x116606a8c1d08b1 0x33de148810b05b9) (w 0x26224eac9d50c45 0x29046b049899d9e 0x13bc1e14a419aea 0x342e36f8c0a99fb)) (q (w 0xdfa693c7db0cd5 0x17d41db430b8616 0xb6c0d8828f0522 0x17d61748e310f32) (w 0x32c23ccc3990edd 0x111424d8d431482 0x28fe51f8a889483 0x26943fe870501b6))) (q (q (w 0x16c45434d2b8fe6 0xf841cd4a878ac2 0x1e9c3e54d4b8062 0xfb412a8421074e) (w 0x26244d0834f0092 0x15742fe8ecf0b26 0x1dda12ac5cb0d0e 0x1a9428b8f0f07aa)) (q (w 0x219471f89af0d46 0x1a1c3bc870512ee 0x10861f68734869f 0x2c0a39ac5071d65) (w 0x6c417285b703ce 0x272c37541e782fe 0x1f2e03981208f4f 0x198c1d08f131895)))) (q (q (q (w 0x26260888491092a 0xfa21c7c019071d 0x2ad203cc39500f2 0x3d5a1cac0ed01e6) (w 0x113c51b49a19d42 0xafc16a86fa889f 0x6146e846fb8512 0xad46e849cb8ac2)) (q (w 0x2c2b084c11282 0x2ec22684490cb6 0x28de08583b48177 0x169c2d282e10812) (w 0x353e2b08289001a 0x2c44a082b90509 0xc346a786fb01be 0x158405d86650622))) (q (q (w 0x37c4e540bb8512 0x6142c0821b0586 0xa242b081b703f2 0xb8237dc0bb0016) (w 0x272e37d82890162 0x6142c0821b0585 0x354e1ae88989a9f 0x353c0fc8a370789)) (q (w 0x169c2d284091396 0x158400680bb0df6 0xa145ea40bb8512 0x11445f046fb8312) (w 0x17941e082c303f2 0x6242c083b5050a 0xf742bf49cb8012 0x294c2f0863f1272))))) (q (q (q (q (w 0x15c1d883c50c2a 0xa240dd85a70b4a 0x2ec00785611bd6 0x2ec4f1800e8763) (w 0x158414482e30df6 0x37c4023890687bb 0x18fe336884712ee 0x18fc4878e9b1249)) (q (w 0x255c02287428c7f 0x142c424832b134a 0xd4c1ad884b0a02 0x244c26b8dcd0cda) (w 0x18fc48d890511ce 0x169a022c3dd0d0e 0x6dc5c98613076a 0x62414282c314a6))) (q (q (w 0xa242b083b10012 0x247426489268763 0x1141d889371222 0x17dc19e81f8808b) (w 0xa141cb8d4f0586 0x6244e585830b02 0x168c5c981bb001e 0x2ec14485610b4a)) (q (w 0x6141428d4e87bb 0xb82264c2890ac2 0x6ec2d3863f80ae 0x2ec00782890ac2) (w 0x12f425b85509273 0x18bc31886650786 0x128c2fb830d0c1a 0xb9c1cb82c3008a)))) (q (q (q (w 0x1bec2c18581050a 0x15840fc89390312 0xec41ee85fb0512 0x3c0c2d340458992) (w 0x1140db8613078a 0x1161ee82890ac2 0xa242d0863f0769 0x62400743b18c1a)) (q (w 0x3a251c1bb07bb 0x6ec25184bd8fc2 0x2ec1d885a70947 0x12f21d8c0450ac2) (w 0x169225ec00f0312 0x11405d85610946 0x15c1e28b908947 0x158425e81bb0b4e))) (q (q (w 0x128c02280bb0512 0x12f2022c4a30762 0x3d6a1d8c5610176 0x18342fb44a38766) (w 0xb0c2c083c3067a 0x3c01a8a2f072e 0xf742c144bd8ac2 0x13240fc8ad9097a)) (q (w 0xa242d385a3036e 0x11425183b10176 0x1ad42fb44bd8ac2 0x7e433281b717e2) (w 0xb0c1e18ad90896 0x160c2c08285072e 0xa24264800f0312 0x158425183b10176))))))) (q (q (q (q (q (q (w 0x11602284bd075a 0x2ee02285ad11fd 0x263a1d8c44b1509 0x12f60c483c3072e) (w 0x1326007810b05c1 0x214c39c80d10b3d 0x238a2cfc9010ce2 0x313a2d0c8ab189e)) (q (w 0xa242cf46b59416 0x23d4022859d0b5e 0x1bee17182d88b3f 0x11c47b49398512) (w 0x272e2d78900931f 0x1142d787ff1201 0x102c11b82391417 0xa241708057076a))) (q (q (w 0xc54022859d0b32 0x21d410c809c8b33 0x257c1868a0b03f2 0xffc584800f00de) (w 0x15c1da83bd0816 0x158416c82e1056e 0xc5405d85af0512 0x16742cf893918a2)) (q (w 0x16b42cc8a530b62 0x16c44334599808a 0x22da433c0bb008a 0x2cc245bc0011666) (w 0x11cc2a68a0b80fa 0x61453984a50a8e 0x2d5c58481670af6 0x10d41de83ff0586)))) (q (q (q (w 0x15c24183b51442 0xe842d7828901d6 0x22dc3b080011272 0x214c3d2884712a6) (w 0x167c2cc88670ce2 0x1142d885ad0b3a 0x1142ce828905c2 0x23dc02285af1202)) (q (w 0x1142ce893911c6 0x12e41f183c28a8f 0x199426487990756 0xecc1d684451442) (w 0x15842ce859f0a8e 0x1a6225cc0450512 0x11141c9847309ea 0x14ac09d44c98986))) (q (q (w 0x125c26184c90786 0x12e40858dcf1616 0x158414484450cca 0x1acc1f18d948277) (w 0x1e640c483ab0586 0x151e089878e8993 0x4ea264c0e10991 0x151c264800f01be)) (q (w 0xa242b084450cca 0xb0a09dc0450b5a 0x2312264c185068a 0x266444245478512) (w 0x1a622ccc8b511de 0x2c2c26185470992 0x257c06f82891b9e 0x16842cc44c38ac2))))) (q (q (q (q (w 0x214c21945998f4a 0x2f5c46044338b32 0x76419c8a7d0b33 0x12e414482e31956) (w 0xc342cc81f88b3b 0x12e414489db03b2 0x167e2b0895f01be 0x1a4c2d0cfe10785)) (q (w 0x16ac0fc86130696 0x37c2ce84b905aa 0x15844af830d0986 0x2723ccc59f056a) (w 0x7cc1068219188e 0x244005806f0f32 0x15842cf82d50b56 0x1674219800d0972))) (q (q (w 0x16c4261810701be 0x24602285ad0b5e 0x153427785491415 0x6145ab8473094a) (w 0x10cc04882c30af6 0x4ec2d785ad0512 0x342d8806f0892 0x37c2ce800b008a)) (q (w 0x2cc403981228123 0x1524429807d0e72 0x1294338854d09de 0x6145ab89cb08e6) (w 0x24418a82c30af6 0x4ec2d785ad0512 0x130c03780eb0892 0x2c022800d0b62)))) (q (q (q (w 0x1852039c0df0b3a 0x16ac03ec6990782 0x86c1d5800f0376 0x7cc0fa81850586) (w 0x1142d682890ac2 0xb0a048c0730972 0x2844239857b0696 0x1142b082890cca)) (q (w 0x946008432841b 0x2d5c23984a50a9a 0xb0c1de84110af6 0xc3413c8615188e) (w 0x16bc2d5820d03ee 0x12e402285ad0b62 0x158414486650276 0xf74161420d91c6))) (q (q (w 0x166c0dd88c1061a 0x12e40228091041a 0x1584144866500e6 0xf0c27a84728123) (w 0x23040fc86130f76 0x24434986950992 0x158414486650972 0xad42d0834a8123)) (q (w 0x3904473420d888e 0x211c4bb895306ba 0x272c44982198ce2 0xb0c0c4800f021a) (w 0x17ec5eb8613041a 0x1584460854703f2 0x4ec25c80450512 0x214a106c09100e6)))))) (q (q (q (q (q (w 0x94433488a306b2 0x222c448889f0002 0x16b438c821b912e 0x272c09d80450b62) (w 0x272c02242b5808a 0x17245158902861b 0x15841618585062a 0x19c442489570726)) (q (w 0x3d2c48c434b8002 0x23ca1a5c34b115e 0xb840c9834b1456 0x172422383bd097a) (w 0xe402e82c3062a 0x4ec2d8818907ce 0x21244ab88530ec2 0x22c00783ab0ce2))) (q (q (w 0x16b404880730512 0xe602283930ac2 0x16b4048c1f70c29 0x12e42b085ab077a) (w 0x2aec106434b808a 0xef402285ad0696 0x12e42b085ab0b3a 0xd660c285f08697)) (q (w 0x1142d681bb1861 0x8340fb83bd0972 0x16742b0839306b2 0xe416a834a87bb) (w 0x3c5ea82b5061a 0x1cc144859d07ba 0xad61ae88a08073 0x2f5c1718c9711e2)))) (q (q (q (w 0x151c0fc80eb021a 0x3c0dd85ab0122 0xa2401c80c301c2 0x12e402285ad0b5e) (w 0xe4c1ac83bd00e6 0x447b40398ac2 0xad41ae821a8123 0x16bc09d85b10b5a)) (q (w 0xb64171808b008a 0x2242086c2890376 0x17ec08688f10432 0x4ec25c85610b56) (w 0xb8c04580450b5e 0x22e0dd828905b2 0xb0c2f7833d0419 0x6241d58b090b3a))) (q (q (w 0xe4045800f01c2 0x1142d782890ac2 0xb8c4f1403980e6 0xcfc2cc40738512) (w 0x3c562833914fa 0x16740398b0d0162 0x1ce25c828905c6 0x532045c113179d)) (q (w 0x2ec481810d84a2 0x2ee02285b11156 0x4ee429873912f5 0x240405d807311c5) (w 0x23d205dc0450b5e 0xc3401c8de101a2 0x8364c788f4829b 0xf0c1a28aff06b1))))) (q (q (q (q (w 0x1a542a185230a8e 0x2df43328497094e 0x53410683b1089a 0x16bc25c8039061a) (w 0x158414480bb008a 0x12f43c7800e8433 0xc340a6820d0762 0x158414480bb0072)) (q (w 0x6147b0421b8432 0x1af42a586c0867b 0x22e4016809c868b 0x9e406180e5004e) (w 0xd142bc85ef0586 0x184c208840314a6 0x125c32d82190512 0x83410d8523092a))) (q (q (w 0xe403980bb029a 0x1142d884b90b5a 0x2f7c43c434b861a 0x2721accb8703a6) (w 0x22aa1eec0870852 0xc4c09c83dd06b2 0x151c13c802d004e 0xd140c485ef0586)) (q (w 0x6dc0dd8a53001e 0x1d841a585ab0326 0x125432d867110a6 0x8341d88523092e) (w 0xe4039830d029a 0x1142d685b10972 0x8642b082890176 0x13dc7d5402d8436)))) (q (q (q (w 0x30fc5f985ab036e 0xef401686e7094e 0x53410683b10436 0x12e401c8073061a) (w 0x2ec02285ad0b5e 0x15fa016c5610512 0x283c48140398f76 0x35f43c9404591ea)) (q (w 0xf9c1f08d0e80e7 0x2e440fb86988177 0x8661278b32829b 0x1aac11283cb0e85) (w 0x86e644831b06de 0x314a05ec1610179 0x8b632f827b045a 0x2ad213dc5f31191))) (q (q (w 0x200a186cc411ac6 0xc6e2f08f771c22 0x26ba1a2c45908c1 0x1f3422e434b8452) (w 0xf9e2d88a4486b3 0x2b82214c5251495 0x1b3c6b344338d9e 0x11ce070881288b3)) (q (w 0x18420f8c6dd03e1 0x112c57c44a58b5a 0x12e636788448897 0x2f8a25ec4ed17f9) (w 0x199c7dc44c3875a 0x150e36a885c89ef 0x1dca2a3c5610ea9 0xf7c321454b8dbe))))))))) (q (q (q (q (q (q (q (q (w 0x15ee1278d8c8af3 0x5c22ccc0c71a79 0x8fc125417180ca 0x36240c08dbc847f) (w 0xb445e424b8ac2 0x182a2cec8d10b37 0x3d7c41583bb0a22 0x28ac1028a628b3f)) (q (w 0x255c42987050662 0x1a1c59a45a19092 0x1b6c6ce45ab8776 0x1a922f9c5bf0be3) (w 0x2422254c6890952 0x2ef2305c915015e 0x7f42b746118a0e 0x197e46688e48c87))) (q (q (w 0x8940e746ab91e2 0x1c6619989808dcf 0x49c00c80151c31 0x66c3108a6303a2) (w 0x560b7855d04fe 0x35e2093c6d31a51 0x66c60947558b72 0x34d424084e1099e)) (q (w 0x254c22d809b059e 0x1cc439789a512aa 0x35c13f80fd086e 0x27c47b18cb48137) (w 0x2dc43c087b711f6 0xfcc47e8afd0752 0x64c0cd81c70742 0x254c1678d350902)))) (q (q (q (w 0x3c8c13f843712aa 0x240c04d812100ca 0xea606b80fd015e 0x3d940e3878b0201) (w 0x1de43ea8afd1ce6 0x3c8c09080650752 0x10dc13f80d70136 0x26e057890301fa)) (q (w 0xea605784e51205 0x341c56786871755 0x238c17886dd1a3e 0x2bc481843706ae) (w 0xb3c0cd88fd0752 0x240404d88bd01fa 0xcdc28382c8899f 0x20d447f88fb1f66))) (q (q (w 0x2bc48182f1174a 0x133c47c84a1141a 0x114c480809b117a 0x66c1d488fd08ee) (w 0xb2602380fd059e 0x23e21d4c2f31b31 0x23e421b8e211bae 0x2c047c744cf81fa)) (q (w 0x1b7417a83651126 0x2404267835711c6 0x10dc16488ab008e 0x67a164c0af1206) (w 0x4820cfc2c904fe 0x2e6a164c06501aa 0x242a267c5251452 0x36823b9c0af0002))))) (q (q (q (q (w 0x1e3e32d83bd1b0e 0xfc61f883ef135d 0x7e22d0c5a10cd9 0x1e4e330828f1f1a) (w 0x165a0d1c2ef0345 0x29423ccc2270452 0xf642ab47cd8a42 0xed455443d98aa6)) (q (w 0x200e5b489ea8aaf 0x13a3a9c1b10ea5 0x21045ad840911ba 0x198414789651bf2) (w 0x1cd2027c1b105da 0x204e39787390ffa 0x1f3c1de800918dd 0x1da2415c5611552))) (q (q (w 0x3c5a3b4c0fd0a0e 0x2ad437c88459d16 0x219e338893690bb 0x244216ec28905b9) (w 0x3b14092487989b2 0x17641bc488b823e 0x28aa1bcc2450656 0x255c4a385d91d6e)) (q (w 0x22d6283834a915f 0x29444587b1071d 0x164a052cd63194e 0x992300c601032e) (w 0x1c6c79d426584de 0x1cd2137c32b048a 0x1c6e3cd87a31352 0x12c245bc6e51add)))) (q (q (q (w 0x231634388c18a0e 0xcb46208d630389 0x71633688530e72 0x14f210fcd4b043d) (w 0xf2c350421b8436 0x3a2299c4db0a66 0x3dc24240e98daa 0x233628089c69193)) (q (w 0x70210ec21d1791 0x8044ee41c1809a 0x3a9249cc6230c52 0x29f24bdc8470d92) (w 0x1b6c602498f977e 0x98c5c5826c9397 0x30a2136c2730682 0x1d8437349dd93ae))) (q (q (w 0x29f445e4195832a 0x13c413880e88dcf 0xf3c57440e98682 0x19bc4bd8e6e84e3) (w 0x15bc1e880a4879f 0x2bbc1e140a58ae2 0x16b468245718896 0x126453a45ad8ac2)) (q (w 0x2f0c6dc82c492f7 0x21e626f887893c7 0x4505c0471211 0x27fe36989fe941f) (w 0x28463a182410101 0xf0a510c27d0e31 0x1fd400740b98172 0x28a65cc8b648feb)))))) (q (q (q (q (q (w 0x343451bc0431155 0x23e425084770be6 0x272a2f9c6db05e2 0x163c6f449cb85e2) (w 0x22f44e588fe8b1f 0x29160338c9c9397 0x292e26b8cc91969 0x380a528c4d708b5)) (q (w 0x33c7394a6381ae 0xd8c1808a4494e7 0x188400a81d10402 0x66c0b780ff1d3e) (w 0x3fe06b83fc802b 0x1521fecb3d1205 0x385c6748d07069a 0x1b6c14b82eb0702))) (q (q (w 0x82e319820a80ab 0x23fc02a8a1711a1 0x2a4c38446219396 0xbd455946338e32) (w 0x13b427a88b28e13 0x16e42a182630bc2 0x1b6c04d88f50126 0x28143c0409b9156)) (q (w 0x1f8c263831512a2 0x23d445585650a86 0x26c47b86db152a 0x150e6158ca089eb) (w 0x14d2459c60f1685 0x105426c83430a16 0x27c44d488b30c8e 0x39cc47e87810e6e)))) (q (q (q (w 0x35c27a88fb002a 0x1b6c1b58a9511ea 0x26c47b88ab04fe 0x234431089030e12) (w 0xd0e4e588ff00aa 0x16e447e801511f5 0x3fcc3c040158b66 0x9d406b8e7310f6)) (q (w 0x13d41a188f511f6 0x26c47b8015152a 0x188448187091156 0xdac02a88d104fe) (w 0x15647f86db1396 0x240a1a1c2f518bd 0x23dc05784370f56 0x9fc24f849d11ea))) (q (q (w 0x1c264f287188c43 0x1e1e0cd82cf0f0e 0x262c04d88fd1206 0xd0c455827f01fa) (w 0x23fc02a88f90c42 0x35e447b48b39396 0xd0c45580151166 0x272c47f836b0c42)) (q (w 0x30321a1c05511f2 0x1902310c8ab02de 0x16fc7d186491f6a 0x1724382862104e6) (w 0x10dc5fc868b0fbe 0x1a1c4a6849d11ee 0x240c47d834d11ea 0x14c5c7838116d6))))) (q (q (q (q (w 0x23e41a188d105d6 0xa5c47f86db00aa 0x385c46840559396 0x1b6c1998d3b0687) (w 0x25141524641819e 0x240c72988d104fe 0x9cc17a86db0c82 0x287c47c4641819e)) (q (w 0x21947fe88f712c6 0x1cdc55989030e0a 0x19041a182f50f02 0x3f43c343438db6) (w 0x1cdc052464184fe 0x18843bf87811016 0x23ec2ae816f168e 0x23f432088d1171e))) (q (q (w 0x114c5838d0711ee 0x2961a188ab0db6 0x294320cb3d11e9 0x1c6407a8ac2814b) (w 0x5844498b87019e 0x18ca345c27f02be 0xd94449815b170e 0x29417588d104fe)) (q (w 0x29602a83431156 0x1e1e3988fe311f5 0x540678de509ea 0x22ac1b5815b10f6) (w 0xd0c052890304fe 0x1e1c37648b380aa 0x2a5447a84f501ae 0x23dc13f88ab0db6)))) (q (q (q (w 0x224c07a80150136 0xd0c455836b1166 0x2cfa00ac0a51206 0x39cc263809b8caa) (w 0x1bb439889e50f52 0x2f7453b44f581ae 0x2ad4697881d194a 0x1e0c1c58b371016)) (q (w 0x216c1568e190efe 0x13d407580ed01e6 0x3b62ae816f01ae 0x2c1c079c09311ed) (w 0x379454982ac8f07 0x29c431c887b04fa 0x13d407680eb1126 0x5bc3c188f501ae))) (q (q (w 0x2e3c6d988fb11fa 0x240c00a88d105d6 0x1b6c1a188ab014a 0x2963848730802b) (w 0x33c38c8c830f01 0x17ec56440ed84fe 0xd04136837e8687 0x22aa384c2f10db6)) (q (w 0x25c7fd83151ff2 0x1ff41b2873914b6 0x240c34384df154a 0x141c17886db0e12) (w 0x296a384c49f11f2 0x240c34384df0ad2 0xa245c78e170126 0x23e4283870911a2))))))) (q (q (q (q (q (q (w 0xbc436d8d07093e 0x1c2636d8ec68ad3 0x57c0688f731125 0x23d425080af1206) (w 0x22f423b87090ad2 0x17ca02ac055002a 0x23dc4ec8ac1160e 0x15417886db0cce)) (q (w 0x23fc00ac015117a 0x273c08c81d080ab 0x3e43b087050f8e 0x34dc429835f01de) (w 0x30aa08cc19b0cde 0x3b9408f41d18f4e 0x214c39c831d0f4e 0xa7e14f82030cda))) (q (q (w 0x11d22b4cf390909 0x11d6263869f1516 0x21444d485071549 0x3e475745f38cda) (w 0x10ec21c8019078e 0x29ac08f853d024a 0x13640688b27163e 0x21244d288530e72)) (q (w 0x1a7e33688511352 0xfe2384c50f19f5 0xf5466e47838a56 0x3dac515816f0dd2) (w 0xccc6068f23144e 0x22f21eac8bd019e 0x5b41ea478785c6 0xf5638c8c0d0506)))) (q (q (q (w 0x1fb23d4c2831d59 0x20762e487c78666 0x11c485485b8c8a 0x9d405048b3922e) (w 0x22ac5c38cc08143 0x22f41998ff084eb 0x240c36f827503ae 0x58444980f700a6)) (q (w 0x22aa0ebc8f702be 0x3e84449874f07aa 0x212439c870512ae 0x14c481866d10a6) (w 0x75c70688bd11ee 0x3a0ebc8ff0dbe 0xf0c28f8e711a86 0x111424c857119b2))) (q (q (w 0x8e406287d684eb 0x191408d8247184a 0x172439c876112ae 0x19ac18488531092) (w 0x23f443d88ab170e 0x207445e411b8d0e 0x46c1398a6f0c8a 0x3c20484c70022)) (q (w 0x39c42d4855101d6 0x109c2918d5f16f2 0x14c481857104ea 0x30cc0b084450932) (w 0x185c42d411b8dbe 0xdfc4e0834d117a 0x91e13982e9077a 0x12c2da81b10a81))))) (q (q (q (q (w 0x12e1748273048e 0x22f461b85f91619 0x19ac42987050c42 0x13bc38a88fb0096) (w 0x46c1de83bf0856 0x12642228c3302c2 0x240c47f86df03ae 0x14c1fe404b80a6)) (q (w 0x1c0474b411b91ea 0x46c45e8f7f02c2 0x27041bf411b9156 0x2cf445e41d785d2) (w 0x34408d827303ae 0x14c48188ff0dbe 0x3202025c04b11ea 0x4442fa411b89ae))) (q (q (w 0x1d5c7c38bf683af 0x1740eb88b902b6 0x11141fc80cf024a 0x75e63288bd0daa) (w 0x129c06b8ed70921 0x319445e81d711ea 0x141c20a88f70222 0x14dc29e889309fa)) (q (w 0x1ce44d289a918fe 0x19b4429884910a2 0x172471b41d791f2 0x22ac4eb86c311f6) (w 0x91e36a88ab16c6 0x91c17482730615 0x47c09280eb007a 0x19b442987390e0a)))) (q (q (q (w 0xd044ee42478daa 0x9d636a82e30e16 0x9d445e80cf048d 0xaaa0ebc1d7098e) (w 0x8161988a2b040a 0x23fc0eb8ee11205 0x91e02588f900aa 0x3194552850711ed)) (q (w 0x320442888931352 0x91c45e84df0cda 0x15447c81d71206 0x1d0a0ebc04b11fe) (w 0x2502123c36106ce 0x245a13ac449022e 0x25ac48942e38ee6 0xd0650789148617))) (q (q (w 0xd3614b8edd1e3d 0x32cc7ce83d1071d 0x1c843c88368871f 0xff636d861487ab) (w 0xd1c2c083930bed 0x10260c585af0ac2 0x1e8a253c5071469 0xa541d84541940a)) (q (w 0xc6e18d88068b53 0x92a2fac0371e9d 0x1fdc1b7424b8b5e 0x1f9451d82a28c43) (w 0x37c4438886d0e0a 0xc6e233831a8e03 0x1c2e1ad8f971e4d 0xc0c17687930ea5)))))) (q (q (q (q (q (w 0x345a3a7c5610b5e 0x28bc3a9c1bb10d2 0x2b5425847578522 0xb6c3b9c10b020e) (w 0x1a1c3ab8f25001e 0x19dc2bf8581006e 0x16bc2b08d090c5e 0x1194060895e8eaf)) (q (w 0x1dcc1cd83c308d6 0xdc51783d70d0e 0x82c30685810c92 0x1584684802d0e9e) (w 0x113c1e140c18b5e 0xf0c56c84a08417 0x7e4105800f0732 0x14bc06085e50bc6))) (q (q (w 0x1584684860d0606 0x18fc68b40c18b5e 0x3063ab80c10376 0x111c4bb8df11209) (w 0x1a5c66a866510b2 0xf0c0fc868715b2 0x343c5e285c90bca 0x183418185fb0182)) (q (w 0x3af42d785611a12 0x28e2060c02d117a 0x7e42f2858102ce 0xc0c060827d051e) (w 0xb445e85af0ac2 0xfb404040c19206 0x255c4d486a30a76 0x21ac43784cb09b6)))) (q (q (q (w 0x37c428387011846 0x28b424840818d0e 0x28bc148844d1a72 0x20447b84a30bf2) (w 0x59c01b81f503f6 0x18bc2bf85811b8a 0xc9c0608e511ade 0x22f42b286191206)) (q (w 0x158468485fb005a 0xe6447a40818b5e 0xe641f18d0e8183 0x16bc2b08dfb14c2) (w 0xa940638e7c8417 0x257c105800e87c7 0x14bc45b43ed8ac2 0x3a72227c08106d6))) (q (q (w 0x1f44af463f8d52 0x10240fa81f30ac2 0x2d5400746a9805a 0x128420481f30d52) (w 0x3424297802d0c7e 0x113c04085af0ac2 0x1c062fb8dc48813 0xa441e28a4918dd)) (q (w 0x126c25185f9001e 0x16bc2b08d090812 0x24321e2c44f0102 0x2a62204c9351d7a) (w 0x102443a89030d0e 0x18541178235013a 0x2ec2278d090936 0x16bc29783bd07ca))))) (q (q (q (q (w 0x343c2e480810ac2 0xe5c1a381830052 0x155c01688bd078a 0x2042d78561077a) (w 0x342205dc3c50012 0xf962d785611bda 0x272204c4030861 0x1584684840907ca)) (q (w 0x3021f2c52f0b5e 0x2ec52789031d7a 0xf1404085af0ac2 0x18fa040c02d117a) (w 0x6c47288dcb11ba 0x2ee2d7856105da 0x1f4a060ccef11b9 0xf163568d390912))) (q (q (w 0x347c5178581165a 0x14bc41a84a10946 0x2ec0168afb0016 0x10262b085af0102) (w 0x102468785ef0789 0x2aa41de840d05ae 0x347c25080c10b4e 0x1584684852f106a)) (q (w 0x30605d80810b5e 0x188418a8f1d0d7d 0x2c8c31388371352 0x2f9c1e2c3e510ea) (w 0xd1c2e4802f0052 0xdac68485fb1a1e 0x20405d802d15f6 0xf12204c5610b5e)))) (q (q (q (w 0x160459685c904f2 0x1024517802b0062 0x2bec33b865b089a 0xef45f9840d092e) (w 0x169c55481b705aa 0x2041b58d090bf6 0x128c060802d0176 0x1bfa018c5af0ac2)) (q (w 0x122c59781590976 0x2cba13cc36b0cee 0xec41698279179a 0x8d46e285ed0786) (w 0xeb46778b9103e6 0x16bc2b08d090062 0x30401680bb0102 0xb404081cb11ee))) (q (q (w 0x30616a8bf28063 0xc6468803111fd 0x1adc4af8dfb001d 0x18540f98dc50d5a) (w 0x2a5425184450986 0x16bc01680bb0936 0x72c47b42358ac2 0x8d4016808104f3)) (q (w 0x16bc2b08d090062 0xc6a018c8d10102 0x20401886cd1ca6 0x371c3f1403191a2) (w 0x2b6a040c02d1ca6 0x37140fc85e3051e 0x15fc56b8152846b 0x2abc11a85e5030e)))))))) (q (q (q (q (q (q (w 0x22f46b784a101ae 0x23942d78303005a 0x158404088f30d0e 0x113469c4187971e) (w 0x15842518a2f0522 0x35146f842358b5e 0x1a6411a88e7086e 0xdc1cd81f5077e)) (q (w 0x15fc2c08dc50712 0x17ec29781870c5e 0x15842d78d090c1a 0x20447984d7005a) (w 0x39420c3cb8f11ca 0x129c473431b8e9e 0x23cc34388bd0936 0x2d451743c588ce))) (q (q (w 0xe6438f81cd0946 0x20d4317857f0b02 0x2e447983c51ade 0x183445e818708ce) (w 0x1584684831b005a 0x23445c780310b5e 0x73616a8492830f 0x3a018c03111c5)) (q (w 0xef468b8a610d52 0x16bc2b083fd1722 0xf161758d1f0da2 0x184c5b887530769) (w 0x20d424d83c5036e 0x23741da43c585d6 0x6dc3098b710ea6 0x158468482eb106a)))) (q (q (q (w 0x2b3441a44098b5e 0x2e1c579444f85d6 0x11743ef8739024a 0x8441f28edd11ea) (w 0x19942c0802b086a 0xb5c11a8c6f1a96 0x7d41c4807d089e 0x10342d38701149e)) (q (w 0x10241fe8b91077a 0x1584684802d078a 0x347c36881870b5e 0xae01888d105d6) (w 0xbac2d7804f13ed 0xef40048556809f 0xd1c52782170316 0x8462d785611a1e))) (q (q (w 0x61c018804f0055 0x2cf4483402b91a2 0x22f41b589850063 0xbac68f86dd005a) (w 0x7d434c895e809f 0xed4380800f0782 0x168c1c983990376 0x13c1e282110b4a)) (q (w 0x2e3c01685af0ac2 0x13e1758d1f0da2 0x16bc0278b4d0061 0xb445e836b130a) (w 0x13e1758d1f0dba 0x1a8a0c3c49d11f1 0x35c34382ab1426 0x238c47a83c5864e))))) (q (q (q (q (w 0x62c01988bd1206 0x17241a38167042e 0xf96027802d1a1e 0xff6367849d0265) (w 0x343c2f683c311f2 0x15ea1f2c3e5075a 0x23a4483888101ae 0x20d2204c49d1162)) (q (w 0x104404e84090182 0x6dc5f38aa9188e 0xa41f285a70b46 0xbc10b818b0066) (w 0x1584687834702ce 0x16bc027802d117a 0x2e440f98700805f 0x2dc41d683c30762))) (q (q (w 0x158441a82d305aa 0x20d441d802d0b5e 0x15842fc8397030e 0x1b92060c02f0b5e) (w 0xf0a0c5c3b102c6 0x2adc34c4217872e 0xf7c3328dc503ea 0x85c007839b089a)) (q (w 0x20d4168818b0f76 0xb402784a31ade 0xeb42d280c1005e 0x61c2b085af0b46) (w 0x7cc5c88c3e8317 0x15842c08dc5046a 0x354a11ac02d0b5e 0xb4e47483c3179a)))) (q (q (q (w 0x1c0455481f31721 0x8d41ef82d30d9e 0x62c0c38d6f17e6 0x16bc2b0802f0182) (w 0x2344015804f005a 0x1e743278d8e805f 0xc9c1288c4f1532 0x62e7c588ac8183)) (q (w 0x239211acf8b1219 0x62c11a80c11f16 0x199421a88bd1dba 0x1f468b82d107da) (w 0x7cc0fa8b910a8e 0x158436789030e02 0x35bc01685af106a 0x72c37240c18b92))) (q (q (w 0xf7c060418b9226 0xef41f68c6e8183 0x2e4430a807d1a2e 0x371401b81f303ea) (w 0x62c36780c10b02 0x13c2d78d6f0ac2 0x193c66a4037805a 0x160415285c90183)) (q (w 0x27c40b3870510c6 0x10dc22e83590fbe 0x8420c5c32701ae 0x1b3c4894235805a) (w 0x2c63742d38396 0x1a6433283ed08a2 0xef41e0870103ea 0x168c0dd82d1076a)))))) (q (q (q (q (w 0xb4c11a80370b4a 0x16bc2b08d6f106a 0x127c3204037805a 0x34e211ac02d117a) (w 0xf0423287011596 0x158414d8211077a 0x264416880310b5e 0x15942c482350dca)) (q (w 0xb445e804f006e 0x16bc2d281bb0b46 0x190445e42118ac2 0x37142e48a988537) (w 0x16bc2b08b9103e6 0x248c4588251117a 0xd66481868711d2 0x1f448384650cc9))) (q (q (w 0x1c041c481f50316 0x6dc16883bd149e 0x26441ac85a71552 0x84411a88e90dca) (w 0x16bc2b085650b12 0x22f40278903006e 0x2344015802f005a 0xbc13c802f11ee)) (q (w 0x202017c8d1005a 0x17847d488071a82 0xde2d785610d9a 0xaaa03ec49f11f1) (w 0x335443287051f36 0x23a448383270d0e 0x3e444734081917a 0x13020c5c8bd11ca)))) (q (q (q (w 0xf1445e41b78d2e 0x20424e818b11ea 0x343c1a385c902ce 0xdc481804f005a) (w 0x17d40a9408180fa 0x18c402c41538b02 0x1b6424e85490a9e 0x10340db83c28317)) (q (w 0x15842aa80590692 0x3c1c4734059805a 0x56454c88e51122 0x169432382d50472) (w 0x85c252860d0816 0x22f42d786850d2e 0xc4c2b080bf005a 0xdc02c85450692))) (q (q (w 0xe6c14785c916de 0x7e405f818b0bc6 0xb436c81530bca 0x158424e85af0606) (w 0x1a5c25b8d3880b3 0x7e4147805909f6 0x1b640a985e50bc6 0x15842d78303005a)) (q (w 0x1f40408031006e 0x240c027802d117a 0x262c47c402d806e 0xac468802f005a) (w 0xac18d80ba8057 0x2b91a2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(3,220453289377796),(10,136905372475504),(16,841829453254155232924540739662),(18,62871669684270893737582734),(21,136904701681718),(25,1121514519010779269),(28,71335183677961896652873934),(31,1261029337617039367),(32,13209129821303330324487),(33,1026920227353051177),(34,138552692613170),(35,8120885333),(37,1013416031312355440),(41,139103321989303),(42,16711688304),(45,59847953106111429574983815),(47,66521930014727),(56,71939609662750368669941926),(57,7969952819275179122823),(60,71334740884036637108084869),(61,8301904120267162984468),(65,62870046294216368882516103),(66,119860794851527),(69,8523364137141049639047),(71,123709622493304),(72,139102583955577),(73,1139536064345866327),(75,9445602261634589638672),(76,68628007620304712102776319223770759174),(77,414377898384998420),(79,4612194984565821636688),(80,72846082603469412171366536),(82,154489772744754),(83,1139534415078555768),(86,1531274456545288211),(87,16979255381),(90,571997517233665424539738333316),(91,9445872502353862172860),(92,8892371100950639321294),(94,77379554463065167384551569),(96,14020088505350670950451),(100,222656809050118),(101,1531274456545533971),(108,1387164214124494853),(113,626472924366137529570195841204),(115,1026939476591943827),(116,633901773564549396598755860640),(118,68725315657781),(121,1139536064413343912),(127,3800484189479467655209),(128,1396163716931960851),(129,8486430124843388559510),(134,563016481458626601),(138,819742003734659205),(140,544992183452082217),(141,563016480385048607),(147,9335137998564702724284),(152,9334921798841399500947),(153,9445872500154771898583),(154,633901773380059439514267467926),(155,118209849516179),(157,207263646269448),(159,63145469517485875874379903688447328334),(160,33853944789819433645621292),(162,33854018585804027250196524),(166,9298289548613520146631),(167,9445872500154973249752),(168,1441255792191217705),(177,1013430327178879126),(184,454910294830161925),(195,136903762042976),(198,1121523314164293729),(200,1333127614860394513),(202,1950088878375641124),(204,45633423876103),(206,292767513970909190),(207,1396208799056568375),(208,6287802010311564371225781291073540),(209,7121289988698977591441),(210,871539107576426620995645063212),(211,6004321182253595113821105285267465),(220,33852062992223840661471248),(222,71939646596776408078729384),(224,1035927981531652233),(226,563016479713796137),(229,139103724535895),(230,65289927305006456356921511),(232,14647975868945192624151),(235,106115153993840),(236,828761849185280148),(237,226507784724567),(239,75264524615086170844102863),(243,9187518980838741319813),(248,1121520016703365303),(258,14020912673427523215380),(261,623997044287580282018370068613),(262,14363033721),(263,66800826099900788803485832),(265,77379554490089513994674321),(266,7261375016049396473581712483434500),(268,1441220604597706769),(269,63145470000283397004509128841547489340),(270,15905955972),(271,71334445664062866655125668),(278,4868328016146831701700284345737360),(279,131957436039345),(285,1819489987478298665),(287,277325772619590373231521382449),(291,405366852517462047),(293,75264155698213594986782852),(298,2535581006038903828712371236995137),(301,2398297428505179242500),(304,77380587498735597725679761),(305,1139543212245393585),(306,132503634845841),(309,106115355779217),(310,9335137974922451001521),(311,4612235513111626752041),(312,1711436586065436741),(314,529902719899391998714707165318),(316,139103724814516),(317,9445872497405053116589),(322,8560320698774942154901),(323,4888516330822665503396764843049092),(332,92914571714625),(333,14228553853),(335,544969093707898917),(336,27807507699143586621849612),(340,37782326446705681499455508),(342,1387155418031472676),(343,169333179736117),(346,136350046027841),(349,77380144848943670346965168),(356,1261054627659563013),(357,77380587498735597457416340),(358,106389051217818917315919916),(361,77682819084264536679022688),(363,8191322751510859112615),(366,828762948898177174),(369,1139537163924217958),(380,76472970819351584565633209),(383,13135342843908778795013),(386,194069977014277),(388,68727597793372),(389,1139533865389334624),(390,1788082989532782610),(392,124258908332187),(396,66526292402184),(411,1711436585461653596),(414,9335083949869669720237),(416,1139536064412590180),(417,633901471333126026384050061423),(418,102762089251001896788328454),(419,1121523316177797284),(421,210015110283311),(422,32988905898006),(423,93394131746692323263086636),(424,96718234938697844852793399),(426,463922444504473607),(443,633894216007104708911106392080),(444,4612140932571649646633),(450,633883637574033570398586331237),(451,12581165902558564524052),(455,881511235427155532821632942089),(458,218255138676740),(463,1121499673590669445),(468,1121523315305259177),(469,8707894651364685815941),(477,224306412503116),(484,13909408048608216727629),(487,4464575984431777759254),(490,2361444479903111413790),(492,9445746397715736666272),(494,68009715098090362155139208),(497,762601289559132622183368818694),(499,1040457422299537541),(504,210015110176847),(507,8377581055865370199753447348756550),(508,8191322758108935544991),(509,9445872513898734166197),(510,1139547610023682263),(512,9445746396616225054880),(526,139104865656919),(528,13209409044479287631951),(529,74962182511230070920511590),(532,1013428127954034847),(534,123709689569425),(537,9335174023513430990996),(544,8120606742),(545,14351972260597132320786),(549,1013430327178879111),(554,1540287703718486023),(555,6247705145132758223098010373619716),(556,9335174023513430991036),(559,27808430166961558508437516),(561,136903762026582),(568,1121518367436087494),(569,8560320691626237665413),(570,59155027340310336708069658296381251625),(572,13208364209366274596947),(573,106389641527148867842260996),(575,188022797295635),(593,8560329705974398378119),(596,1711436584253612092),(598,13221855373),(599,1585320401255948368),(600,563017030140936257),(602,56826586148181901351099326660969087020),(604,9335174029560744943764),(606,77380587557302186171629781),(607,106398017173120917380440084),(609,70126220951342823417462991),(610,77380587521267887567216724),(612,9335083925129450070164),(615,77379554463065167250063519),(628,77379554490087315307290784),(634,77380586962747859380019222),(635,1139547610492436564),(636,138553499295951),(641,1585320401255964703),(646,1585320400517718047),(649,188022595969055),(654,29017724957496355706208286),(662,1008928926910234782),(665,114860939934234693262360653),(668,1724931989905834064),(672,11843260105867508809769),(673,3579096234049386242052),(677,72846082535910472374550687),(687,213861857525859),(689,169337474703413),(691,8449568153646822473861),(692,115465033909145139824680982),(694,1860047126156468231),(696,8302007728900404772999),(697,13134590742768994590756),(699,633901773269419512416526049468),(700,72846340956972236466946222),(709,224855832305670),(711,103367253218159251729866791),(716,47832312872979),(717,127008962437172),(718,127008961380404),(719,123324527417623729115086924),(720,563016477566214189),(724,626465972267852926118792691858),(725,940872212958121493595920220206),(726,1085494519158710445),(738,4612194981816908365865),(746,8191327264456402460831),(749,1585329197751697425),(750,69219231389185426411004063),(751,37480722248663321169739820),(756,9445872508950931841197),(760,1121528813937238197),(761,68727597703255),(764,118209782145156),(767,13208377720165559361615),(768,13208377720165357707305),(772,4095641104608263618604),(773,1139536064413335652),(776,4501514517374382604375),(781,1265562078530912276),(782,7822248250201546596484),(783,1121520016770474167),(790,68727597809758),(793,68723033915400),(795,66524144721940),(796,1121502422369714326),(799,9187519004480456024233),(800,14228103221),(801,13134568224772871036973),(805,309517654545131344502293037076),(811,4169401061502011736081),(815,963886881375723584),(825,267425577478387965482737369108),(837,68009198521683606138953769),(838,115464480452784681483092044),(840,11363649242107861958661),(846,1139547610023395412),(847,66526963736631),(851,1711436585126035516),(853,1117010369560707136),(856,100066162040855),(858,4169256927622238224392),(860,102770058275970783923052564),(861,990910679572979859),(880,193520556703775),(883,106115557081140),(884,213856219611140),(885,153935184723973),(886,153937332576278),(887,554664543184246700757000372357),(888,136903760986196),(889,213858904293420),(890,222652312633348),(891,3318039),(892,224851335888900),(893,869295345544609958),(894,15385147558008749203476),(897,1265541735216627734),(898,3547445),(899,126035128835757662777286697),(900,66526963736607),(901,1819630175680634921),(902,3252489),(903,3318025),(904,3350793),(906,69219305189674169868632270),(907,3318029),(908,169333179719730),(909,176478126530639),(910,3318031),(911,68725987008565),(912,216057927548972),(913,999917878962077875),(914,4169401061502011752465),(915,3252503),(916,25993897505195122300600324),(917,3514653),(918,3350807),(921,12618969110134265028615),(922,1860180166660776015),(923,3514649),(924,3547417),(927,3416349),(929,3320765255823988736044),(930,3547421),(932,3252517),(934,3350821),(936,69521204589670399349014662),(938,1121528813736173783),(942,102770058244436240212721684),(943,1396146124611698710),(944,3547433),(945,10920720212157964410888),(946,1950091627557322772),(947,33249260523574189116170278),(948,4169428084752130695209),(949,222105241501740),(950,224854020571180),(951,990910129817288852),(954,220458121805900),(955,222657145061452),(957,3579091736498750930966),(958,15385147558008749203492),(961,7933045821429597528223),(962,10603913239),(963,106115288719412),(965,11474325221644538396692),(966,3547447),(967,9261301474976778084557),(970,139101174472756),(971,3350847),(972,196819494158383),(978,3547457),(979,1261074419808641029),(980,15385134050510213914643),(981,562996688168853554),(982,3252549),(983,3318085),(985,1720568579890094159),(987,3252551),(988,3318087),(989,1031444175731146949),(990,1333122117302255623),(991,1657386792527462447),(992,3726481021160122384392),(993,1878068121400131634),(994,1896082519909613618),(995,68727597793333),(996,14020088513049668231213),(997,1261100264304328724),(998,77379554476576516424859807),(999,70126220951332925597876358),(1000,3318097),(1001,1040432681274671254),(1004,1294391),(1005,207266331369573),(1006,217707194990636),(1008,8560320698775009263749),(1009,9335174030110769184956),(1011,103672178258014779611078750),(1012,3514711),(1014,68727597793340),(1015,10134429749),(1018,69823436044574056038678660),(1020,139096341798996),(1021,1612398075388420134),(1023,66524816048176),(1024,69292256807205571728195901653097193508),(1025,30528513261094473681895444),(1026,10134429781),(1028,3449189),(1029,3481957),(1030,37783101291044111051563044),(1031,14020088513050473963580),(1033,154487893975119),(1034,3481959),(1036,1153060607593504956),(1037,762589200042650530363560067078),(1039,8523368657784919023751),(1040,8855504620655411175605),(1041,68915560935102388437680265),(1042,114861087508179586625601596),(1043,76472970819351584565772492),(1044,4612194980714980483113),(1045,5111761501465298894218081038942376),(1048,4612194981816907989030),(1049,3481969),(1050,1121523316177961144),(1054,11843372695856515293204),(1055,4612194980714644938793),(1056,8560329705973257527465),(1057,77380587633869427754893516),(1058,123325045007327751536566348),(1061,563017031751532604),(1062,544968543817842708),(1066,544968543952085012),(1067,7969952807730374058131),(1070,871543943390372032053053014020),(1075,206725099487356),(1081,1022608294705032921024213737494),(1084,138552692973661),(1087,102769025258302657396310036),(1089,53332153114644),(1092,16980295765),(1093,1842126185061228564),(1094,1139547610493231285),(1106,1139547610426122409),(1107,1819630178901958709),(1108,9335016377178527531072),(1111,1878069770869030957),(1113,1035945576267456614),(1114,1720443783642538031),(1117,896316943107276935),(1119,77380144799408473028944017),(1120,563017030140878913),(1121,1139528367697477686),(1122,68725987008577),(1123,92368641400917),(1124,1540282755446259743),(1125,270245117116448776),(1126,309519165997576291463540981806),(1180,7464206541841105018671076584259600),(1181,2892073),(1182,2892057),(1183,4612122919273994035222),(1184,101167352160406),(1185,423386199433068552),(1187,3416421),(1188,113948047724718785959805015),(1189,963857191810539654),(1191,1387155418836803634),(1192,1387155418501275701),(1193,3383639),(1194,3383607),(1195,3416445),(1196,4612172460519632535612),(1197,4612235516962065334364),(1198,4612235513113774637133),(1199,1126024165952250003),(1200,2140070034720277184516),(1202,1071984270166614182),(1203,153937466810388),(1204,623994323909329235072704127109),(1206,423386199433068564),(1207,51682885140499),(1208,8412679167448890220630),(1209,633901773527669425848832401617),(1210,115461750888668854173417566),(1211,3383679),(1212,3137917),(1213,9445746396066402181280),(1214,4612194981816908087344),(1215,37783433377478385121067088),(1216,169328817643570),(1217,169330361245749),(1218,1157562001754161216),(1219,1139547609419489449),(1220,886432171481282703125365244007),(1221,1121528813870391512),(1222,2629753),(1223,5213094309532466498054025662046344),(1225,9150310206077084893214),(1226,2531613),(1227,1715933584797696041),(1228,1441187618913329169),(1229,1396198901304148006),(1230,549499634189058140),(1231,3449141),(1232,250083534935786620391442776072),(1233,14610114072242869878825),(1234,3416405),(1235,3579091739247865643028),(1236,3514721),(1237,3579091739246523285552),(1238,1531274456545263635),(1239,210015110414430),(1240,126457864577158),(1241,3449173),(1242,106397278551254632002863169),(1243,14094852763866106617878),(1244,77380144799411771899838671),(1245,3407993),(1246,544965795038658580),(1247,2793593),(1249,562997787881906196),(1250,4612194981816908087334),(1251,37783101318059662709833774),(1252,106115355779241),(1254,9335065917328211648672),(1255,1387138925356941332),(1256,193521630584909),(1257,7121289991448763293841),(1258,1616854396015837264),(1259,9445872508951536042172),(1260,140751985377400),(1261,959370087072440467),(1263,37783101318059662709833783),(1264,4169256917176542199816),(1265,574473397238435683150463410340),(1266,3416373),(1267,9445872508950931939516),(1268,2793781),(1269,25692699239112873404039188),(1270,1139532216391082190),(1271,108210888628097960200814670),(1272,3514709),(1273,1153058409375244457),(1274,13577312605486698831920),(1276,3383655),(1277,950360688727212182),(1278,4612231013362102345748),(1279,76473450434700799750308045),(1280,77379554463065167451660447),(1281,8043753310768959438996),(1283,1491102),(1284,8892375605649039736918),(1285,1026937271394009175),(1286,1572919),(1288,2211030262009598127979195036737580),(1290,8781695141208057848015),(1291,68725986746421),(1292,68727597662268),(1293,1391681012522254396),(1294,37783433282875301464145940),(1295,208915598680117),(1296,169336804188213),(1297,454892702778335254),(1298,34155880939183128199897108),(1299,208915598639164),(1300,14094924823110016024646),(1304,18135842865286575351300104),(1305,139103053717710),(1307,1026920232117870678),(1310,3449113),(1311,102770058298488782059905044),(1312,1121518367771648213),(1313,33854018585810625662386222),(1315,3137879),(1317,841837009372600742880777240582),(1318,193520556744735),(1320,12544348973407935283220),(1321,139100905971886),(1322,1661854653530554376),(1323,68725987065909),(1324,14020088513050473963612),(1325,4612235510914550038588),(1326,4612235510914415722556),(1327,1153058409308233897),(1329,563003285440004149),(1330,3689754181594427990020),(1331,828762948898160788),(1332,14020088513050473570349),(1334,13134545706772720951337),(1335,959367338091946117),(1336,9445872482560236576913),(1337,1387164214124494889),(1340,124828380101250448532160599),(1341,188572754493532),(1342,106115557138606),(1343,138551351550127),(1344,208915598770268),(1345,1531278304836354068),(1347,1139537714687090857),(1348,1531277205324841013),(1350,626466576952132673365574328488),(1351,1711436585461653564),(1352,68725315903543),(1355,3121433),(1357,1153058409375260853),(1358,8560320698774472663204),(1359,563017030140616757),(1360,1491009),(1361,1573046),(1362,193522435891294),(1363,226507784724574),(1364,8855482117502896029894),(1365,1585329197751713809),(1366,3137895),(1368,114860497212360430753120276),(1370,218254266122244),(1372,4612100396326377136148),(1374,1531274456545517588),(1375,13909259409475521249300),(1376,1121520016703365301),(1378,846777897163571333),(1379,153935319212039),(1383,131956697178221),(1384,1657454962584436784),(1385,1333127614860410897),(1386,117658348167263),(1388,1017933926738911410),(1390,563000536660975669),(1391,810716658913681473),(1393,968361341193601156),(1394,1711436584052219964),(1395,136901614182452),(1397,127005875298344),(1398,828762948428464278),(1400,869298094524858417),(1401,127004800630824),(1402,846777897297813668),(1403,1333121018260430853),(1405,5132024103121443089840328007811204),(1406,1387155418165714980),(1407,1153060606586691772),(1409,1121496924677243028),(1410,141303956250688),(1411,1153058408234655928),(1414,106115154485398),(1415,851279296895164548),(1416,89464680070542517336350758),(1417,217709342736460),(1418,14094969865704030462000),(1419,1265558230038773780),(1420,12886392990),(1421,3542180230654153293840),(1422,972895731307806868),(1423,186923486978116),(1424,105565331374134),(1425,79172421296209),(1426,1121499673590669476),(1428,13909353997715435724841),(1429,136901480063126),(1431,1294401),(1433,175930249584688),(1436,216195324652470280),(1437,8892344074404938391697),(1439,414377900465373204),(1440,117660629778487),(1442,196819494412335),(1444,1153058408301519017),(1445,4612194984564613455913),(1446,1121523864994226360),(1447,1085494519158989007),(1448,115154353777909426801123369),(1449,186925366042709),(1451,8597155632980245651604),(1452,1153058408905760952),(1454,8302007727800624390277),(1455,68725315903553),(1456,68725315903548),(1458,1720442135448969310),(1459,1531292598487629844),(1461,1153058408905744568),(1462,136352327729207),(1465,77380587498748243787415740),(1466,1121520016703365304),(1467,1607853794636169276),(1468,8523409190731657134287),(1469,1013430327178879174),(1471,11437445226701668032534),(1472,15385147566807594008612),(1473,1573022),(1474,68725181661244),(1475,9664012297),(1476,8523395679932774604932),(1478,77380144799411771631329440),(1479,1121528813735911607),(1480,131957435981998),(1482,1612350795918647366),(1483,1657386792527913008),(1486,77380144799408473029337248),(1487,222105711386670),(1488,4726373431238916359465472586301590),(1489,8412688192243149996164),(1491,9445602261634188107936),(1492,101167352135703),(1494,1040432681274720431),(1495,563017030879060050),(1496,68727597604924),(1497,4612235519711112765522),(1498,9445872513900143747260),(1499,1080990368634101844),(1500,1035945576267300947),(1501,1044962122310688903),(1502,4501514517374382620764),(1504,68725181661206),(1505,1022420481855627428),(1507,77380587521266241387331744),(1509,309519166071345247860969291820),(1510,986407080079646870),(1512,1873557925038669862),(1513,1711436586065502273),(1514,8449437547608159715461),(1516,1612349146651205670),(1517,3375225),(1518,101167351906343),(1522,12214525975),(1523,8855301943827497287845),(1524,1121520016770474168),(1525,1139547609218089056),(1526,131951059410985),(1527,9445746381770670342303),(1528,8892375605650314879142),(1529,1076479072627450006),(1530,9335065929974743187604),(1531,139101174472878),(1533,31133566403653505653219348),(1535,1135007166018068534),(1536,16911966269),(1537,37783101318059662709923844),(1539,1130533264211607716),(1540,77380587570812985120686244),(1541,77380144799408472895103136),(1542,169333179719716),(1543,125355601207437),(1544,1121520016770474165),(1546,4612194981816639930460),(1547,1153058408301519029),(1548,153937332477957),(1549,9297667975439354175529),(1550,3136320334185749331972),(1551,563003285574426655),(1552,414377899525849108),(1553,563003285909987388),(1554,208915598639163),(1555,4612194980716322758697),(1557,218256749289476),(1558,963857187447693335),(1559,13208377720165559099433),(1561,9445818456958974992544),(1562,1837530776884428881),(1564,34155733477832071730741252),(1565,10921215642202641129513),(1566,4132476041012858945552),(1568,18790817797),(1569,15237433991081509568534),(1570,68725315903510),(1572,76473450488747290592059524),(1573,968374537145335967),(1574,27179261958),(1575,1441214007528095785),(1578,7707625168553152713035555084550220),(1579,15436669071),(1580,37480722248671019093557292),(1581,1531274456948449300),(1582,184668477859217416),(1583,9187564039927108141225),(1584,130307430326404),(1585,968375087236792479),(1586,968380035039142047),(1587,544961945942654984),(1588,23623114843),(1589,193520556793941),(1590,8855482117502895767718),(1591,623994323909329235074583462020),(1592,126035018155287723565793317),(1593,1788082989398564895),(1594,153937332396051),(1595,869298094457921700),(1596,13578406981846893895725),(1597,1837662169597747281),(1598,1139534415213011077),(1599,193520556802079),(1602,55617339755601603964158039),(1603,8523368657785120546951),(1605,1121528813736100033),(1606,563003285909766175),(1607,1585329197751697485),(1608,1585329197751640141),(1609,222657614962764),(1610,544961945942671368),(1611,8120352788),(1612,13208765033581937877033),(1613,7932964725840985636894),(1615,10000211990),(1616,217709812637772),(1617,1860048775423967270),(1620,9187446928742395822239),(1621,869298094457921684),(1622,216195324518236168),(1623,1720568578346590287),(1624,1121517267924459668),(1626,841829755485587614731245502468),(1627,13209454080476299665487),(1628,1468220762757849127),(1629,1612345298024800335),(1630,1139516820879220884),(1631,63477898181175538368174589953589231692),(1632,8120352776),(1633,175926222888977),(1634,1459212464192790532),(1635,77379997225459182223335584),(1636,1531279404817883141),(1637,1603340847884836932),(1638,1139516820879220900),(1639,8376914974006278891119924023509068),(1640,66526963810396),(1641,108207052182773762571952211),(1643,1040457422433755271),(1644,123709890928846),(1645,66526963794000),(1647,563017030879158366),(1648,1139547610023657656),(1649,9335178533710866424028),(1650,633901773121827541580049457358),(1651,9445872513900143747292),(1653,3579091739247999860758),(1654,68727597703262),(1656,1139547609419489464),(1657,1139547611097399480),(1658,69521204589670402033369222),(1659,968375087236694163),(1660,4169459609949858037808),(1662,1013431426824708302),(1663,37782510954696409709248534),(1664,3689691126247949647876),(1665,68915560935102388437680260),(1667,1153058409979633848),(1669,72846082639509208333557920),(1670,1153058409979617464),(1672,824246153117843588),(1673,100615985488004),(1674,972895731307823254),(1676,136901480063111),(1677,1153058408301600951),(1678,1121527164602982497),(1679,1153058409308528824),(1680,9335174015816044126392),(1681,1720437186371412047),(1682,454899300049428488),(1683,68727597834341),(1684,9445872506202488479932),(1685,1589824000480477237),(1686,7969961830873688367239),(1687,1603340847884836900),(1688,3579091739248268337174),(1689,1531276106215890964),(1690,1540278906820018231),(1692,1126026915805282482),(1693,1387141674270367764),(1695,270245118055989268),(1697,990910679573217413),(1699,18790916118),(1700,136351656640577),(1702,15237519568273140015145),(1704,169337474687026),(1708,66524480462901),(1710,1607818055877165076),(1711,972895731106570390),(1712,1121518367436087446),(1713,153937466695687),(1717,1153058409173917865),(1718,1153058409979633880),(1719,1153058409308528856),(1720,999917878962176135),(1721,8191327264457945768071),(1722,1121518367436087431),(1723,8523395679382683246727),(1724,1121528813937500375),(1725,76473819383094722090934476),(1726,12080816263),(1728,1139543212782297220),(1729,8191322758109539254407),(1731,1130525566757953671),(1738,1135039063399170237),(1739,9150310206077084893239),(1740,1121523315305283753),(1741,13577312605486631624745),(1742,1153058409375342773),(1746,68727597662261),(1747,9335137994716412084412),(1748,139103322218702),(1749,1139547611097530552),(1751,72845455396146612939251857),(1759,1837528577726980174),(1760,405366852517552172),(1761,1153058409375604949),(1762,71335183677961894102401192),(1766,563010433071169621),(1769,762589200042650530362150666244),(1770,4095582550116190863404),(1773,9335137996365679403184),(1775,8120336392),(1778,153934379515921),(1779,30830006751651893837357065),(1780,1540284404713701431),(1783,1720497661390233703),(1784,1720443784515035223),(1785,193522435891280),(1788,1121523865061089449),(1791,4464621029224144510998),(1792,436900846740611092),(1796,9187514498681872752846),(1797,1139534415213011092),(1801,500916249433740749382317311395753055584297),(1802,188022327394323),(1805,202317723697199),(1807,1261055728110698504),(1811,31133160660864922755940356),(1813,15385147574503235821645),(1814,732948758531360015135107252228),(1815,131947905556497),(1817,1139534415213011140),(1818,15385071001762416369684),(1820,125358352932996),(1821,7464233777429770628539699872514124),(1822,72846340961463739788607638),(1823,210014103625815),(1824,1720563081526566943),(1826,3505273228957730586668),(1827,1387155418501308469),(1830,193520556818509),(1831,1139547611097530584),(1832,1121522215793647785),(1834,98966181159044),(1837,5132024103121443089840328007811207),(1838,141303956119607),(1840,1387141674538803220),(1842,17531416839961858464342022),(1843,1139547610023649464),(1844,77380587552798587014054061),(1845,1612349146650796070),(1846,124833028351988749761298454),(1849,11363649242107862130708),(1853,67103352950438941372235908),(1855,13577312605488510918735),(1856,1697924137312157775),(1857,544997681681367081),(1858,105565801316527),(1862,188022327492639),(1866,34156250045217882449068076),(1868,544988887064780841),(1877,1711471770639147109),(1880,66526292385823),(1885,31131795439656287464644612),(1886,563003285440045109),(1892,162179173105668),(1894,563012082606710825),(1895,13245325257006199382081),(1896,34156176249234388490338350),(1897,4612194981816908169281),(1902,1474581),(1904,68727597703221),(1905,2140070034720612728836),(1906,261239017910231044),(1907,1720442134777831503),(1908,153935184994309),(1910,13134536697925339521029),(1911,103916332499085),(1912,1788082987385126916),(1913,1139547610023633080),(1915,6896247072203837765530578852036612),(1917,1333091881135185928),(1918,1711436585126060123),(1919,224855966539780),(1920,27203708975711765798461486),(1922,1720443784716410974),(1925,30829748429675369062522886),(1926,13577312605485356417069),(1927,27112513580),(1931,1837662169597747294),(1932,196819494387759),(1933,116561924366473),(1936,7342632904285098229892),(1937,1261055727171174407),(1939,1819630175680692265),(1941,66526292205588),(1943,123625283092460846325055492),(1944,15237452008780970213426),(1945,1657439573716639854),(1946,37782363340203724858834988),(1947,14094852772111974023247),(1948,210015110160455),(1949,14020088513049668362285),(1951,1121512868065763509),(1953,66526292115475),(1954,1261030437128667143),(1956,1121522215793655977),(1962,562997787881906229),(1963,11363649248705133223956),(1964,945894395664112099661947134046),(1966,11363487112520941248532),(1969,1783494178157273166),(1973,1387137825308483604),(1974,13208364209364596613161),(1980,36573769570976976991485972),(1981,98530332310453589293457414),(1984,828762947891486855),(1986,13577312604387119996969),(1991,9445746381770938843295),(1994,1153058409173934249),(1996,824246153117745284),(1999,175926222889001),(2001,1153058409308151977),(2002,7121262956101197283358),(2003,1031427681043259561),(2004,1139547611097522392),(2008,13577312601638340788271),(2009,3579082729299831341076),(2011,3689713644246086500356),(2013,124828380101270790168436830),(2014,11807303351597028188180),(2016,123157516910657),(2017,124806919282838),(2018,1153060608063275196),(2019,8191286701821508370577),(2021,193520556793943),(2022,2398351478297777455108),(2024,188022595969046),(2027,77380587588826833874542796),(2028,1139547609419489463),(2031,16980279383),(2032,9335083949870810767524),(2034,1720437186975457367),(2037,270246217768943636),(2038,3468379732013882720276),(2039,423386197755600918),(2044,9445818439364976746665),(2046,153937466810421),(2048,224853684822022),(2049,77380587593335930254500013),(2050,77380144848951916751347888),(2051,1139541013222342862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1984420848d0c7d 0x6c417682d905be 0x1212016c5b71bf2 0x324c453402f94f6) (w 0xb601688d08063 0x2e0471a80c308e9 0xc3201bc16f128e 0x309c481404f88fe)) (q (w 0x3041524059815e 0x20631c88e280fb 0x3941cf8a7d11c5 0xa245d680810162) (w 0x29f2040c8d105ce 0xafc47180bb975a 0x234417382890102 0x127c60888e28103))) (q (q (w 0x2e1c35a40818102 0x2d7413a80eb07ba 0x25045f38c0f0066 0x29fc5818b571046) (w 0x3c1cf80e1062a 0x127c07386811a32 0xdac17382890d36 0x2b3c5a588f48067)) (q (w 0xb401580810066 0xce01688ab11a2 0x22f4199883f11f5 0x2fe24f861e8103) (w 0xb401580811155 0x2eb452940338066 0x20617382891e7e 0x30647d8a2511c5)))) (q (q (q (w 0x54e45e8edd1156 0x22f40a9832511c5 0x14c016802b0102 0x206019890311a2) (w 0x1b3c24f8c1701c5 0x240c040809311ee 0xb4468802b0066 0x5bc4f288008067)) (q (w 0x20426387068103 0xce01988fe82a7 0x1fd20c5c64d0961 0xa445d041b78bf2) (w 0x23ea0fac5f9036e 0x752108c9031052 0x1d6c6278b111bce 0x85e128816f0f3a))) (q (q (w 0x5c44f080611f99 0x28940b7825111ea 0x234417588e2846b 0x22ac19280c08473) (w 0xb401582391dba 0xb9c45e82eb11fe 0x84447140c191a2 0x198c0c684928423)) (q (w 0xb4455423985be 0x3c0dd89fa84eb 0x1bbc0fa41b7836e 0x11145a68d611abe) (w 0x44411c8ca885a3 0x6dc22681f48473 0x21ec5388044836f 0x19d447a80d70cae))))) (q (q (q (q (w 0xb5c27e852b1552 0x9f433082df031a 0x126c6328ca9117a 0x7d624d88f4808b) (w 0x31d437085031871 0x1e0403087371352 0x35c00882ad0f82 0x6ec45e800f02de)) (q (w 0xb7c595827d0522 0x9d40fa81bb85b6 0x224c46888ff0182 0x23fc0608275008a) (w 0x11601588fb11a2 0x8e447d81bb1125 0x11411c82d111ea 0x30447f803311a2))) (q (q (w 0x23d2022c2750056 0x22520a5c14b05a2 0x357c4f641bb85a2 0x6dc47a84451a86) (w 0x10c45e41b78d02 0x6dc23b821103eb 0x52e0a581bb179a 0x279415682830469)) (q (w 0x22f40b780d7042e 0x23ec0dbc8e30086 0x23442c4814b08a6 0x30423b88ff0066) (w 0x52e02282750056 0x11dc47f8589036d 0x126c02282750056 0x23d401588fb0296)))) (q (q (q (w 0x2e0a022c14b0936 0x52e46880450222 0x2ee14480bb073d 0x1b4447d84f511e9) (w 0x240a0dbc0eb1a42 0x9d40db81bb9d9a 0x2ec45e802b11fe 0x30402285f90296)) (q (w 0x11601588fb11a2 0x24540e5871f1259 0x52e0158297008a 0x52c47b81cb0375) (w 0x22ac14b804511fe 0x3464007414b805a 0x2ec68180df036f 0x306c47d41bb8512))) (q (q (w 0x22ac04981bb11c6 0x1b920ddc8ab0086 0x10c2508c171fbe 0x192a108c8ab0376) (w 0x2bc48184d7159e 0x59c47d88f5086e 0x340c53e80c3164a 0x10c10880bb175a)) (q (w 0x22f445582890376 0xac06080450296 0x23fc01988d1005a 0x2892016c03311f2) (w 0x240a019c325019e 0x370c54d82790536 0x23e401685b30db2 0xb42d988f91af2)))))) (q (q (q (q (q (w 0x3e8c468404391a2 0x10c0c681cc808b 0x27c405640bb91a2 0xf403287810e52) (w 0x13641ae8f57069a 0x23d406b83251a4a 0x238c45588fb02de 0x10c01584770936)) (q (w 0x1142d98a9b117a 0xb468382eb1ada 0x9e4481404591a2 0x1142d98a9b0183) (w 0x12fa022c8d1005a 0x52e39b89f11352 0x126c4718ebd11e9 0xbac6b6804311ee))) (q (q (w 0x2a6c45e80451a0e 0x1c7c01685b311a2 0x234454d88bd008a 0x11601685b30086) (w 0x1120a2c3f50289 0x7d20c6c02d160a 0x22c00741bb9d7a 0x6c467b828903ce)) (q (w 0x10c56f88d105da 0x6ec45541b1831a 0x10c01588f70362 0x18d403c41b1831a) (w 0x259443d84c7001e 0xb844cc8a270522 0x2794382879d10ca 0x280c2f580c30556)))) (q (q (q (w 0x44471e8bcd0786 0xd74193816f1126 0x321c45e88ab1412 0x126c17382ed0176) (w 0x23dc47a8445169a 0xb42d9802b11f6 0x6c40c6804511a2 0x1e636689028057)) (q (w 0xac016c02d008a 0xb434380431182 0x16cc2f8402b831a 0x10e00585a8805b) (w 0x18543e783bd1cb5 0x19ea022c5611722 0x37c16140bb8d9e 0x1b6c6b6418d851a))) (q (q (w 0x6ee17a8d988363 0x736222849b08d9 0xd1c1c98d9513c5 0x92a0f3c5610b02) (w 0x8462db856112d2 0x85e34a82931a71 0x8d627889730ab1 0x8e63688d9d0395)) (q (w 0x92e1d6852b08e1 0xac16386130089 0x2a741a342758b5e 0xa6e1ab802a8523) (w 0x111c69c82b10d81 0x30b2156c69309da 0xd5c47442b181fa 0xb565678cde85a3))))) (q (q (q (q (w 0x283401543038a0e 0xc6e1288b328627 0xc0a1a3c9711225 0x28da181c8f90d0e) (w 0x2d7c481434988ee 0x1a640fb81bc869b 0xa341df8d39029a 0x20ac2b0800f18de)) (q (w 0x23e20a6c02b058e 0x1b7441a83a90692 0xd1a0dec2f10cfe 0x1b740de89030606) (w 0xbc467888350cfe 0x6f645e83a90626 0xac2d985f11419 0xa420dec1bd117a))) (q (q (w 0x23d2148c5af0ac2 0x222448143039112 0xd26057834c868f 0xa442c08d950589) (w 0xecc0a68189050a 0x23d20a6c82b090e 0x311447c81bd093e 0x2a34481802b01fa)) (q (w 0xbc436e8d1f14be 0x6f447c88bd0626 0xc4c47c8ac111ee 0x5342504291917a) (w 0x14bc0de802b058e 0x16bc2b0802d0522 0x22f41788d1f0da2 0x5367178884805b)))) (q (q (q (w 0xd3627f84cd1a61 0x6f40c081e70421 0x79e2db88bd05e6 0x22f2108c0550625) (w 0x25a179c291146e 0x19e445588e30e4a 0xa440de88bd0cea 0x180c4e343598422)) (q (w 0x256c4ce835f06c6 0x141c343834d09be 0xa44108802b01fa 0x1744c781a2872f) (w 0x21ec20a811d02b6 0x292c2ed853d01f2 0x218c39c89b31352 0x344449886510be))) (q (q (w 0x23d41b286a10a16 0x137c56788fb05aa 0x1b9434381e70056 0x14bc2db88bd13e6) (w 0x1a6c10886190522 0x4760de839708c6 0x94460085411665 0x22ac47a802d11c6)) (q (w 0xbcc2b282110d36 0xe5c23184df023a 0x1a82016c291037a 0x476343886313be) (w 0x2b1c60c858b1de1 0x27c41af811c8347 0xd5c44688e2823b 0xb448188bd0056))))))) (q (q (q (q (q (q (w 0x16dc2d782f283cf 0xb448180af03ce 0x8e41b2835883cf 0x141c1ab88e3114a) (w 0x79c37880fd1206 0xb414881bd0056 0xb414b8278805b 0x186400a8312837b)) (q (w 0xf0c0218afa83cf 0x7cc0fb8dc50bda 0x16bc68e804504ea 0xa5c01582c70ac2) (w 0x52c3c04043805a 0x10c47d80459ce6 0x9fc18988a51156 0x72c37880d708c6))) (q (q (w 0x79c015802d052e 0x1a6c060849d11f2 0x34e2021c02d052e 0xe20a5c4470d26) (w 0x52e14a814b200e 0x29ca0f3c449042d 0xbda108c75b13ca 0xb1c33d867f0b6e)) (q (w 0x10c01682970056 0x13f4591853a842f 0x38e41b880a31482 0xf840dd881f00de) (w 0x26a46788373073a 0x1b0c18a82a50f02 0x11146a181cd18c2 0xac13f86d10aca)))) (q (q (q (w 0x92c5198cb10186 0x28e02a802d0086 0x224c45580f51445 0xac016827f0146) (w 0x72c47b80430376 0x23d4189802d052e 0x10b46d485588147 0x64211cc161017a)) (q (w 0x5bc11c887d0422 0x1b3c2db8217115a 0x243448383fd0176 0x72c015827f120a) (w 0x10c7d4802d052e 0xbe447c41cb8146 0x8462b2804319e2 0x85c11cc3571309))) (q (q (w 0xac05181cb0422 0x2d43dd40a38d36 0xf9c05ac1cd001e 0x130c17b8a3319ae) (w 0x11142b085af106a 0x85c36782d3123e 0xb414b802b058e 0xbe448f41cb8086)) (q (w 0x72c67886d11ade 0x35bc47d41cb8086 0x23aa108c0430da2 0x52a13ac2110536) (w 0x18541da81f7001a 0x3a006c5611552 0x31b40fc81b303ce 0xac163800d0c26))))) (q (q (q (q (w 0x10c7d4802d052e 0xf9c54385af0ac2 0x335c51980b4801b 0xf9c00684450986) (w 0x16bc41a8d1d05ee 0x72c10882750ac2 0xb414b802b058e 0x3605188f50086)) (q (w 0xac6b786d11419 0x11445540a38086 0x9fc47188fb0376 0xa6c05180d70086) (w 0x116015802d001a 0x3ac263861b0f95 0x196c21a84951086 0x2de41d68523017a))) (q (q (w 0x28e09980d70786 0x1f6405ac15f099d 0x35bc0de88f90146 0xac01681bb0da2) (w 0x11400680431f52 0xac34d8238801b 0x360068217008a 0x1a1c0158a9f0059)) (q (w 0x11602a88e28087 0x240a051c00d1205 0x240a021c00d0086 0xb413f800d0c66) (w 0xc1c097414b8056 0x3d461581470e76 0x1e043958333019e 0x6408f827f0e32)))) (q (q (q (w 0x1eac23084390876 0x27c439b80cf09ca 0xb413f87190f02 0x240c0a588f50056) (w 0x3364520414b801a 0x226a0ddc44516f2 0x11b444f8393151e 0x147c1e184ef06ca)) (q (w 0x11145bc81bb0a4a 0x2d020ddc98b0056 0x2a3c48a8d6f0dba 0x1c1443281bb1232) (w 0xccc015827f0e32 0x6ee0a5898b005a 0x20941c484c70399 0x202c19985cb0d4e))) (q (q (w 0x1c6438288650efe 0xb413f800d1206 0x14a401c41bd8056 0x16bc10585c91712) (w 0x6f448f86a30ac2 0x1c1443283330c32 0xd9444c824b0d0e 0x9fc00689030e32)) (q (w 0xb4201cc02d0056 0x244c01c89230362 0x240c0a5802b0376 0x126c489400d801a) (w 0x10c0a5800d093e 0x379449e85da801b 0xb3c1138f0a8073 0x31c08f872f12aa)))))) (q (q (q (q (q (w 0xaa002c27f000a 0xa5c76e800d12ce 0xb413f80a5005a 0x2a3a006c0a30056) (w 0x2452015cf0512f2 0x3992016c89b0a4a 0x238a021c0490446 0x186402a80a38532)) (q (w 0x127c47a849d11ee 0x52e14c88f4814b 0x3f406b878b033d 0x3e546b588d1117a) (w 0x52c47186dd11f6 0x127c24e88f711ea 0x1a1c05288ff1766 0x23d405784371206))) (q (q (w 0x29624e849f11ee 0x29462f8acf175d 0x240c34384370aca 0x28a0a5c8f5015e) (w 0x28e47a814b05ea 0x18943dc81fd1e1d 0x202441989ef1a5e 0x25fc42f88611976)) (q (w 0x17f4767855d066e 0x3d8a0a5c6870b96 0x9541f989ef0f6e 0x3b4c2fe814b09c2) (w 0x238c47f89031d9e 0x14bc36e86d90d9e 0x67e00688fd0aba 0x2940cf8b491541)))) (q (q (q (w 0x238c17a8b74833f 0x23d405188f7033e 0x16f405286808147 0x28320cfc0a311f6) (w 0x23440cf81b185ea 0x29405188fb1ca2 0xbb40d888d08147 0x234453781b6833f)) (q (w 0x67c052885706ae 0xa746e941b18146 0x7f412087c50e0a 0x11e4432885f02ea) (w 0x203c406897d074a 0x15747678ed30056 0xd5c4688e5111f6 0x1a1c00688fd0bfa))) (q (q (w 0x10a4597402b864e 0x23dc0dbc8d102eb 0x22f401581bb86ae 0x29462f88ff0362) (w 0x28c0cf8ef31206 0x238c36e89d88057 0x294333819f0056 0x28e367814e8057)) (q (w 0x25fc42c841b199d 0x15742fe85cb14b2 0x275465f40a58d0e 0x3b9c05284db0a62) (w 0x172c343855d1e0a 0x1a1c26b8610814b 0x2962fe80a4829f 0x520cfc2f11179))))) (q (q (q (q (w 0x1eec23640158c32 0x127427484708363 0x72e1df8fd6837b 0xcda0e6c5391e09) (w 0x2672052c0a512f2 0x2b1445e41e78c9a 0x145c1b185aa83fb 0x38fc4d7835f0792)) (q (w 0x25dc42489570d0e 0x351a105c66d108e 0x148c0ef4211872a 0x85e21589fe83bf) (w 0x195414082250969 0xa947de84cb06de 0x279437e89530f46 0xc9c398872f0e6e))) (q (q (w 0x89e1938ab88447 0x1bf211ccb2b1179 0x88e398822309b6 0x92e20d85d112b1) (w 0x296a12ac28d1179 0x22f213ac6890996 0x8943144279873e 0x2a3c1f1428d8c0a)) (q (w 0x1a1c534831f0502 0xa5636a85e88523 0x3ef214cc19b079d 0x2194558429b819e) (w 0x1d140a4429d8fbe 0x22f214ec4e5053a 0xaf445e417b82f6 0xb0616088bc857b)))) (q (q (q (w 0x22f215fc2bf1179 0xce445e42d185ce 0xb5619f88bc85a7 0x22f2161c2c31179) (w 0x37c45e42c5858a 0xade15b88bc81bf 0x22f2070c0e11179 0xbbc45e42b98572)) (q (w 0x5fe0bf88bc85cf 0x22f2172c2e51179 0xacc45e42898512 0xa2e14588bc8567) (w 0x22f20c0c1811179 0x62445e4185830a 0xbbe14b82fa8313 0x22f2178c29705ed))) (q (q (w 0x250445e42f395ea 0xbee58188bc85ef 0x22f2183ca9b1179 0x294c45e41d983b2) (w 0xce65ea88bc8627 0x22f219fcbc31179 0x32f445e4359961a 0xe5e66688bc86e3)) (q (w 0x22f21cdcc771179 0x39c45e439d9956 0xe7e63288bc81cf 0x22f21d2cd191179) (w 0x25c45e437786ee 0xea61fd88bc812f 0x3a121d8ca671179 0xa5c14343c5852e)))))))) (q (q (q (q (q (q (q (w 0xf3e7d388bc850f 0x22f21eec9cd1179 0x223445e42cb8596 0xf8e7fc88bc87c3) (w 0x22f21d5c3ab1179 0x152c45e43e588e6 0xfb660b88bc87cf 0x22f21fdc2971ca9)) (q (w 0x208445e44098d76 0x104614b8b0e8817 0x22f2216cac11179 0xa5c071444793b6) (w 0x1ce14b807281c7 0x35f2224c4c91179 0x159c45e444f852e 0xcf619e88bc88a3))) (q (q (w 0x22f2232c6fb1179 0x17c445e42dd85ba 0x11b64f188bc88cf 0x22f20c6c18d1179) (w 0xa5c060426d84da 0x3a607488bc8183 0x22f214bc5ad1179 0x5c3ae42ad855a)) (q (w 0xac464b44738032 0x242a23ac91b11aa 0x3d1223cc90f001a 0x1454123448781f2) (w 0x25dc58a44898a36 0x122e4278833108e 0xb2403280230ec5 0x123661581208593)))) (q (q (q (w 0x37606e816d1379 0x11d2252cd330a39 0xb3a253c15f019e 0x164a25ac27f1dca) (w 0x12d225bc45b0ca2 0x12d60b6816906be 0x3bf418082251e01 0x255c3f68e810c4a)) (q (w 0x26bc42788331092 0x19ac1e4884712ee 0x146c62a44bb8d0e 0x10041e144c18a2a) (w 0x313a261c6d7178e 0x11140d844c9907a 0x5cc40644cb8932 0x136c12544e98662))) (q (q (w 0x254c51e804e8497 0x3c9c027c79b0f3e 0x133428387771626 0x31344b744cd89ba) (w 0x3c3c3ee8d63156a 0x3e7c1ad8c4106a6 0x141c266871b1026 0x204c3fe82cc899b)) (q (w 0xb361ad8f9f0e72 0xc3226ec0c512dd 0x13e26e804f059a 0x1f64f2895700f9) (w 0x190a166cd4307f5 0x360471944ef8402 0x240a093c12718fa 0x14c46844f5815e))))) (q (q (q (q (w 0x238c48188f909f7 0x1eea27fc35b06c6 0x12647198d5f02c6 0x269435c4163888a) (w 0x184633450393ca 0x9f613e82c08a3b 0x17f47678bdd17b1 0x14c626b80a48a53)) (q (w 0x33c69d829f139d 0xa7e33688530e0a 0x3ec21f3c15f07cd 0xac446a4539847a) (w 0x15c45d45418d62 0xa6607e82988a8b 0x108a2a3c5750585 0x2282211c1930336))) (q (q (w 0x64c381454b86ca 0xc9c264454f823e 0x155e2fc83588993 0x222a2b3c5071829) (w 0x4002186c30d018a 0x26da2bac88b1ac6 0x254c4bb85070bfa 0x254c28389b68af7)) (q (w 0x3aec153457f92ee 0x9c1074589838e 0x3f41b4420f810e 0x167c21e87970902) (w 0x2194534443d9486 0xd3e3438705069e 0x39922c5c68d074d 0xc5c73040498092)))) (q (q (q (w 0x84e21782128b3f 0xeda03dc0d100f5 0x168e24e8b7b0896 0x123c2a8878f0109) (w 0x146c1dd40858cb6 0xf042d145158a2a 0xf1c43f451b801a 0x37bc66945a388c2)) (q (w 0x23422d4c5fd0c9a 0x279a2d5c0530c6e 0x2c08a45ad89e6 0x150418a8fea8017) (w 0x108a08ac15f058e 0x8dc12e88ab0cde 0x255442882cf0326 0x7e408f872f0e6e))) (q (q (w 0x15dc22c85ef0d2a 0x454211cd290d7e 0x103c20684070a82 0x57c13f82c70a46) (w 0x101e36b84f10802 0x13c413f86d70845 0x2fdc2a78236881b 0xb1c2a0840d06ea)) (q (w 0x125211bc15f04fe 0xffc11b8c7d07f6 0x101c2a884050806 0x30c36b84f10802) (w 0x111408a86be846f 0x30c11b88270cb6 0x1b5c2788401077a 0xc540678fea822b)))))) (q (q (q (q (q (w 0x196c22286bf0a82 0x10040af811508de 0x45636b84f1058e 0x45424c8091011e) (w 0x2bf208ac303011f 0x27944aa8237896a 0x2fb40e9875b0eb2 0x22ac5c3819b11ea)) (q (w 0x12743aa82f5017a 0xc0e480808f0dae 0x4541818e671201 0x3447e411591f6) (w 0x454200c9010607 0x22ac07f88fc822b 0xae00688f50056 0x3fe04781151202))) (q (q (w 0x110401e84731dc5 0x1c144d2831d1bbe 0x26f442988490406 0x3fc13f866f109a) (w 0x23e04788f501ae 0x186407fc0551201 0x170c3078bf6822b 0x15641ba8ddb0c8a)) (q (w 0x1b5c2f386c30856 0x158c361440589e6 0x1c1436b84f30bce 0x101e08a866f10a6) (w 0xf0c26283651129 0x103e31b8892881b 0x131608a842381ae 0xe0a2a0c4eb0785)))) (q (q (q (w 0x150436185550c7a 0xc54262815f0a4a 0x1c1404786d712a2 0x222408a866f10a6) (w 0x23c36b8407081a 0x342c1e14407822a 0x131636b849912f6 0x1b43228233050d)) (q (w 0x101471c8c6103f2 0xdcc1ba844f104e 0x4cc6728b3b0676 0x126409384c517ea) (w 0x23dc7198c7d088a 0x101c2788001052a 0x23c36b81150cce 0x2bfc18a8854822b))) (q (q (w 0x2fd409980c30786 0x1b5c71984450932 0x27241c14127811e 0x1afc1c0869505de) (w 0x214c25387051aa2 0x199c00081270cd6 0x13c413f86d7058e 0x27244c98382824f)) (q (w 0x127c48d809306ca 0x2bfc2f6869516e6 0xdac2978d290d7e 0x8ce36b84f1024e) (w 0x240424f8ce50469 0x264c1b98ef2846b 0xdac2978365046a 0x49c08a808f0dae))))) (q (q (q (q (w 0x2402119c233077e 0xac47f64235824e 0x30c1b987cd09fa 0x12e4779849f0146) (w 0x1a4c35f8315046a 0x1b5c47b82330786 0x28e2788115011e 0x4cc67282f9014d)) (q (w 0x1b5c09380a30932 0x2dc2e040a3811e 0x399c4c3867b06e6 0x127427986d7001a) (w 0x4541b5852f1b2e 0xf0c28d8d96814f 0x23c1b5852f014e 0x2c1db8134814f))) (q (q (w 0xf5c60484110012 0x13cc5e385ed0ab2 0x261c33d83c30b82 0x152c006849d07fa) (w 0x45404786d7058e 0x2d41e140a7814e 0x240436b849d07fa 0x2062053c08f014e)) (q (w 0x23c36b83c309d6 0x214c3828951062a 0x155205ac0a70cde 0xd94016889b02be) (w 0x13cc36185ed07b6 0xc5423b86d7016a 0x19bc429870512a2 0x331c361402d814e)))) (q (q (q (w 0x13ac0e540b589e6 0x57c29280b50786 0xb42b284230dae 0x4540478951062a) (w 0x29c33788530e0a 0x2d418a8d58805b 0xd9444a815f0a4a 0x1b5c053802d081a)) (q (w 0x23d444480a3011e 0x100c50a402d8146 0x149c594855505c6 0xf0c48d89190cd6) (w 0x9ec04989150b8e 0x34a42e48fc50bde 0x127c24c83dd1156 0x1a4c3ca815f0986))) (q (q (w 0x1b5c01684f10752 0xf0c2f680f2811f 0xe0c130822d0a4e 0x34a42618499011e) (w 0x13c41d486930f2a 0xb40af83dd0dae 0xb436b815f01d2 0x30c20e8474811f)) (q (w 0xb1c1738ef30596 0x23c36b802d09e2 0x11642a540a791ea 0x29c47b80010126) (w 0x23d4047802d0f2a 0x10242b8800e811f 0x38cc63e849915fe 0x13c41d4865b011e))))))) (q (q (q (q (q (q (w 0xb43ca86d711ea 0x2404068840e811f 0x23c261815f0127 0xb4216802d0f2a) (w 0x36a2053c6d70266 0x1af205ac0a70a46 0x123a05bcbb51892 0xdec05b86b30576)) (q (w 0x1e5415f82c305ce 0x1242074c255089a 0xb422680e90162 0x2d41e18b9d084e) (w 0x1b5c09980a709e6 0xb0c17380b68163 0x361c1d78723057e 0x1e5405880e5001e))) (q (q (w 0xf0c0478453005a 0x4cc05384f3016a 0xdec13640b18dae 0x17841f185c2816f) (w 0xeb405b86470c8a 0x2c4005849517e6 0x2d41e18427173a 0xb42168795058e)) (q (w 0x29c27986d70266 0x57c5ce8da88017 0x2e05386d70016 0x2c65c3813b0cdd) (w 0x64c0cd8071125d 0x24cc44382531672 0x12545c380eb0162 0xf7420183ff1156)))) (q (q (q (w 0xb4216815f1402 0xf0c05e8523011e 0x29c27981330016 0x16a422d400b8dae) (w 0x10b4005809280e3 0x2402005c08f005a 0x153416580c3081e 0x1b5c1ee82e702be)) (q (w 0x24e005802d085a 0xef4012808903f1 0x61410f833c804b 0x196434a826b004a) (w 0x4e2012c7950d7a 0xf0405980e5041e 0xb421689008113 0x33242438cb4814f))) (q (q (w 0x1ce44d288fb01a2 0x22ac33788531092 0x131c04780a70126 0x151c18840b187d6) (w 0x554135830f0112 0x231c04380250706 0x116c2d584351126 0x152429f854d098e)) (q (w 0x1b5c3ca845301a2 0x23c01680b1137e 0xf0c05380930016 0x231a012c4f309d6) (w 0x1b5c3ca807b04c2 0xb404980a7004a 0x23c05788f7011e 0x1afc57f8d7a804b))))) (q (q (q (q (w 0x1c2a016c4f116e6 0xfda03dcee90dea 0x254c1f886070a2e 0x6d4170408992ee) (w 0xf3c455408f8226 0x234c02388d48127 0x34c03288ca814f 0x1d843de807a815f)) (q (w 0xe42058c7a50e72 0x13544f5860917b2 0xd4c12281c90f5e 0x31ac14180ad0876) (w 0x2bc03d836f0e16 0x1de44fc88cb00c2 0x27943ce89a913e2 0xaac3c08737023e))) (q (q (w 0x9402988d48167 0x2de0f389a6816b 0x1e7c4d28a3d10fd 0x105c05b80310f3a) (w 0x252a018ccf90836 0xe9411c800f020e 0x3a606b8d3e817b 0x3ce082800300d1)) (q (w 0x86a08ac4c70159 0x21244ab88530f4a 0x22aa093c8511352 0x1e5415f413583d6) (w 0x4ee0c088aa8273 0x53208dc11b111d 0x31fc449414d9646 0x60626c88f482ab)))) (q (q (q (w 0x61648385091129 0x159a0dac3651135 0x3d2445541c989be 0x3c145568f6c8397) (w 0x1c144e741e78bfa 0x83e1e585de83d7 0x374a0d3c1a718cd 0x1e94382829b044a)) (q (w 0x325c3ff8853007a 0x33c192866d1bbe 0x87e26f8a5c8437 0x8b62e884db013d) (w 0x23fa119c00d122d 0x23e211ac8fd0296 0x11146b8800f18fa 0x98636985ac84a7))) (q (q (w 0x9ae46a80011185 0x1b02136c30d0775 0xa4c098427b980e 0xa1e2958d728263) (w 0x3822149cb5309e9 0x10bc0504295801a 0xa6e5b084f48143 0x1192158ce2b09e9)) (q (w 0xc9c03e42cb8512 0x2261d1808880fb 0x11ca177c2011421 0x157402040d581aa) (w 0xde01b81528083 0x22aa0a9c5bf1155 0x9a4455426784ce 0x5ee0bd88aa84d3)))))) (q (q (q (q (q (w 0x22aa12ec25d1155 0x16f4455427384e6 0xc362dd88aa85f3 0x22aa187c5b11155) (w 0xbb445543118b6a 0xbd617a88aa85db 0x22aa174c2e91155 0x97c45542e785ce)) (q (w 0x7760ee88aa84bf 0x22aa035c06b1155 0xb94455417f82fe 0x6a60d488aa85cb) (w 0x22aa0d5c1ab1155 0x6cc45541ad835a 0x5f60be88aa8367 0x22aa0c1c1831155))) (q (q (w 0x6bc45541e183c2 0xcee57388aa835f 0x22aa0f2c1e51155 0x7a445541e383c6) (w 0x6fe0e181be83d3 0x9da0c7c1c3031d 0x70c17e42778386 0xdce0e185c085fb)) (q (w 0xbc2037c1c300dd 0x34425f41c38386 0x16077800485e3 0x160a077c3270445) (w 0x9cc0f442238276 0xdee57585a686eb 0xb7a1c0c30d0445 0x2daa1d1caeb05d2)))) (q (q (q (w 0x8940dc43a98db2 0x255c25481268373 0x26a429e83ef1092 0xfd421e412790a2) (w 0x37c46f4853306be 0x1a1c2838357116a 0x5c15343af86ca 0x3a090c0d30242)) (q (w 0xa601481e119ee 0x1d920f0c2e906e9 0x86c6ef8853002e 0x86e06783250cda) (w 0xb7c4af81af001d 0x1bd21bac2ed1f86 0x34021dbc0c9135a 0x1cf409783b9196a))) (q (q (w 0x1e054803d000e 0x7bc29a841900ed 0xf4c60e80071942 0x1e044f88b1f1512) (w 0x1ba455a89510e26 0x1cc4092803d0e52 0x2a406b8d2b0a06 0x5244ca8950800f)) (q (w 0x49401e80070e52 0x2a406b85030e62 0xa8432a845e800f 0x4e00b80190026) (w 0x1d044d9899f147d 0x4940098007028e 0x1e06b85030e62 0x66197831d1dc9))))) (q (q (q (q (w 0x3322097c4b3025d 0x7be13f80d913d2 0x6607a8019000d 0x19344bb87fd0f65) (w 0x1cbc39c832f1b82 0x1bb40748b3f0716 0x9fc0f780191842 0xb9c1bf40e981a2)) (q (w 0x1954328867281eb 0xa860b7838708b6 0xf0a197c1531af1 0x1b641ec8b9d0a36) (w 0x12740ef4387893a 0x2414292889483bf 0x178c1c985868773 0xed402b87d2877b))) (q (q (w 0x1d7a02bc37b05d2 0x194407e8d350b1a 0xefe2738a80876b 0xb7a1e0ceb11125) (w 0xf3e575887301d6 0x60c0f243d397b6 0xde2e5803687af 0x17f478283c90981)) (q (w 0x211c4bb884912ae 0x40a1ecc6870cd6 0x40e2228d151abe 0xa9e0638283054d) (w 0x345201bc0371375 0x60c3f043db99ea 0x1220c1c30f0ac2 0x16442c98e1b06c2)))) (q (q (q (w 0xf762fe8811105e 0x13f424983a103cd 0x79e2228d75021e 0x55a1f1c3991639) (w 0x3a1f8c49518ae 0x8e21facf211a5a 0x70c0a943f78222 0x2e8a201ce4f19e6)) (q (w 0x16e42228009089e 0x11141ed40099c9e 0x10160d481f887b7 0xec21a7c5fd069d) (w 0xc7c73043b18276 0x120c1f98480880f 0x10360a98daa87e7 0x103e032816d1461))) (q (q (w 0x1cdc03dc79d00f5 0x3c3c7ae878113ca 0x1046128840f0dea 0x2ddc2ec81730add) (w 0xaea0b9c3310bb2 0x401424b42bb87fe 0x1b9c0d482ca87ff 0x7e40bd81348833)) (q (w 0xffa026c1ab009a 0x6b45f8417b8576 0x1e5435e43ff8622 0x109e29189b88847) (w 0x185c80182770c89 0x10be01284fa84ef 0x2394012805311a5 0x17941348648886b))))))))) (q (q (q (q (q (q (q (q (w 0x4ec2c3443d861a 0x6ac036444d861a 0x13602681e488bf 0x119621585eb0c89) (w 0x133c3e68b9d0785 0x3d2239c49902be 0xf0a23ac2730832 0xb72240c7cd0a4e)) (q (w 0xb7617281af0226 0x1432241c4ab1e61 0x74464b448f882e 0x74633688530e72) (w 0x1f6203814100f9 0x2942249c32d1761 0x135c4d2895715ca 0x97c0d681e8894f))) (q (q (w 0x102c16241ad8622 0x16042c1828507be 0xb9c2b0830f0276 0x1ac087805a83d3) (w 0x14ea02dc3b30366 0x27441a884170a0a 0xf7c6ca406b9f96 0x8c611881be8367)) (q (w 0xa1212fc1c71379 0xa2c56c4351867e 0x102e26d8c8e8767 0x21444d487a500d5) (w 0x8c2035c66d10a6 0xe4422e405180a2 0xe461e881408463 0x1a9435184e10281)))) (q (q (q (w 0x212c10386a08283 0x123624687dc840f 0xcae122832b0ffd 0x1a8a254c10f1b05) (w 0x137c09342ef85de 0x21444d4832d154a 0x78e02e81e2824f 0x2fda255cc2b0ebd)) (q (w 0x8a41ea44b38352 0x7ec14784048453 0x32da0fdc2db05be 0x1ff440b8871195e) (w 0x12fe0a98e4e880b 0x350c1fd844f07b5 0xfee222849b1962 0x2404227c00d0302))) (q (q (w 0xc3c2c044c1898e 0x131617c867c8987 0x29b20fdc1fb1e1d 0x1772267c16f1aba) (w 0x341fd44eb8a56 0x1c14202874289e7 0x32b43b38589032e 0xdb4304816f02e2)) (q (w 0x5bc0598323062e 0x1a5473481f88167 0x16e467383c50cb2 0x1b3427989090fc6) (w 0x5c41fd891082e3 0x131c2274171801a 0x2fec32a8802862f 0x21ac7ac432382de))))) (q (q (q (q (w 0x1e940a843fb9022 0x366c04288390d7e 0x2342042c551082a 0x1a5477741518056) (w 0xe2467183c507d2 0x133c2f3842b04c2 0xff40ef81710786 0xd741dc4171819e)) (q (w 0x24345db80850713 0xdac006847702e2 0x13cc19283fd0d9e 0xd5c4694085893a) (w 0x399c042817185da 0x240c2798479120e 0x10ac1c48550810b 0x77c36c851b0786))) (q (q (w 0x22521c4c49d08ee 0x234c4fc83b91312 0xd5c3cd8bb706ba 0x11dc1c4890d189e) (w 0xe2624e8327001a 0x54c36c81710d05 0x14a44844171893a 0x225417681110396)) (q (w 0x24341ab835d11a6 0x241c24e838902e2 0x216279808508f2 0x7e430b826508c9) (w 0x338c1e282770d2a 0xf0c2f3842b04c2 0xff4367800d03be 0x198c2a289b082e3)))) (q (q (q (w 0x4442a88491092a 0x1b3c24e800d0a4a 0xdac73381c3165e 0x139447c8903098e) (w 0x9861768aa083bf 0x77c47c89031cce 0x1304263808509ca 0x109c1e140859202)) (q (w 0x4ce36982170266 0x19f20efc2cd08dd 0xc5c47c421786e6 0x24d426b890c84cb) (w 0x90e121862884ef 0x237a132c2651201 0x132a166c02500a6 0xf5a18bc51f0a46))) (q (q (w 0x16941d6800f045e 0x2bac1bd84a319ee 0x2f2a117c30f0ac2 0x139444a437b8c0a) (w 0x1b7417a8b588713 0x13941b288d28773 0x57c1c4c3891a36 0x13cc36e849d0aa6)) (q (w 0x2404263842f1206 0x14941c443c584ca 0x1b7424e84f3078a 0x2404263842f1206) (w 0x21604288e304ca 0xc1439c8019023d 0x10e459f42658ffa 0x33c0f780e90032)))))) (q (q (q (q (q (w 0x3a606782648033 0x7be343850f1779 0x44416f84b306fd 0x286c69d426585d2) (w 0x14dc1828c2a8713 0x1f743b58c93127e 0x32446498536860b 0x1ce43d187fd114e)) (q (w 0x1fcc2ed43c58e6e 0xc0568069134a 0xf438786f7020a 0x269406a8ef68007) (w 0xc453879d13ca 0xf1409286ed007a 0x3072001c35d01ae 0x118429e8023078e))) (q (q (w 0x26943fe8afd08b6 0x35c398873913ca 0x26940cc845a80d3 0x30d40d1873100d2) (w 0x14dc29e850b1942 0x35c0748c9118d2 0x1c39886ec80d3 0x39ca003c0d70a06)) (q (w 0x2b64f289a5157a 0xfe4331805105c1 0x14942ea405198ae 0x182400e821481ab) (w 0xeda00eca6d0aba 0x9341208dd313d2 0x140c3ce88a706de 0x2f3451981b081d3)))) (q (q (q (w 0x55a082c4451abe 0x4a400e415780a2 0x524104812d0256 0x202c3958d2f028e) (w 0x1dfc3c0838b13f2 0x36c15584cf0ef2 0x6447a401d82de 0xb7a00cc8f911f6)) (q (w 0x2344088826503ba 0x126c24e84770032 0xbd4368867d098a 0x36e28780b68033) (w 0x23fc47e88930bfa 0x3447c80cf11ea 0x238c00c849d0936 0xc941ae80068033))) (q (q (w 0x4c074400791ea 0x1cc408f8125007a 0x241c49183250a06 0xa009c0cf000e) (w 0x4c00c400386ae 0x127424d808508ee 0xccc10f40199202 0x6c5328b1e81d3)) (q (w 0xfbc280841b1366 0x3a442f82a9053a 0x1a1c50f8333133a 0x23f448185fd014a) (w 0x2404006808508ee 0x126c47a80cf11fe 0xcc4182401b9202 0x1a1c1c48363063e))))) (q (q (q (q (w 0x23e400c801a81d3 0x295200cc901093a 0x6e29c823d032e 0x1b4446882eb14e1) (w 0x21ec00988e300d2 0x35c06d88930072 0x23d400688fd0bfa 0x35c12880308027)) (q (w 0x126c24e80128063 0x300c1a2401388ee 0x20bc0308065134a 0x14043a185390036) (w 0x734116809f0a16 0x1a608881568037 0x373407484fd11a2 0xcc400d841b01ae))) (q (q (w 0x4c4818a63063e 0x224c01888e302b6 0x17f401c80db10f6 0x23d400688fd01ae) (w 0x127447c88ff0936 0x1e340cd82368027 0x4c00c401b8e0a 0x40a009c901010a)) (q (w 0x14b414a40198222 0x19ea01cc4f309f2 0xbd469040e985f2 0x4ae4808a0d0253) (w 0x2cba081c00d0205 0xbb4081812d8222 0x2342081c12911c6 0x40e48081030256)))) (q (q (q (w 0x238a094c2f519e1 0x40c47a81290006 0x2404009808508ee 0xbd4372400391fe) (w 0x29447d81cb01d2 0x21423b80031206 0x3447e852f0026 0x11c2001c8ff1202)) (q (w 0x1e2429588151932 0x3ac2798b7f1466 0x4c1b28893020a 0x3447e85fd0006) (w 0x412074c8ff1202 0x238c1ae88930222 0x4c07488d11fb2 0xcc47140e99202))) (q (q (w 0xdcc47d867b0da2 0xc006801301d2 0x1c2074c8ff1202 0x6c3ef881710e2) (w 0x35c4718fd911a2 0x17f407488f50062 0x23fc47e8013010a 0xc6480800d0006)) (q (w 0xe2038ca171205 0x3429782eb0032 0x289a00cc07111a2 0x190201cc327132e) (w 0x23fc01c88e30032 0x21400180311206 0x38a001c0131202 0x72a00cc0bb05f2))))))) (q (q (q (q (q (q (w 0x23ec468803185da 0x240c471814b06ae 0x23f423b80190772 0x23ea00cc8ff001a) (w 0x338417c82ed02a2 0xbb455140398176 0x354449407185ea 0x5cc4ab88d107ba)) (q (w 0x2b3c2ae83370056 0x1a1c03881cb11f6 0x23f400c80391206 0x21447c88ff001a) (w 0x6600180131202 0xae2918cfd062d 0x240c015868b0379 0x23446e1800b06e6))) (q (q (w 0x146c00680bf0dba 0x238c1ab81b68057 0xe0a015c8f90056 0x224c18a8a011e66) (w 0x1a1c34583650d4a 0x6c481883910ca 0x1b7468d88d10016 0x3447e88ff0bfa)) (q (w 0x194c30085de8017 0x3d746cd8625079a 0x20cc1a98149129e 0x1e844fc873f13ca) (w 0xc94627879b0f3a 0x159412880d70bfa 0x23f434d80bb06e6 0x2c47188ff001a)))) (q (q (q (w 0xc47c802b11ea 0x21448080130032 0x204429289888037 0xc9c1ae86fd1126) (w 0xd5c468801b1206 0x23d406b800b11c6 0x23f447f85fd0056 0xc009808511f2)) (q (w 0xe480800d0032 0x2ca005c0f9074d 0x2b41e887f318d6 0x72009c2a10646) (w 0x15e478d4019864a 0x17940be81350b0e 0x238a00dc1f304d2 0x24040018015802a))) (q (q (w 0x7940e08134803b 0xe61308b4c8057 0x98420640ad8b72 0x2ce47a8ebd1206) (w 0x2b63aa88f9015a 0x357c2a280730785 0x44468a83db179a 0x1114006835d1126)) (q (w 0x16e45a681c30936 0x1a039c36b015a 0x23e2003c07308ee 0xe2003c0070eaa) (w 0x3f0201cc0b302a6 0x54c5a68d7905da 0xe40c384be80e7 0x2b741978906815b))))) (q (q (q (q (w 0xe403980ad1206 0x2409683da8073 0xc1b5800d0806 0x2600e89010936) (w 0x3c3c3ad87bd0de9 0x28743be80d3018e 0x5bc1bc83270d0e 0x2447e88fb1206)) (q (w 0xc01c8007001a 0x2600e80851202 0x23ec47a80d70025 0xe4003800d11fa) (w 0x2404289010006 0x5744494013803a 0x5c46d48019173a 0x3447e86cd06d6))) (q (q (w 0x268200cc49d11f6 0x645c3887b049e 0x23ec47a816f01ae 0x1e01c800711f2) (w 0x224c24e86d9117d 0x26641ae88f910f6 0xc9c51388650f4a 0x4c00480071206)) (q (w 0x21448080030072 0x184c02b4003803a 0x2bac63685a503e6 0x3c12003c561061e) (w 0x10dc28c8e8d148e 0x144c1a583d48013 0x4e288895312ee 0x47a00cc5610985)))) (q (q (q (w 0xc947f7401d81de 0x2bac18785a48073 0x1ea40d040578ac2 0x36fc100876c80e7) (w 0x1a8c1ad835306de 0x1cdc4ab87a3144e 0x1bd2042c6870e62 0x99c0fc40ad80c6)) (q (w 0x24dc16688f08167 0x35613385f68177 0x15ea071c1350b02 0x1cbc6a340e997ca) (w 0x23f447f878514f2 0x5c79740ef801a 0xaac4c181251e2e 0x29e44f2872f0fe2))) (q (q (w 0x33c19283fb0fce 0x141c01c80f101d6 0x23f447f841105da 0x33c01c80f101f6) (w 0x238c1928507001a 0x141c52b89028207 0x3ff2094c00311ee 0x3a607488d10e5e)) (q (w 0x2aac43d8a7101dd 0x1b441758a790fe2 0x23f447f80e90a0e 0x23fc0748103001a) (w 0x3400188f711fa 0x23e409488f91202 0x2be0b680ae81d3 0x3c477f8ab51089)))))) (q (q (q (q (q (w 0x96a077c9d101f6 0x23da081c9ab01f6 0xbd447140038006 0xc27a84351de6) (w 0x4a648080e91206 0x4a40e180a311a1 0xc27a84351de6 0x28e48080e91206)) (q (w 0x1464094cfa50709 0x28c07688d08257 0x14c47140a38006 0xa6c47a40ed9206) (w 0x238c4808333017e 0x3a4051800301da 0x1a72076caa10147 0x384c5cb414985da))) (q (q (w 0xfac12885fd1fca 0x23ec24f84bd19ca 0x3d7447e84f711ea 0x1e844bb89e51066) (w 0xcc627879b0f3a 0x240c27a86cf0292 0x33c192852f001a 0x3b4a019c0031202)) (q (w 0x27144be84e90086 0x101c24f803111f6 0xc9414d834f11ea 0x3447e82c7019e) (w 0x39aa018c9010006 0x1c642038ebb1d2a 0x1e744fc89e51eba 0x103c26984e70f36)))) (q (q (q (w 0xc412884c9189e 0x2404006803311fa 0x3b447f80cf064a 0x242a018c0a301d2) (w 0x163c62140338692 0x10e28389530afe 0x5648080150061 0x19f2051c8d106ae)) (q (w 0xc40a980a305da 0x3d5427a40a39202 0xd5c38f88d681d3 0x28c36686d91206) (w 0x5448080030062 0xc403c80a281db 0x441ba40799202 0x7ec16d86f50cba))) (q (q (w 0xdbc773823e8293 0x1fac3f487a510de 0x31c713877b090a 0x9d4343801d01a6) (w 0xd4c1938c2309b6 0x3ec0a4401d8a0e 0x186400e80eb01e2 0xc4076830305da)) (q (w 0xc00a80791202 0x5403c8ebd11ea 0x240405186d911f2 0x2e341e1401d8062) (w 0x127c60587cd0902 0x240c77988d280f3 0x23d2051c8d709ea 0x34e27a890317d6))))) (q (q (q (q (w 0x40a076c35b1035 0xe426e84cd015e 0xc00e8507064a 0x57403c4039802a) (w 0xd744cc889310f6 0xb418a80810f3a 0x16e433c84f111f6 0x1b345f584f711f2)) (q (w 0x114c480801d0062 0x1ea03cc039002a 0x47c27380f10dfa 0xeec6b18327019e) (w 0x144428b80850aea 0x1b646e1407b864e 0x20647d85b911f2 0x3c3c3f584550de9))) (q (q (w 0x2bc03d85990162 0x5cc0b78003064e 0x2042ae801d002a 0x240c34384010062) (w 0x23d4480803900f2 0xe00a800301d2 0x13fc3ee8f0b0955 0x19b4429878d063a)) (q (w 0x3c3200ac2030006 0x12bc221401d83fe 0x5dc3a3855f0f86 0x180c28586ca8063) (w 0x1e677080028073 0x1e00382e9045d 0x13f40c987fb05ad 0x318c0888fbb05be)))) (q (q (q (w 0xa03dc5fd13f2 0x8f477d40818436 0x2be1718930810b 0x1232058c0b511cd) (w 0x2d63828739080e 0x164a074c4351221 0x2472024c5910092 0x97405940b18162)) (q (w 0xb641be828f0167 0x1e641ea410385d2 0x3a0a4c407040a 0x17e40b1414b9aee) (w 0x316c3a1415198fa 0x1454316860306f6 0x55e00184070eda 0xa425186610115))) (q (q (w 0x9cc17481e103ca 0xf52014caeb0622 0x1c14045c205080e 0x19b4424895710a6) (w 0x288416c41638006 0xba445a892115d6 0x1264278813282db 0x5c613588e08267)) (q (w 0xa0b9c8a911e5 0x149403441198232 0x214c10181ea82fb 0x61e001866b10aa) (w 0x18aa0cbc4830a6d 0x324c555825718f6 0x20cc42889a90bbe 0x1dac0018671109e)))))))) (q (q (q (q (q (q (w 0x274439087710eda 0xc33888511352 0x30d464981968333 0x1d2c3a6841b0abe) (w 0x31c0bb80310e8e 0x391c15182a5003e 0xc7434782810e0a 0x211c42488530332)) (q (w 0xc33888511352 0xc64fa8938803f 0x1f7400180cf03a1 0x247c029892c818f) (w 0x48c1ca836882ef 0x189412b80950dd6 0x214c39c85df0c46 0xc338884f1066))) (q (q (w 0x1c843c887710fba 0x24c40298920812b 0x48e468817700ae 0xe5403182570061) (w 0x2541b48d471bbe 0x31c06781230bf6 0x1c843ee87710f22 0x213c41988530e72)) (q (w 0x7e00f80030ce2 0x7c14083011301 0xc33888530e0a 0x23f402b88fa803f) (w 0x107c079403191a2 0x2c4c71d870d0e4e 0x1864018861507d6 0x27446348ddf007a)))) (q (q (q (w 0x21444d480cf0882 0xc338884f1066 0x1814110836306ce 0x7e00f84ff003e) (w 0xc6140831d0549 0x1db43b58c931e2d 0x15e06789d10062 0x214c38288511352)) (q (w 0x1d7a031c0030ce2 0x215400a80f9007e 0x1e3406780d9137a 0x19c442987050e72) (w 0x377a00ac27f0006 0xc220803f807a 0x194c3484095819e 0x1f741ea821105fe))) (q (q (w 0x1c1439c80cf0062 0x19c4424894710a6 0xfc08f40c78006 0xfe33888530e72) (w 0x31a058c0b11225 0x56031801f002a 0x90a00fc0e9120d 0x1cb40794063883e)) (q (w 0x8943148c350e22 0x11046348ddf012a 0x18c1b388511352 0x213c419860506c6) (w 0x13fc06780030ce2 0x25d200ac8e3002a 0x18e18a836d15a2 0x258200ac0810029))))) (q (q (q (q (w 0xc404a87a7000a 0x19c442987050e72 0x2342002c0cf0006 0x2352014c8e30052) (w 0x1401488e703ae 0x5447e800311fe 0x32c0118fb6800b 0x2c7c04a8abf19b6)) (q (w 0x214c39c82f109b2 0x21444d48849134a 0x5606b80030ce2 0x234a002c0810009) (w 0x2ba011c8e503ae 0x1423b80318182 0x33c0c340058006 0x238c3f783a28183))) (q (q (w 0x304040800311a2 0xa002c00511fa 0x14ac7e340c1853e 0xa0c7398c58818f) (w 0xd9c3148729082e 0x3ba411e86050f7e 0x15c4e8809518d2 0x214c38287391a8e)) (q (w 0x213c41988511352 0x11dc02bc0030cda 0x14c47c800303ae 0x30400280cf11a2) (w 0x25604088e280a7 0x194764405380a6 0x9240ea81a70a3a 0x32e0b481ed0006)))) (q (q (q (w 0x234406581d70129 0x214c38282a70ec2 0x140b480030cda 0x1648180530182) (w 0x1d7c39c825f1c3d 0x19b4429878d01fa 0xc400140538006 0x3ba40774005800a)) (q (w 0x26a442987391a8e 0xc6001866d10a2 0x328c726868d1971 0x224c287848f1452) (w 0x23440eb82e900f6 0x27e447b88e30182 0x21444d4884712ee 0x25600280030cda))) (q (q (w 0xc04a84f50ff1 0x33c7b58056812b 0x15e33688530e0a 0x400280950232) (w 0x75c46840c18006 0x46406080cb91c6 0x3060018005012a 0x11dc02bc0570005)) (q (w 0x36600280950232 0xc06c80150045 0x1404a80c10232 0xc408c8056802b) (w 0x5432f817103ae 0xc04a80c10232 0x23d2002c081000a 0x10bc47c401589ea)))))) (q (q (q (q (q (w 0x4074402391c6 0xc618580b1008e 0x49401f80f10159 0x2040114057823e) (w 0x54447d4005800a 0x240a04ac8f511a2 0x1e603c8005800a 0x2b628284210a75)) (q (w 0x255c42987050409 0x5c39440b19092 0xabc38c8c0d0506 0x1c1464b8ddf007a) (w 0xc002866d10a6 0x23dc01488fc802f 0x5e06780168053 0x23d444986df08e5))) (q (q (w 0x3aac47d403d91c6 0x23440af80070206 0x23f447183c115e6 0x255c47c86190006) (w 0xc7bc866d1092 0x23a40b688d68183 0x211c4bb88530e0a 0x234206cc0030cda)) (q (w 0x364074c8e30096 0x3040018f7902c6 0x5c03c8005019e 0xd7c09080728183) (w 0x3f41da83630b42 0x1ce43c6884904fe 0x211c4a988530e0a 0x1ce34380030cda)))) (q (q (q (w 0x11f4329812108ad 0x40043b681491e32 0x2c4c1dd82910e92 0x12ec1e4856d0b96) (w 0x3f942fe8f0514d2 0x255c42987050e72 0x1a1c4bb89f91092 0xc33688470112)) (q (w 0x175c66540d980e6 0x3a447c40ef84e2 0x364039800301e7 0x1e400280170182) (w 0x1c56787c6802f 0xc47e88e311a2 0x5c00283650c32 0x23fc1b28028800f))) (q (q (w 0x2d92003c017000e 0x255c4bb8a690912 0x19ac42488470792 0xa634380030bfa) (w 0x1ce001836501d1 0x14003802911f2 0xa003c01700f2 0x20400b80071d62)) (q (w 0x10a442a88d0800f 0x39ea00bc0031126 0x2de46a1831703be 0x23ec47e84c7190e) (w 0xdc01488d11b4a 0xccc00b807306ca 0x111424c8003019e 0x1400381bb11ee))))) (q (q (q (q (w 0x3cd4128848a802f 0xaac1ad816f00fa 0x212405887050b3e 0x19b411384e110a6) (w 0xa6193800301ae 0x1e3405a81c70969 0x18427083b6806f 0x4943b5815700ca)) (q (w 0xf24252407386ce 0x8f4302848b0c5a 0x2c434380f307aa 0x1c142038849134a) (w 0x2bf203cc00310a6 0x2c406e8363006e 0x19b4429870501ae 0x1cc03c40378006))) (q (q (w 0x2694203803701e6 0x214c42487390e0a 0x35c33680290162 0xc297801711ea) (w 0x23e200bc005000e 0x5c00180299dc2 0xc9c0764017800a 0x1ce4791808b006f)) (q (w 0x1a1c424895714d2 0xc33688530e0a 0x19c1e48b1a80e7 0x214302828d0a2e) (w 0xdc00980730696 0x1d8439c8f23080e 0x211c4bb88530e0a 0x255c534884f1066)))) (q (q (w 0x1a1c001866d1092 0x3c8c05880368027 0x19b442987050e72 0x348c79b40378006) (w 0xdc07440678a2e 0x5c067800300a6 0x4a01bc005000e 0xdc067852f00a6)) (q (w 0x3ac40028007002e 0xc0148003002e 0x7e41d98003800a 0x2d3c1ff83810f76) (w 0x160018561052e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139102516093015),(1,53),(2,8892371100950437994536),(4,4612194981815968768031),(5,12027664488512300179479),(6,2040039),(10,14228095063),(12,1062976521021718568),(13,596757225119624655775154413608),(14,1657386792661786669),(15,954831297166606400),(16,841829453254155232924540739662),(17,16979329088),(18,139103321989175),(21,574473698252265859756737200168),(22,77380587534781988810170556),(23,3579091739247999762454),(24,9335016339795132284992),(25,1035944469373575233),(28,1720442135448920143),(30,8892344071647299895326),(31,8120336391),(32,1612442605139566599),(33,15237474528977861664790),(34,16711024704),(35,8120885333),(36,7261375016049396473587210377330728),(37,1013416031312355440),(38,574460400068223070638363279400),(39,14647151695372124430377),(40,569519521387187736220951240745),(42,16711688304),(43,14943123774126692663313),(44,4169419072055183679529),(45,8523364123394603802664),(47,66521930014727),(49,7748791668936527308815140590723133),(51,14094852772113718894671),(52,69521425950584440523841577),(53,4464621025927757307959),(55,75325540171817),(56,16711622696),(61,124829523803925104816955495),(65,62870046294216368882516103),(68,1860055372493676623),(71,968374537145409671),(72,139102583955577),(73,1031427681042202664),(74,9335065929417403039798),(75,9445602261625932595216),(76,68628007620304712102776319223770759174),(77,414377898384998420),(79,4612194984565821636688),(80,8892344059556766269576),(81,75262421492553099585970230),(82,37783101291044113534910550),(83,963886880704634934),(86,108211848903624906580353103),(87,1035945570361876582),(89,106115355779112),(91,4058720597063177510932),(92,8892371100950639321294),(93,1117016410968490048),(94,9187442419642928234548),(95,1121520016569147575),(99,7933032284789574647953),(100,222656809050118),(101,66527970197558),(105,1121497470607294551),(106,76171182140342293417566248),(109,4058720595963195678740),(111,117107988783156),(112,117107988668468),(113,343044507402265591544284910129212891922472),(115,1026939476591665204),(119,114861087508187283341484109),(121,544997134005960758),(122,9445602263833277530152),(127,12952993904),(128,1396163716931960851),(130,76473007672306785582309526),(134,563016481458626601),(138,1531345375045279763),(141,55011954526609400052490294),(142,103065538317122905999786039),(147,207266331238465),(148,348481215084853312711237929825930897178654),(149,2854758113975118337730461121134025912439463990),(150,118209782145089),(151,10404337488229109555218),(152,1139516821147476115),(153,9335137992517187461333),(154,8560118009300698333224),(155,118209849516179),(156,9334921797192131969076),(157,125905154768936),(159,63145469517485875874379903688447328334),(160,63140865403075183620047479161483542572),(162,33854018585800178959499308),(165,69823657405502941157277828),(166,131951059804241),(167,4612194981816639873109),(169,136905372803112),(170,193524650483804),(184,963870384137904182),(185,7896071222853985009728),(186,1013428127954034753),(189,5192893616968319584908098972024982),(190,69521536631048882781151273),(191,90718635196456),(192,14227873885),(193,1040457422299242536),(194,8265096195010676318292),(196,125905155432500),(197,563003286044172353),(198,959370085729984564),(199,1026915284114505769),(200,1333127614860394513),(202,1950088878375641124),(206,292767513970909190),(207,136902151184436),(210,871539107576426620995645063212),(212,100617059360808),(213,96218475716648),(214,8892371076208741384232),(215,100616522227752),(217,1135039063399112893),(218,125354929586231),(220,4132331908230315048976),(223,1035923583015108649),(226,563016479713796137),(228,563012082741289047),(229,1121522215793655848),(235,106115153993840),(236,828760199582089268),(237,226507784724567),(241,6789194543930003488777),(242,8560118009300832780328),(243,338957130970386377639716738531928775778345),(244,72544072604080680148041768),(247,4612194981816639914015),(248,1121520016703365303),(250,1026874047126208553),(254,846777896961876020),(259,14020088513051010760749),(261,4612231016112089391159),(262,14363033721),(263,37480722248666069948809260),(265,77380144799411771899371665),(267,77380440014875344246341673),(268,1441220604597706769),(270,15905955972),(273,8560320698773867495464),(276,4095465446629133615134),(280,841897153395179037689869664260),(281,136903559790678),(282,72544035242157141809348673),(284,136901479809076),(285,1819489987478298665),(291,405366852517462047),(293,563012082338471996),(297,76472749417889753648480352),(298,12013690932),(302,106114751782952),(305,1139543212245393585),(310,119996218178805023392759849),(311,4612235513111626752041),(313,132504104607784),(315,9298239993615932465245),(316,1121499673590276148),(317,76473265985273360310304932),(318,828752501322186803),(322,8560320698774942154901),(323,972895730904850567),(324,12282388532),(325,12550823988),(329,22817726549),(332,544992185599582249),(333,5839167548),(334,562996686692188172),(342,626468995025186888999563993140),(344,1878068120661958733),(345,98417364869172),(346,136350046027841),(347,103916265185332),(348,101715899752500),(349,9445818463005751959728),(350,846777896962129972),(351,846777896961998900),(352,828760198978109492),(353,846774597487591476),(354,846777896022474804),(356,89470841211007741446135813),(357,106115154362420),(360,136901614297140),(361,106115557187636),(362,106115557072948),(366,968374534258720808),(370,101717106917416),(371,106115287646248),(375,517249969381962190631913368772113999544369),(376,12988039205703236984917),(377,846777897297674292),(379,101167351906356),(380,136904835899432),(381,1121496923536261172),(382,1116998273120780329),(387,1153058409375260724),(388,68727597793372),(390,132506789388328),(391,128108608659496),(392,132506789404712),(393,139100905914420),(395,8449622218285445210325),(396,66526292402184),(397,1441220607819128873),(405,563016478237237289),(411,1711436585461653596),(412,8449437545956878884916),(413,136901613223976),(414,9335083949869669654580),(415,1022420481855488052),(416,1139536064412590180),(417,633901471333126026384050061423),(419,14362312789),(420,5839167553),(421,210015110283311),(422,53332421566486),(424,574473397053855650222317936692),(426,463922444504473607),(428,106115154231348),(440,1139516820878950452),(441,1080992019110461481),(443,633894216007104696812518670352),(450,633883637574033570398586331237),(451,9187564039927511048352),(455,881511235427155532821632942089),(456,33853944789815585354924076),(459,1139516820879081524),(461,869298094457782324),(462,869298094457651252),(463,968380035038961716),(466,136901479686196),(468,1121528813467639992),(469,8707894651364685422644),(471,63478344985992275992593129074552660023),(472,8449437548705657290792),(475,14943393974161281957892),(478,8892375604549931081892),(479,208915598770253),(484,13909408048608216727629),(487,124830114099735459160317992),(489,69822255308789218525503528),(492,37783396483986388605911071),(496,1139547610493231156),(497,8449581681490282053765),(498,8560320691626237272116),(499,8892344059559383654452),(502,1153058408301518900),(504,69521425955105632337256598),(505,1540278906820091926),(506,534855084593230303423527796868),(507,1121514516997464116),(508,8191322758108935544991),(516,990910679572701236),(517,1585335795895246925),(518,1139547611097137192),(524,869298644212678696),(526,139104865656919),(529,9445872513899807907892),(532,1013428127954034847),(534,1121520016703365172),(537,9335174023513430990996),(542,9445818459157528158248),(547,959370087072161844),(548,9335083923479846879284),(549,1013430327178879111),(550,8892393618947298459688),(552,8449568153646620778548),(556,9335174023513430991036),(559,6457112606110146134056),(561,136903762026582),(563,1121528813937238068),(566,574473397238435683150463270964),(570,9445818439364640145448),(573,106389641527148867842260996),(575,188022797295635),(579,1261038134985129991),(581,1697925786579361840),(585,68727597604929),(594,6896256978444272175831821391740948),(595,15385147560759206051860),(596,8191322758109539328135),(598,13221855373),(600,563017030140936257),(603,886467830881747137868582928404),(604,9335174029560744943764),(605,563016481458995308),(610,1153058409173942312),(614,3579087232898116845609),(622,6308945939),(629,8449613206687674048671),(631,1603336999258169389),(634,8322211925),(649,188022595969055),(654,544961945942654983),(664,37783101291044113534861397),(673,3579096234049386242052),(674,109413689344135),(683,968380035038740532),(692,115465033909145139824680982),(697,13134590742768994590756),(701,15237519568273341603862),(709,7748160274177235508669432103231494),(717,127008962437172),(718,127008961380404),(721,102769025258302657597653012),(738,4612194981816908365865),(749,1585329197751697425),(751,37480722248663321169739820),(761,68727597703255),(764,118209782145156),(767,13208377720165559361615),(773,1139536064413335652),(782,7822248250201546596484),(847,66526963736631),(853,1117010369560707136),(856,100066162040855),(883,106115557081140),(888,136903760986196),(889,213858904293420),(890,222652312633348),(892,224851335888900),(897,1265541735216627734),(900,66526963736607),(906,69219305189674169868632270),(907,3318029),(910,3318031),(912,216057927548972),(916,25993897505195122300600324),(921,12618969110134265028615),(922,1860180166660776015),(924,3547417),(930,3547421),(932,3252517),(936,69521204589670399349014662),(938,1121528813736173783),(944,3547433),(948,4169428084752130695209),(949,222105241501740),(951,990910129817288852),(954,220458121805900),(955,222657145061452),(961,7933045821429597528223),(963,106115288719412),(966,3547447),(970,139101174472756),(978,3547457),(982,3252549),(983,3318085),(985,1720568579890094159),(987,3252551),(988,3318087),(996,14020088513049668231213),(1000,3318097),(1004,1294391),(1005,207266331369573),(1006,217707194990636),(1023,66524816048176),(1026,10134429781),(1048,4612194981816907989030),(1049,3481969),(1070,871543943390372032053053014020),(1075,206725099487356),(1084,138552692973661),(1089,53332153114644),(1111,1878069770869030957),(1113,1035945576267456614),(1122,68725987008577),(1124,1540282755446259743),(1126,309519165997576291463540981806),(1181,2892073),(1185,423386199433068552),(1187,3416421),(1188,113948047724718785959805015),(1189,963857191810539654),(1193,3383639),(1194,3383607),(1195,3416445),(1198,4612235513113774637133),(1199,1126024165952250003),(1203,153937466810388),(1206,423386199433068564),(1211,3383679),(1222,2629753),(1229,1396198901304148006),(1230,549499634189058140),(1233,14610114072242869878825),(1234,3416405),(1236,3514721),(1237,3579091739246523285552),(1238,1531274456545263635),(1239,210015110414430),(1240,126457864577158),(1241,3449173),(1242,106397278551254632002863169),(1249,562997787881906196),(1251,37783101318059662709833774),(1256,193521630584909),(1257,7121289991448763293841),(1259,9445872508951536042172),(1276,3383655),(1278,4612231013362102345748),(1283,1491102),(1285,1026937271394009175),(1286,1572919),(1292,68727597662268),(1299,208915598639164),(1305,139103053717710),(1312,1121518367771648213),(1318,193520556744735),(1325,4612235510914550038588),(1326,4612235510914415722556),(1330,3689754181594427990020),(1340,124828380101250448532160599),(1343,138551351550127),(1345,1531278304836354068),(1351,1711436585461653564),(1352,68725315903543),(1355,3121433),(1360,1491009),(1361,1573046),(1363,226507784724574),(1365,1585329197751713809),(1370,218254266122244),(1385,1333127614860410897),(1386,117658348167263),(1393,968361341193601156),(1397,127005875298344),(1398,828762948428464278),(1400,869298094524858417),(1403,1333121018260430853),(1411,1153058408234655928),(1417,217709342736460),(1419,1265558230038773780),(1420,12886392990),(1423,186923486978116),(1424,105565331374134),(1428,13909353997715435724841),(1431,1294401),(1433,175930249584688),(1439,414377900465373204),(1442,196819494412335),(1446,1121523864994226360),(1448,115154353777909426801123369),(1459,1531292598487629844),(1462,136352327729207),(1468,8523409190731657134287),(1474,68725181661244),(1475,9664012297),(1479,1121528813735911607),(1482,1612350795918647366),(1483,1657386792527913008),(1487,222105711386670),(1491,9445602261634188107936),(1492,101167352135703),(1495,563017030879060050),(1496,68727597604924),(1498,9445872513900143747260),(1499,1080990368634101844),(1500,1035945576267300947),(1501,1044962122310688903),(1504,68725181661206),(1512,1873557925038669862),(1513,1711436586065502273),(1516,1612349146651205670),(1524,1121520016770474168),(1527,9445746381770670342303),(1535,1135007166018068534),(1548,153937332477957),(1551,563003285574426655),(1553,563003285909987388),(1554,208915598639163),(1559,13208377720165559099433),(1561,9445818456958974992544),(1565,10921215642202641129513),(1566,4132476041012858945552),(1568,18790817797),(1573,968374537145335967),(1574,27179261958),(1575,1441214007528095785),(1579,15436669071),(1582,184668477859217416),(1585,968375087236792479),(1588,23623114843),(1592,126035018155287723565793317),(1593,1788082989398564895),(1596,13578406981846893895725),(1599,193520556802079),(1602,55617339755601603964158039),(1605,1121528813736100033),(1606,563003285909766175),(1610,544961945942671368),(1611,8120352788),(1613,7932964725840985636894),(1615,10000211990),(1620,9187446928742395822239),(1627,13209454080476299665487),(1632,8120352776),(1633,175926222888977),(1634,1459212464192790532),(1636,1531279404817883141),(1640,66526963810396),(1644,123709890928846),(1645,66526963794000),(1647,563017030879158366),(1653,3579091739247999860758),(1654,68727597703262),(1663,37782510954696409709248534),(1664,3689691126247949647876),(1670,1153058409979617464),(1672,824246153117843588),(1673,100615985488004),(1680,9335174015816044126392),(1683,68727597834341),(1692,1126026915805282482),(1700,136351656640577),(1702,15237519568273140015145),(1711,972895731106570390),(1713,153937466695687),(1720,999917878962176135),(1723,8523395679382683246727),(1738,1135039063399170237),(1741,13577312605486631624745),(1747,9335137994716412084412),(1748,139103322218702),(1751,72845455396146612939251857),(1760,405366852517552172),(1766,563010433071169621),(1770,4095582550116190863404),(1775,8120336392),(1778,153934379515921),(1785,193522435891280),(1791,4464621029224144510998),(1792,436900846740611092),(1797,1139534415213011092),(1802,188022327394323),(1807,1261055728110698504),(1814,732948758531360015135107252228),(1824,1720563081526566943),(1826,3505273228957730586668),(1830,193520556818509),(1838,141303956119607),(1846,124833028351988749761298454),(1855,13577312605488510918735),(1856,1697924137312157775),(1857,544997681681367081),(1862,188022327492639),(1868,544988887064780841),(1896,34156176249234388490338350),(1910,13134536697925339521029),(1913,1139547610023633080),(1918,1711436585126060123),(1922,1720443784716410974),(1927,27112513580),(1941,66526292205588),(1946,37782363340203724858834988),(1948,210015110160455),(1949,14020088513049668362285),(1953,66526292115475),(1969,1783494178157273166),(1981,98530332310453589293457414),(1984,828762947891486855),(1986,13577312604387119996969),(1991,9445746381770938843295),(1996,824246153117745284),(1999,175926222889001),(2009,3579082729299831341076),(2016,123157516910657),(2021,193520556793943),(2024,188022595969046),(2032,9335083949870810767524),(2034,1720437186975457367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c2238bbb001d 0x60c11183df1b2a 0x4ec2b0830f0032 0x94a003c00305ce) (w 0x13c424c80df062e 0x6ac0f140139c16 0xcf40fc8ddf04ba 0x3c087810508d6)) (q (w 0x224c14580c301c2 0x63419f82bd058a 0x238c3ca82e706ca 0xc09d890306ae) (w 0x114406f800e802f 0xa2417282dd0762 0x5c46880298006 0x125a00bc9030122))) (q (q (w 0xaec29584a915c6 0x275c32c8a330756 0x1b5413187950846 0xd94449835711c6) (w 0xde00184450bc2 0x14e6ff85431a99 0x11141cc84eb0295 0x184c20a841280e7)) (q (w 0x336c1d6852b011a 0x1dbc2638a3303f2 0x1e600182c30516 0x56c041852b0861) (w 0x87443d805d1aee 0x3846f28ddf001e 0x161419e80790186 0x23f42b08fe100e6)))) (q (q (q (w 0x6344e88c4100a6 0x26a4423852f088a 0xd94449879510a2 0xc33888530e72) (w 0x42406383c280f3 0xe4c2be8073055a 0x35dc57140738006 0x274a03ec52b018e)) (q (w 0xacc15c8d390d2a 0x1cc03e8a330ede 0x2744620805311fa 0x6240c8887b02b6) (w 0x1e54449807902ce 0x1d844d488e306ca 0x211c42888ff0e72 0x1114338835710a6))) (q (q (w 0x23e201bc003006e 0x5c48180370026 0x2740b240138006 0x1bc0df822b095a) (w 0x1a402885451362 0x11141cc84eb07f2 0xc1448c4b0222 0x5ec357895e806f)) (q (w 0x7dc115855b027a 0x315c0df859502b2 0x14ac25484150742 0x13b45198cdb0f06) (w 0x64c01b876f098e 0xa2422284491896 0x1784338884713f2 0x35c201bc0030222))))) (q (q (q (q (w 0x3c222846b09d6 0x14600180df01c2 0x3c5198469050d 0x14e00180df01c2) (w 0x14c13d82b905ed 0x3c047831300a2 0x44401b80df01c2 0x32c0eb835d1126)) (q (w 0x23f447c86190bc2 0x159404a88d10512 0x5c009859d08a6 0x177a01bc0031206) (w 0x3a0c5cb841b003a 0x9441a98d9b06b6 0x17f4338884f1066 0xdc4070855680a3))) (q (q (w 0xdc47f805111c6 0x167446888f911fa 0x114c2b28013012a 0x4e00180171206) (w 0x4e00980911205 0x5e001833b0395 0x5a01bc13707e9 0x3841f140518936)) (q (w 0x4e009890080a7 0xd7444983f71541 0x1a6009800311c6 0xc1cb81890aad) (w 0x4c0cf8d2080df 0x1a6001890300d2 0x10cc77982b708b1 0x2f41d840738006)))) (q (q (q (w 0x238a03cc0030676 0xc468835707c2 0xcec17c83e500f2 0xc481801300d2) (w 0xc1c0cf8aa280f3 0xc36685b91a1a 0x2063b488fe80fb 0x13746208d6308f5)) (q (w 0x23fc53c872f0fe2 0x141c04088d105a2 0x23e400688fd0006 0x23dc03c807d00e6) (w 0x4e481801300d2 0x1a6001833b0989 0x2f2039c00307c1 0xc3ca837104f2))) (q (q (w 0x4d40b0845e80f3 0x30cc1f281e50056 0x1418682730dbe 0x1f600182e70276) (w 0x20629385210171 0x160a041c5fd0415 0x1a6c18780190366 0x216001813b0026)) (q (w 0x1b420a815b1b5d 0xac09a81ab1be6 0xb9c13983e503ca 0x4ec18683bd0026) (w 0xd944498a0d0006 0xb1c47b88f9000a 0x23fc33688511352 0x12ec01c88cc800b)))))) (q (q (q (q (q (w 0xd7c1b1868711f2 0xae00985fd1e0a 0x23f41ab800711c5 0x25dc01580130d36) (w 0x1430c866d108e 0x95406f82c0800b 0x255c02183ae8057 0x211c4bb89531092)) (q (w 0x3f433688511352 0x22e00988f900db 0x387c16780c304f9 0x4d40f2805d0326) (w 0x3f409d830d04e6 0x12046c00305ce 0x1ccc42e408b8116 0x259c0668cc1018a))) (q (q (w 0x214c39c878d13a2 0x21444d4884712a6 0x22c00280fd0cda 0x1f4471400591f2) (w 0xb1c47f835711ee 0x14e001805280fb 0x283203ec07d0009 0x214c39c878d011a)) (q (w 0x1f603e88ff0cda 0x14941f88d7115c5 0x23f41ec889302be 0x14c1ab88e3000e) (w 0x1a6c47b84450932 0x1e30c852f0026 0x88c1ef80d506f9 0x15841878019010a)))) (q (q (q (w 0xb9c0af808311fa 0x4ec34d88e31126 0x4c1b283570c32 0x1403e8003000e) (w 0xc01540059202 0x38541f98f7a800f 0x1edc55a843f0202 0x137c09f401981fa)) (q (w 0xd9401e88f90f66 0x255c34384530aca 0x26a442389771092 0x4c47f866d10a2) (w 0x81c6e0402b91ee 0x1ecc20584df18d2 0x211c4bb884912ae 0x1a1c33788511352))) (q (q (w 0x266a03ec02b0026 0x57c2c983f10ca6 0x224c0cd85fd0a4a 0xd9447c849911fa) (w 0x214c3c688e300fa 0xac337884713f2 0xb3c3da800a8107 0x174c79c86530e42)) (q (w 0xd8c25d85970b26 0x245c0cd85fd06be 0x25dc4fc88530f1a 0xac041866f108e) (w 0x112c007400b8026 0x14c66c87150812 0x1f447c849916f2 0x23dc001800b088a))))) (q (q (q (q (w 0x3362005c00506ae 0x2e1c0508213010e 0x20466086df00ba 0x23f444983af11f2) (w 0x255c07e88ff11c6 0x211c4bb89531092 0x4c33688511352 0xefa015c3650532)) (q (w 0x64589807d8ba2 0x1e3418c806100ca 0x3f44424895710a6 0x254c015806701fa) (w 0x4c336884712ee 0x24040058357000a 0x224a005c8d1000b 0x30c47b8f2b1f02))) (q (q (w 0x3c01481af0762 0xa241728451000e 0x23da014c0030276 0xae30c80f302ea) (w 0xc029855711c5 0x214c3d2831b11ee 0x20647f80130cd6 0x238c093802b11f1)) (q (w 0x19c4009861903ae 0x4c18d88fe8057 0x1ea041c8530f4a 0x23f447181550f0e) (w 0x166c00984df11ee 0x23fc42889a9108e 0xac01486710106 0x1264040407b8006)))) (q (q (q (w 0xac03d88f711f2 0x16002800b0052 0xae01481c50025 0x1ee30c81d711c5) (w 0x3f94040c26d1625 0x166c033807d11fa 0x255c42987390052 0x23fc4bb89531092)) (q (w 0x19ac423802b00f6 0xc00580050026 0x2b8c3a840059202 0x322c471400b83ce) (w 0x23dc55080050936 0xc19d86808053 0x1b9c12e804c8057 0x3c015846d05a6))) (q (q (w 0xbe400388e707ca 0x1409d80510676 0x2c44940078006 0x3447e88ff06ca) (w 0x126c029849b088a 0x1c0148013000a 0x1e47b88d11542 0x2a9a005c9551cd9)) (q (w 0x3f400985070086 0x1400688fd000e 0xa624f8be8800f 0x14471819f11f2) (w 0x23440018aa1000e 0x33ac0758238800f 0x23dc28384df0316 0x1c16885b9169a))))))) (q (q (q (q (q (q (w 0x1140018013000a 0x23da015c0050c32 0xb441448463006e 0xb4414484510006) (w 0xde0018005000e 0x4c47e81c911fd 0xac01b8005001a 0xe947cc82388027)) (q (w 0x1144001835d1126 0x1c00282d10512 0x23e2015c8e30006 0x1c009802b017e) (w 0x1e47a8005800a 0x1c0a009c8d10d3e 0x2402015c11f0136 0x18ec09a40138026))) (q (q (w 0x10e1a882c4806f 0xc2dc84671419 0x112026c01311a2 0x13447f405186ae) (w 0xc0028042809b 0xc09d833b05f2 0x176c49d8ad28087 0x1cf421d812e80a7)) (q (w 0x3443ba8021028e 0x21943a2824b14ba 0x1a1c352885f1366 0xd941af80390a02) (w 0x1a9442c89771e0a 0x1cc43c89030d0e 0xc54003856511c6 0x23f400282f90086)))) (q (q (q (w 0x4c0268aa1001a 0x27c54b85a28043 0x14044e3811d0d42 0xd7c1b180b70a16) (w 0x1a1c26b85fd01a2 0x240c36880968073 0x13640298003033e 0x66c00388e306ca)) (q (w 0x3447e80070072 0x2a8402680130042 0xc160401391a2 0xe600182be8043) (w 0x1e1a021c003033d 0xc16a404d8006 0x19e00182c480a7 0xada03dc00301bd))) (q (q (w 0xc07040838006 0x21e0018288810b 0x5e2045c0030515 0xc3ca408d8006) (w 0x24600182f2811f 0xbda04ac0030471 0xc17d409b8006 0x27e0018278813b)) (q (w 0xc1a050c0030dcd 0xc0ec40b18006 0x2de0018312816b 0xd6205cc0030671) (w 0xc1b840bf8006 0x316001839a8183 0x39a063c0030739 0xc0fa40cd8006))))) (q (q (q (q (w 0x35600183a4819f 0x25a06bc00306ed 0xc0fe40978006 0x3760018e2c81b3) (w 0x10b206fc00307d9 0xc22340e18006 0x39e001859a81c7 0xe7a074c0030595)) (q (w 0xc16840ed8006 0x40600183e681f3 0xb9a081c0030275 0xc05e41058006) (w 0x4260018138817b 0xb92087c00302fd 0xc04941198006 0x47600183b08127))) (q (q (w 0x3d208fc0030aad 0xc1fb40f58006 0x48e001844c8243 0xb72092c00308e9) (w 0xc20c412f8006 0xe00181e8826b 0x83209cc01311f1 0x1b64034413b800a)) (q (w 0x37603080dc827b 0xe4209fc1050201 0x13944fe8461040e 0x94481414781a2) (w 0xd5c09c814991c6 0xd7c1b181468297 0x255c4d28565000e 0x52c343866d1092)))) (q (q (q (w 0x51e09c87551202 0x66c06884e50055 0x239c1a380fd027a 0xae00288e50d56) (w 0x15448d8a91121d 0x1401289030276 0x4e41ab81470056 0x23b400686aa8057)) (q (w 0x4ec002802b01fe 0x5a015c357028e 0xac47f4017893a 0x8c481402b91a2) (w 0xc54578848a81ff 0x57c0688bb1094a 0x26944718893020a 0xf244d783651092))) (q (q (w 0x211c4bb85fd0d0e 0xd5c0a580070ce2 0xac23b81390026 0x4e400b890111fa) (w 0x140018a0c8027 0xe009802b0c32 0x3402009c3570291 0x121c4d684610592)) (q (w 0x23d406884e500fa 0x1d8439c80050aca 0x21244ab89a510a6 0xac001814b0cde) (w 0x38447140039202 0xe09c83570006 0x2a4448d407d8276 0x1f40038003068e)))))) (q (q (q (q (q (w 0x4ec72e80688277 0x10c34140698272 0x8cc48d413b8dba 0x2c3ac8ad2828f) (w 0x66c2fe80970017 0x1b7402188fd06ca 0x2404471800d01fa 0x1a403e835711ee)) (q (w 0xe00181390056 0x246c21b8bc1068d 0xe00188d08057 0x1a605b81a905b1) (w 0x46404380051222 0x24da03ec0030126 0x24c08c808700d2 0x2ea464b41398006))) (q (q (w 0x46408e80c3010e 0x4b404a41498006 0xc0a48139025b 0x2bb203ec07d068e) (w 0xd7444a81398222 0x29fc07380050036 0xc0498119061a 0xbba00dc69b06d6)) (q (w 0x211c4ab808906a6 0x1ffc27384d31092 0x15943438a190cda 0x39c002890b120a) (w 0x3ac04a414b8006 0x137c283818b19d6 0x52c487813d120e 0x14486801b120a)))) (q (q (q (w 0x1f40018093062a 0x52e03e84930037 0x1b8c450843d0271 0x6a434d836b06ba) (w 0xc043811905b2 0x129c3f98df3082a 0x4740618315124a 0x4640a5807d0036)) (q (w 0x48a09cc0030126 0x39401a8027006e 0x4e405880950216 0x4740818005061a) (w 0x2c2013c0030232 0x9c49982f90dca 0x52c03e869b06d6 0x44415a40278006))) (q (q (w 0x21c08c803585b6 0x9c00b8003006f 0x1d453240278296 0xf344d98c3d163e) (w 0xfbc280829d10be 0x135c52e8a5b144e 0x30c04983150aca 0x6c0018119023a)) (q (w 0x244a03ac07d0d0e 0x47406180751386 0x46403e801b004e 0x270c48d40758006) (w 0xc08c811d0186 0x6c0a5802700fa 0x4f44e189188217 0x6c01380750216))))) (q (q (q (q (w 0x46408e80c300fa 0x6a40f2401b8006 0xc34013c2730142 0x40c002890d11ca) (w 0x6c00180930232 0x4d403488f280eb 0xc0498119010e 0x326c16d40698036)) (q (w 0x46404382c7191a 0x1d403484e5062a 0xc049813511d2 0x2ec4478410b8036) (w 0xc5409a810b002e 0x1d400d80030126 0x464013406980d2 0x239c44188e8804f))) (q (q (w 0x24c081830d004e 0xc08c811d0186 0x23fc03480750036 0x4f401386aa80eb) (w 0x24c0818005061a 0x1d4034801b0006 0x9c09a88ee804f 0x6e00180930036)) (q (w 0xb640d480b70dc9 0x2402013c2f90162 0x19345e940698292 0x1d64d2895716ce) (w 0x24c043802700d1 0xdac00d86190232 0x21c01a40278006 0x46401380170292)))) (q (q (q (w 0x1d45e840178006 0xcc0a340278bfa 0x64c142855b004e 0x1a433382f905b2) (w 0x1400b800700fa 0x30c08180e7010e 0x6c0018119023a 0x24c09a88e2802f)) (q (w 0x249200bc0170006 0x83a00dc047029e 0xd4c3148b97003a 0x1e944198c4f06b6) (w 0x9442b28853109e 0x8c200ec5fd002e 0xedc37a84d50876 0x372013c7af0192))) (q (q (w 0x8ec3ee80270e92 0x1c00b8565048a 0x80c0138f0e8067 0x1ffc0e981cf00c2) (w 0xd4c62581930066 0x26943b080870aca 0x1ce460c835b1092 0xc003866d10a6)) (q (w 0x23e41ae8893002e 0x15346af40279202 0x2ed40be8da90cb6 0xce3ff83151b4e) (w 0x93c0be815d10f5 0xcc001801701ce 0x1b4c1ae88930222 0xc07380171206)))))))) (q (q (q (q (q (q (q (w 0x9e480802711fe 0x39c335801d11f9 0x7601389010006 0x1a1c2b2832d0281) (w 0xd4c42489570656 0x5c003866d06b6 0x10ec2708230804f 0x159406486f5076e)) (q (w 0x23401382510a3a 0x1f743b587490f5a 0x26941a9835b1832 0x214c424832b0e72) (w 0x5c00385650cda 0xa00ec901003a 0x741ae88930242 0x30c18a8038803b))) (q (q (w 0x7600e88f6804f 0x141c39a8fcb0349 0x135c0138a5a8067 0xc04385071106) (w 0x6fa013c4f50d0e 0xd2400e403594fe 0x327c05c4007800e 0x2fc0758113001e)) (q (w 0x2414487804d026e 0xc043800511ca 0x21e4646401d800e 0x1d600388e280d3) (w 0xc03a8805017d 0x75a00ec01d1202 0x61402686711292 0x39c002890b11ca)))) (q (q (q (w 0x1f602380070006 0x22841a38c1f1249 0x11dc002807d121e 0x29e4025407d803a) (w 0x19b444a88470a32 0x13407388b3008e 0x24e00284770006 0x243c45080f70055)) (q (w 0x11dc03e86ab0126 0xae0038005003a 0x1447280ed1209 0x1aaa03ec0070006) (w 0x7423b8007000a 0x37600181d70127 0x7c34383c90101 0x29e47f285070a2e))) (q (q (w 0x1ce44bb80dd0bfa 0x242c3388853108e 0x24c026800701ce 0x7400280170006) (w 0x2492003c01d008e 0x740158101004e 0x243c0018093009a 0x30ea013c005000e)) (q (w 0x29e40628e4515e2 0xc8419a85d10ec2 0x2ebc3ef87d5062a 0x6c0af8293170a) (w 0x5c34380271266 0x24bc049804d0056 0x11dc1a3800301ce 0x14003890f086e))))) (q (q (q (q (w 0x2e3c47f4007803a 0x6e001800700ea 0x1bc43c81ef1221 0x242c4828895120e) (w 0x1d400d80e7000a 0x1bc481401d8006 0x9e001807511ee 0xc5447c869b00d1)) (q (w 0x1d4002811f013e 0x3732015c003000e 0x245c48985fd15aa 0x7400180e70056) (w 0x6e449801b004e 0x1c00d81f111ed 0x12da00dc00300ea 0x216442f89f91366))) (q (q (w 0xc5406184e50d4a 0x27c05c85fd0d0e 0x344c48b83471232 0x39c00d8ca900fa) (w 0xb640c980bf171e 0x21c00380f900ea 0x21e44ce401b8006 0x39c5db8907030a)) (q (w 0x1e44818687171e 0x1c00d8477000a 0xc5414d80750006 0x6c23b894b018e) (w 0xc00380bf01aa 0x2e1c62e401d80ea 0x7436e8ba702c2 0x3ac4a5809d02ce)))) (q (q (q (w 0xb640df8193017e 0x5c073808701f2 0xc003807501aa 0x3eca00ec01b08ee) (w 0x14486892304ee 0x11dc03c80eb171e 0x3c05c80c30036 0x35405f801d020e)) (q (w 0x1c07c808700ea 0x15ec0ed40278006 0x3ac073890b120e 0x1e44818027017e) (w 0x11dc03a80070006 0x6c14d801b000a 0x41c007809f062a 0x1d406a80bf003a))) (q (q (w 0x2fba002c003000e 0x8ac00e80050dba 0x21c07c82d9037e 0x1d406a801701ce) (w 0x3a001c003000e 0x3a002c0e301b2 0x26a003c07b010a 0x2cbc08880cf0232)) (q (w 0x43c01040178006 0x17e404d401b810a 0x2a8a00ec1190036 0x2dc0024017802e) (w 0x21c16f81a9035e 0x49c48e40218232 0x19b444b8d130042 0x33c08c801b06ba)))))) (q (q (q (q (q (w 0x21c00b89051236 0x7200bc0031546 0x5c47c401d810e 0x239c067801c802f) (w 0x2a8c00b88e511d2 0xbc446c40178006 0x269442987390d3e 0x19b442889a91092)) (q (w 0x8600b8fc10006 0x3522013c9a905e1 0x1a7c47440218042 0x5c01088cf11e2) (w 0x26a452688928043 0x464631866d10a2 0x8400b8087019e 0x31c422e402b8006))) (q (q (w 0x2ad464b843b0156 0x32540e780610192 0x109404c4069934a 0x1a4362806317b2) (w 0x50c1b682e10326 0x1344271877700ee 0xedc054807f098e 0x1c5c38e87b90fa2)) (q (w 0xd743b587dd0e52 0x1d84163808706a6 0x27e442489a50e8a 0x213c419884712ee) (w 0x1e947cf835b1832 0x19b442987391bca 0x18e64b80eb007e 0xda015c02b11f1)))) (q (q (q (w 0xac4788925019e 0x9a010c0030042 0x21244288739134a 0x2454489866d10a6) (w 0xc00b80211236 0x9cc36a80f4802f 0x43c0334021811e 0x4bc09a8004804f)) (q (w 0x281c015c105010e 0x2e5465b858a806f 0x53429d40678aba 0x23f46bb805b09fa) (w 0x23ec47f803b00ce 0x214013403b8006 0x274401d8027801e 0x27e44bb89a911fe))) (q (q (w 0x38c338884710a2 0x414481808f0042 0x8600b8037088a 0x21c06080d90c39) (w 0x23d201bc08f020a 0xf2c6e040218042 0x214419a89a91be6 0x286418485010a16)) (q (w 0x234426f8cd10cda 0x5c01088f50056 0x9e07180268043 0xc067802111f1) (w 0xae34f802191f2 0xee0eb811b11c1 0x31fc44d83371145 0x212442889571352))))) (q (q (q (q (w 0x21e401d86690006 0x1c24447403b88a6 0xde229803b006e 0xac01b80ed11a1) (w 0x392015c0170042 0x22c098810901b2 0xac47c4037811e 0xee00180ce8057)) (q (w 0x1bd42b581950ed5 0xcd466486a100b7 0x309424389ad08c2 0x1a1c0688bb109ca) (w 0x26944298739124e 0x247c335884912ae 0x3bb2033c0030076 0x19a037c38d1506))) (q (q (w 0x5c01d836b0046 0x3d8a011c0210056 0x172c19b8e8118e6 0x1ce4493868703ae) (w 0x19ac424895710a6 0x47a033c003123e 0x2264033808f01b2 0x235c043804d01da)) (q (w 0x84015803b0046 0x5e48088f7002e 0x8600b861900a1 0x224c011c12111a1) (w 0x11434384b10a1e 0x5c30c80211206 0xc47d402191ee 0x1bc426b82348057)))) (q (q (q (w 0x23ba01dc00d0056 0x23ac47688e50a62 0xc00689030076 0xee0388b070cfe) (w 0x23da026c4df0149 0x5c01086e50076 0x74551402191f2 0xd5c011403b91ee)) (q (w 0x3442fe80db1126 0x23fc47a818111fa 0xec0068071081a 0x238c00b802111ee) (w 0x13447e402191f2 0x8e00188fb1206 0x8a01dc5cb19bd 0x5c0108055001a))) (q (q (w 0x2cc1bf402391f2 0x34406d8893006e 0x23f447a85fd0302 0x1b440478071001a) (w 0x1a6c690805501fe 0xdac00b80710046 0xc06788f70042 0xdcc039401791f2)) (q (w 0x11dc1ab81728043 0x5c5b6806d09ea 0xcc6618c3c8047 0x2d14726853b1f96) (w 0x254c4fc89a9015a 0x214c42388510f4a 0x23cc49680338cd2 0xde00185070002))))))) (q (q (q (q (q (q (w 0x240c305803311c9 0x13d42838477006e 0xf4c05740338006 0x11dc0b881190066) (w 0x2dc01340338a0e 0x9e08c81a9035e 0x5c01180331201 0x8c2f980168047)) (q (w 0xcc25888f08067 0x5c28380230d0e 0x1c420689028047 0x238a011c02311fe) (w 0x8c00b8033918a 0xde46280168047 0x8844d583531345 0x141c18a80b7099a))) (q (q (w 0xca426689aa809b 0x1f72033c507048a 0x13c033835b06a6 0x19e00b804f8a0e) (w 0x6478800111e5 0x19e011801700ce 0x19c4878e9911c9 0x19e00b802309ea)) (q (w 0x141c01b8ced11e1 0x19e0338073802e 0x13203ac2c71541 0x23f41aa84dd156a) (w 0xe40c780110a0e 0x21c006809d016a 0x1a008c00301f2 0x240c468801101aa)))) (q (q (q (w 0x19c011801700ea 0x1e471803711c6 0x5c00388c50029 0x5c446f400791c6) (w 0x5c20e89028047 0xc0419a8dd4806f 0x33fc4ae899d005e 0x1a1c28384df069a)) (q (w 0x3f4036892b005f 0xc01b8017009b 0x5c2f9803680cf 0xc0419a822880db) (w 0xbc611899d01ee 0x19c036892b09be 0xdac28380370d0e 0xbe0018017000e))) (q (q (w 0xbc00ac015002d 0x136001804c80cf 0x1b623b81d7014d 0x1b448780d11c01) (w 0x141c0178067009a 0x1c02a8007002e 0x5c1ab8000800f 0x2394035890e805f)) (q (w 0x5c27a8007005e 0x24ac1a0892c805f 0xf3c057404d8006 0x24dc4338c85108e) (w 0x141c20e811908ee 0x11dc0178023000e 0x5c000804f002e 0x26a439a89b48003))))) (q (q (q (q (w 0x214c42388510f4a 0x4472890f0ce2 0x1c00b850709ea 0x282c495400180e6) (w 0x9c16c40238006 0x240c03888d1010e 0x2f2017c001141a 0x238c4688011010a)) (q (w 0x11dc5068903005e 0x2342008c001002e 0xcc008402f81be 0xce00a8011802e) (w 0x11dc50684a1005d 0x1b940088001002e 0x1c30c80330d36 0x1b441b280968003))) (q (q (w 0x15ec3f88aab1206 0x23f407e81050a0e 0x9c0744011801a 0xdc008890311a2) (w 0x460008007002e 0xdc00680211205 0x400386190022 0x17cc49540118006)) (q (w 0x5c283803b0006 0x860088687000e 0x141c494857b154d 0x141c01d8003001a) (w 0x2a9a013c0fd0d0e 0x141c46c892914f2 0x10c013803b0006 0x443438021001a)))) (q (q (q (w 0x400380170a0e 0x8a008c0150003 0x4434385070076 0x5600b80070002) (w 0xc484814f1251 0x1a1c00a800d0076 0x141c00380010022 0x2422000c8f9002e)) (q (w 0x54c34140078926 0x14c07a401180e2 0x36409b800e802b 0x5e0438119025e) (w 0x234c44785250265 0x312c0d480b68043 0x5e0438893002e 0xd5c1ae890311a2))) (q (q (w 0x224c21488f48047 0x864818021004f 0x21ec39481150425 0x3446f28c97007e) (w 0x8444985251832 0x8c1ae89030da6 0x214c4248739134a 0x861ab80010cd6)) (q (w 0xd74000802711a1 0x8601083570926 0x26b4230820700b5 0x3094243806f13fa) (w 0x3fa011c0d109ca 0x8400080278a5e 0x41b2803c8067 0x4fc44940378042)))))) (q (q (q (q (q (w 0x8c1b2800111c6 0x255c0198687006e 0x212439c89a5128e 0x84015866b10a6) (w 0x8c01080ca8047 0x2bac16c402191ee 0x23fa011c0870232 0x4c00040218042)) (q (w 0x240424e802e8027 0x4c00089030da6 0x2402009c8f70042 0xce028802f8042) (w 0x127436c80df1641 0xcc000802f01c2 0x139452088d2805f 0x1e744ab86a5098e))) (q (q (w 0x233c5ff88770432 0x441c380df02ba 0x2404070849d0db2 0x4019802f0a4a) (w 0x4c343869b0042 0x5c2008c8ff11ee 0x17a009c47706ae 0x6e402b8c4d01f6)) (q (w 0x1e9459983531e1e 0x1a1c79d88530e72 0x44336884912ae 0x4400980218056) (w 0xbe08288e30232 0x1ebc6ef8167071d 0xc545cf819d0122 0x313402b82588067)))) (q (q (q (w 0x13bc390876b0ee2 0x214c39c87ff06a6 0x443368849128e 0x251c02380330056) (w 0x1ce4020855d1092 0x211c4fc8853168a 0x2bc01580110cda 0x4423b80130046)) (q (w 0xc448140138042 0xc623b852f0043 0x22bc6e08247111d 0x251c2ae80ef0112) (w 0x3f44343884912ae 0xac336884712a6 0x2841bf40338022 0x227418c805d035a))) (q (q (w 0x9cc00086df06ca 0x39041888342806f 0xcc01b888f11b6 0x19b4423897712a6) (w 0x5400886b10d36 0x2c6413980010dbe 0x144c12340158006 0xcc02588908067)) (q (w 0x19b442389530002 0x3bc04488af0022 0x21244ab89470aba 0xac33688470d0e) (w 0xd2c0a240338022 0x146472088c906c2 0x1b7c09240378022 0x1944457403b9122))))) (q (q (q (q (w 0xcc01d8e8d006e 0x25dc4a988490002 0xac008866d108e 0x238a00ac013002a) (w 0x4c00080150202 0x401780130062 0x3d0a009c9010022 0x310478786f5189a)) (q (w 0x1e9439c8d631f3e 0x4c008866b10a6 0xbe0188000802b 0xefa019c0150022) (w 0x145c2b440378bae 0x18403280191626 0x3f47e88319006e 0x21244ab88530f1a))) (q (q (w 0x19ac423897712a6 0x14bc07980110056 0x4c00a80330002 0x2c5c60c40139202) (w 0x3c406486f5071a 0x32200ac43701f6 0x664a1896d00c2 0x2cfc3988d630191)) (q (w 0x145c7228f350562 0xd4c78780150032 0x1a1c137843706b6 0x46015801109ea) (w 0x2a8200ac52f01a5 0x4c36c81530162 0x6600980450002 0xce55080450025)))) (q (q (q (w 0xea447a80110031 0xcc009800101f2 0x4647f8013008a 0x12009c0830059) (w 0x3406a82d9006a 0x15ca002c0f9010e 0xd7400b401982d6 0x31e41a98048802f)) (q (w 0x251c2fe855d168a 0x20cc42389f91092 0xb6008866b109e 0x18a00bc0171205) (w 0x23d462680690d8e 0x1f743a3808d1206 0x1941018f0f0de6 0x1d840e981cf00c2))) (q (q (w 0x19ac0c988531092 0x224c1a984291896 0x9441ae835b189e 0x44000852f002e) (w 0x24044c68aa1010e 0xc00e8006802f 0x5c008866b0fb6 0x5c008810d1542)) (q (w 0x4b455040079202 0x9c003c8f7000e 0x349c00840178002 0x5e00b801d8056) (w 0x2402003c00711c5 0x400b800701c2 0x139c73f8dc0800f 0x27e419b87c9105a))))))))) (q (q (q (q (q (w 0x30bc5a888311dfa 0x1a1c2fe819b0b8a 0x23da00bc0110b96 0xd5c0104007800e) (w 0x1c23b80010a5e 0xd4c7688b288043 0x2d1401685ff1fca 0x19ac42389f912ee)) (q (w 0x840088667009a 0x4018800708ee 0x8c0b84027800e 0x11dc01380af0042) (w 0x331400c4021800e 0x2ad437c87dd0f62 0x3e1431286c908fe 0x254c4248947008e))) (q (q (w 0xd6c4278833108e 0x1d8457b8c4f0602 0x1ce412887a51ac6 0x134008866b10a6) (w 0x84333800708ee 0x391423f86f48033 0x642e785cd1e1e 0x313c1808af71ac6)) (q (w 0x1ce43d2835b04a2 0x211c4a988530ec2 0x11dc02680110cd6 0x660108667000e) (w 0x7400c802f000d 0x12e436780128033 0x4430c82fd093e 0x3bca009c0030002)))) (q (q (q (w 0x240c05d801f00e2 0x1c000852f09ea 0x64480401d8032 0x8e21b8bae8043) (w 0x403880291545 0x172c01140278042 0x1a1c00388eb11ca 0x1f62014c0030022)) (q (w 0x4015838502be 0xa436e88fd0022 0x1c4006801d0002 0x1b7400481288053) (w 0x233c46988d911b6 0x3403880270052 0x4297801d0042 0xc55080070022))) (q (q (w 0x940098ef2803b 0x13d448180bb003e 0x6400380010a5e 0x23b2009c01d1542) (w 0x7455088eb002e 0xc010800d0026 0x7e00181b4802f 0x186424f83730275)) (q (w 0x5c006801d0022 0x9600180010042 0x17f40cd800b01ad 0x3f40088929003e) (w 0x2252005c003000e 0x1c1b2801f8046 0x2c2e580250d0e 0x5c02180010dba))))) (q (q (q (q (w 0x4400e8021001a 0x2ee45d740238026 0x57c1c280279216 0x11dc00585cb0046) (w 0x4c343801d000e 0x1b74021800d0022 0x940008021002e 0x28c09585c48017)) (q (w 0x3402186dd11b6 0x2c46f88cf11b2 0x42978aa1003a 0xc00c80070022) (w 0x1c00a80008017 0x4e005802101f2 0x26c06680d5022d 0x1c23b8001093e))) (q (q (w 0xc005802101f2 0x24a4004889a802b 0x3400380111212 0x5e00180130042) (w 0x1c008800911e9 0x1a004c0150026 0x5c2e58687003e 0x660098011002a)) (q (w 0x172c00c8009004d 0x1c23b8015002e 0x4c3438021001a 0x33468840098022) (w 0x424f801b0136 0x2c01080f9010e 0x23d200ac0030012 0x5600380150692)))) (q (q (q (w 0x436e81351f1d 0x24005802101f2 0x27a004c01511c6 0x226c083800f14fe) (w 0xb640c981bf1062 0x34043809501aa 0xdac34d802101f2 0x24008825106ba)) (q (w 0x3e001800b0026 0xdac004869b0009 0x1600980210016 0x24a400280591215) (w 0x840068007001e 0x1600180090022 0x186400086dd042d 0x8407c800d0022))) (q (w 0x600180090016 0xc5404f80bd0071 0x11dc2fe8b51151e 0x8407c8087000e) (w 0x23ac2e580090016 0x4c00880050002 0x1400088ed0006 0x21001a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h28 h31 h36 h44 h52 h58 h59 h63 h64 h100 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1080 21),(R u101 Z1986 101),Z2813⟩,⟨⟨(R Z326 u5 5),Z3909,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1242 57),(R (R Z2193 u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z528,(R (R Z4111 u36 36) u100 100),Z528,Z528⟩,(R u31 (R u21 Z1449 21) 31),(R u63 Z2385 63),Z3335⟩,⟨Z924,(R Z1655 u95 95),(R Z2589 u122 122),Z3569⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R Z2033 u36 36),Z2875⟩,⟨⟨Z404,Z3978,Z404,Z404⟩,(R Z1309 u28 28),(R (R Z2271 u76 76) u100 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4134,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R u14 Z1510 14),Z2412,Z3410⟩,⟨Z956,Z1765,Z2639,Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3840,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1191,(R u57 Z2083 57),Z2907⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,(R Z1338 u122 122),(R u101 Z2320 101),(R Z3209 u122 122)⟩,⟨(R u14 Z689 14),Z1539,Z2465,Z3454⟩,⟨(R Z988 u81 81),(R u101 Z1895 101),(R Z2696 u100 100),Z3665⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3877,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1216,(R (R Z2143 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z505,Z4063,Z505,Z505⟩,(R (R Z1393 u95 95) u123 123),Z2346,(R Z3311 u127 127)⟩,⟨Z823,(R u63 (R u31 Z1569 31) 63),(R u121 Z2516 121),Z3515⟩,⟨Z1029,(R u101 Z1938 101),Z2790,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1086 21),(R u101 Z1996 101),(R u63 Z2824 63)⟩,⟨⟨Z336,Z3916,Z336,Z336⟩,(R u121 Z1265 121),Z2200,(R u57 Z3111 57)⟩,⟨⟨Z551,Z4116,Z551,Z551⟩,(R u31 (R u21 Z1462 21) 31),Z2389,Z3351⟩,⟨Z929,Z1712,Z2594,Z3577⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u31 (R u21 Z1144 21) 31),Z2046,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4019,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1313 u58 58),(R u37 Z2278 37),(R Z3183 u58 58)⟩,⟨⟨(R u14 Z619 14),Z4141,(R u14 Z619 14),(R u14 Z619 14)⟩,(R u14 Z1514 14),Z2421,Z3427⟩,⟨Z967,(R (R Z1788 u33 33) u36 36),(R Z2645 u123 123),Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1195,(R u121 Z2100 121),Z2911⟩,⟨⟨(R u12 Z463 12),Z4046,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u31 Z1352 31),Z2330,(R u63 (R u31 Z3231 31) 63)⟩,⟨(R (R u14 Z697 14) u16 16),(R Z1549 u78 78),Z2472,Z3491⟩,⟨Z995,(R u37 Z1907 37),Z2753,Z3680⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3881,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1221,Z2156,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4070,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,Z1425,Z2356,Z3317⟩,⟨Z894,(R u31 Z1574 31),Z2551,Z3522⟩,⟨Z1040,Z1957,Z2794,Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3786,Z35,Z35⟩,(R u85 Z1106 85),(R u101 Z2000 101),Z2842⟩,⟨⟨(R Z352 u69 69),Z3966,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1277 121),(R Z2219 u123 123),(R u57 Z3124 57)⟩,⟨⟨Z557,Z4122,Z557,Z557⟩,(R u85 Z1493 85),(R u63 Z2394 63),Z3359⟩,⟨(R Z934 u81 81),(R (R Z1735 u33 33) u36 36),(R (R Z2615 u52 52) u59 59),Z3608⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R Z2058 u100 100),Z2888⟩,⟨⟨(R u65 Z434 65),Z4025,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1319,(R u37 Z2291 37),Z3188⟩,⟨⟨Z656,Z4152,Z656,Z656⟩,Z1518,Z2437,Z3433⟩,⟨Z971,Z1810,Z2677,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1200,(R Z2112 u97 97),(R u57 Z2926 57)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z4053 u36 36) u100 100),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1369,(R u14 Z2336 14),Z3303⟩,⟨Z755,(R u31 Z1554 31),Z2482,Z3501⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1911 37),Z2767,Z3694⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3886,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1225,(R Z2167 u122 122),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u12 Z516 12),Z4076,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1433,Z2367,Z3322⟩,⟨Z899,Z1643,(R (R Z2565 u52 52) u58 58),Z3546⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1961 37),Z2798,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),Z2020,Z2859⟩,⟨⟨(R Z375 u16 16),Z3972,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1293,Z2250,(R (R Z3155 u117 117) u127 127)⟩,⟨⟨(R u12 Z567 12),Z4129,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u14 Z1503 14),(R u63 Z2401 63),Z3380⟩,⟨Z944,Z1758,Z2626,Z3613⟩⟩,⟨⟨⟨Z87,Z3832,Z87,Z87⟩,Z1182,(R u57 Z2070 57),Z2898⟩,⟨⟨(R u65 Z446 65),Z4034,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1328,(R u101 Z2310 101),Z3199⟩,⟨(R (R Z666 u69 69) u78 78),Z1527,(R (R Z2459 u16 16) u64 64),Z3439⟩,⟨Z981,(R u37 Z1879 37),Z2684,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1205,(R (R Z2138 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u14 Z476 14),Z4057,(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R Z1389 u95 95) u123 123),(R u14 Z2342 14),Z3307⟩,⟨(R Z776 u95 95),(R u31 Z1561 31),Z2487,Z3508⟩,⟨Z1017,(R u101 Z1933 101),Z2771,Z3710⟩⟩,⟨⟨⟨Z286,Z3903,Z286,Z286⟩,Z1230,Z2181,Z3098⟩,⟨⟨(R u12 Z520 12),(R (R Z4105 u36 36) u100 100),(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1443 u76 76),(R Z2379 u78 78),Z3327⟩,⟨(R Z908 u17 17),Z1648,Z2580,Z3563⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1972 37),(R Z2804 u117 117),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1081 21),(R u101 Z1987 101),(R u63 Z2814 63)⟩,⟨⟨Z331,Z3910,Z331,Z331⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),(R Z3104 u122 122)⟩,⟨⟨Z532,(R (R Z4112 u36 36) u100 100),Z532,Z532⟩,(R u21 Z1456 21),Z2386,Z3337⟩,⟨Z925,(R Z1656 u95 95),(R Z2591 u122 122),Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R Z2034 u36 36),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z405,Z3979,Z405,Z405⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2273 u76 76) u100 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4137,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1511,Z2413,Z3422⟩,⟨(R Z957 u17 17),Z1782,(R Z2641 u123 123),Z3618⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3841,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1192,(R Z2086 u33 33),Z2908⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,(R Z1339 u122 122),(R u101 Z2322 101),(R Z3210 u122 122)⟩,⟨(R (R u14 Z692 14) u16 16),Z1541,Z2467,Z3456⟩,⟨Z989,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2697 u100 100),Z3666⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3878,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1217,Z2144,(R u121 Z2944 121)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4067 u36 36) u100 100),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1421,(R u14 Z2347 14),(R Z3313 u127 127)⟩,⟨(R (R Z824 u76 76) u78 78),(R u63 (R u31 Z1571 31) 63),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3517⟩,⟨Z1036,(R u101 Z1939 101),Z2791,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u101 Z1997 101),(R Z2829 u53 53)⟩,⟨⟨Z343,Z3963,Z343,Z343⟩,(R u121 Z1268 121),Z2201,(R u57 Z3112 57)⟩,⟨⟨Z554,Z4117,Z554,Z554⟩,(R u85 Z1481 85),(R u63 Z2390 63),Z3352⟩,⟨(R Z930 u81 81),Z1729,Z2606,Z3578⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2051,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R Z4022 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2281 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u14 Z621 14),Z4145,(R u14 Z621 14),(R u14 Z621 14)⟩,Z1515,Z2426,Z3428⟩,⟨Z968,(R (R Z1789 u33 33) u36 36),(R Z2646 u123 123),Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1196,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨Z469,Z4047,Z469,Z469⟩,(R u31 Z1353 31),Z2332,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z724,(R Z1550 u78 78),Z2473,Z3495⟩,⟨Z1001,(R u37 Z1908 37),Z2764,Z3689⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,Z1222,Z2158,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,Z1427,Z2358,Z3318⟩,⟨Z896,Z1606,Z2560,Z3524⟩,⟨Z1041,Z1958,Z2795,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3787,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1107 85),Z2009,Z2851⟩,⟨⟨Z353,(R (R Z3969 u36 36) u100 100),Z353,Z353⟩,(R u121 Z1280 121),(R Z2220 u123 123),(R u121 Z3137 121)⟩,⟨⟨Z558,Z4124,Z558,Z558⟩,(R Z1496 u95 95),Z2395,Z3372⟩,⟨Z936,Z1755,(R (R Z2616 u52 52) u59 59),Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),(R Z2060 u100 100),Z2889⟩,⟨⟨(R u65 Z437 65),Z4026,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1322,(R u37 Z2294 37),Z3192⟩,⟨⟨Z660,Z4162,Z660,Z660⟩,(R u14 Z1519 14),(R (R Z2456 u44 44) u64 64),Z3434⟩,⟨Z972,Z1811,Z2678,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1201,Z2117,(R u57 Z2927 57)⟩,⟨⟨(R u12 Z473 12),Z4054,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1370,(R u14 Z2339 14),Z3304⟩,⟨Z772,(R u63 (R u31 Z1557 31) 63),Z2484,Z3503⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1912 37),Z2768,Z3697⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3897,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1226,(R Z2168 u122 122),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u12 Z517 12),Z4077,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1435,Z2369,Z3323⟩,⟨Z901,Z1644,(R (R Z2567 u52 52) u58 58),Z3551⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),Z2799,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1111 85),Z2025,Z2862⟩,⟨⟨Z401,Z3973,Z401,Z401⟩,Z1294,Z2252,Z3158⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4130,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,Z1504,(R u63 Z2402 63),Z3384⟩,⟨Z945,(R (R Z1760 u97 97) u100 100),Z2627,Z3614⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,Z1187,(R u57 Z2074 57),Z2900⟩,⟨⟨(R u65 Z447 65),Z4035,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1331,(R u101 Z2311 101),(R Z3205 u122 122)⟩,⟨(R (R Z668 u69 69) u78 78),Z1530,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3445⟩,⟨Z982,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2686,Z3651⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,Z1206,(R (R Z2140 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨(R u14 Z478 14),Z4058,(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R Z1390 u95 95) u123 123),Z2343,Z3308⟩,⟨Z811,(R u63 (R u31 Z1562 31) 63),Z2488,Z3509⟩,⟨Z1020,(R u101 Z1934 101),(R Z2776 u53 53),Z3712⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z3906 u36 36) u100 100),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1231,Z2185,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u12 Z521 12),(R (R Z4106 u36 36) u100 100),(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1444 u76 76),(R Z2380 u78 78),Z3328⟩,⟨Z920,Z1649,Z2583,Z3564⟩,⟨Z1076,(R u37 Z1974 37),Z2806,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3775,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1083 21),(R u101 Z1988 101),(R u63 Z2815 63)⟩,⟨⟨Z334,Z3914,Z334,Z334⟩,(R u57 Z1251 57),(R (R Z2195 u44 44) u59 59),Z3105⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,(R u31 (R u21 Z1458 21) 31),Z2387,Z3339⟩,⟨Z927,(R Z1657 u95 95),(R Z2592 u122 122),Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u31 (R u21 Z1131 21) 31),(R Z2037 u36 36),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4017,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2274 u76 76) u100 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4138,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,(R u14 Z1512 14),Z2415,Z3424⟩,⟨(R Z959 u17 17),Z1785,(R Z2642 u123 123),Z3619⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1193,(R u121 Z2093 121),Z2909⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4042,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,(R Z1340 u122 122),Z2325,(R u63 (R u31 Z3226 31) 63)⟩,⟨(R (R u14 Z693 14) u16 16),Z1544,Z2468,Z3458⟩,⟨Z990,Z1905,(R Z2698 u100 100),Z3668⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3879,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1218,Z2145,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4068,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1422,(R u14 Z2348 14),(R Z3314 u127 127)⟩,⟨(R (R Z829 u76 76) u78 78),(R u63 (R u31 Z1572 31) 63),Z2541,Z3519⟩,⟨Z1037,(R u101 Z1940 101),Z2792,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u101 Z1998 101),Z2838⟩,⟨⟨Z346,Z3964,Z346,Z346⟩,(R u121 Z1271 121),Z2205,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z555,Z4120,Z555,Z555⟩,(R u85 Z1482 85),Z2391,Z3353⟩,⟨(R Z931 u81 81),Z1732,Z2610,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1158 85),Z2052,Z2886⟩,⟨⟨(R u1 Z421 1),Z4023,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1316,(R u37 Z2284 37),Z3186⟩,⟨⟨(R u14 Z622 14),Z4146,(R u14 Z622 14),(R u14 Z622 14)⟩,(R u14 Z1516 14),(R Z2432 u127 127),Z3430⟩,⟨Z969,Z1808,Z2674,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1197,(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4048,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,(R u31 Z1358 31),(R u14 Z2333 14),Z3301⟩,⟨(R u31 Z743 31),(R Z1551 u78 78),Z2474,Z3496⟩,⟨(R Z1010 u28 28),(R u37 Z1909 37),Z2765,Z3690⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3883,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1223,(R Z2164 u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u12 Z513 12),Z4072,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1429,Z2361,Z3319⟩,⟨Z897,(R u31 Z1608 31),(R (R Z2562 u52 52) u58 58),Z3525⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),Z2796,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),Z2011,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z372,Z3970,Z372,Z372⟩,(R Z1282 u81 81),(R Z2221 u123 123),(R u121 Z3138 121)⟩,⟨⟨(R Z559 u76 76),Z4125,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1500,(R u63 Z2398 63),Z3373⟩,⟨Z941,Z1756,(R (R Z2618 u52 52) u59 59),Z3611⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1171 85),Z2064,Z2893⟩,⟨⟨(R u65 Z440 65),Z4030,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1325,(R u101 Z2304 101),Z3193⟩,⟨⟨Z663,Z4163,Z663,Z663⟩,(R u14 Z1520 14),(R (R Z2457 u16 16) u44 44),Z3436⟩,⟨Z979,(R (R Z1813 u97 97) u100 100),Z2680,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1202,Z2124,(R u57 Z2928 57)⟩,⟨⟨(R u12 Z474 12),Z4055,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1375,Z2340,Z3305⟩,⟨(R Z774 u95 95),(R u31 Z1558 31),Z2485,Z3505⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1913 37),Z2769,Z3707⟩⟩,⟨⟨⟨(R u14 Z258 14),Z3900,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1228,(R Z2169 u122 122),Z3095⟩,⟨⟨(R u12 Z518 12),(R (R Z4103 u36 36) u100 100),(R u12 Z518 12),(R u12 Z518 12)⟩,Z1438,Z2372,Z3325⟩,⟨Z903,Z1646,Z2574,Z3557⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),(R Z2802 u117 117),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1112 85),Z2026,Z2863⟩,⟨⟨Z402,Z3974,Z402,Z402⟩,Z1296,Z2255,Z3166⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4131,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,(R u14 Z1506 14),Z2404,Z3388⟩,⟨Z946,(R (R Z1761 u97 97) u100 100),Z2630,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3835,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1189,(R u57 Z2076 57),Z2901⟩,⟨⟨(R u65 Z449 65),(R (R Z4038 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1336 u122 122),(R u101 Z2313 101),(R Z3206 u122 122)⟩,⟨(R (R Z669 u69 69) u78 78),Z1533,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3446⟩,⟨(R Z983 u81 81),(R u101 Z1889 101),Z2688,Z3661⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,Z1213,(R (R Z2141 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z479,Z4061,Z479,Z479⟩,(R Z1391 u123 123),(R u14 Z2344 14),Z3309⟩,⟨Z812,(R u63 (R u31 Z1563 31) 63),(R u57 Z2490 57),Z3510⟩,⟨Z1022,(R u101 Z1936 101),(R Z2777 u53 53),Z3713⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z3907,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1235,Z2188,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u12 Z522 12),(R (R Z4107 u36 36) u100 100),(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1445 u76 76),Z2382,Z3331⟩,⟨Z922,(R Z1653 u95 95),Z2586,Z3566⟩,⟨(R u21 Z1077 21),Z1983,(R u63 Z2811 63),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3776,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u63 Z2823 63)⟩,⟨⟨Z335,Z3915,Z335,Z335⟩,(R Z1256 u17 17),Z2198,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z550,Z4115,Z550,Z550⟩,(R u31 (R u21 Z1461 21) 31),(R u63 Z2388 63),Z3341⟩,⟨Z928,Z1658,(R Z2593 u122 122),Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u31 (R u21 Z1140 21) 31),Z2045,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z415 1),Z4018,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2275 u76 76) u100 100),(R Z3182 u64 64)⟩,⟨⟨Z618,Z4139,Z618,Z618⟩,Z1513,Z2417,Z3425⟩,⟨(R Z962 u17 17),(R (R Z1787 u33 33) u36 36),(R Z2644 u123 123),Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1194,(R u121 Z2096 121),Z2910⟩,⟨⟨(R u12 Z462 12),Z4043,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1341,Z2329,(R u63 (R u31 Z3227 31) 63)⟩,⟨(R (R u14 Z694 14) u16 16),(R Z1547 u78 78),Z2471,Z3488⟩,⟨Z992,(R u37 Z1906 37),(R Z2699 u100 100),Z3670⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3880,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1219,Z2154,Z3052⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4069,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,Z1424,(R u14 Z2349 14),(R Z3315 u127 127)⟩,⟨Z883,(R u63 (R u31 Z1573 31) 63),Z2547,Z3521⟩,⟨Z1039,(R u101 Z1941 101),Z2793,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3784,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1105 85),(R u101 Z1999 101),Z2839⟩,⟨⟨(R Z349 u69 69),Z3965,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1274 121),(R Z2217 u123 123),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z556,Z4121,Z556,Z556⟩,(R u85 Z1490 85),(R u63 Z2392 63),Z3357⟩,⟨(R Z932 u81 81),(R (R Z1734 u33 33) u36 36),Z2613,Z3604⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),Z2057,Z2887⟩,⟨⟨Z429,Z4024,Z429,Z429⟩,Z1317,(R u37 Z2287 37),Z3187⟩,⟨⟨(R Z644 u5 5),Z4151,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u14 Z1517 14),Z2435,Z3432⟩,⟨Z970,Z1809,Z2675,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4050,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,(R (R Z1365 u28 28) u59 59),Z2335,Z3302⟩,⟨Z751,(R Z1552 u78 78),Z2479,Z3500⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1910 37),Z2766,Z3691⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3885,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1224,(R Z2166 u122 122),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u12 Z515 12),Z4075,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1431,Z2366,Z3321⟩,⟨Z898,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2563 u52 52) u58 58),Z3545⟩,⟨(R u21 Z1046 21),(R u37 Z1960 37),Z2797,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3792,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),Z2019,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R Z374 u16 16),Z3971,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1288,(R Z2222 u123 123),(R u121 Z3150 121)⟩,⟨⟨(R Z560 u76 76),Z4126,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1501,(R u63 Z2399 63),Z3378⟩,⟨Z943,Z1757,(R (R Z2619 u52 52) u59 59),Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1180 u95 95),(R u57 Z2067 57),Z2897⟩,⟨⟨(R u65 Z443 65),Z4032,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1326,(R u101 Z2307 101),Z3198⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4165,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,Z1522,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3437⟩,⟨Z980,(R (R Z1814 u97 97) u100 100),Z2682,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1203,Z2135,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u12 Z475 12),Z4056,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1381,Z2341,Z3306⟩,⟨(R Z775 u95 95),(R u63 (R u31 Z1560 31) 63),Z2486,Z3506⟩,⟨Z1016,(R u101 Z1932 101),Z2770,Z3708⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3902,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1229,Z2170,Z3097⟩,⟨⟨(R u12 Z519 12),(R (R Z4104 u36 36) u100 100),(R u12 Z519 12),(R u12 Z519 12)⟩,(R Z1441 u76 76),(R Z2377 u78 78),Z3326⟩,⟨(R Z906 u17 17),Z1647,Z2579,Z3560⟩,⟨(R u85 Z1066 85),(R u37 Z1971 37),(R Z2803 u117 117),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,Z2031,Z2869⟩,⟨⟨Z403,Z3977,Z403,Z403⟩,Z1305,Z2261,Z3178⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4133,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1507,Z2409,Z3399⟩,⟨Z954,(R (R Z1762 u97 97) u100 100),Z2636,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3837,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1190,(R u57 Z2080 57),Z2906⟩,⟨⟨(R u65 Z450 65),Z4039,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1337 u122 122),(R u101 Z2316 101),(R Z3207 u122 122)⟩,⟨(R u14 Z688 14),Z1537,Z2462,Z3452⟩,⟨(R Z985 u81 81),(R u101 Z1891 101),Z2691,Z3663⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3876,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1215,(R Z2142 u58 58),(R u121 Z2942 121)⟩,⟨⟨Z495,Z4062,Z495,Z495⟩,(R (R Z1392 u95 95) u123 123),(R u14 Z2345 14),Z3310⟩,⟨Z813,(R u63 (R u31 Z1566 31) 63),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3512⟩,⟨Z1023,(R u101 Z1937 101),(R Z2778 u53 53),Z3715⟩⟩,⟨⟨⟨(R Z321 u5 5),Z3908,(R Z321 u5 5),(R Z321 u5 5)⟩,(R u57 Z1239 57),(R (R Z2191 u44 44) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z525,(R (R Z4110 u36 36) u100 100),Z525,Z525⟩,(R Z1446 u76 76),Z2383,Z3333⟩,⟨Z923,(R Z1654 u95 95),(R Z2588 u122 122),Z3568⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),Z2812,Z3765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
