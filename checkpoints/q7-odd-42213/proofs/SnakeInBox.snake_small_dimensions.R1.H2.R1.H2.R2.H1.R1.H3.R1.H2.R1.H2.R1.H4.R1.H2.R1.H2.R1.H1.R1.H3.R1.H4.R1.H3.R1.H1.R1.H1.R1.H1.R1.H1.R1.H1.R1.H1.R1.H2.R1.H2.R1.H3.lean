import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2748102 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1035927981128999046) (lf 14027432081) (lf 141304224653533)) (node (lf 92919001391241) (lf 3691405331) (lf 104576584825608357357961242) (lf 3424553)) (node (lf 86321931657349) (lf 8523341871) (lf 140202833862871) (lf 3424599)) (node (lf 102814874558611) (lf 7969930299079227113608) (lf 15906480301) (lf 126454307012636))) (node (node (lf 13221568645) (lf 1532079) (lf 14698602707) (lf 9445881521099733975230)) (node (lf 9961593105863934074886) (lf 99517749035156) (lf 53332555702301) (lf 3506485)) (node (lf 1677910023) (lf 55530505183301) (lf 123710025212065) (lf 3539297)) (node (lf 990879889489035404) (lf 7315628109) (lf 131407143362735) (lf 1835104))) (node (node (lf 9597689991) (lf 7449485359) (lf 1761367) (lf 3416479)) (node (lf 1812111379) (lf 101717107974313) (lf 139103322218701) (lf 3522881)) (node (lf 118207768879239) (lf 1026937276964839556) (lf 1603340847750594596) (lf 3342701)) (node (lf 55528088969221) (lf 7449731143) (lf 2023635) (lf 55528088969221))) (node (node (lf 40133852209157) (lf 26941189333009) (lf 123709622509769) (lf 3424537)) (node (lf 46731190542357) (lf 434221) (lf 53332690001999) (lf 3260747)) (node (lf 88520954929289) (lf 118211393151111) (lf 1892521) (lf 3416479)) (node (lf 56628540153895) (lf 53331750412305) (lf 8523849851) (lf 56628540153895)))) (node (node (node (lf 9798992004) (lf 26940786647049) (lf 15101206673) (lf 139105000063196)) (node (lf 7379454317793767399558) (lf 12148170899) (lf 14967070875) (lf 3162411)) (node (lf 117108257235077) (lf 8523341879) (lf 1008928926708973774) (lf 3359067)) (node (lf 119859250946194) (lf 181425459019852) (lf 1957999) (lf 139649252048936))) (node (node (lf 13221666949) (lf 368677) (lf 51132995510293) (lf 141304359002337)) (node (lf 95667176464518) (lf 1396149973036711974) (lf 68725718556701) (lf 3424567)) (node (lf 47830433718279) (lf 55531042086981) (lf 9445746397716005191888) (lf 3457381)) (node (lf 1288081174635429902) (lf 14832738501) (lf 1941713) (lf 138553901154406))) (node (node (lf 11208351879) (lf 7449600047) (lf 1540278906820018198) (lf 3514795)) (node (lf 10134659219) (lf 101717040758936) (lf 121510330736797) (lf 3293509)) (node (lf 819738705199775878) (lf 56630687899719) (lf 15369543845) (lf 3309935)) (node (lf 125905692598437) (lf 14966989007) (lf 2056371) (lf 125905692598437))) (node (node (lf 40134926016521) (lf 3288702993) (lf 123709622493337) (lf 3244315)) (node (lf 46731190509573) (lf 1024045) (lf 6510338127) (lf 3178833)) (node (lf 119309428007049) (lf 1646665) (lf 1646761) (lf 3539325)) (node (lf 10846928735012546469894) (lf 12396576851988690042896) (lf 8523833403) (lf 10846928735012546469894)))) (node (node (node (lf 4630585349) (lf 1333091880732508168) (lf 5704933395) (lf 1720444884832075838)) (node (lf 112710479126669) (lf 1482805) (lf 68725987057755) (lf 3309867)) (node (lf 117110136348821) (lf 105015844192430) (lf 1585320401457348688) (lf 3293533)) (node (lf 6241361947) (lf 14631420108) (lf 1648378493358686254) (lf 139650191573046))) (node (node (lf 1006706695) (lf 11611185293) (lf 12544200348022960848916) (lf 3187075)) (node (lf 79724190736521) (lf 11437260579116744491030) (lf 139103322218715) (lf 3277117)) (node (lf 47832446984211) (lf 125908377215173) (lf 9445746397715736690848) (lf 3408231)) (node (lf 123705863938193) (lf 15906480269) (lf 1007715) (lf 123705863938193))) (node (node (lf 7305658333200028598407) (lf 11879702671) (lf 8191327264458147414166) (lf 3211535)) (node (lf 1220629) (lf 483355) (lf 8265136760400524181660) (lf 3408201)) (node (lf 963870385950048390) (lf 56630687883271) (lf 61029808365639) (lf 3391859)) (node (lf 125906229502117) (lf 13893165199) (lf 1126035161941164210) (lf 125906229502117))) (node (node (lf 84122371432583) (lf 97318390276241) (lf 1008925627905638552) (lf 3440927)) (node (lf 83418980732527781374738436) (lf 1564735) (lf 8523604059) (lf 3277139)) (node (lf 7969822186296669536392) (lf 44535120437257) (lf 68726792429613) (lf 3441023)) (node (lf 100616656707719) (lf 15101206735) (lf 16980598971) (lf 100616656707719)))) (node (node (node (lf 78582687194285503361908741) (lf 483375) (lf 12470404365078758055954) (lf 14093884496544365527102)) (node (lf 918828892453707908) (lf 101716973625493) (lf 53332555767885) (lf 3227955)) (node (lf 1237015) (lf 516145) (lf 193520556818512) (lf 3408225)) (node (lf 88521223348365) (lf 7315529805) (lf 16040911023) (lf 123159530176596))) (node (node (lf 1543626759) (lf 1433647) (lf 990910679573217428) (lf 3260675)) (node (lf 7674638256168252850316) (lf 9076653869361651925142) (lf 139103053766813) (lf 3408193)) (node (lf 47832446984199) (lf 125908377182341) (lf 15436906723) (lf 3539303)) (node (lf 123156108116112) (lf 6376005711) (lf 811059) (lf 123156108116112))) (node (node (lf 40133852209159) (lf 16040583343) (lf 9076798001593970114710) (lf 3277077)) (node (lf 46731190509587) (lf 483381) (lf 1826911) (lf 3539273)) (node (lf 153933305790484) (lf 113812943986823) (lf 1612345298024710182) (lf 3449251)) (node (lf 1368103) (lf 8781650092566125265038) (lf 16577781975) (lf 1368103))) (node (node (lf 84122371432581) (lf 1466419) (lf 1794139) (lf 3211559)) (node (lf 117108257235091) (lf 4228309039) (lf 8523604047) (lf 3490133)) (node (lf 1946378259) (lf 1477224663142137864) (lf 16980484325) (lf 1179664)) (node (lf 127005875298439) (lf 14027432137) (lf 68727732019293) (lf 127005875298439))))) (node (node (node (node (lf 1106053) (lf 1384489) (lf 15101206729) (lf 1153060609606910172)) (node (lf 110511187435657) (lf 11289668611578937106450) (lf 14967087323) (lf 3457321)) (node (lf 99516339658901) (lf 1040447) (lf 140202833862863) (lf 3473751)) (node (lf 120407060603027) (lf 647245) (lf 139104127590573) (lf 1277980))) (node (node (lf 11074117765) (lf 12483674284) (lf 14430134419) (lf 9445881521099197104318)) (node (lf 96216999387271) (lf 101167217803412) (lf 68725987057693) (lf 3522869)) (node (lf 3691192343) (lf 55531042054213) (lf 141302345490593) (lf 3375461)) (node (lf 6375858199) (lf 100344827939109294114897932) (lf 1958125) (lf 1867876))) (node (node (lf 10134560903) (lf 4228243495) (lf 52232641372183) (lf 3449251)) (node (lf 5570207763) (lf 101717107974297) (lf 123709890863261) (lf 3547567)) (node (lf 118209782161559) (lf 1630279) (lf 1603336999258325028) (lf 3211631)) (node (lf 55528894275589) (lf 5302181903) (lf 2023603) (lf 55528894275589))) (node (node (lf 40134925950981) (lf 3288719377) (lf 123709622509721) (lf 3473689)) (node (lf 29138736029701) (lf 434205) (lf 69825498701911) (lf 3293515)) (node (lf 101715631349911) (lf 127007486173319) (lf 1876169) (lf 3441021)) (node (lf 56627600613383) (lf 53331750395977) (lf 8389615707) (lf 56627600613383)))) (node (node (node (lf 1089541) (lf 10920688686960707141640) (lf 1728595) (lf 140754468831452)) (node (lf 7379454317793767399556) (lf 12550856883) (lf 9224371956933029675162) (lf 3195179)) (node (lf 117110136316053) (lf 8523341871) (lf 1144037465621479630) (lf 3391835)) (node (lf 1286173) (lf 1695949) (lf 69826438291535) (lf 116560312827956))) (node (node (lf 13221798021) (lf 7315234853) (lf 1531274456545771588) (lf 17249067233)) (node (lf 113261375774854) (lf 1396149973036711958) (lf 105181121531399715726917660) (lf 3473719)) (node (lf 47832447000599) (lf 55531042021381) (lf 8302034753247350751392) (lf 3506533)) (node (lf 1288081174635397134) (lf 15906480325) (lf 1941681) (lf 2064508))) (node (node (lf 13355835527) (lf 7449468943) (lf 1540282755446259734) (lf 3547567)) (node (lf 10403094675) (lf 101716906541208) (lf 139103053717661) (lf 3342661)) (node (lf 963853893275631750) (lf 47833655336967) (lf 130307497435301) (lf 3342703)) (node (lf 99517145063557) (lf 14027448463) (lf 1859795) (lf 99517145063557))) (node (node (lf 40134926082057) (lf 3288670225) (lf 119311307448473) (lf 3277083)) (node (lf 46732801187861) (lf 1024029) (lf 8523620447) (lf 3211601)) (node (lf 6789122479188201341064) (lf 44535120453701) (lf 126459139653800) (lf 3359103)) (node (lf 10847144907794660253702) (lf 12396644407632502292496) (lf 8255135803) (lf 10847144907794660253702)))) (node (node (node (lf 2483200005) (lf 1333091880732491784) (lf 6107619411) (lf 1720444884831944766)) (node (lf 112711552868493) (lf 29140480991253) (lf 53332555816989) (lf 3326251)) (node (lf 117110136283269) (lf 139650796044470) (lf 1585320401457348688) (lf 3342685)) (node (lf 1946329101) (lf 1679437) (lf 1648386740299874350) (lf 116561655005256))) (node (node (lf 1543577607) (lf 15906218149) (lf 1531274456545656852) (lf 3195139)) (node (lf 6493974569610265067656) (lf 105015777091735) (lf 123709890977949) (lf 3309885)) (node (lf 3691175943) (lf 117111478853765) (lf 9445746396616225063072) (lf 3424615)) (node (lf 123705863905425) (lf 8707854109071898083468) (lf 1007699) (lf 123705863905425))) (node (node (lf 1122313) (lf 12819226791) (lf 9076798002144061571222) (lf 3244303)) (node (lf 15944596496403) (lf 4228341811) (lf 9298167940976811344028) (lf 3424585)) (node (lf 1253401) (lf 12027736546106405347334) (lf 61029808136231) (lf 3506547)) (node (lf 125905692565637) (lf 16040845519) (lf 17114783975) (lf 125905692565637))) (node (node (lf 110510650499207) (lf 11879686289) (lf 977398781112287384) (lf 3490079)) (node (lf 83418980840616371454885892) (lf 4228341815) (lf 69825364418639) (lf 3375445)) (node (lf 7969822190145161576584) (lf 1477224663142154308) (lf 1639378441399468076) (lf 3506559)) (node (lf 127005875314855) (lf 123709085573265) (lf 17114816731) (lf 127005875314855)))) (node (node (node (lf 9463472261) (lf 163831125229612) (lf 14430150867) (lf 140203773386943)) (node (lf 1171471) (lf 101167217918116) (lf 68725987057749) (lf 3375413)) (node (lf 1677910035) (lf 21475344432) (lf 193520556802128) (lf 3440993)) (node (lf 720662262378037388) (lf 5436448781) (lf 17114718415) (lf 1736788))) (node (node (lf 2617434119) (lf 3288719399) (lf 972894631594852500) (lf 3293443)) (node (lf 7674638256168252850312) (lf 9076626847213796245654) (lf 123709890928845) (lf 3440961)) (node (lf 100615582834835) (lf 954875284611965060) (lf 1876069) (lf 3178861)) (node (lf 1351717) (lf 7449747535) (lf 679987) (lf 1351717))) (node (node (lf 40134925950983) (lf 8781505959783715618958) (lf 123709622509781) (lf 3293461)) (node (lf 46732801122323) (lf 483357) (lf 53332690034775) (lf 3162443)) (node (lf 153933305790472) (lf 127008023060679) (lf 9076870067985174806694) (lf 3187075)) (node (lf 30239724216359) (lf 1712209) (lf 16577781943) (lf 30239724216359))) (node (node (lf 110510650499205) (lf 3691421747) (lf 6241869851) (lf 3309863)) (node (lf 99516339626131) (lf 516151) (lf 123710025195735) (lf 3539285)) (node (lf 3959660571) (lf 13490512069) (lf 15906676909) (lf 1245208)) (node (lf 819750800968704134) (lf 114912724066449) (lf 8389501021) (lf 819750800968704134))))) (node (node (node (node (lf 1204357) (lf 26940786663461) (lf 123709085524113) (lf 140754468946156)) (node (lf 110512261243017) (lf 12282405043) (lf 14832853147) (lf 3506473)) (node (lf 117108525703317) (lf 69823216705591) (lf 140202699612375) (lf 3490135)) (node (lf 120409073885339) (lf 745549) (lf 130307497500845) (lf 138548935098396))) (node (node (lf 13221601413) (lf 401453) (lf 14698569875) (lf 9445881518900173848766)) (node (lf 113809185431687) (lf 1499191) (lf 68725718556749) (lf 3359031)) (node (lf 5838675991) (lf 46734143692805) (lf 123709890896033) (lf 3391845)) (node (lf 1288081172219478030) (lf 14832771277) (lf 2105583) (lf 139653278580836))) (node (node (lf 13355786375) (lf 7449468967) (lf 1540282755446358086) (lf 3457285)) (node (lf 1812127763) (lf 101717107875993) (lf 139103322218653) (lf 3178821)) (node (lf 118209782145171) (lf 47834058006599) (lf 13134568224772871192612) (lf 3244399)) (node (lf 10773348927599370608644) (lf 7449731087) (lf 2056419) (lf 10773348927599370608644))) (node (node (lf 22541666230281) (lf 3288703017) (lf 119311441666201) (lf 3490073)) (node (lf 46730922074117) (lf 1024053) (lf 6510338135) (lf 3342667)) (node (lf 101715631349909) (lf 127008023044231) (lf 1876137) (lf 3473789)) (node (lf 56628540203047) (lf 53331750395921) (lf 8389615675) (lf 56628540203047)))) (node (node (node (lf 1409359877) (lf 1333091880732508196) (lf 5839167571) (lf 2089087)) (node (lf 86321394720901) (lf 12282388627) (lf 1810525) (lf 3244331)) (node (lf 99516339626117) (lf 140200551866551) (lf 1843297) (lf 3178845)) (node (lf 1946378261) (lf 1794253) (lf 69826438291503) (lf 1474612))) (node (node (lf 7231862348606289805445) (lf 892973) (lf 1531274456545771540) (lf 17249050849)) (node (lf 1187857) (lf 1396146124410372118) (lf 105181121517887267174711324) (lf 3506487)) (node (lf 3691175955) (lf 11953868503918762827780) (lf 9445746397716005191840) (lf 3539301)) (node (lf 88521223381137) (lf 13758931085) (lf 2105521) (lf 2080894))) (node (node (lf 13355901063) (lf 11879702695) (lf 135804653068439) (lf 3383707)) (node (lf 10403111059) (lf 516155) (lf 139103053652125) (lf 3342663)) (node (lf 963870386017198226) (lf 56629748359175) (lf 1062975421309026468) (lf 3482023)) (node (lf 125906229469349) (lf 14966972615) (lf 1859763) (lf 125906229469349))) (node (node (lf 79791760533807327459983364) (lf 11215841098488869093392) (lf 123709622395033) (lf 3326235)) (node (lf 46732801122309) (lf 8389042221) (lf 69825364451415) (lf 3244369)) (node (lf 7969714099905612644488) (lf 40136939708425) (lf 1941613) (lf 3383707)) (node (lf 10847144912193109417990) (lf 123709085573321) (lf 17114833147) (lf 10847144912193109417990)))) (node (node (node (lf 4630683653) (lf 12416524453) (lf 5839151123) (lf 14093884496544365527102)) (node (lf 112710479093893) (lf 3557072917) (lf 68725718605909) (lf 3178801)) (node (lf 6641530511650192507012) (lf 139650796044462) (lf 193520556818524) (lf 3318163)) (node (lf 6241361941) (lf 5436448837) (lf 17114718439) (lf 123158724870216))) (node (node (lf 2617319431) (lf 15906218125) (lf 121510330671253) (lf 3227907)) (node (lf 7674566190327676371080) (lf 7010591510958326464662) (lf 139103053766869) (lf 3350935)) (node (lf 5838659591) (lf 125908377247941) (lf 1859683) (lf 3457383)) (node (lf 88521156264080) (lf 1695823) (lf 1007667) (lf 88521156264080))) (node (node (lf 13745036271623) (lf 11745419407) (lf 9076770979996205891734) (lf 3326223)) (node (lf 29138736029715) (lf 12819325107) (lf 9298154428528259072156) (lf 3457353)) (node (lf 1261021641035644936) (lf 12027736550504854511622) (lf 1612349146651181126) (lf 3539315)) (node (lf 125906229436549) (lf 14966972559) (lf 17114783959) (lf 125906229436549))) (node (node (lf 92919001325703) (lf 11879653521) (lf 1008925627905540248) (lf 3522847)) (node (lf 86321931657363) (lf 516155) (lf 6376054863) (lf 3391829)) (node (lf 7969822190145161560200) (lf 1477220814650114056) (lf 1639370194458083372) (lf 3539327)) (node (lf 127005875364007) (lf 14027448465) (lf 17114816699) (lf 127005875364007)))) (node (node (node (lf 10000343173) (lf 1433773) (lf 14698586323) (lf 9445881521099734106334)) (node (lf 3154255887) (lf 101167217918100) (lf 53332555767837) (lf 3391797)) (node (lf 30238247673875) (lf 1613893) (lf 123710025212121) (lf 3490145)) (node (lf 990879889489084564) (lf 6241755205) (lf 17114718383) (lf 1753174))) (node (node (lf 4764917767) (lf 4228259887) (lf 990909030104334484) (lf 3326211)) (node (lf 7674638256168252833928) (lf 9076653869361651826838) (lf 139103322218709) (lf 3473729)) (node (lf 118207768879251) (lf 1026932878649892996) (lf 59930162274341) (lf 3244397)) (node (lf 55528357437477) (lf 5436465167) (lf 1666398938913718322) (lf 55528357437477))) (node (node (lf 13745036271621) (lf 1450033) (lf 119311441764553) (lf 3375385)) (node (lf 15944596496389) (lf 1024059) (lf 69825498701915) (lf 3195211)) (node (lf 153933305774088) (lf 118210990497927) (lf 1892581) (lf 3219847)) (node (lf 56628003282983) (lf 53331750412361) (lf 16577650871) (lf 56628003282983))) (node (node (lf 92919001325701) (lf 3557187603) (lf 6376087635) (lf 3375401)) (node (lf 117108525670547) (lf 8523341879) (lf 140202833862875) (lf 3359063)) (node (lf 6107144219) (lf 14564270277) (lf 16980484301) (lf 98966515908636)) (node (lf 1035927981531660455) (lf 15101206733) (lf 1711436586065690716) (lf 1035927981531660455))))) (node (node (node (node (lf 1204359) (lf 22542605918217) (lf 14027399313) (lf 140754468946140)) (node (lf 7379454317793297612932) (lf 12550840499) (lf 14967070931) (lf 3522857)) (node (lf 99516071190661) (lf 69823216672815) (lf 140202699579599) (lf 3539287)) (node (lf 119859250954395) (lf 745551) (lf 1135037413527748780) (lf 1376296))) (node (node (lf 11074183301) (lf 7315267629) (lf 1744981) (lf 17249067261)) (node (lf 113811198713999) (lf 34638307581975) (lf 51132995575837) (lf 3408183)) (node (lf 30238247673863) (lf 55530236715013) (lf 141302345474209) (lf 3424613)) (node (lf 1288081174635429910) (lf 14027432077) (lf 2105581) (lf 1884262))) (node (node (lf 10134610055) (lf 4228243471) (lf 1540282755446358038) (lf 3482023)) (node (lf 5570224147) (lf 101716973658265) (lf 139103053717709) (lf 3227973)) (node (lf 118209782145159) (lf 56630151028807) (lf 1603340847750348836) (lf 3285391)) (node (lf 99517413531813) (lf 14027448519) (lf 2056403) (lf 99517413531813))) (node (node (lf 40133852274697) (lf 26941055115281) (lf 123709622493385) (lf 3522841)) (node (lf 46732801155093) (lf 368669) (lf 69825498701903) (lf 3391821)) (node (lf 119309428072601) (lf 1035941177416278150) (lf 15369576617) (lf 3506557)) (node (lf 56628540137479) (lf 53331750363153) (lf 8523833435) (lf 56628540137479)))) (node (node (node (lf 2483101701) (lf 1333088032240467976) (lf 6107603027) (lf 1720444884832075870)) (node (lf 95118293082253) (lf 12550824083) (lf 53332555817045) (lf 3260715)) (node (lf 117108525670533) (lf 140200551833775) (lf 53332690051153) (lf 3277149)) (node (lf 51129237069845) (lf 1794255) (lf 69826438094895) (lf 1490998))) (node (node (lf 1105927) (lf 11879686309) (lf 1531270608053633044) (lf 3162371)) (node (lf 44533509398537) (lf 1396149973036613654) (lf 123709890978005) (lf 3522871)) (node (lf 5838659603) (lf 117111747322053) (lf 9445746397716005126304) (lf 3359079)) (node (lf 123705863938201) (lf 15906611405) (lf 1153052362329948336) (lf 123705863938201))) (node (node (lf 13356032135) (lf 12819243183) (lf 9076798002144061571270) (lf 3178761)) (node (lf 7748434236364146507923) (lf 483379) (lf 9298167940976811344076) (lf 3375433)) (node (lf 963870386017198214) (lf 56630687948871) (lf 1892455) (lf 3359091)) (node (lf 99517413499013) (lf 16040714439) (lf 1728691) (lf 99517413499013))) (node (node (lf 79791760605864921497911300) (lf 11879702673) (lf 1008925627905638600) (lf 3359007)) (node (lf 83417800140907063963435012) (lf 11658900732827557789724) (lf 6376087639) (lf 3342673)) (node (lf 7969822190145161576596) (lf 44535120453641) (lf 68726792429645) (lf 3408255)) (node (lf 100617059377319) (lf 14027448521) (lf 16980599003) (lf 100617059377319)))) (node (node (node (lf 4630814725) (lf 385069) (lf 6107586579) (lf 1720444884026638398)) (node (lf 112711552966797) (lf 1387137825643986964) (lf 51133398294557) (lf 3211569)) (node (lf 7822122132367603810436) (lf 139650796011694) (lf 1585320401457348688) (lf 3375457)) (node (lf 88521223397525) (lf 6241787981) (lf 16040911055) (lf 1638472))) (node (node (lf 4764803079) (lf 1062946280693858444) (lf 990910679573217476) (lf 3252619)) (node (lf 7674638247921714299016) (lf 9076653869361651925158) (lf 121510733455517) (lf 3375425)) (node (lf 5838921751) (lf 125907840311429) (lf 6913040483) (lf 3506535)) (node (lf 123156108116120) (lf 5436465223) (lf 811091) (lf 123156108116120))) (node (node (lf 22541666164743) (lf 16040452263) (lf 9076798002144061472918) (lf 3178773)) (node (lf 46730922074131) (lf 12819325083) (lf 9298167940976408625308) (lf 3490121)) (node (lf 1261021641035644936) (lf 118211393167559) (lf 1612349146651181094) (lf 3252619)) (node (lf 1026915284316102788) (lf 16040714383) (lf 17114783927) (lf 1026915284316102788))) (node (node (lf 110511187370119) (lf 797232803100295312) (lf 1008925627771322520) (lf 3227941)) (node (lf 99516071190675) (lf 8523341883) (lf 8523604055) (lf 3473749)) (node (lf 1269787) (lf 1477224663142154248) (lf 1639378441399271468) (lf 85771570872336)) (node (lf 127005338427527) (lf 123709085556937) (lf 2072701) (lf 127005338427527)))) (node (node (node (lf 11074084997) (lf 1532077) (lf 14295916691) (lf 9445881521099734106302)) (node (lf 5301739535) (lf 828761849185206420) (lf 68725987057741) (lf 3473717)) (node (lf 47830433718291) (lf 46734412161093) (lf 141302345490653) (lf 3514795)) (node (lf 990878240020267148) (lf 7315497029) (lf 140203773452495) (lf 139652339056726))) (node (node (lf 4765048839) (lf 3288719375) (lf 990910679573102740) (lf 3350935)) (node (lf 1543675923) (lf 9076653868811560468630) (lf 123709890928797) (lf 3506497)) (node (lf 100615582834823) (lf 1026937276696404100) (lf 1603340847750594628) (lf 3309933)) (node (lf 55528894308389) (lf 6375989319) (lf 2056439) (lf 55528894308389))) (node (node (lf 22541666164741) (lf 3288719401) (lf 119311441764505) (lf 3408153)) (node (lf 29139004497941) (lf 8389091381) (lf 6510338139) (lf 3244363)) (node (lf 88520954929301) (lf 127008023109831) (lf 1892553) (lf 3391869)) (node (lf 30239321546759) (lf 44535523123217) (lf 2056315) (lf 30239321546759))) (node (node (lf 110511187370117) (lf 3959873587) (lf 8255168603) (lf 3408169)) (node (lf 117110136283283) (lf 516143) (lf 123710025162959) (lf 3408215)) (node (lf 10404369013426366930962) (lf 14564270217) (lf 16980484269) (lf 116558702215196)) (node (lf 1035923583082487942) (lf 123709085556881) (lf 139105067180253) (lf 1035923583082487942))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11123d7c3490889 0x1e0a3d8c34f09c2 0xb8c30487b38996 0xad42e182bc8f6b) (w 0xaf63ac871a856b 0x1ee628a87b78cc2 0x1eee08681cf0545 0x184a3dec2850571)) (q (w 0x1f0618487bf8bc2 0x10aa3e1c40d088d 0x184a3e2c5fd0b66 0x1d8439247c78b66) (w 0x193437e844a8f93 0x1f360ad87cb8cba 0x139422547cf89ca 0x1754283844e8fa3))) (q (q (w 0x1f563b686fc8fa7 0x16e415646cf8d9e 0x192439a86ad0ab2 0x112c38187050c8e) (w 0x1a92323c34903c2 0x1f6632e87d78eda 0x39c13d81590556 0x1f7627587c08fb7)) (q (w 0x1c643afc7610ebd 0x127c3efc5150bfa 0x17c00047e18ade 0x4ac0ac47e380ae) (w 0x26405280b68fcb 0x171c30e40a58722 0xa419e47e78b82 0x180c21b84390af2)))) (q (q (q (w 0x19723f4c41d0bde 0x1fb622387eb8faa 0x1fc603387ef82b6 0x1fce30985b50555) (w 0x190c32487710d5a 0x1e1a321c7010e0a 0x1c403a877904d6 0x1fd62dd84468c93)) (q (w 0x180c3fbc5c70871 0x4dc13d82aa8ff3 0x1ff62f686028ff7 0x114a3ffc40d0859) (w 0x1db43b548018baa 0x13dc32184469007 0x115a402c40d026e 0xd5c228c4510b82))) (q (q (w 0xccc21d445789fe 0x1f42404c113100f 0x14dc2aa47d1824a 0x1e5c235879a9017) (w 0x1e5a407c77b101b 0x1dec408c7a108da 0x205608584389027 0x1bf440bc76d0de5)) (q (w 0x206e3ae86dc9033 0x1c5a40ec5ed0c0d 0x20863b5881f8eda 0x206421748238a32) (w 0x19343a785bc904b 0x209e16387868e9f 0x1e563ca846b0f31 0x1e5423684690f25))))) (q (q (q (q (w 0x1e561ae80508f27 0x1e6639a874d0e05 0x150a414c7d70d35 0x1d8437a482b8b6e) (w 0x1bf2417c719105b 0x1c7c38e481f903e 0x145a418c6bf0e3b 0xd6c22a48338e32)) (q (w 0x20de2d9860e906b 0x1e3241cc32f086d 0x17b43024827904e 0x20f61ae84509077) (w 0x1ada41fc2fd0c25 0x18a440e48418eda 0x21163eb86b69087 0x1df63be810b0efd))) (q (q (w 0x10fa3bfc5c30539 0x1a941544847865e 0x212620185328d4b 0x212e3c6810b0f35) (w 0x1812426c5790c15 0x1c54371484f8b92 0x214610d83890d22 0x3fc429c2890539)) (q (w 0x215e1ae800890ab 0x1a4e10d863f0d25 0xae242cc41b0871 0x4143c5485b8bae) (w 0x10e23bec77d0206 0xa1414e478b8996 0x20c6418831a90bb 0x1a7242fc22f0445)))) (q (q (q (w 0xb143c7469d8ec2 0x218e2be860a90c3 0x1c7c3504865899a 0x10bc350c2970df2) (w 0x1e72434c27b10cf 0x1bda435c79708ca 0x10bc436c7290e9a 0x20bc28d486f8a86)) (q (w 0x21ce088829c90e3 0x1daa43ac30d0445 0x21de18d88419082 0x181a37cc71f0df1) (w 0x15b430548798a46 0x21f63b6872e90f7 0x179c309487f8e46 0x17042e782ba9103))) (q (q (w 0x22162f7848a9107 0xaea443c4c10a51 0x16ec21748898bae 0x1a46348821a9117) (w 0x181a446c4bd1085 0x60c245488f898a 0x1f1c2234425884a 0x224e2ee82ba9123)) (q (w 0x5b244ac4c9108d 0xbf415448978106 0x226e08081749133 0x227634087590d75) (w 0x16441c4881b0e85 0x1d64380481b8602 0xc6a450c771113f 0x1d6436948a38606)))))) (q (q (q (q (q (w 0xddc452c71b0da7 0x1872454c519114f 0x1d6435448ab8bda 0xaa4456c7710d53) (w 0x1d5c31a48af8c26 0x22ce000868d1163 0x1b7a45ac7590d01 0x22c61c480011162)) (q (w 0x1b4245bc4e30889 0x1a9245cc6f50ec2 0x16e415446a58c9a 0x22f613d82a89177) (w 0x150a45fc2550155 0x208430948c1837e 0xc0c27585191187 0x18f631f863c918b))) (q (q (w 0x14fa31fc289019d 0x1c9421588c78b6e 0x1742392c6410dea 0x1c7c38248c98516) (w 0x1452466c6ad1197 0x234624d88cf8e2e 0x234432686fd0889 0x3ec42948d1881a)) (q (w 0x234e0df820c90a7 0x217246ac28b0445 0x193446748d7821a 0x236622288cf8dfa) (w 0x10ba46dc2fd1179 0x17bc2e848dd8b6e 0x17d62fa822291bf 0x1f3a470c8cd0559)))) (q (q (q (w 0x1c7c36b47cf824a 0x199e32586668daf 0x10aa471c06b06ed 0x18d400048e58646) (w 0x206445b48e78c6e 0x572474c40d085a 0x1ac0ae47b98f72 0x138c46788b691d7)) (q (w 0x234627188d091db 0xdd2477c06502b5 0x1a4c3a548f180d6 0x23d6142829a91e7) (w 0x146c15ec2bd0d01 0x1a1a340c3e70422 0x192c35746878c96 0x192e32586a28d5f))) (q (q (w 0x146a351c8b30435 0x1a3410d48b3914a 0x1b7e36f83888d1b 0x23de28d88a506e5) (w 0x23e630385c90541 0x57247dc21f0621 0x1f2436848fd80a6 0x24063e4867e91ff)) (q (w 0x1f6a481c0e7052d 0x1b523edc1230612 0x241633186d58e9a 0x682055c0ab016d) (w 0x1bd42194907811a 0x1aec18d46418c82 0x18dc31a87e28deb 0x18de09182ae8c6b))))) (q (q (q (q (w 0x56a3f1c5b50c25 0x197a484c2af0fb2 0x1264215490b905a 0x18c43178000921b) (w 0x18c618486368c5f 0x1934487c65d02b5 0x1d34341464d8dfa 0x1122489c6631223)) (q (w 0x103409587e50fd6 0x245e24e8514922b 0x112a470c8e10891 0x192c48149198232) (w 0x10b448581589237 0x247e093815a923b 0x1aec330c7590cc1 0x248e17d82ae9243))) (q (q (w 0x187a492c1bb0415 0x103445b49278bda 0x164417b88f29253 0x24ae30786130492) (w 0x1122496c06102b9 0x24840ad492f8b76 0x24ce071815c9263 0x146249ac1bf041d)) (q (w 0x56a49bc44b103e 0xa342e84905920a 0x1db433e4939883e 0x233e467844a9277) (w 0xc0c309493d89ca 0x250620d8452927f 0x11224a1c08502e9 0xac61588945919a)))) (q (q (q (w 0x1f024a3c7c70855 0x2114157494989c6 0x1f640ac494b8636 0x2536343820c8fb3) (w 0x1a0c3a6866302b5 0x10ea4a7c2110d07 0x1db439149518836 0x24fe27b893e92a7)) (q (w 0x255614b85b90a81 0xbf44abc1231211 0x256e035821092b3 0x25762aa85b10c31) (w 0x11244afc5b70aa9 0x258e254842c92c3 0x21424b2c4050701 0x1dc20bec17b02fa))) (q (q (w 0x87c18a49678eb2 0xc0a54969843a 0x22e41bc496b800a 0x25b627f844e9173) (w 0x17740a2842308a9 0x25c60a2800892df 0x25ce3e188190859 0x87c14381d70535)) (q (w 0x13402782ba92eb 0x162c2c6885092ef 0x25ee367837492f3 0xd243ff88190891) (w 0x13dc3e0497d881a 0x1c7c39b855892ff 0x112415887050b72 0x1c161fb85328563))))))) (q (q (q (q (q (q (w 0x1d6439347378982 0x260638f872a8e4f 0x1cca436c86d0a7d 0x205c3b5496792ce) (w 0x1cd63a687348ed7 0x14c240bc3f10a61 0x14b24c1c3f109fe 0x1cba4c2c4fb0966)) (q (w 0x1fc44d472f9276 0x261e1a1855a9277 0x1d3439449898b12 0x5cc00e816e8e53) (w 0x263608182a29317 0xe024c7c5c90539 0x22843e14991863a 0x250622d89409327))) (q (q (w 0x1bf24cac5790c09 0xc8c224854312a6 0x217a4a9c5370692 0x264c4bf485f849e) (w 0x10ea4bfc13709ee 0x25f43cb49978216 0x266620d899692fb 0x1e9a31ec63d0001)) (q (w 0x13ec228499b83c2 0x267e2808450933b 0xac24d0c06906f1 0xc3c43a49a38692) (w 0x26960ea829e90eb 0x10bc215818f034d 0x1db43ac86f30ce2 0xc8c22386fd0e02)))) (q (q (q (w 0x95c15b418f881a 0x175c2f6830f0c3e 0x1ef412982ba84af 0x210430b4671850a) (w 0x17c433882228dfb 0x14dc2ab47018b7e 0x140018150934f 0x26464c8879682a3)) (q (w 0x1ef2360c6c30d81 0x102405e49a990ea 0xd2429b85589357 0x24fc4508446935b) (w 0x26c62f089af89ee 0x19924d4c5d71351 0x1c0a649819302 0x1d64399414d829e))) (q (q (w 0x1cce25e8438829f 0x156a3acc40d12e5 0x8421d49738b12 0x19d636186749367) (w 0x17d2361c5e1127d 0x26d631286210b3a 0x1e063d482eb0f01 0x1ea6361830310ed)) (q (w 0x18924dbc5c50a99 0x75a311c6230b7e 0x22fa312c0230462 0x118422b40498092) (w 0x22fe22f899888af 0x24ccc1371245 0x18cc000463b8c76 0x631c80008c67))))) (q (q (q (q (w 0x86a00cc6450031 0x1a2c10d46398d12 0x86e347821a8c8b 0xe22141c6990505) (w 0x1b741c446898db6 0x1a3e37083888d17 0xe2234cc6e30711 0x1b9c1d143898dca)) (q (w 0x106637884188747 0x120236dc7090901 0x1d442de44818e16 0x1b863aa85bc8dbb) (w 0x19ba2dec7530b79 0x1db436d466f8eda 0xe8e3b083a28db7 0x1b72240c7610901))) (q (q (w 0x1d3400c46dd8ec2 0x199638f86648033 0x18e2339c71f0ce5 0x1d6c34446398eb6) (w 0x18ce3ae86328d13 0x1a2a322c75d0c89 0x1d5c33b468b8eba 0x1b1e3ab86c68cef)) (q (w 0x2141c7570505 0x1d1c10d40018e8e 0x1a3e3a3868e8437 0x1b2232dc7150cb5) (w 0x1c5438846c98e2a 0x18ee38a863a8dc7 0x195234cc7150d31 0x1ad433646558d6a)))) (q (q (q (w 0x1ad61c687e88cdb 0x2552052c0030149 0x166c1c846e5837e 0x6fc2a346e78fce) (w 0x1c2628183908de3 0x1fe420e857d0dce 0x22373c4bd0872 0x10e421f841f0666)) (q (w 0xb943c2470b897a 0x4ec004471185c6 0x4dc1554715827e 0x1abc155471f85f6) (w 0x216a3a6c7750e8f 0xe7c428475190ea 0x1d4e2a08543044e 0x22ac31082590621))) (q (q (w 0xd2c47342598bda 0x1d56223844b082a 0x1d5e18182fb0f21 0x1d6e14281cb053d) (w 0x140c3aec3f10a51 0x1db620f80088ec3 0x14523c2c1230555 0x9c14d47e9891a)) (q (w 0x25d64ba828712ab 0x22c2362c6c50659 0x10ca4dcc411081e 0x26f60ae89bb9216) (w 0x2142459c8b306f1 0x103c0de8243059a 0x10b410982110636 0x198441689110d76)))))) (q (q (q (q (q (w 0x26fe0ae865f0cc6 0x16dc15181bb0a85 0x1f24219842b01a2 0x78c35149c1905a) (w 0x17b431049c383ba 0x9c11981d6938b 0x181c2e4829b053a 0x25d414e49c78c16)) (q (w 0x13744404975850e 0x27262e486089103 0x5724e5c5c708a9 0x7844d349cd81ba) (w 0x274626f8514939f 0xa9e0ad82a70421 0x274e2c484d90c39 0xa9e3438667054d))) (q (q (w 0x39406b81270c79 0x5624eac15d02b6 0x18f24ebc11d01ae 0x27544ecc05f00ae) (w 0x208428a49db93ae 0x123c26e888113bb 0x9fc08e82aa93bf 0x77c0ed86930c7a)) (q (w 0x84c10881c1037a 0x278e14082aa93c3 0x27644f049e5823a 0x123c21549d993ca) (w 0x279e26e851493c3 0x17544e249e9891e 0x27b6246887a93d7 0x27424f7c0170865)))) (q (q (q (w 0x46c0ac49f1891e 0x1f1c21649f381ae 0x1c6438b882d1006 0x14141c849f58a2a) (w 0x249c4f583d313ef 0x16ec15549f98baa 0x197441687d7085a 0x27ee09181590cbe)) (q (w 0x27f606881bb0541 0x1ac24ffc5f10c0d 0x84a10dc2ef0436 0x22d4330815d13fa) (w 0x196600086588d63 0x279400980f3024e 0xa9c0ae815b0426 0x280634386670d5e))) (q (q (w 0x2624f3c49313cd 0xac19e4a03875a 0x4740698158940b 0xa9c31a868c940f) (w 0xb9c18d82f305f2 0x18d63338a070d82 0x185a503c1e10ab1 0xe22504c30909d6)) (q (w 0xd641c04a0b93b2 0x1abc34389d886b3 0x136408c87f2941b 0xe42507c44f08aa) (w 0x1ac3cb4a118752 0x44421c42a7854e 0x181a50ac4cb1427 0x17b441d89f9075e))))) (q (q (q (q (w 0x285e1ab87d293f3 0x181c1d784b50721 0x20e250cc5ed1076 0x44c21c4a1b898e) (w 0x1c8436088a2943b 0x18ea50fc4eb0a32 0x23405e4a2181a6 0x28962da82a89447)) (q (w 0x289e035832306f1 0x28a6046807b0179 0x56a515c48d0859 0x56a516c0570242) (w 0x200c32e4a2f80d6 0x1dd433a81a69463 0x1fce40187f29467 0x28d639087170d5e))) (q (q (w 0x7b251bc49b0a35 0x9419e4a398a6e 0x4440d0843d075a 0x28f622e84389477) (w 0x12dc51fc4c90721 0x117421c8a171483 0x25c2521c1110836 0x9043084971828e)) (q (w 0x3440ae4a45847a 0xa8414282c8948f 0xec1074a498546 0x1a1c333805702b6) (w 0x1a2439d85769497 0x293e1138399149b 0x2912528c40f11c9 0x289611e823b144a)))) (q (q (q (w 0x1ba2529c0150a8d 0x295e1f48a558d12 0xd6e2ec835b089d 0x1b2a52cc2270aed) (w 0x1b2e00a832d0c7a 0x296e20d845d08a5 0x57252ec6271155 0x189c4f54a5f802a)) (q (w 0xb4c141868c93d7 0xb4e2dc85588507 0x298611e823b055d 0x1c962b783290e49) (w 0x150a32cc65901e5 0x292251cc20f1472 0xf42ac4a638376 0x90411d89a694cb))) (q (q (w 0x17c072815c94cf 0x10cc19489b894d3 0x17c52f4a6b885a 0x299601d8a6494bf) (w 0x14fa536c39914b1 0x5fc0d44a6f8a6e 0x294e0e08a5294e3 0x18ca539c3dd0dbd)) (q (w 0x29d6516815b0236 0x29de1c3838507d1 0x1c3c06b80d30959 0x29e636f868f11ce) (w 0x1d0251ec41b1479 0x184a53dca590d26 0x14fa53ec2f70bd2 0xe8429f4a7f8b72)))))))) (q (q (q (q (q (q (q (w 0x2a0629b8a648743 0x6a2541c41b0879 0x239c34682f505a2 0x15b43014a85945a) (w 0x14641dd860e950f 0x2fc32c4a8989ce 0x2a3601580089517 0x297c547c5fb0a8d)) (q (w 0x29c611f8a709523 0x572549c57f03ad 0x199c02b8a4b13fa 0x247e02b891e93fb) (w 0x10b2525c013041d 0x84a063c0d7018e 0x20d254ac1c100be 0x181a54bc41b08ba))) (q (q (w 0x2a2a54cc5ed0c4e 0x8440ad815d0076 0x244e48982129537 0x3445314a9d82ba) (w 0x10f2531c15d0426 0x184a54fc41b0222 0x1a1c5314aa185e2 0x298e10181530cce)) (q (w 0xfa406b88e70dd9 0x1bb602b806514d6 0x10ac23f853d0bf9 0xec47389b90dbe) (w 0x56c1098211018e 0x11fe1dc8a690dda 0xc6a376c7450b21 0x17a43084aa385fe)))) (q (q (q (w 0x2a9e2cd88aa954b 0x88a554c57f1075 0xe643e24aab92ea 0x27cc4584399872a) (w 0x2ab653489f1145a 0x1a8a3a5c74b0b21 0x2abe5348a2d13e6 0x97c3338ab185ba)) (q (w 0xee44284ab384ca 0x14544f882dd0732 0x1bec39087690a36 0x126c132825f1566) (w 0xbfc17486a29567 0xb745348a2d13e6 0x1b043338ab58636 0x2ade24d85150e42))) (q (q (w 0x1a4255cc7b702b5 0x2aa255dc25f04ca 0x6ec5484abd8c4e 0x54c4fe8a490cb2) (w 0x1b443e482030522 0x199c0ad815d017e 0x21c0554a918db2 0xe343bc8189000e)) (q (w 0x87410f822f0716 0x75c19e83db07ce 0x18940158379033e 0x80c0a98a491522) (w 0xc743c782850f46 0x11743cb806b153e 0x1e0c088841b0872 0x1e6c3ce848d0946))))) (q (q (q (q (w 0x22941bc40878936 0x2acc3cd40ab8a32 0x2fc079422f9486 0x22cc0ad815d14be) (w 0x8bc3cb806b144e 0x1c8433382910316 0x2aec32d871b0da6 0x1e0a452c51b05ba)) (q (w 0x22964528a9185d6 0xb744284abf8f5a 0xf8c561c4df1583 0x1e741178797158b) (w 0xee4132825f0f5a 0x1e8c3ce8abf1522 0x2b1e17f8850957f 0x1e6c39284df09d2))) (q (q (w 0xb7418d879d1486 0xbac3c182e90e32 0x2a6a564c7210d82 0x2b243cb806b144e) (w 0x1a1c3698a9505d6 0x146c390871b0cce 0xbfc5604acb8522 0x1aec560c31b05d2)) (q (w 0x1912556caad0cc2 0x1941f486eb05ba 0xee426f8aac8dd7 0x290c3cd8ac91596) (w 0x2b263ce87970f5a 0x1c9435c865f1569 0x1e74521879b1592 0x2ad654887970f5a)))) (q (q (q (w 0x1ac442886bb1545 0xa1426f82dd05d2 0x1e3c3d68acb0772 0x2b2c55a806b07c6) (w 0x2ad63d687a3157e 0x3cc0e08a5f1471 0x57405f8ab3145a 0x8bc3cb806b02b6)) (q (w 0x196c33c82eb0f06 0x97c1328abb0c8a 0x199c3d6879d0522 0xb743e487210d0e) (w 0x1e8c55a85150e32 0x290c55b879a81e7 0x196e17587830f3a 0x1e5c0358ab71535))) (q (q (w 0x3cc54a82eb0cb6 0x145439086670d0e 0x1e8c14887ad156a 0xc6c44e821081e7) (w 0x228c18c87be8cb7 0x1c8438b86c11006 0x3cc18cc4eb0a2a 0x17ec5294087810e)) (q (w 0x247c0ad815d1516 0x1b6436886670f92 0x1e5c18e806b06f2 0x1e6c3c18a43153e) (w 0x123424d84a30a1e 0x8bc54840f38522 0x22763d6879d0f2e 0x227445283b91589)))))) (q (q (q (q (q (w 0x1eb4079825f04ca 0x22763d1879d010e 0x1e6c452c9d70c75 0xbe41748a430d22) (w 0x247c54a878305ba 0x199c34386350636 0xc6a4ebc7210d82 0x1c9435c8a3985f6)) (q (w 0x297e28d83b9155a 0x239c0dd8913123d 0x34406b80e50546 0x1bae34686eb137e) (w 0x1d7c33088b508fd 0xc6c35c86bb105a 0x297c1c286eb05f2 0xba43c18a430f36))) (q (q (w 0x146c1dc82dd05d6 0x1eb4079879713ae 0x18d454d43858f3a 0xc9c19186670d0e) (w 0x1ac28d88b30e42 0x76c17c865a88ff 0xf8c1748ac30c6b 0xe14035847f0772)) (q (w 0x1e7414880f3113a 0x21c15282c90f46 0x3ce3d681530406 0x18d41c2c2e90d21) (w 0xf7434c82dd1576 0x1e5c18e806b0156 0x1e0c0888a431506 0x128c24f84910f36)))) (q (q (q (w 0x56a23fc48d0936 0x1e5c03586358246 0x199c1758783045e 0x8be23f85150e42) (w 0x8bc4eb82a70635 0x11fc28a87210d82 0x1e743d187ad01e6 0x2aec50640f3810e)) (q (w 0xe241bc86d905ba 0xbf4273850f0d32 0x8be0358491093e 0x1a64153c2dd1575) (w 0x2ac3ba83dd1402 0x1e5c035822f107e 0x10e4541845d063a 0x1e6c3c1841b0222))) (q (q (w 0x126c251849f0922 0x8be2f08291091a 0x70402f8a530031 0x146c47383950736) (w 0x1c9c38e89e5123e 0x1d943b386af0cce 0x15bc2fe87690ec6 0x97c132868d10a2)) (q (w 0x27642b783888033 0x1f5c3af88b50bfa 0xc6c35b86b90d76 0x178427384dd0032) (w 0x20fa00cc2dd05fa 0x1784117801913ba 0x1e743d1808701e6 0x21e27587ac8033))))) (q (q (q (q (w 0x3ce2ee897108a5 0x17741ae814708a9 0x12241ab8a10845f 0x33c4b784390876) (w 0x8bc004814501fe 0x106c404828501e6 0xfe419783808737 0x115428280430722)) (q (w 0x106c2ea8a17089e 0x21d4310447f86ba 0x143e2f686271552 0x21a375c8a70a35) (w 0x643d584d90a1e 0x21e3ce878f0bba 0x189c554887513f1 0xb6c256450f8f56))) (q (q (w 0x1a2634488510e1a 0x1a1c15f81d9041d 0xdd40eb86d912d2 0xa8418e81bb0056) (w 0x124c3c18111153e 0x22a41cb83dd0d12 0x177410184590686 0x97c246850f050a)) (q (w 0x1b6620d842704ca 0x69c0c882d10435 0x56c32e83030cde 0x291c54147658232) (w 0x2ac390831d0cce 0xe2c50247678a32 0x44454f850b0542 0x1a2423c84930f06)))) (q (q (q (w 0x1b643b3839707ba 0x1234142850d084e 0x1eb412f82650eca 0xa443cb806b0a1e) (w 0x5745348a788db3 0x184a3b2c66713fa 0xbdc2f487650eea 0xc8c05583dd10a2)) (q (w 0x1b643cd8499091e 0x1ac3d1825f04ca 0x143c3d682850f2e 0x1d9618186f48db3) (w 0x1e5c36c806b0d62 0x1ac628787ad050a 0x2a1432883c30141 0x1bac193803d0c66))) (q (q (w 0x57405f86751166 0x1454390866702b6 0x29f442843c380d6 0x67c0bb86da8db3) (w 0xa8418186250f8e 0x1da62f388030996 0xc0c3e3818d0db5 0x1ac333815d1006)) (q (w 0x103c215418d8bce 0x1da4528879a8db7 0xf8c36c818d0f06 0x99406883c307ba) (w 0x200c0ae826b04be 0x1c5c3338a63105a 0x1ac428a87210e32 0xa14043850f0f5a))))))) (q (q (q (q (q (q (w 0x1eac3ce82030f1e 0x1e5c03587a30032 0x16bc1d28602810f 0x141c12783910afa) (w 0x1674455861f0a0a 0x17b43138aa91556 0x1e6a0c6c7ab0baa 0x93e05587670646)) (q (w 0x1a243ba866713b5 0x99412f86d90712 0x1abc13c87848787 0x1e6c3c1877510e6) (w 0xf0c24784931102 0x80c0c687ad05fa 0x1f5c45a8a0a8787 0x1dd435b86bb1102))) (q (q (w 0xf741e18a630636 0x1e8c246824f072e 0x1eb427582fd00d6 0x54c15282c9031a) (w 0x37431d424f8406 0x20fc2f4821b1576 0x247c0ae825f04ca 0x199c531880313ca)) (q (w 0x145439087170d5e 0x1eb417e84eb049e 0x21c15282c9031a 0xa440a9879700d6) (w 0x21e00c879d0406 0x63628782c90319 0x29e4150803b1249 0x56c0ae8a6901a2)))) (q (q (q (w 0x572127c661116a 0x11741cd450f9242 0x86c2f486148737 0xc0c4f98a85078a) (w 0x200c39086750cce 0xa44132825f0e2e 0x1c8436088a30d13 0x1ac602f839b0f36)) (q (w 0x18543ba86751509 0x27cc473868d0bd2 0x99412f805700be 0x200c30b46158606) (w 0xc0c30a865d0ed3 0x1bf637e831a8c2b 0x14641dd83bd0c2a 0x1e6c24e83030d62))) (q (q (w 0x99436c46158736 0x1b04401831b04be 0x295c28c87210e2e 0x123c24c83030c2a) (w 0x1941cd879b06d2 0x227618189f48c2b 0x229e26684b90721 0x97c13280a11509)) (q (w 0x1ac445188e70ca6 0x19d444e80d701c2 0x145439086c10cce 0x17c02b80650c2a) (w 0x80c0c687ad09d6 0xe6c3cd801902a6 0x18563ce80870f1e 0x1c84344866714d1))))) (q (q (q (q (w 0x29a44f98a848ca7 0x185c3ba86670cea 0x14641dd83bd0606 0x194e12f82650ca6) (w 0x86c0ec81bd0415 0xbdc1808119057e 0x1a1c18d815b05e2 0x1822344c6c10cce)) (q (w 0xc0c37e46b18be2 0x1c8428c83bb113b 0xa4424e86530d12 0xe6c3cd82850bba) (w 0x38432986889227 0x1454390866702ba 0xa142ee82911226 0x1b62489c39b0f36))) (q (q (w 0x97c1328a571046 0x93c3b2492584d6 0xa142478499124a 0x2a1432880a0849f) (w 0x97c1328a2d14ea 0x31c070868904d6 0x20b40ad815d14d2 0x1c8438c86670cea)) (q (w 0x1854489824f0a2a 0xa14275839b0f36 0x1e8c148878f0bba 0x1e7400c818d0f5a) (w 0x21c1b481530406 0x19bc0c881a6818f 0x34409181590cba 0x117420d848d0872)))) (q (q (q (w 0x17644cd8898849f 0x200c41f8a0f0b6a 0x145439087170d5e 0x243c1835d049e) (w 0x117442a8809142a 0xf0a127c2fd0836 0x1e6c24e84990ca6 0xe221cdc7ab049e)) (q (w 0x1c744ed85190776 0x1bf435d86bf0cc2 0x277c24c839b0636 0xbf43d5824f0f36) (w 0x9942f4821a8737 0x200c18d883f04be 0x1c8438b80e10d82 0x1e6c1cd851513ea))) (q (q (w 0xbf416484eb049e 0xa4404380c7054a 0x640c687ad0f56 0x660a982030f3a) (w 0x842043c7d70fe5 0x1b541bc40c78e5e 0x2404107418d8cc6 0x93e29b81e10a86)) (q (w 0x15621cdc72f041d 0x78429b89cf0782 0x117420d835a8787 0x18562c4860e86b7) (w 0x282329c0a70175 0xe4232ac1ab0caa 0xcf21fcc3ef07f2 0x1a2621c843b0752)))))) (q (q (q (q (q (w 0x18123b2c00501fe 0x27743df47f38be2 0x244e1dc85149203 0xc6a492c48d0c0d) (w 0x15fc302450f8a1e 0x1340a4499b8446 0x239a4dfc453089e 0x275e51689f314d2)) (q (w 0x1a6239cc6af0e71 0x22ba4ecc4e709ba 0x27d24edc5e904fe 0x27824eec49d01c2) (w 0x1a9433e49e1881e 0x28063b4871693fb 0x15624abc2fb12ad 0x31e29b81e1018e))) (q (q (w 0x27d2502c49b0a29 0xf9428d4a0b8936 0x1452507c499141b 0xd0c22c4a118946) (w 0x1edc28c4a2d8232 0xd5c1c84a4382ba 0x294620d8808948f 0x1bd2043c2fd010d)) (q (w 0x7844a546f58cc2 0x297e0f0865a94a7 0x1454417c82f0859 0x25564aa829c94c7) (w 0x29d61ae814708a1 0x183a53cc4230011 0x682410c5151042 0x131c3fe4a858122)))) (q (q (q (w 0x13ac44e4a8b8afa 0x18942e782a0913b 0xdcc1df8518952b 0x98c55143bf87ba) (w 0xdbe1b7815a9537 0x14fa554ca670635 0xaaa555c3210ade 0x16ec556c12305f6)) (q (w 0x2ade1d5833c956b 0x2afe39586f90855 0x6aa489c9130a35 0xaa2561c12305f6) (w 0x1552562c2f903ca 0x164a564c3bb076e 0x13a428c47438e86 0x2b36282844e9597))) (q (q (w 0x248a0d1c1a30a29 0x39421949238246 0xe342694acf8656 0xf9c28c44d389ae) (w 0x2ec00d809889af 0xf9428b401b8172 0x2b46081829c87cb 0xc5a1f6c3ed0a61)) (q (w 0x249a110c3130442 0x148443c43138bae 0x14863168602862f 0xd9a43cc4bd087d) (w 0x25cc30b4ad3808a 0x2b562d9844692e7 0x207e28a881f088d 0x5d256bc56d0a7d))))) (q (q (q (q (w 0x220c22a4ad980f2 0x139440f4adb8286 0x5bc021817495bb 0x2b863ea87c295bf) (w 0x2392571c4e50a31 0x111a572c7af1032 0x231438b85b30faa 0xd242254ae78a32)) (q (w 0x230e461851495d3 0x2bae08f81290c79 0x2bb636f83890eaa 0x2bbe22587990aa9) (w 0x21ba578c7990ab1 0x2162579c5370646 0x21f44b04af588b6 0x12f430549618faa))) (q (q (w 0x259e4b3861095ef 0x150257cc10d1349 0x104c40f4afb8a6e 0x2bfe24884db15fb) (w 0x1122580c4030a61 0xa421c4b038256 0x26ec0ac4b05886e 0x226a4ddc0e1093a)) (q (w 0xa24546489b80fa 0x10f4546c2a3053a 0x138c17e8642960f 0x245e27189169613) (w 0x2b72585c7d5116d 0x11a440a4b0d826e 0x100c2308528902b 0x43c199843e961f)))) (q (q (q (w 0x2c4e204852e9623 0x7341514b158c5a 0x165430e4b17858e 0x2540d04b198ba6) (w 0x166c2818622812b 0x2c762ec84549637 0x10f241ac5d91069 0xcc421d4b1f8a96)) (q (w 0x2c8626586088663 0x1cb23a3c7470e0d 0xfcc298494d929a 0x114c1e6845487e7) (w 0x48c51a85149647 0x9ec3c24b2585f6 0x2c9e33f82128f0b 0x2ca621c83a90875))) (q (q (w 0x2cae34f87290a85 0xc6a596c35f0fa5 0xc243c24b2f84d6 0x113c02684528f0b) (w 0x2cce1b084509663 0x69c59ac6730d59 0x2cde0918aad05f6 0xaaa59cc1af0a59)) (q (w 0xcf259dc27b05fa 0x56a59ec5790afa 0x1abc44c4b3f80ce 0x2d0e34a826c9683) (w 0x2d1620d845d1435 0x117c5a3c1050f15 0x171c3034b498836 0xa7410a82a09697))))))))) (q (q (q (q (q (q (q (q (w 0x16fc2e38b30969b 0x69c59a82aa969f 0xa2421180ce96a3 0x14a25a9c13d01ee) (w 0x107c21c4b558a02 0x1fce2bc87f296af 0x13fc599c1411665 0x2d6e2108b3096b3)) (q (w 0x20d25aec5a90c05 0x208c30b48358846 0x100404880bc96bf 0x2d862f689948803) (w 0x14525b1c2030ad5 0xd9c2274b6589ca 0x42c22f885896cf 0x2da6210845290b3))) (q (q (w 0x5ba5b5c07702e5 0xf6c2974b6d835e 0x18b44264b6f89b2 0x15e4313860296e3) (w 0x123454346038bda 0xa4c36e4a878a7e 0x2dce13582128527 0x1ff25bac4bd086d)) (q (w 0xaea5bbc4bd0c52 0xe342854b7983e6 0x11b40428172871b 0x2a9e2818aa696f7) (w 0xe025bec2c10539 0xd9453c4b7f80f6 0x29e62ec845108a6 0xd025c0c5db056d)))) (q (q (q (w 0xdd25c1c029086a 0x81e4d68349040e 0x232254bc5d9152d 0x17843ef4b858bb6) (w 0x9140f447df8936 0x20820f4c5550ab2 0x88a5c3c49b0bc2 0x3b431e46b18d62)) (q (w 0x21d41894b8981b6 0x4ac3fa82aa8627 0x2b325c5c7d50fae 0x1142566c5d50842) (w 0x20e25c6c14308c6 0xedc1a948398976 0x1ab446587c2971f 0x1fee3fd81371723))) (q (q (w 0x2e4e206849b103d 0x112a4a9c40d12a5 0x2e561a489ad0f32 0x1f3a5cbc0d110b9) (w 0x2e6e0358b998692 0x143e032826b0a1d 0x66605d8199016d 0x29425cec4eb0a29)) (q (w 0x14045c64a5188ba 0x2e861918542973f 0x1d6e16081070eb5 0x20225d1c8030f8d) (w 0x13ac4fa480988d6 0x20de41b8446974b 0x21625d3c57d1075 0x173c14f4ba9897a))))) (q (q (q (q (w 0x2eb610182c89757 0xcc620d845d0661 0x2ebe2ca85d3124d 0x184220cc68f0831) (w 0x138c30748ad915a 0x126c3ff4bb18bc2 0x2ece1f3851a8fff 0x2ed609f807502d5)) (q (w 0x250a424c46d1091 0x214237494388da 0x10f25dbc16f02d6 0x2eee5908bb98b8e) (w 0x5b25dec4cb0c0d 0x2d2c3994bbf810a 0x14ca5e0c469097a 0xe5c25643c98792))) (q (q (w 0xedc2d988b69787 0x4f441a4bc59512 0x2f1e246851a906b 0x14c25e4c57f0c15) (w 0x2e0a5e5c1b30812 0x189c5d74b838752 0x20d62328834975f 0x2d823b0c62b0ec1)) (q (w 0xb145da4bcd8c4e 0x1ad625a86b4976b 0x1c92385c4670e15 0x177456d4725894a) (w 0x1b9e31586e695b7 0x2b9a23fc45d08fd 0xc0454ae789c6 0x107c3b240898112)))) (q (q (q (w 0xe6625283988117 0x1d9624784990711 0x28825e7c5371181 0x13144264a2181ba) (w 0x23e42e38b1e97a3 0x44426586070c16 0xac10a81d6963f 0x1724119843d053a)) (q (w 0x181c47c860b0b8e 0x1a8a10ac4cb0222 0x8f416680bf14ca 0x22f4156820d052e) (w 0x9ec35786870c96 0x894106423d83c2 0x8f60f08687047a 0x299c12489fd0419))) (q (q (w 0x18ea4fec9cf03c2 0xab400a8a65017e 0x1f243eb82970a86 0x9ec33f867d0d3a) (w 0x2f4e0f081bf0a6e 0x192c11e800d052d 0x1044370423d84f6 0x296431d832d0bc6)) (q (w 0x1d4c008836d073e 0x8f439685430a82 0x2f4c107820d006e 0x1a4431c86c90e76) (w 0x14dc0f085590786 0x1b260df827b13fa 0x105e2f584170dc1 0x179419689b90dc1)))))) (q (q (q (q (q (w 0xe7c36f8a4d0d8e 0x18bc20786c4865b 0xcb42f584170dc2 0xdb41cf82270d92) (w 0x8f439685430a82 0x83c01b820d0786 0x8f629b81e10ab2 0x83a196c1c3052d)) (q (w 0x22aa0f1c1e300ae 0x18ac589436d8c52 0x67c0028188873f 0x181a1e1c62503ae) (w 0x174220bc5ef0972 0x101429945d18a72 0x10bc5c487648bcb 0x47c22446c591ca))) (q (q (w 0xa5a363c349082a 0x1fac3e146c99656 0x155a3a9c1590dc3 0x152419e47eb9176) (w 0xd242aa48ab8056 0x14a245dc5370aab 0x2b424fec40308ce 0x2fc3654b13858e)) (q (w 0x111a595c15d02b6 0xd3c4584bd3823e 0x1f0c222811f17ab 0x2f661a4844897af) (w 0x3be317865701dd 0x5ba56cc10715b1 0xa725edc13d01ee 0x13943cf4bdd8216)))) (q (q (q (w 0x8ac2bb479f89d6 0xf261e4852c97bf 0x4ac098813901dd 0x1754280845897c3) (w 0xff4261852e97c7 0x2dd622d8b7497cb 0x11425bec28516f9 0xaba5f3c043008a)) (q (w 0x2dfa5f4c309026e 0x13b43074b7f8666 0x13bc2234beb8bce 0x1b341a94bed824a) (w 0x2fbe2e5843c86a7 0x14525f8c12502b5 0x14225f9c519072e 0xf7442845098906))) (q (q (w 0x1dec22f879c97eb 0x2144190853e97ef 0x3d4080800897f3 0x2fee5f9838881eb) (w 0x2ff631d867b03d5 0x2f0c5ffc68f0e1d 0x69c01c81a89803 0x300e241850a8073)) (q (w 0xd2c2c888e70e89 0x1d163d788b70782 0x9a652b826910a1 0x16fc2e481ef0575) (w 0x88a602c6090d62 0x17242f882bb03de 0x6240cf4c078b7e 0x1600280270046))))) (q (q (q (q (w 0x1bc327c62f0c9d 0x1a443348a7080df 0x27d2538c63b11ce 0x123c5314c0989c6) (w 0x1d40b94c0b89b6 0x226e44d87150012 0x22c2606c12b0ea5 0xca405f803d076e)) (q (w 0x11143e18511002a 0x227c38e842d0856 0x1dbc3b88773105a 0xdca607c4e3081a) (w 0x22f2608c3dd068a 0x7942c68307115a 0x17740a28452915b 0x6fc14b4c138846))) (q (q (w 0x305e2b78850982b 0x19c260cc2350341 0x2f9c0b646718586 0xa542a34c1b8282) (w 0x30760928752852b 0x225a60fc2c111e9 0x2fc077489788ca 0x138426d86de9843)) (q (w 0x1d440f788d49847 0xb0c4d248d5856a 0xc7c45849a5820e 0x2de62ed8b78984b) (w 0xccc084846b087d 0x261e0ec89868667 0x309e13d812b0555 0xa7454685cf132d)))) (q (q (q (w 0xac2614c10b15be 0x3240ba42b1826e 0x78445e4c2b82e6 0x18de0f08636985b) (w 0x18443df84f112f1 0x25364a68540985f 0xd4a618c5d30c3d 0xd0c48c43538c7a)) (q (w 0x24662ed855b057e 0x1b72619c0290675 0x4040b54c35882a 0x30e60988446986f) (w 0x2f86215801517c1 0x32e01480cb0011 0x30ee2718b090895 0x30f60d680f502d9))) (q (q (w 0x2f7614282c317b9 0x2c125bac41b16e9 0x150261fc4bd0836 0x30722a0c229045a) (w 0xb843494c4181ce 0x1ac32d4c4385b2 0x311e2c6868c988b 0x1b2624c323179d)) (q (w 0x784154406d8c9e 0x21f416982a88c9f 0x4943e642d38d5e 0x313603582129897) (w 0x2b4e22a8ad302d9 0x1cbe469872f134d 0x2c243fa874d0c2d 0x313e271812b05fa))))))) (q (q (q (q (q (q (w 0x2f625ebc32b17ad 0x154c4574c518faa 0x138c5848c3b0fea 0x22be09582fd189e) (w 0x53c3d785b70aa9 0x138c5d88771113e 0x2ec6206842a8aab 0x23fe29f88ff06e5)) (q (w 0x190c3a6c7f50e99 0x30ee17e812b0f82 0xd9a52fc2fd14bd 0xc8c217404b8096) (w 0x47608e8158989f 0x183a629c27f0551 0x1b6a62ac4e70b16 0x111262bc323092a))) (q (q (w 0x31661a4841309da 0x84a62dc63b1575 0xfaa62ec1bd04ca 0xcac2a143eb94aa) (w 0xe7428d4a558382 0x1a5a62fc3e306f2 0x9b403080590c66 0x1016202852a98c3)) (q (w 0x318e34681df11cd 0x146a632c41511cd 0xfc31e4c678932 0x31ae322867898d3) (w 0xbdc3484c6d83d6 0x176c2ad4c6f8602 0x31ce2d8855698e3 0x1c7a61bc07d186d)))) (q (q (q (w 0x31d627281370fea 0x239a506c49f1419 0x9242ab4c778272 0xf8442842438486) (w 0xc8c4154c799536 0x31ee07688e69057 0x2bac31e83510891 0x223e316888e98fb)) (q (w 0xe8619483a10855 0x31fe31684c511f1 0x12ae347870f0955 0x56a347cb8f0889) (w 0x7b2387c12900ae 0x2e3e10782130476 0x2f42640c03f041d 0xb0c42e4bd18c5a))) (q (q (w 0x2222642c1031907 0x129c45848898586 0x292a643c0e9092e 0xa144444a4b801a) (w 0x986130868c9913 0x184c1e085e70711 0x8b42bb4c8b8c2e 0x6bc424422d8dca)) (q (w 0x323e2eb82be991b 0x324625284950dbd 0x83a130c26704c1 0x1a34130823b00da) (w 0xbfc346406d91ce 0x1b4106426185ea 0x17ac3a7406d9386 0x16d42fe42678d1a))))) (q (q (q (q (w 0x1d3e3a0822c8bd7 0x3232649c46d1601 0xdc6404c95898a 0xec019820e9903) (w 0x30c2640cc810892 0x16c1ba4c318b2a 0x3646434c978696 0x278e09889e2990f)) (q (w 0x32662e9859506d9 0x30820e2c22b0389 0xbe4348422b826a 0x327641688e49937) (w 0x96240cc81917b1 0xa7464fc5c3050e 0x2340164ca196fa 0x278c6348448805b))) (q (q (w 0xe2417d81371332 0x2efe2368bbe98d3 0x328e16c82e10d21 0x1122652c1af1285) (w 0x13bc63444498696 0x14dc2a14c6989ea 0x32a609c8448994f 0x562444c1f11111)) (q (w 0x4d42244cab824a 0x32b60e68c1e8893 0x23521e7c3cf0c39 0x15fc3fe48d590ea) (w 0x1202658c627195f 0xa1444444818bc6 0x6bc0d987769967 0x131460c87fc8eef)))) (q (q (q (w 0x131442147fd8c52 0x32d61428b789833 0x2fcc57583b70711 0x138c072851913d2) (w 0x32de2b6854695d7 0x30920f5c24503d5 0x39431e4325864a 0x15044bc4c2581ae)) (q (w 0xe8265cc5370c2e 0xe863e4882d0a6e 0x32ee1a4897b0889 0x2efa65ec2330445) (w 0x7ac30b4bbf835e 0xc1c64541eb917a 0x8a431e88e70d1a 0xa5c1ce8a7d002e))) (q (q (w 0x329200bc27b085e 0x2352114c14d0206 0x3843bd47fd8ffa 0x1e645ec48bd8f06) (w 0x32fe17587aa994b 0x1c52660c4e50f41 0x2e5c3c6475b8eb6 0x1f0c5758444972f)) (q (w 0x2bae20688cb0e3a 0x12aa661c1251361 0xf1423d84ab873a 0x6ac0d3842f0c2e) (w 0xc0c33a882d0ee6 0x1c1c37f88cb1362 0x103408c87590f86 0x330c44787aa998b)))))) (q (q (q (q (q (w 0x13dc66282bb0b7e 0x62c142840d0a1a 0xdc44c84cc583e2 0x20b41ed8157085e) (w 0x1c1c37f8ae70cce 0x464021804d0f86 0x2bea1b8c4e3081a 0x1bfc3d181bb0f92)) (q (w 0x1f0c6568c1f0ada 0x1eac2468125180a 0xbc45058c0912d2 0xdc465a82b50f4e) (w 0x33143d0847109c6 0x4343bd800903e2 0x109c42e810301f6 0xdc63068b970882))) (q (q (w 0x103448b849d105d 0x20be2b4879688e3 0x307c3d181bb15e6 0x1d6c65a87a7195a) (w 0xc4458475b881a 0x185c0088179078a 0x55c0d381ab085e 0x199c33a882d0ee6)) (q (w 0x125c38386ff1196 0x4943ac87c3094e 0x1d6c3bd84f70606 0x2e5c20683710f06) (w 0x5e60e3829a82af 0x240f882b710ea 0xa145be80fb021a 0xdc60ab87ad0bae)))) (q (q (q (w 0x3dc38a88890011 0xf16142885d020e 0x109c064896b022d 0x5e446a41178882) (w 0xdc41e28b7d022e 0x45e14281570f5a 0x55e27b8993127d 0x1e3208bc1170f19)) (q (w 0x45e08b81798582 0xdc608b897f0f1d 0x2f941f884b30721 0xf1631585310a5a) (w 0x254c3adc5610f4d 0xa8c3cb81190376 0x8a4220814d0206 0x2c4a0a6c1170882))) (q (q (w 0x1f403a80090512 0x8a608181af02d6 0x1f5421780e518d1 0x197441687250fae) (w 0x19c3f88bf10cbe 0x22260958323081a 0x13f4458c4c30721 0xf1429989178a06)) (q (w 0x254e0d8862b0812 0x10bc485c90b0fc9 0x254c3bc496b881a 0x1dec444c4731112) (w 0x110421387970452 0x1e3c0a685690f5a 0x146a0a6c371022e 0x8a60958b0306de))))) (q (q (q (q (w 0x2c321b7caf11605 0x1e8424d878f081a 0x258a0a6c117029a 0x103445e877b1216) (w 0x2f643ad43718f06 0xc8c4e086ff0eb7 0x12a409b882f081a 0x53408b878f0f06)) (q (w 0x242e2048532829b 0x258e3bd88bd1239 0x21c647283e710e1 0x25fe2718b090f85) (w 0x181c3d685df02ad 0x20ba0abc62d1086 0x15a44be4991831e 0x328464c80d10f4e))) (q (q (w 0x264426c84f70f5a 0x55c24684c50f06 0x55e17d81370c5a 0x2066206881911c9) (w 0x1e3c3d581570f41 0x92c65c859082af 0x2a643d68a0914fa 0xef434c874905f6)) (q (w 0x1c5c3b981ab15c6 0x126424786750f92 0x1bfc3ea88cb091a 0x13943e1881f0e0e) (w 0x103409b82fb02ae 0x45c0a687ab0f1e 0x55e2b287a2829b 0x25f624d840d15b9)))) (q (q (q (w 0x5340ab4991826e 0x264e5ec87a6829b 0x150a2b3c5670f2d 0x29fc1554a0b957e) (w 0x1e663cc88ba94ff 0x1efa4b5c0e112d5 0x71c1114abf8602 0x2bc614e82a3050e)) (q (w 0x1e32579c49b1239 0x12cc458414d829a 0x1f5438c82289163 0x1bec379882d0cce) (w 0x21b6436842a8453 0x2012543ca870855 0x2c0e3c7880585fa 0x22243cb4b0d822e))) (q (q (w 0x1eb43d08441084e 0x3032444c77b06e2 0x15a44444b1381a2 0xc8c3cb48898f46) (w 0x1e0c4b58b7d8ad2 0x22243d585ed111e 0x1eb43d087a30ef6 0x1e3c1018827161a)) (q (w 0x25f2444c14d022e 0x209c3bd878f0256 0x222408b814d0406 0x32a402c864c92d7) (w 0x10a43578a7e8c9b 0x2e2c60687070e46 0x18242b684e50f86 0x1eb43d585ed091a)))))))) (q (q (q (q (q (q (q (w 0x25ac17d812b12fe 0x1dec08b878f1112 0x5343d18203104e 0x4ac206888915ba) (w 0x1e3c10188270ef6 0x26c2444c117029a 0x1de24b5c12b081a 0xda423989530fe2)) (q (w 0xa823f8c77b0882 0x1abc15582791626 0x254e09587c30e0e 0x19743ea855d1325) (w 0x6c43bc806717e2 0x1eb24bec12b081a 0xdc44be83c512d6 0x11041b484730ef6))) (q (q (w 0x56a1e2c4d9084e 0xf143d046f58dea 0x1fc43d643c58f1e 0x103421383c51876) (w 0x1e3c3bd83710256 0xc921b8c5670f42 0x1384114842b0c9a 0x159c095840d103e)) (q (w 0x126c57f8af301ae 0x1dec095840d06e2 0x2dc43d042298f1e 0x258a1b8c48d0f56) (w 0x4ac206837117a2 0xdc63d087ab0ef6 0xdc40e684e512a5 0x222411482fb0ef6)))) (q (q (q (w 0x53441381170f1e 0xd2c4bd41178406 0x6340ad414d9952 0x7360d88b14831b) (w 0x257208bc1170f19 0x1c0c46587350ee6 0xd3c279858b088a 0xdc6628865c8453)) (q (w 0x1e9a1e2c87d1015 0xdb22b3c4d91632 0x1c221b6c59f0ba6 0x159c3e1464d89fa) (w 0x239437987d51032 0x120c2684567881a 0x13cc1a78aee89a3 0xfde1fb839089e7))) (q (q (w 0x3440758bbf0f05 0x7cc4d687a68e13 0x259c4d347f183b2 0x1e663cc87ae9017) (w 0x11c2444c9770011 0x1034572495381d6 0x304436787c292bb 0x2e2447387651846)) (q (w 0x258e24c80db01da 0x103419188250f5d 0x25ae2728c1c92cf 0x1fee27282fb0ff5) (w 0x25ee252849510a1 0x1eaa4bec28d0011 0x269e08b899385ca 0x14ca288c68f0a21))))) (q (q (q (q (w 0x13f41c8468f87fa 0x29fe1a88bd49363 0x25f661b897d16f1 0x269c572c62d0f41) (w 0x1dcc17086d895e7 0x123c465858d0b16 0x25743d787990932 0x1e5c08b840d0f4e)) (q (w 0x1e6657984e50ac2 0x269c3cc86270f59 0x201640287ac8f33 0x55a4aec00f06e9) (w 0x92c36c47998f32 0x1dcc0d58617077a 0xe5c38388cb0cea 0x10345738add0f86))) (q (q (w 0x2bce18189df09c6 0x1c7a586ca290ef1 0x4dc2728b139722 0x1fee3fd878e962b) (w 0x2c2a3ccc5690f31 0x185c0f586f30aa6 0x2c2e2068c0f0856 0x85c3e485770529)) (q (w 0x8a40f58bfd0ede 0x236c58584990eca 0x269c2fb8203081a 0x19e45c4874105fa) (w 0x3b44bf81390c66 0x322a14ac11701b6 0x1dd421589290932 0x1ab4357882d1196)))) (q (q (q (w 0x2782585c40d0d4e 0x2c2c14a88810ed6 0x25fc09c8b8905fa 0x233445b4295822e) (w 0x303c1148c8b03d6 0x45c101840d0712 0x1d1e3a387c28ed7 0x144429b81e504cd)) (q (w 0x1f5438c82a905c2 0x1bec379882d0d5e 0x154c0f5426784f6 0x1f5440189290c2e) (w 0x1abc31988db0cf2 0x21a437d86f30386 0x4e417e840d085e 0x1bf20e1c97f0262))) (q (q (w 0x236c5fe858f0476 0x24a20f5c2fd0406 0x20b44658775002e 0x1a9c35686af0d3a) (w 0xe243b5822903d6 0x18f419482fd081a 0x70c19586330cf2 0x4c409c8203022e)) (q (w 0x99c216401792fe 0x239c3668017091e 0x10340e1832b0c7a 0xbf41b481170406) (w 0x5e4bf81310272 0x1bf20f5c4f70f59 0x210c0f5422984c6 0x3ac3c184c503d7)))))) (q (q (q (q (q (w 0x1e844d3811704cf 0x1bcc3ea875a8a23 0x10343cb8323085e 0xe42288c5110ad2) (w 0x1e3a2a9c4b10982 0xb8c3c1475b826e 0x14bc494c4c510d3 0x1bdc36a837307b6)) (q (w 0x2dec3cb8323085e 0x110c08c84d9081a 0x21a2133c2c504ce 0x99c3d04443835e) (w 0x1444221875b0ef6 0x1e644d381170f42 0x5fa133c4e50ef6 0xc0c0d3847b05b2))) (q (q (w 0xdcc1a580010cd6 0x19d441686d511ca 0x1f0c38386ff0e06 0x36c133840d0f5a) (w 0xc8c29783db01da 0x269c262852d1026 0x45c0758783035e 0x210c3cc87a10ef6)) (q (w 0x3ac3c189a7098a 0x1e9a221c7a1022e 0x14e029897d1976 0x24fc2ef85b1150d) (w 0x1e5c1918799134e 0x2cec4308943081a 0x1abc41687c90ee6 0x1f0c38386ff1196)))) (q (q (q (w 0x1e0c0d780d10f5a 0x14463d0811701d6 0xb143fe80950e29 0x2c4a3fec1af098a) (w 0xe443fe878f04f6 0x110c288850309fa 0x45c06880eb0f06 0x1e84133877b134e)) (q (w 0x20b45be842e8887 0x144620687c30dfe 0x1cda221c2670886 0x1cde3d087971026) (w 0xb145da805302d5 0x344133840d0eb6 0xc8c0758783035e 0x110c08c87090f2e))) (q (q (w 0x14e08b877b0f42 0x176c5bc85cd12e5 0xd2415a87a705e2 0x200c22287f10686) (w 0x10bc37987d510fa 0x1c263d6840d0646 0x1d6c08c82c5105e 0x14c22182670ef6)) (q (w 0x45c60c886880a7 0x14e4d380530f42 0x11ba221c2e115e5 0x2edc09d889b0ad2) (w 0xb142868441084e 0x45c075878301a2 0xde401b83728277 0xc8c47283e712c6))))) (q (q (q (q (w 0x20b436a882f081a 0x1de43e186ff0e06 0x45c0758783035a 0x45c3fd85110276) (w 0x4ee02982670ef6 0x5fc35b866f0351 0x19a404e8a9b08df 0x277c31d88e70d22)) (q (w 0xc0c09a82e105b2 0x254c3c181ad0ef2 0x27607680db0f5a 0xca421489df0ed5) (w 0x19ec5c482fd052a 0x45c06d80ed0c76 0x2745db88610272 0x1434220842701a2))) (q (q (w 0x27608b87ad0232 0x70c19180170f2d 0x1eb408b820310c2 0x87418a4017813a) (w 0x17242f88c070572 0x1e3c24686070b7e 0x5c181813713ea 0x1e644d387ad013a)) (q (w 0xbcc64d40178232 0x2edc09b8860813b 0x110428680d10232 0x21c44174139884e) (w 0x218446a8cb1091a 0x6b43bc81370f1e 0x103407587830272 0x5c08c89a7022e)))) (q (q (q (w 0x1e9c4b3882e802f 0x14c09d80170ac2 0x5e0ab877b04ce 0x12aa029c4f71839) (w 0x10bc60e84ef09ea 0x56448e865f105a 0x17dc206818b024a 0x45c00b80e7134e)) (q (w 0x39c4b5811710d2 0x219a00bc117002e 0x10b209cc1bf0646 0xaf4109413b8d42) (w 0x182c2b686f082af 0x26820e1c48d0852 0xf4c4e2426787ce 0x8b214ac5ed0c3e))) (q (q (w 0x21ba116c69d0f92 0xc8c09c82bd8b72 0xc243a34139837e 0x15b437242f389ee) (w 0x1bfc305864b0f92 0x1d64223848d0e0e 0x21ec37243d3881a 0x120e24183908853)) (q (w 0x22179c13705e5 0x1dc00444ab83f2 0x1cd452a823c8a23 0x1a9c35587c91222) (w 0x187e13d81bf0a6e 0x1f2421689ed0dc9 0x88a334c69d105a 0x157c3cb46a18afe))))))) (q (q (q (q (q (q (w 0x1d6e2c786fc8e8f 0x2274451824b08dd 0x455d86910cd6 0xb644ef81350c76) (w 0x138c181844305c2 0x606d80ed12a6 0x298a221c07f0a21 0x31f43a7446f81ce)) (q (w 0x1bdc13e864b0e52 0xcac216813b0df6 0x6fc29b886f0652 0x30b2288c0e7081a) (w 0x120c310466b8c3e 0x15f418988750b36 0x17b441d86070afe 0xc4a241c5d70c4e))) (q (q (w 0x325443443138b46 0x120c3d6474f8ef6 0x126437f8bd68ed7 0x19a44378c0b0252) (w 0x1034073875308de 0x2bea237c537037e 0x1a7c2478729149a 0x1b413e82970276)) (q (w 0xca419582e105b2 0x4ee29b81bf10de 0x1bfc3988a650f62 0x103433483d30cfe) (w 0x138c23785370bee 0x2aec4a643d38002 0xb6413e863b1386 0x1cb432582e11206)))) (q (q (q (w 0x1234305856d15f6 0x21bc19585f70a22 0x6fc37f8c810a6e 0x1d3c20686690cfe) (w 0x1e0a237c7a10f2e 0x39c075877b192a 0x1e5c1e987a108de 0x18ec55d872e87a7)) (q (w 0x4a408f89791386 0x1d4c60582e105b2 0x21bc194832b09c6 0x11be29b840d037e) (w 0x1b94216848f1499 0x19fc34e882d0f92 0x22dc3d8803d0276 0x6fc43783290bee))) (q (q (w 0x4ee1708537081a 0x1cec532827d0c5d 0x192c1168735052e 0x6fc38386ff0e06) (w 0xcac2fb813b0a6e 0x10340df886f0652 0x293209dc46f0a6e 0x1b9416c897909e6)) (q (w 0x123c32587c905c2 0x1f0c3ac87070dfe 0x103443783290276 0x138c29b81bf0bee) (w 0xf4c31687a10002 0x1e9c3d1878d0ed6 0x187c38f413b8e8e 0x1e9c09d878f04f6))))) (q (q (q (q (w 0x4ee3a3878d0f46 0x4ee09d85630f2d 0x8b62f784b90c11 0xc4a09dc13b0f0d) (w 0x325c36242978afe 0x103436b86f91822 0xd0c63843138646 0x7640ed83730f1e)) (q (w 0x2aec2bb88d307c6 0x239c31d87410d1a 0x1b542cb8c811712 0x1bcc37b83910faa) (w 0x70c30588e50972 0x36c07685f710ca 0x103409c80eb0f06 0x31243d385350d0a))) (q (q (w 0xb6417085470ada 0xc4c191872b1182 0x1b3c60841c3837e 0x183c495858f0e8a) (w 0x70c31387ad09c6 0x230462485b105c2 0xc8c18987730e56 0x103409c80db01da)) (q (w 0xf340fa855a8387 0x17c429783910446 0x16a42d185c50bde 0x219430586070afe) (w 0x6bc2ed84c50c5a 0x3ac3c181c30f42 0x103409c80e70ef6 0x1cb4357871e8627)))) (q (q (q (w 0x9ec305856d0de2 0x18b419183130f1e 0x1e0c0e187a1098a 0xc4e206813901d6) (w 0x1b5c2228b6f06e5 0x3124391872b0faa 0x6bc18987a70692 0x70c3d0862d098a)) (q (w 0x39c075877b0f06 0x3ae20683230272 0x1eb4000c00111d1 0x15e4426883b091a) (w 0xd243d080eb0f46 0x3ac3d1855d0f4e 0x4e609d878d0f0e 0x24fa000c48d0001))) (q (q (w 0x15e400086090bbe 0x1ebc46587730692 0x3ac3d1855d0f4e 0x1eb4271878d0f0e) (w 0x4ec3d081390c4e 0x24a44264001881a 0x431680eb0f46 0x609d878d0f0e)) (q (w 0x298a075c63b1945 0x23342234139881a 0x70e2ef86068277 0x14b2189cb8b0cb9) (w 0x40448343d39362 0x13ce038800888df 0x2692288c0251405 0x116c61f45a3850a)))))) (q (q (q (q (q (w 0x187e3148aa68b53 0x2fb2113c22714f5 0x49411546698826 0xa5e2d382968457) (w 0x8f234fc285193d 0xdf419e423d837e 0x2c1c00184390756 0x18242e7843d0a96)) (q (w 0xa8c265829d0b92 0x2c7c10a43ab8222 0x152e0928adc842b 0x1a82158c2fb0561) (w 0x1a86303860b0be2 0x1eb2362c06702b9 0x2029c77b00a6 0x46457046cf802e))) (q (q (w 0x103462787090de6 0x321423887828df3 0x1e8402987ad0d9e 0xe4c5ef44718f1e) (w 0xc741a0886d1416 0x18bc03b873b0702 0x111452a80090686 0x1f5439480f7020e)) (q (w 0x4d437986f7053a 0x109c3ac842d025e 0x271a384c53b081a 0x1e9c29b8709091a) (w 0x13dc2b487870abe 0x14ec02982c308da 0x1e3c14287ad0bee 0x11c4201862d0d9e)))) (q (q (q (w 0x1cbe2b187a28e13 0x23ac3c347098e12 0xb0427b86f88e63 0x1dea160c6cf0f5a) (w 0x3dc25546f98e62 0x176c42e82bb12aa 0x111c3d781190f4e 0x1be427b82c3050a)) (q (w 0x1bcc33387d50582 0x1b3c2068c4f0df6 0x1c243cb878f0f5a 0xa6c0e887008583) (w 0x168c38a8285132a 0xb043d180530586 0x11c43c786cf0c5a 0xb4c3794053900a))) (q (q (w 0x1ce42ac42c18df6 0x17b4492875885a7 0x120c3c781370c4e 0x123454c447180a6) (w 0x204c51585288957 0x1ab441686650fca 0x1e8420189990d4e 0x2c643d381e109ca)) (q (w 0x10343cb847109b2 0x120c3c786270bda 0x313c3d1447180a6 0x1bfc3d3882d0aba) (w 0x103409b84470c8e 0x191e02984830f1e 0x1e9c1a481e10561 0x11c432384d91632))))) (q (q (q (q (w 0x1e3c31385ed081a 0x1e1a029c0530906 0x32f2029c053002e 0x95c14d883b12ea) (w 0x9e458a42578586 0xf4e1e483d288e3 0xf4c2a9850307d9 0x1e8431487970e6e)) (q (w 0x95e142825687a7 0x6ec14d81650541 0x1e9c0f08537129a 0x1a7c2b6855306da) (w 0x17b418b883b1086 0x6cc3bc826b0c52 0xdbc2dc88e082cb 0x19437a43178256))) (q (q (w 0x18a60318c2086df 0x994323ca7d0435 0x1dcc181831b04be 0x39c0708aeb0d7e) (w 0x1e1c02985f70ef6 0x34464146cf89c6 0x458186f580a6 0x1b3e3d087ad0d9e)) (q (w 0x1e3c164847112a9 0x292455e848303ae 0x1b3c02980d10002 0x2238c6cf179a) (w 0x2bec3d346f58dea 0x1e5c0dd87c90abe 0x1fd42b382a10dfe 0x2c54272813704f2)))) (q (q (q (w 0x189c492883b0ada 0x1e8c2f6805301a2 0x11c437a80010f1e 0xd2415844718d9e) (w 0x1e9c0f085630f2e 0x1034241878f0aba 0x1bd603c816c8563 0x1b3c3c382b108e1)) (q (w 0x8cc1e142b18f42 0x105c30588f90be2 0x53602d814c8787 0x13dc09b813b17d1) (w 0x11c60f089a28277 0x18b426283c30c0d 0x4158805301a2 0x63c27a8c868787))) (q (q (w 0x53409b82fb0ace 0x1e8c3c3840d0646 0x95c3c785ed0f06 0x14c1e188bd0002) (w 0x20440b283d2829b 0x1e1c158850d029a 0x1e3c3c180e10f46 0xf0c45e800104ae)) (w 0x14d80a6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139509673046237269),(2,8117549279416625111173),(11,11342110805),(12,8412530502476195242009),(13,515044718053547161499015979150),(22,59243416400319521383055493),(28,1288081174635429895),(36,13825794191),(37,1035941177416278159),(41,139094060081172),(54,402911437705313977339673357268952100683780),(55,21762140573662811898560516),(67,1860056471401062422),(68,900812294652559497),(69,8412688192242479177875),(74,8117490718327281188997),(78,222105577119788),(82,4422080338314117699579800034803847),(85,3579091732649990455304),(99,31133566412661804285370376),(101,108312298430598),(117,238716070226083844),(119,15717068780756244143063044),(121,8191327264458147291268),(122,86321931657350),(139,92914571714612),(142,1261038133911388179),(156,3579091739247999885332),(157,572004986935238694),(166,77380661434349920377823317),(167,3449191),(168,117659959222405),(171,1589797059492610056),(188,101717107875892),(190,2878034374362090676251),(198,2951807851951399550984),(204,62870636581021727692275848),(209,1585320401322893335),(225,140754468700283),(226,10773389486384832880644),(230,9335065933273747398801),(241,10920936384940078211079),(244,886453927976544622506294968326),(245,1139534415547588695),(259,7261914757906635710466344683380773),(266,1153060607123431581),(269,4575053767648745979932),(272,17047216310),(275,4575283464424686755886),(276,4685968442362444505105),(277,3209967671400791711748),(278,139104060399773),(279,7969961829224622252167),(286,7261835529744121302002566739337220),(289,1612345298024652847),(295,31133566403654604560826376),(300,77380661434359819607163062),(304,26575626284),(307,12101501001654058950673),(308,222853690697250034379311685678),(321,19042574141505591390339090),(329,126035018141776923609833493),(330,9445881522749001294014),(331,140204713025719),(339,222109737820201),(344,1139533862302048341),(346,855785096552431766),(350,30528513261094473547677716),(352,12581143367518601535526),(361,1400676115538296870),(377,572004987136565298),(393,10367493555622657843225),(395,31133049957879182753316889),(396,69827377766492),(402,27203967239142594794635270),(406,11363649242107861958661),(408,1031442526463664276),(409,990909029500002437),(425,30830486416546749686530052),(428,65289669037080275546341511),(429,1040453574143418569),(438,9408979015306290381007),(439,2287612460463764455441),(440,10367534088020646502422),(450,222109737893934),(452,224306412503116),(454,1144037465621381325),(460,14021056788617746849869),(461,1616814808764809224),(463,9408852909568585629841),(464,15385048483766427336781),(465,126034501605920164077404172),(469,1139527816062607517),(479,12987985061900918005828),(481,9335079414381587128405),(482,1860047126156582982),(484,9445746396616225054880),(487,77380661420849020725223623),(498,12986944728738600427537),(501,3542180230654153293840),(502,77379554490087314904653984),(505,77379554490087314904318097),(507,1013429776953229513),(508,14631444681),(512,7563957791726800871560),(514,68010268698602296885641361),(523,140754468692125),(524,27204004159657838140555282),(530,9224371956933029240979),(532,7221300467344781963859570448474132),(545,110511187443849),(548,1540278906820042759),(552,999917878962077846),(555,1013428127551529110),(567,8117288054694513614981),(568,255041945254959779763485745174),(575,1148536116775297159),(576,126035128804232467466305562),(577,17114833079),(597,17114832989),(616,8265145769249046364316),(617,1135030266232471708),(619,1585320401457192977),(633,689131017068421252),(644,1008928926910300366),(647,279245718563225617),(648,108313439338637),(656,1139548160517742812),(672,195719848542253),(677,436899747228958745),(681,139103322218702),(682,38388006954235494054682697),(721,1031424932129742981),(724,1139534415213011077),(734,1927607717301207090),(744,9224480048822248685746),(754,77379554481080115246923921),(757,1711436585126035507),(762,140204578291884),(769,140204712960220),(778,1720506457818873950),(783,1148557009711014095),(785,1153061708313116862),(786,125355601207437),(788,1480744659223180397313852478398470),(791,213856219611140),(792,1396185707164516377),(793,216055242866692),(794,153935319080968),(795,11437445230550092947481),(796,213858904293420),(797,222652312633348),(798,224851335888900),(799,7748447747163028619411),(800,1878051627853185044),(801,12655038443398636167190),(802,216057927548972),(803,945824577984019191734559146012),(804,84121834545201),(805,3547445),(806,140202833862860),(807,11437445230550093021225),(809,62871780364736985262334088),(810,8296213658008639173179419511619590),(812,25389360799403214108672004),(813,279249567927812104),(816,3449113),(818,3514649),(819,3547417),(820,188022595969049),(821,31133566480219647456485417),(822,3350811),(823,3383583),(824,9076622342514455814294),(825,3514655),(826,3547423),(827,3252517),(832,240188175608655739887695306760),(833,163279154626568),(835,3547433),(836,68916741670855888258367620),(837,216060075294796),(838,217707194990636),(839,9445746396616225038496),(840,222105241501740),(841,224854020571180),(844,222657145061452),(846,3416373),(847,9445881522747390468275),(848,140754468700334),(849,2140029502323630850052),(850,1860020734655873062),(852,3449143),(855,3547447),(856,1139540462862188716),(858,9445872496856035664072),(864,3547457),(865,210015244755031),(866,1261048029516038161),(867,12618036865012607426579),(868,30528992813381748808515604),(869,25390246441303524251942918),(873,3449161),(874,3481929),(875,3514697),(876,945824576877196547209141010476),(877,1531274456948449348),(878,1878068121400131634),(879,217709342736460),(880,1265563178176782358),(881,3318109),(882,107605761626495690282967060),(883,9408979012007151444116),(885,3579082725450735730696),(886,1783486482179801134),(888,13134568224770857803817),(890,65287897906426778783719557),(894,572017632124321840),(896,76473819184913246393303190),(898,77379554481080115515695264),(901,9335065928324669931654),(903,1261055727171215367),(904,16912711733),(906,100615582834820),(910,3514721),(911,170430141227058),(914,1878069770868924493),(915,3449189),(916,3481957),(919,1646692),(921,9335065929974743187604),(922,3481959),(924,2941239),(929,1765480330611507246),(930,465527381693864558343302455483131960115204),(931,1892424),(933,1837529677708247086),(934,115767265224433358701256726),(936,9408668240540568223894),(937,3468379745755899019284),(938,119998505593084561550655492),(939,17047142463),(941,4685896376522069377071),(942,9445746397716005191887),(943,3416445),(944,1148541614803321039),(946,1837521980522930254),(947,4462662491399139192998255449546760),(948,1860056472475123774),(950,117112149426308),(955,1013398437112283152),(958,689132662241525788),(959,135802035544212),(960,138553901416550),(962,1396185707164639257),(965,9335025395928627650708),(969,977365238222061640),(970,64987179143083960426365063),(975,139652338819167),(980,69827377684528),(983,12618036868861838114889),(985,139103053717532),(986,1139548160517644341),(987,2892057),(988,3579091739243838603272),(989,828761848849604741),(990,9076653869361651949718),(991,1720444885033271358),(992,1720444885033271351),(993,1540282755446382614),(994,114860497212369227316109380),(995,1720444882952806462),(996,3416421),(997,1265563178176659478),(998,3468379737509561810952),(999,436896997308571656),(1000,1540284404713701401),(1001,9408812373322977894598),(1002,3383639),(1003,3383607),(1004,170975736021012),(1005,572003885611655193),(1006,1720444885033295927),(1007,4686036004055785652309),(1008,4612235513113774637133),(1009,1720444882952634419),(1010,1261055728110739476),(1011,1153061708313116883),(1012,193528878342238),(1013,108210298332287599078989862),(1014,1265563178176757782),(1015,3468379744106631577608),(1017,140754468774075),(1019,1130524467246309524),(1020,77380587570808037050065044),(1023,12544348973408069525524),(1024,9408839395470833500310),(1025,3383679),(1027,7969952822025367224453),(1028,7859258841835083341957),(1029,38387896273771052065603622),(1030,119307279958088),(1031,119302649348120),(1033,119303454654488),(1034,8302025742199402438809),(1035,9445746397715736682656),(1036,31133566511758590756855830),(1037,38387490409365485067534399),(1038,140754603188444),(1039,3579091739247999860758),(1040,4686022494356415168604),(1041,210562987049040),(1042,1544781406935744532),(1043,101715093651496),(1044,2548021),(1045,13134536690778379984932),(1046,3416405),(1048,23689936944),(1049,1873550777609060432),(1050,1040449724912705683),(1051,115465033918161135642271766),(1052,8302007727800893153481),(1053,140754603188460),(1054,8191327264457543041159),(1055,1720444884831944759),(1056,3137857),(1057,140204712927452),(1058,2629943),(1059,8117540287063462060180),(1060,9445746396615218036889),(1061,84122639433780),(1063,140754468831411),(1064,3320765255823988736044),(1065,101167217746067),(1066,117110337872019),(1067,968384434159108228),(1068,990910129817165977),(1069,9408695262688423854230),(1070,101167352160404),(1071,105015844151461),(1073,140754468700365),(1074,140754468577437),(1075,25692699239112873404039188),(1076,1278005),(1077,119307279974472),(1079,30528992889958886600376340),(1081,959367887847833757),(1082,140200551833772),(1083,25703202864),(1084,9335065929974743072916),(1086,3383655),(1087,2941285),(1088,1720444883154198590),(1089,950360688727212182),(1090,9335052421375286984858),(1091,77380587521269540660576461),(1092,74356280539203979342659716),(1093,1531270607113969684),(1094,140204712927445),(1095,139104999973021),(1096,115465033918152339079282710),(1097,7932928714643804045462),(1098,7969952819276588228756),(1099,64987179116064012466552977),(1100,1396185707164614694),(1102,69826371133488),(1103,3449175),(1104,3137879),(1105,21475876912),(1106,122414069795498687861932036),(1107,139103053660317),(1108,3579091732649990471688),(1109,112163609419941),(1110,4686022490505305563183),(1111,38387896242242555199545369),(1112,123709890871453),(1113,3579082725450735714312),(1114,3449129),(1116,1535771458297954312),(1117,13208364209366677250121),(1118,85772108210197),(1119,968391031027835033),(1120,13134536697924198768681),(1121,4686022487209388245054),(1122,69827176439888),(1123,1603340847750471748),(1124,9224480046622017282231),(1125,3514711),(1126,2810167),(1127,3579091739247999762454),(1128,4686035998007800537158),(1129,10920927384338698674214),(1131,828762948898103429),(1132,3579091739247999860806),(1133,1396185707164639270),(1134,1531278304836354068),(1135,9335160511064878760114),(1136,26297162157928486757777430),(1137,12101424440460527869977),(1139,218254266122244),(1141,1261048030589820948),(1142,4685909894469455069254),(1143,1261030437330010129),(1144,12101392913613734617113),(1145,201764276387884),(1146,101167352160420),(1147,3579082725450735730756),(1149,105015575691437),(1150,153940822007828),(1151,32644723813294625893433412),(1152,4686035998008270356542),(1153,11363577184513824161817),(1154,180871340670984),(1156,2287643984011888607240),(1157,9445746396616224669841),(1158,12544222866021097775172),(1159,226501073223688),(1160,3481897),(1161,193520556802127),(1162,3210116313280386637844),(1163,1148541615004688541),(1164,56829324605287432133439569433671221335),(1165,15975263202941212065817),(1166,3394583760612538630164),(1167,1261038134985170951),(1168,2629913),(1169,170427993604121),(1171,9445881522749001547966),(1173,115457101795687044351639596),(1174,1261048029516038149),(1175,1540278906014556182),(1176,176473294159880),(1177,1261037034399662085),(1178,10920927384338228887560),(1179,3579091736498750930966),(1180,9224480046622218576019),(1181,65289410679057909577621637),(1182,436899747228860438),(1183,210015244730455),(1184,9076811516241478590614),(1186,1400667318371532822),(1187,945888953394594157173219557438),(1188,14093884498192760496183),(1189,279253416688271382),(1191,1771072099553237975048),(1192,972895731307806868),(1194,101167217918085),(1195,30239120105480),(1196,571987391796158472),(1197,10920801280799883444249),(1198,12101392913613734584325),(1199,1612349146651058246),(1200,15237506057473788264470),(1202,68010047252095123510665352),(1204,17047216301),(1206,74357239914028594649227462),(1207,972895730301067411),(1208,118209782145156),(1211,9076694401758298259591),(1212,38387490413869084560539692),(1213,37782363340203724858834988),(1215,4685909891720541560854),(1216,2924825),(1217,9445746394417134690464),(1218,77379554476576516559077533),(1219,9076870067985173766183),(1220,9076838540034976899143),(1221,7969822190145161576581),(1222,828761848245624985),(1223,138001058799764),(1224,563003285574426679),(1225,2064437),(1226,140754468946149),(1227,7969952822025031950489),(1228,170430141227046),(1229,1153060609606500526),(1230,8302021240249378193558),(1231,9408852906269715513494),(1236,9408668240540769550486),(1237,8301827554674377588872),(1238,13208332683068834390054),(1239,572024228724490262),(1241,7969952822021810364549),(1242,9445881518899099844780),(1243,1130533264211607716),(1244,3136320334185749331972),(1245,3579051193653321211926),(1246,3394583752915957219336),(1247,609133602681357536392912240786),(1248,126037305911851280644087876),(1249,31131979875570177766735876),(1252,139104060407987),(1253,9261373529272213880982),(1254,1261023840260128773),(1255,13208364209366676987945),(1256,193520556802139),(1257,9445881521099733065823),(1258,15090697706923012333576),(1259,1788082989398564889),(1260,1824027674583752780),(1261,4685896367176019271718),(1262,38386973864499874327928857),(1263,572010485097603134),(1264,1531277205727518788),(1265,1396163717401862163),(1266,1396149973036507155),(1267,1585336894333083677),(1268,1585336894333083733),(1269,1148557008100319422),(1271,12544200348019940556805),(1272,193520556793941),(1273,153937332346899),(1275,1148540514956067020),(1276,1153061709319692478),(1277,3394583749619435642900),(1278,9445746397716005167305),(1279,140754468700347),(1280,1589840494832894014),(1282,1585335794821480533),(1283,13208332681418425950249),(1284,1720444884026662967),(1286,1585335794821341201),(1287,1585320400853245969),(1288,1585335794821480477),(1289,8117540287063797440669),(1290,9335025395928627847325),(1291,9408812373322977894601),(1292,1153061709319676110),(1293,9335025395928628043977),(1294,8117540287063797440645),(1295,69825498578992),(1296,1823973793681547270),(1297,62870636594536924620849285),(1298,14094708658021262041135),(1299,99135643833552435346219033),(1300,62871559003799854209179781),(1302,9076798001593969074199),(1303,1261048030589820950),(1304,3137817),(1305,1724930338490368022),(1306,13023973324872827199510),(1307,1585335794821406800),(1308,21475287088),(1309,564567156693471051243937071261),(1310,990910129817329812),(1311,995415378712182941),(1312,121510330744989),(1313,3579091732646768836616),(1314,1720444884831576111),(1315,981902929958609095),(1316,815243902537891988),(1317,1333088032240345093),(1318,4575283472122610548780),(1319,4575283472122811891761),(1320,968391031363379333),(1321,3800308532600855928854),(1322,13134536697925339521029),(1323,3320778767723590647824),(1324,1639378441399271473),(1325,9076798001594171465878),(1326,1148557009711120606),(1327,4685936895723636596744),(1328,1396146124343336982),(1329,3579091739247865643028),(1331,1612345298225864751),(1332,1261054627659587589),(1333,841829755485587614731245502468),(1334,1639378441399312433),(1335,1603340847884836932),(1336,389298648012074461388361259449365779496964),(1337,14610258205025279508553),(1338,8191327264457543311495),(1339,1513259508011958288),(1340,8523395679932774531204),(1342,210015244501051),(1343,31133160660864922755940356),(1344,1612345298225651719),(1345,990910129817288852),(1346,8117490718327281189009),(1348,14094897809210108289103),(1349,1153061709319676109),(1350,887310293809660038),(1351,13134644785966200946724),(1352,1278077),(1353,9335119979764321132676),(1354,8412665656650008526989),(1355,1040449725718405270),(1356,17114833116),(1357,21475221521),(1358,1771072098453726330888),(1359,8117535783463230546077),(1360,1720480069539807326),(1361,21475229743),(1362,1720444884026376251),(1364,13209309965288424849455),(1365,13134644785966536564809),(1366,170427993702425),(1367,84627943580750642961260569),(1368,84629419441873729664393241),(1369,4612122914323775692825),(1370,170429872791577),(1371,1067478469435760772),(1372,194065480204296),(1373,222105241526313),(1374,17114833069),(1375,1720444885033271343),(1376,11806479206610792710192),(1377,1288081174165659662),(1378,1396172513025081391),(1379,3320765255824324378668),(1380,1612345298024800335),(1381,193520556703823),(1382,1148538315999994054),(1383,12544240884268098854917),(1384,828761849185149081),(1385,334876068736615116461166612390952561721492),(1386,1540298698834763798),(1387,1603411766250586180),(1388,65288783476248604302254213),(1389,65289927250955564112724121),(1391,7969822190145161560199),(1393,193520556761168),(1394,17249050720),(1395,572010484829126678),(1396,12618036868861838041110),(1397,1062190940680720776838831611925),(1398,6936816844380297962602180143947780),(1399,33249260510085932839911446),(1400,828761848916811924),(1402,1013430876867567764),(1403,1153060608667295957),(1404,8449437547608159789189),(1406,3579091739248268337174),(1407,563003285842878486),(1408,9445746397715736633504),(1410,990910679573217413),(1412,12655038445049581330454),(1414,62871559003799854209081360),(1415,9445746397716005183689),(1416,8117540287063193264261),(1419,1031423831812808852),(1420,1153061709118496990),(1421,1153061707440578750),(1422,8523368657784919343254),(1424,1139548160517644445),(1425,9076770979996205965462),(1426,4685909895569302020121),(1427,1873523836016951304),(1428,972894631594926228),(1429,693271812246254257468029861894),(1430,9408879927867479834831),(1431,175926021529617),(1432,9076798002144061571207),(1433,8191327264457945718919),(1434,2547999),(1435,423368604898246681),(1436,77379554490089514531528857),(1437,1396185707164639254),(1438,1139541011276013700),(1439,1261048029516054545),(1440,1950128461331185702),(1441,14314894102872073764880),(1442,1139528917520589001),(1443,9335025395928627650713),(1444,1139528917520195737),(1445,140754468700371),(1446,99517749076116),(1447,1130525566757953671),(1448,3468267139274218094614),(1449,968373436022988947),(1450,77380661308244735987212496),(1451,990910679572709523),(1452,8302007728900203028615),(1453,9076798003793396162695),(1454,1153060609606779089),(1455,4685968444013859700798),(1456,140754603188453),(1457,126459139653673),(1458,193520556802135),(1459,4990042282019735149658621567631494),(1460,9076798003793396162710),(1461,65289410679057909309161607),(1462,68010047175511386971357332),(1464,139103590686940),(1465,1333088032106094600),(1466,1139534415213011140),(1467,1148557009039925461),(1471,65289853509024612403519621),(1472,8523251547150365376678),(1473,125359158239381),(1474,9224412492627606724791),(1475,4686036005155297280085),(1476,1842018980395655174),(1477,15237433991081979469849),(1478,8302034750497363517593),(1479,732949363068065805943653335046),(1481,4612122919274128515094),(1482,31133566520765789206003734),(1484,3800466176181677531144),(1485,3800466176181677662233),(1486,193522570109020),(1487,9408852905718818726041),(1488,13134536697925339783204),(1489,1860056471401291838),(1490,4685909894469320687636),(1491,140754603188429),(1492,9335065929424987136153),(1493,950360688592978068),(1494,101717040627753),(1495,140204712976574),(1496,1531274456680013892),(1497,1585320401322975249),(1500,1130524467044843668),(1501,76473265944737115373019284),(1502,1153060609606721693),(1504,9445872500154368729236),(1505,105181121517887267174752284),(1506,945892588104301574292467490895),(1507,193528878342224),(1508,140754468700333),(1509,9445746397715736240273),(1510,17114833125),(1511,13134545706772720951337),(1512,139103590686877),(1513,12617996332616565071891),(1516,12618036865013211799574),(1517,65289927187903518518485139),(1518,117110270763161),(1520,56494056017969720086927536568496480277),(1521,9408852905719624155286),(1522,9445746397714998100125),(1523,999917878961578119),(1525,1720444884026613847),(1527,1022438075987951764),(1528,153937466564616),(1529,193520556818509),(1530,240187571441019956135555612716),(1531,119311306506264),(1532,59152836562759460663617828604738912300),(1533,15054128484548451450958),(1535,191870819483724),(1536,307037240588872628475169177628),(1537,1144037465621504206),(1545,999917878961954963),(1546,11363649242107862130708),(1547,309517956776577237110430744620),(1548,140204712927389),(1549,67103352950413652806238343),(1552,15717068780757343856017412),(1554,1842018978516606982),(1555,11437373172956055117849),(1556,7969952807730373984409),(1557,7969822190145161552008),(1558,11437445230550093045801),(1559,7748194943148349920961368431214636),(1560,1153061709118496958),(1561,954875284611965077),(1562,15385134050510213890067),(1564,12617996332616565317651),(1565,4686035996358532849689),(1566,65287787225962336325009542),(1568,423386199433322521),(1569,27447959598),(1570,2693503884329522348057),(1571,14610393324560448962604),(1573,423386198426460168),(1574,10920801280799883427865),(1575,12544240880419607224340),(1577,1396149973305188390),(1578,14093884496543895789647),(1579,12544348975607361216585),(1580,12618144960200965808201),(1581,2140043011473245519876),(1582,1333121018059104264),(1583,12987985061900783788040),(1584,1480737233094692327419541605974025),(1585,143617668984422448746939432964),(1586,1787976886391980036),(1587,1585320400853270605),(1589,162181857787948),(1590,30829748429675369062522886),(1591,222109872152620),(1593,1612356293946564646),(1594,1540401503373287479),(1595,14647106637931078631428),(1596,792310944914547797315796959249),(1597,14647097629632178044934),(1599,9335065910730000933012),(1601,100617461899412),(1602,100617461932185),(1604,9408663735840623763606),(1606,9445746396615218012313),(1607,9408695262138332397718),(1608,1783494178157273166),(1609,9445746397714729664665),(1611,12101455965657785245703),(1614,15385039471619370270793),(1617,27112415278),(1618,13245226163519336554518),(1619,1603338098971279396),(1621,153937466564628),(1623,1153061709319733421),(1624,140204712886445),(1625,77075773324008039138902151),(1627,1603411766250340388),(1631,2064413),(1632,15033163863),(1633,572025877991931929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2748102,get4 s2748102 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2748102 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76c47382e70d19 0xbcc09d827f03be 0x3442068c830f1e 0x3a445e80010f0e) (w 0x14c1e1878301b2 0x1e9a06cc14d0f5a 0x18b406c40e98abe 0x4944d740d98562)) (q (w 0x30642ef87ad029b 0x1dec45e84c50c0e 0x5961588053081a 0x320c3c781e10275) (w 0x2d843d6855d0f4e 0x1e1c02980d1081a 0x18b4000816501b2 0x562000c0170562))) (q (q (w 0x27fc111401781ce 0x32ac09287ec80a7 0x317c16c822681b3 0x1f2436a87210dca) (w 0x198c333825f0d3a 0x6fc0ae8a9d0cbe 0x2a2440d413b80d6 0x1dd45f987c70c1e)) (q (w 0x10a20b2c5b30e42 0x32aa0c7c69d0f92 0x18b425e818f0cbe 0x1e1c3d1813b0f42) (w 0x17dc3a3879b0f1a 0x56209dc77b0002 0x77e20a811f0fda 0x7b2113c7cb02b1)))) (q (q (q (w 0x97c42841ed806a 0x4ee2ae813a84af 0x49428c87b702b1 0x9c21f42b189ca) (w 0xbce55d831a804f 0x6821e1c4670bc9 0x2b52087c08d021e 0x5921e9c93f09ee)) (q (w 0x59627184470826 0x158409d44298f5a 0x12d426383908277 0x177c49f87ac898f) (w 0x1e6c25e86071086 0x2e8c32e45678002 0xc0c27b8cab01b2 0xb6c173869081b3))) (q (q (w 0x286c2e385208bcb 0x17345c045218afa 0xd0c2c482f10ab6 0x111c22588370f8e) (w 0x183e2ed87d51006 0x2462367c0fd0011 0x17142e485df0c2a 0x177c3ea88031542)) (q (w 0x1f5440183d28c2b 0x1be619a83908dcb 0x4945f8860f0cb9 0x1cc60fa86a08e13) (w 0x157c3cb806b0e11 0x1e1c384c6a103ea 0xb2c27b84bd0f1e 0x43cd85610f42))))) (q (q (q (q (w 0x1e1c26587088e6f 0x1584165878f0f06 0x1cdc271813b01be 0x1bb2165c0010f36) (w 0x112c41b87550782 0x1641a587cc8ddb 0xb2e57282ca8697 0x2fac44083010e89)) (q (w 0x1c261ee8aed0826 0x1ac20581250fdd 0x110423a87970872 0xd4a39bc4cb0a1a) (w 0x199c1e0815b00ae 0x200c214844b106e 0xd4e271860d0faa 0x1ba43868a771785))) (q (q (w 0x145428c80570c5e 0x197438b815b11de 0x138c00085f706a6 0x1e1c39b8369024a) (w 0x37c068854f0f06 0x158427180d501c6 0xd4e271870880af 0x416580570f35)) (q (w 0x4a41a540578276 0x15e02b878c8597 0x20dc22382490f8d 0x232c1e9434b8dda) (w 0x2cec35787750d5a 0x15e02b878d0256 0x1c7462f83530a31 0xd2a1a9c4e30dae)))) (q (q (q (w 0x243c1a5c7d51006 0x1ba620e86f88853 0x1bb62f686271779 0x37c02b87ad0f06) (w 0x1e34000879b0276 0x9401080b480af 0x104c22340df867a 0x3c2276c4ed0277)) (q (w 0x1d52078c62f0cae 0x30e2317c8e7026a 0x279c5394657882a 0x1dea384cbf30a32) (w 0x2624222405780ae 0x156c1eb80508e1b 0x1c3430b43d786c6 0xff41c8470d8f8e))) (q (q (w 0x212429983c90d6a 0xf263168469097a 0x181a35ac6930e95 0xa8239bc2e30f66) (w 0x17042e1880903ae 0x1d162f687368b83 0x1d2e3eb87d518e9 0x92c2c982e711e5)) (q (w 0x273c0d381ab02f6 0x1aac35687350ce6 0xbec09b81e11332 0x156c129831082f7) (w 0x2da129c5cd050e 0x1e5c1f387790b56 0x18940eb855f003e 0x1dea188c3db0542)))))) (q (q (q (q (q (w 0xc44068884b0fca 0x2c641ea83cd04a6 0x5ec3d385d3175e 0x166c24687a30a26) (w 0x20ec54c8995076a 0x1d2c32e87171432 0x1e0c27280010f0e 0x2af42f6860d042a)) (q (w 0x5ee3c684830f1e 0x94e3bc80670f2d 0xc4614080c1166d 0x23ea289c69b1829) (w 0x24141bb4593843a 0xab42db82d286ef 0xc5c2dd82d391c2 0x1a6e39c89ce862f))) (q (q (w 0x15b421e831d0de1 0x34457b86070b8e 0x63e3e484bd031e 0x2fc23a7c4fd1631) (w 0x1dae3cb875980d6 0x1e663eb86370f4d 0x2da3d8c10b1781 0xc9c2a147b38146)) (q (w 0x9fc35147b78382 0xc5e09583168f97 0x156a3f6c1e10692 0x7de2d081f706c6) (w 0x2fc21b1c0c90229 0x2dda2d0cb8b0cba 0xc4c6554297852e 0x140c1b6431385f6)))) (q (q (q (w 0x1fbe27b8c4a86db 0x1fc61f183dd0711 0x17923fac6991575 0x1a645e480530472) (w 0x2fcc1ee848d0926 0x146a029c5190a2a 0xc6a3fdc3e30942 0xbe617c87fd84be)) (q (w 0x1a45b948058bca 0x293c10948118376 0x704031854706f2 0x1a641908c970c76) (w 0x190c3a688909037 0x2d92321c309026e 0x20be3a5874d8e2e 0x88a3fec3010ff9))) (q (q (w 0x4bc317483784de 0x2a540d0462f8eaa 0x2ffc25647559476 0x212602f89cc9087) (w 0x1462425c05f1265 0x213640187d5178a 0x31da185c30b0c2d 0x9143a148618262)) (q (w 0x1a2e45d89ad0d16 0x1d0e07180d50c79 0x21b63ea88031121 0x1eba438c34911e1) (w 0x1f5449f84f70b66 0x12f4290487b9006 0x6cc295452188ce 0x226e51085e49123))))) (q (q (q (q (w 0x22de27b8137010d 0x4a609483510895 0x101246ac41517a5 0x24b431d44058362) (w 0x120c3c748e19442 0x9b431c869491cb 0x3ae11c80ea8d2b 0x2c9a3f7c06b0fdd)) (q (w 0x6fc0c7826b00d2 0x63e31687a30ef2 0x1b620bdc29102f5 0x2c2456a48e987ba) (w 0x22be271812b115e 0x55e03481570a31 0x1cda478c4e30c85 0x10f230ac7170c2a))) (q (q (w 0x1cdc05385c701be 0x6b42d7857d0722 0x30043bc847904de 0x14541ed83dd07ce) (w 0x166430a851917e6 0x132c08287310d42 0x42fb82e30f06 0x1e34478878f09c6)) (q (w 0x1d143d6879700ae 0x20fa06fc78d0ad6 0x14c38b88030386 0x220440d405389c6) (w 0x200c3698131100a 0x28d436086870f92 0x1c8438c87170e36 0x12342638515076a)))) (q (q (q (w 0x1e0c2fb82fd00a6 0x10a2029c4e3042a 0x36609280d901ba 0x197433387d502c9) (w 0x1ac06c40dd82b6 0x14c3c78bdd0ef6 0x153c0bd87ad09c6 0x8543c187870f46)) (q (w 0x1e843cb856b01be 0x30543db80f080a7 0x16d42d8864b0f92 0x1c8438c8135025e) (w 0x3665718ae7118a 0xe440fc807107ad 0x2fbc20f841d0012 0x1c54048833d087a))) (q (q (w 0x1de40d6810f0342 0x1e8c3cb80d907ce 0x4140c585db02a6 0x9ac1f3815681bf) (w 0x7b41708c6a81e3 0xc6c10988d305ee 0x1b043fe8687037e 0x36617180d8821f)) (q (w 0x4be49585e70db1 0x43c40187fd04ca 0x43e39087170d82 0x43c28a848d01bd) (w 0x54c06c83dd07c6 0x138c2a782a50002 0xa4402b87970f46 0x190c3c740d990d2))))))) (q (q (q (q (q (q (w 0x138c3c3856b01b2 0x1ac09280dc81b3 0x10fa06fc1ad0ef6 0x6ec18e8a4902ce) (w 0xf9c03480f10156 0xeac3aa80df0ef2 0x15ac2a784cb0222 0x37e27187970f0e)) (q (w 0x1b0440187fd025d 0x1c5c190834501e3 0x146405588a90e42 0x3c438b410f89c6) (w 0x1ff42f240f18e42 0x1adc3ea862e825f 0x1c244f38699025e 0x43c1ee83e301e2))) (q (q (w 0x1e1c27181c1037a 0x97c47441318f46 0x31743fd851913ce 0x200c45a871d0426) (w 0x4d635b86bb0d7e 0x3c44f38699025d 0x138c08783dd07c6 0x4c409a80f185ce)) (q (w 0x43e27187870f46 0x2c22098c3030f59 0xb6c346865710c2 0x1ff4173812f0c76) (w 0x2184384412f89c6 0x1adc35f834b0e3a 0x16c5ee878f025e 0x1e1c2a7810f00c6)))) (q (q (q (w 0xd4a087c7ad09c6 0x4d43ea88030382 0x1ac27186b70d7e 0x1ac06e811f01e2) (w 0x37c3c1810f0ef6 0x1e8c3cb856b0a9e 0x3643c687ad0f0e 0x1e8402986270f5a)) (q (w 0x36645b86b680a7 0x6cc3d8818f0f19 0x159a06ec7870792 0x1e1c3b5865d1006) (w 0x14c3cb80dd0ef6 0x37e27b864281bb 0x14e029862d01b9 0x14ba06ec485099d))) (q (q (w 0x16ec43740f18362 0x43e0df83230d92 0x318a08fc3030c2d 0x794405412f83b6) (w 0x12c45ae4135860e 0x55e25885290bde 0xe2408d81210c79 0x13e02782be82cb)) (q (w 0x29ba0bdc357089d 0x11840bd418f8646 0x15b4463417b89fe 0x20b43e4860b085e) (w 0x118427f83ec8387 0x113c2e5855a83db 0x13fc1f942bf8bb2 0xc8627d8156860f))))) (q (q (q (q (w 0x2ae21a5c5bf1395 0x121c285435380d6 0x10ca1f6c45108aa 0x199c072815d0022) (w 0xfce38c882d0e42 0x10a60ad800d02b1 0x11e60f38351062d 0xd45618b351331)) (q (w 0xb7434640358062 0x2f2267c2e9090f 0x29aa285c40704e6 0x2b3c0ac815d0066) (w 0x159e24883888ab7 0x10b401980111371 0x15ae0ac815d0866 0x2bd2131c26314ad))) (q (q (w 0x514067457d8222 0x113a2ccc423051a 0xa722e5c5c30b9e 0x185614882eb0efa) (w 0x112a317c3e71151 0x190e3ea896113a6 0x2aac5ec847d0d15 0xee43e487d510fa)) (q (w 0x56c1bb865f0cba 0xdde1a485370f9a 0x195e08785b7189d 0x1cc6564834706e5) (w 0xd9a39bc0db18f5 0x12ec38243c7878e 0xc161828aa48e0b 0x10fa32bc0e70cad)))) (q (q (q (w 0x12bc2964745897e 0x12fc2be475589f6 0x1ec6174809c8afb 0x279415580590f95) (w 0x1984354815b0852 0x35c072863a8d53 0x1d1623487448f97 0x2cc2405c4ff1661)) (q (w 0x27418d481b89f6 0x4fc65948619576 0x4fe09f800890df 0x1962319c0d50c65) (w 0x2aa245bc9e3184e 0x10ea121c5370486 0x10aa455cb291156 0x20ae41687c91056))) (q (q (w 0x146a109c6830425 0x9a341c3e3093e 0xf2c05940278056 0xd2416940b3817a) (w 0xf7449b42d383c2 0xd7c4b643cb89c2 0x12ec34748c78bb2 0x324066819a8d1f)) (q (w 0x23a62428188819b 0x146c28a83b907d1 0x8c6118851087d3 0x2da23cfc79f0a29) (w 0x12dc21c48f189f6 0x1d16082874491e7 0x23e620f80ff0871 0x5d421c80210ed9)))))) (q (q (q (q (q (w 0x6bc25f874515be 0x214455d8aa28e8b 0x27c41f183dd0d32 0x1c8416e82e90a36) (w 0x126c33286670d7e 0x17f417485748edb 0xf7436f8c570bc6 0x20b439e849b07c6)) (q (w 0x98418d45758ebe 0x1c8436082e90bc7 0xb7455d85750a36 0x27c43f845758936) (w 0x18f42ba87190a36 0x29a451781210c76 0x126c3b689d713e6 0xd4e1a985188aeb))) (q (q (w 0x1234251877d0871 0x130c04a44a3884e 0x7b40b18456812b 0x1d8c393818e8edb) (w 0x1d8e3608b2e8e4f 0x1ea23bec1b31215 0x2e2c3a647a984d6 0x1cae38e872a8e9b)) (q (w 0x1fae357814f0fd5 0x4e234dc69b0c6d 0x9fc09741398936 0x1dd43f58770825f) (w 0x20b462b47eb8c22 0x33e14780ce8fe3 0xa3e5668b5b06cd 0xd9e030805911cd)))) (q (q (q (w 0x113e20d845f089d 0x23ee1a683470649 0x47a482c7e70fa5 0x13ac28c411f89d6) (w 0x242e5238450920f 0x29721c6c38b0719 0x243e2cd85070baa 0xd52486c31f1219)) (q (w 0xd561b98379006e 0x249607289b90855 0x106623e80c30831 0xaea23ec3651639) (w 0x24a62ee828d028a 0x162c3d78c650dbd 0x4244d9492b89c6 0x24ce26f8850925b))) (q (q (w 0x32e21b80cb0915 0x2b2a4a1c6271515 0xbf4597494d87ba 0x2ec0d6809892a7) (w 0x40404a4961816e 0xeb419d4095835e 0x38c31943ad804a 0x2136271884c8c67)) (q (w 0xc9c2098a811255 0x2aac2a187af0896 0x1dc43e4889f029e 0xd2429b84e30ede) (w 0xc9c4ae45438aaa 0x2aac01d84131256 0x26b43d788bb0896 0x1f2427183490a86))))) (q (q (q (q (w 0x53c369889f0ede 0x203a01dc5370ee2 0x138c3b9871d140a 0x1cec2b9403b8076) (w 0x48447343278c72 0x12fc1e1444b8236 0x108446f43c38362 0x15ce0e882a08a87)) (q (w 0x228a39dc8770c21 0x43ce47af9262 0x1c3c47348778f36 0x102407848499092) (w 0x22ee0d8839e81e3 0x145428c849117e9 0x249421948df97e6 0x24ae25d8390924b))) (q (q (w 0x25141574931895e 0x11ba4a2c40d0256 0x13140e6446f835a 0x20e62338838839b) (w 0x241240dc4211035 0x9ec11e49058a0e 0xf2e1a283ca847b 0xdba415c3231055)) (q (w 0xe5c600436f84d6 0x1d36272874c872f 0x9a24aecb2315a5 0x39c0e1426384c6) (w 0x258e07e884684d3 0x1d3e31585f30e9d 0x259e2eb88751369 0x319a4b5c3f107b1)))) (q (q (q (w 0x309408e496d87c6 0x275403080590c7a 0x25c2c083b2823b 0xb3c16682aa812f) (w 0xb3e2598b38859b 0x2cc21d9c2fd0fd5 0x2bda31ec5d50a02 0x3f45ab47eb8c5a)) (q (w 0x2aec3d8831a92e7 0x1d7627f875c8f63 0x14c24bac2690cbd 0x2f621d2c52d074a) (w 0x313a412c40d104a 0x1ac2d0497d881a 0x38c11e45a185f6 0x2444353869d182a))) (q (q (w 0x262615686ab0e6a 0x43c37d85b91235 0x195e07381bf0cae 0x2c4215ec2bd10cd) (w 0x1c844264867897e 0x142a48dc65d0cce 0x9ac32d450b811e 0x268e33389d69343)) (q (w 0x205620e84af1029 0xa1408380f71111 0x103c2088324934b 0x2daa4d3c433085a) (w 0x224a4d7c14108ca 0x132c54f4893850a 0x125425283ea9363 0x1ee603587b89367)))))))) (q (q (q (q (q (q (q (w 0x8d611a83b10b0d 0x178a1d8c62b13f9 0x275c13045e393ae 0x26d62718c3a84c3) (w 0x1f5c3ea892f0555 0x21c618e8870925f 0x1a4241bc273106d 0x13ac46149b98f96)) (q (w 0x15bc4bc49c58606 0xd740418c3c938f 0x210642087fc9397 0x1adc35f871d1099) (w 0x16ec6528a06909b 0x2ec2169c2d30b72 0x1c644b649cd8936 0x274e08e8388939f))) (q (q (w 0xd161ee83451151 0x23da4e7c725139d 0x236247bc3dd068e 0x1a2a209c4db0826) (w 0x2e3246cc7030e6a 0x278e1af89d589fe 0x17d611185f51709 0x30924f6c25f0d19)) (q (w 0xd9c0ae815b0242 0x27d64f983890dbe 0x27d2501c3dd0a31 0x27d64f8896d129a) (w 0x295a37ac1010de9 0x28b42ac4a0b8732 0x16ec20585b7055a 0x12e1e8804a855b)))) (q (q (q (w 0xe421e8c503102d 0x1d522acc81b1016 0x13941a9475588b6 0x202e316888686a7) (w 0x11f240bc50713ed 0x263c3c6447d8282 0x4be140812e9037 0x4e2140c1e11311)) (q (w 0xf4351488789c6 0x230c17682df0492 0x2e1c40f80db01da 0x138c44388ed0bc2) (w 0x230a124c49b081a 0xb7e271881f0b66 0x215a140c27b0501 0xbb62f98505084a))) (q (q (w 0x10962ea850516d1 0x42c423c4bb108d 0x7c1c048c388da 0x156e489855a91db) (w 0x30d2489ca8d12a1 0x14044b3427d84fa 0x25bc4788a469313 0x25be2ee8461028a)) (q (w 0x22423c467108d 0x2fcc421401d803a 0x27de3fe8ca2931f 0x212250cc40d1985) (w 0xd7c4824a1b91aa 0xffc299459f8b3e 0x197c24681c287ff 0x1a4a0e1c15d137a))))) (q (q (q (q (w 0x643c64a2185d2 0xd4e09283528033 0x43e08785b70579 0x66a15ec82b1065) (w 0x6fc087483391d2 0x2904582410f8646 0xba434c886091d3 0x66a430c2dd12da)) (q (w 0x3fc15040dd81ba 0x6fc364419b8512 0x1bd427946c984f6 0x136c09d4a2b82da) (w 0x145c17d88308277 0x23a647486889063 0x20b44bf8be10ffd 0x10344a4876f05ca))) (q (q (w 0x200c3e047ff8936 0xaac09782ae92ff 0x28b62a08bf8825f 0x1e32422c845165d) (w 0x107447949139226 0x28be24d89c091e7 0x2eaa51dcabb1295 0x9e50e8113004e)) (q (w 0x2d7a1ffc1b107fd 0x29a43514a1d87ba 0xb743fe89e5123e 0xbf436086af0cce) (w 0x136c2498afc8d47 0x2806500851489b7 0x2d7a2adc49d0ab5 0x28d44834a498b1e)))) (q (q (q (w 0x241e09184eb0612 0x20a63c288291829 0x29763ba86af0f09 0x1b1246dcc6d11b5) (w 0x1352532c0e70cbe 0xe2c2948531035e 0x12fc4b944d5871e 0xffe26183fe92e7)) (q (w 0x10da534c4cb1621 0x30a43c646f98df2 0x282652e8a0894d7 0x258a52ec1051129) (w 0x1e324b1c4c908ba 0x79c4dc495592aa 0x15f43c649b983ca 0x446088878c8afb))) (q (q (w 0x248a405c3fd1015 0x29be17d89fb1372 0x280a209c4910825 0x40c3c64a7389c2) (w 0xba43eb8a6e8207 0x29ba53bc2dd0cba 0x27d439086af05d2 0x29be24d82dd14ee)) (q (w 0xa3e1c78505051d 0x2432144c2890f19 0x73c3c64a77905a 0x71e0e3878c839f) (w 0x1e3214dc29b0f19 0x1eec3c6429f853e 0x1ef63de878c8f77 0x1e3214ec29d0f19)))))) (q (q (q (q (q (w 0xa843c6410b8216 0xa8e151878c8543 0x1e3208ac2910229 0x3ec3c6410d821a) (w 0x3de07b878c81f7 0x1e3207fc0ff0f19 0x44c3c64107820e 0xa6614c878c8227)) (q (w 0x1e32163c2c70f19 0xb0c3c641cb8396 0xa16142878c8587 0x1e32143c2870f19) (w 0x7543c641d183a2 0x217642e878c83ab 0x1e3247ac8f50f19 0x265c3c648d791ae))) (q (q (w 0x22fe45f878c932f 0x1e324d4c9a90f19 0x27043c64a15942a 0x29ee54f878c9383) (w 0x1e32045c08b0f19 0x2c5c3c6487390e6 0x2a1e5a9878c9503 0x1e32544caf90f19)) (q (w 0x18fc3c64a8b9752 0x2946528878c8c7f 0x1e32404c8090f19 0x2f6c3c6485990b2) (w 0x2a5656c878c951b 0x1e3210ac2150f19 0x168c3c646718ce2 0x1c06380878c8b47)))) (q (q (q (w 0x1e3254ecc850f19 0x32243c64a9f98fe 0x1a7e34f878c9543 0x1e323bfc77f0f19) (w 0xeac3c6498d931a 0x2a8e578878c8757 0x1e32429c8530f19 0x17043c64aa59906)) (q (w 0x2a9e5a6878c8b83 0x15a30ac6150f19 0xa441b140578522 0xd8e47c878c8523) (w 0x1e32437c86f0f19 0x15cc3c6485590aa 0x205640a878c8ae7 0x1e32449c8930f19))) (q (q (w 0x26943c648f99362 0x66e0cd878c934b 0x1e32461c8c30f19 0x28bc3c649b195a2) (w 0x9e013878c945f 0xcb23c6ca130f19 0x240a196c32b1116 0x44007842f0b76)) (q (w 0x46231828e801f 0xa82016c1010059 0xa1c15041018376 0x61e2428186850f) (w 0x22c44c283f70a65 0x1be20f6c1ed08c2 0x281a1fbc45b0836 0xe6e3c781e10736))))) (q (q (q (q (w 0x1e5a217c4690e89 0xb74510448591d6 0x1b3e58886ce8df3 0x1d1627e84b31175) (w 0x154c25e890f10ed 0x106c22e8a169117 0x1ef616187bc91d7 0x1aec3ea86611435)) (q (w 0x2fcc36c49038d6e 0x246c401872113ce 0x1ff4173865d0cce 0x34e06981de930b) (w 0x28443d584ab0a29 0x199c4c287210f5a 0x77e06989031092 0x200c3ea811907a5))) (q (q (w 0x2d144b1871087a7 0x240e230836312de 0x2c1241cc41b1071 0x8bc004841b08c2) (w 0x240e48184610836 0x106c23088c70f4d 0x115c065839092c7 0x11842df8b050522)) (q (w 0xa6a065c8390836 0xb242d680b70462 0x170c2288569008e 0x11842ac835d17ce) (w 0x291c22a42318806 0x11842ac814911e2 0x115c4ce83908523 0x6d22acc35d08c2)))) (q (q (q (w 0x100c4fe852b0462 0x106c21b88391206 0x242ac844d08c2 0x11841488b05022a) (w 0x45641c89030836 0xe4427d80cb16d1 0x1c1b180c908ae 0x32e08a883908c2)) (q (w 0x3e400481410ab1 0xe4207cc8390666 0x65c2d2848b12d6 0x11c20189fd0a56) (w 0x11841ae8559089a 0x3e406588390836 0x118458880090b7e 0xa4407c80cb01fa))) (q (q (w 0x106c07c80cb01fa 0x118421c88391206 0x92c0be40cb8836 0x10645a881ab0c32) (w 0xc242f085710ade 0x1f24080854481f3 0x178407c86dc81fb 0x4062f08c2e81f3)) (q (w 0x1dd43ec80f904fe 0x110435686af0ce6 0x14dc22b8119076a 0x3e62b785710612) (w 0x5f442884f10901 0x18c42dd827f03ca 0x15c42b780f90556 0x172c1da842701fa))))))) (q (q (q (q (q (q (w 0x46421d831d0e22 0x123452384ff0836 0x1e0c09e877b08c2 0xcc43d18537097e) (w 0xc2425e87ab0192 0x1e3c47587ad08ae 0x12ec4b784af0722 0x15a43c340c98196)) (q (w 0x324353863701f3 0x115c184813d0ef6 0xe443c788eb0f5a 0x32c25d896f095e) (w 0x231c25f84bd0f02 0x12ec257839108c2 0x72064c41b0196 0x7621a838117ce))) (q (q (w 0x1e2414082c90539 0x1a6a07ec7910f4a 0x1e3c3d187870612 0x742b4877b01fa) (w 0x23ac20180c90196 0x13fc22b81190ac6 0x17742e1846106ae 0x3f64b1841b02f6)) (q (w 0x106c00e88070011 0x11c0a4401d86ae 0x32407e858912d6 0x17741ab84ff08ae) (w 0x7207ec41b02f6 0x118427f80fd1666 0x24c420180c90196 0x1304523401d8196)))) (q (q (q (w 0x16e450340c98962 0xa8a065c87d0552 0x187207ec107058e 0x4562ea85f30a0a) (w 0x52609b84e51729 0x1fac2d48b3d16e9 0x2fcc36f417b803a 0x65e00087aa82fb)) (q (w 0x172c2288163053d 0x8c641981a082c7 0x92e4c185530a65 0xc8c3e48a8f1055) (w 0xefc4f882568503 0x1ae436887190636 0x11940a0816c84af 0xb3410d429180ee))) (q (q (w 0x1a62155c6af1676 0x146c28a83e309be 0xb3639a8c728593 0x2aea184c1e10765) (w 0x5411e43318592 0x5613d8c15179e 0xa7211ec2cd0d55 0x40c0ba42cd8512)) (q (w 0xece20e83908667 0x1e9a026c04d009d 0x10660f0804f8aba 0x10760f082fb1295) (w 0x1ad221ac62b1635 0x73c1504439848a 0x10ee2758a7c839f 0x1b12226c4c91509))))) (q (q (q (q (w 0x5040b5448181ce 0x118c448448b80e2 0x13c427c83888963 0x291411d8c728977) (w 0x13263168b0e8477 0x65a131c2631581 0xea406e455985d6 0x15aa06ec4d3075a)) (q (w 0x65a1cac433072a 0x32c411144d38ffe 0x45444281850b3a 0x61625c84210a0a) (w 0x2412210c6f90975 0xcb225dca470b36 0x2b5c304432d81da 0x182a2b4c5df0b62))) (q (q (w 0x1304431456b8c5a 0x1e5c574879c8983 0xf261e488768b4b 0x18122d4c4fb0721) (w 0x88a302c9951526 0x18661c5801b014e 0x1e7444680df0f59 0x32dc304463190ee)) (q (w 0x1b160858aa48d37 0x1c46040808300a5 0x1e741fa83d5016e 0x6cc26888170a12) (w 0x42c1504509835a 0x1e0643b82e30d3e 0x1a7c55385c100a5 0x2dfa2e0c10b0c3a)))) (q (q (q (w 0x3f4151805302ce 0x14241e680990046 0x132c3ce859b0b82 0x243c43b810b07ea) (w 0x17fc30082e30b56 0x1e0c2bf8579075e 0x59e48788770996 0xf5404c80230f01)) (q (w 0x59c2d5801b017a 0xebc30083f50e22 0x1e0c3ce857f0af2 0x6e48788770996) (w 0x72c0b6846b00a5 0x14a00fc109003e 0xa8407e85cf1012 0x6e40a882e3003e))) (q (q (w 0x4243c1879d054a 0x211438f401f90ee 0xa841518279104e 0x1e9a011c2e305f6) (w 0x24467834903ee 0x2a8c42a85cd101a 0xb1c3bf829d14d6 0xb8c085802303ae)) (q (w 0x6e400f84e5026e 0x132c3c1801b0ef2 0x243c3ce88770002 0x1e842bf8579091a) (w 0xb542a140019116 0x175458c82590a72 0xe4443b84d113d6 0x222c00088a7098e)))))) (q (q (q (q (q (w 0x15e41d785ff0c02 0x21ac41e4001854a 0x6e0a084410f2e 0x7e425863b13ed) (w 0x24ca011c4610809 0x2682029c8df129a 0xdc07740fd80d2 0x361bc8373001a)) (q (w 0xde3d5849b0f35 0x1f1206ec0dd0341 0xc1a077c82d0ebe 0x78c00f410988c6) (w 0x59e36086670d0e 0xfe02d803f06e9 0x27e27c809f0351 0x184a0fbc6750ee9))) (q (q (w 0xfe41c042599466 0xc1e2e7829c85ab 0x11944d78a8d0011 0xb3607b82cc86e7) (w 0x221bac1430ce1 0x11521bcc13d0282 0x5040b88045060e 0xebe1f38830860f)) (q (w 0x19243bc84d90f2e 0x1e3c0388be700ee 0xf362ea83070586 0x1e3c413826b075d) (w 0x189c30243af8586 0x1de40d68782880b 0xebe1d7845585d6 0x87c0c4819f1521)))) (q (q (q (w 0xe0431281d70752 0xebc3cb83f90ac6 0x1c22884d9102e 0xc1c16384250006) (w 0x5041e6816d0baa 0x4b416e8a3a8313 0xb0434c842b064a 0xebc17d84e909be)) (q (w 0x1e5c3d3839303c2 0xd8442b83650722 0x10143d581890686 0x1c2e3840b0542) (w 0xb1c212802f0006 0xc1c161878f104e 0x5041e6816d0baa 0x6b459787788313))) (q (q (w 0xbac39087830d82 0x441d419f940a 0x63d586271532 0x6220cfc2fb033d) (w 0x13640cf41898b9e 0x5b400081891002 0x1e3c4138141079a 0x1e742ea83070586)) (q (w 0x2ca440b88008313 0x16e435242c18836 0xbec106839b0cfa 0x1de40dd826b00d2) (w 0x1e9c0d982a103c2 0x6c60d85cf0686 0x140431e899f14f2 0x1e3c41381410006))))) (q (q (q (q (w 0x6e2ea83070586 0x1e840c4849b0001 0x1e3c160879b0036 0x17540a083070586) (w 0x10043bc401b8f3a 0x28e4597825d0c92 0xbac39087830d82 0xbec000819f140a)) (q (w 0x624552878e8313 0x1c620c4c81709b2 0x424d8a051056 0xa8c3d1878f0376) (w 0x1e1c4138a8110de 0x20aa0c4c4d90312 0x2a0415187a30376 0x18a4531419f858e))) (q (q (w 0xbac15682af041e 0x1e9c3c781e105f6 0x20ac3d1855d154a 0x126c2ea802f02a6) (w 0x1c8434386af0e32 0xab6502871710fa 0x4b431d8a4b13dd 0x28e455d8205055e)) (q (w 0xa8c161878f05f6 0x67c3c382ad0376 0x1abc343882d05ba 0x281439087190d82) (w 0x2392156c02f0936 0x1152000c7ab0002 0x1e1a160c49b1766 0x1c64357819f0c9e)))) (q (q (q (w 0x1e9c0b582c10e42 0x173c22c8365008a 0x126c0a0829d04f2 0x1c7435b8860808b) (w 0x82a0cfc6ad0fae 0x4b447380630026 0x76c1c24063855e 0x2aec35d88b500c6)) (q (w 0x25b416488610dbe 0x20b44d3819f05f6 0x18e24d82dd005e 0x243418f80c30019) (w 0x2aec17586990732 0x1c6c36086d31472 0x269c16e80630e42 0x126c017882d0ebe))) (q (q (w 0xb741988a38801b 0x209c00686b90e32 0x13a426f82fb008a 0x2a943c78153055a) (w 0x624000849b0baa 0x118c3d0845f0f36 0x63ce801b10d6 0x1e1a006c9cd032d)) (q (w 0x414217401b80ea 0x18e2bd85ae808b 0x1d60a182c31351 0x219a061c7fd1885) (w 0x334118418988ce 0x25ca066c21f011e 0x15fc2b5419f88ce 0x18b4260420b898a))))))))) (q (q (q (q (q (q (q (q (w 0xab63158b548463 0x65a134c32304d1 0x6b437a42c191a2 0xb264438196858f) (w 0xa3a183c4670e09 0x1e4016428f8baa 0xc96262856a805b 0x65a198ca05032d)) (q (w 0xb0c4d241398272 0xd96315898886c3 0x1852008c5d50021 0x163409a438585ca) (w 0xe4e23289ca826b 0x8ea1a2c4e10689 0x138c575423b8482 0xea624d89b28737))) (q (q (w 0x28aa124c249032d 0x39400743af835a 0x63c2fc8292801f 0x1e1c08b85371032) (w 0x1c0c39a86d5040e 0x1bfc3e48ca7104a 0xc8c0cb840d17b2 0x81e1388786822f)) (q (w 0x1e1a0e3c1c70f0d 0x15843c342718aca 0x9d613a87868527 0x1e1a040c0810f0d) (w 0x1f43c34085810a 0x72e0e5878680fb 0x1e1a162c2c50f0d 0x7bc3c3417982f2)))) (q (q (q (w 0x7ce0f9878683df 0x1e1a0e4c1c90f0d 0x80c10041f183e2 0x7f610181fc8403) (w 0x7fa0fdc20303f5 0x80c0eb41ff8406 0x226101808883af 0x156a101c20304ed)) (q (w 0x12444e8427781c2 0x2e82202c6df079b 0x10ae29b89ad10fe 0x134a02dc05b18b5) (w 0x6c44d5442f85d6 0x1166233896488ab 0x73e2e4810d039d 0x1d92235c4eb1649))) (q (q (w 0x130628d851909ce 0x189c1ee88c50f59 0x15b430587ab149a 0x126417087ab0b62) (w 0x278446086f1091a 0x20b43e4882b05ca 0x13460df83230f42 0xc8c12b894d158d)) (q (w 0x16c46942578e32 0x123c12b405b926a 0x95a269c2d905c2 0x1bc212bc2d905c2) (w 0x1b6c37b87290aee 0xb9419184d304ae 0x43c39b873d05c2 0xe0c1f1835484af))))) (q (q (q (q (w 0xc8c5c486cd04ae 0x19fc02d89c30da2 0x3b406d82d905c2 0xb6402d803f021e) (w 0x43c07680db0646 0xfe26886d10cfe 0x11043cb886b1215 0x2b6a02dc38f0716)) (q (w 0x5c407a835d03e2 0xb1404284650286 0x3b627f85a881b7 0x11743c5822f0d9d) (w 0x29c207ac41b0996 0x27a400b81210236 0x1e3c07a879b065a 0x20b438e88a30f0a))) (q (q (w 0x1abc33386750c96 0x1dd43b787730d82 0xb6417287ab0606 0x43e171878305c2) (w 0x312a12bc62710c9 0x10405c432d89b2 0x4fc0b94041817a 0x60400440b99856)) (q (w 0x4fe0fa81f90446 0xaec17885cd0e19 0x7cc3078119056a 0x7e640187d50bb6) (w 0x2c4200dc01b0011 0x12dc17643559482 0xbb64758355159a 0x24a442d830f03fd)))) (q (q (q (w 0x1dc0048835051a 0x50c0b8807f010a 0x33e0c080ce80ff 0x22fa0b8c33912a1) (w 0x72c15141ff8672 0x1f40ba430f820e 0xad40f7822282eb 0xa2e3a888750516)) (q (w 0x99455d809d18a5 0xce63638366813b 0x16ba1aec4e30251 0xd9e2c08237074e) (w 0x2a21c7c3611549 0x2f2c59982bf04aa 0x13fc1af896b08c6 0xe9e5e489668153))) (q (q (w 0x135225bc7c9031d 0x18f45b344d187e2 0x80a269c5d50a02 0x116c2cf420384a2) (w 0x1356234877c84a3 0x16140e98337136d 0x166c0318b6283a7 0x1f9c5f1406387e2)) (q (w 0x12bc27e852e866f 0xfc61f88390895f 0x137e1fe85810b5d 0xe42270c68f0721) (w 0x1d5427044fd9306 0x2c02270c45b1306 0xc1e183864d08ce 0x7240478207046d)))))) (q (q (q (q (q (w 0x81e0e388f48393 0x224a11bc0f710b9 0x51e0bc81f1028e 0x372103c179040d) (w 0xc741d6843301a2 0xe4206ec49b105a 0x187c2a945099016 0xe941c8452f903a)) (q (w 0x118c00884d1035e 0x14ba1d2c5010c56 0xe42297c5d50c56 0x243c0c2855b90ca) (w 0x2a6c34841858c4e 0x1bc54d868c8ac3 0x3c4f981210896 0x141425c83a6801f))) (q (q (w 0x189c48782570722 0xb8416c800e84af 0x2e649d80b8801f 0x2e7a0e4c5830391) (w 0xe421c7c5d5071e 0x118426184b30976 0xe9e280862b161e 0x209c199c1af0665)) (q (w 0xe42042c46d010a 0x243c3138ba7022a 0x11b60d68a84822b 0x14a19bc35f066d) (w 0x253434c40538d06 0x1ef2259c9f112da 0x189c4fc44b98286 0x187c0ab85088977)))) (q (q (q (w 0x55e28085d50c56 0x10d431085f30721 0x141628085d50c56 0x1d145f280630721) (w 0x9cc31583a70362 0x15960338c608a13 0x106c22f810b1651 0x6a4062817e8ad7)) (q (w 0x30c1c440c58356 0x2142061c4dd07c6 0x27d20bfc9790616 0x1aec35f86610e3a) (w 0x20b400780168353 0x1c6436086670c96 0x39c28c8a430e42 0x5e06d877a801f))) (q (q (w 0x22a4357803311b5 0x25e41e08721146a 0x27641ee8b5f0982 0xb646218ca310a2) (w 0x22b2019c2e105fa 0x25e456281e5047a 0xa4c3d340db84f6 0xb8401980db047b)) (q (w 0xce247849905b2 0xcc06dc0f90f2d 0xc2e0c287ac8067 0x8f2019c78f0066) (w 0x27641ee8b5f12f2 0xb641708ca310a2 0x8fc33a80c48783 0x16340bf86fd0eea))))) (q (q (q (q (w 0x19b427580c5842e 0x1e9c0c58765042f 0xc0c1e082d90526 0x126401982570f5a) (w 0x139c50e423f891e 0xc0c1e0858d047e 0xa4c3d382570f5a 0x8fe24784990066)) (q (w 0x139c1ee858b16bd 0x15e40e486b08783 0x8fc3cb41c98f46 0xcc12b8130847f) (w 0x130662187648263 0xeec1f0826d1139 0xb843228697001e 0x95c3d684c109ce))) (q (q (w 0x8fc00b82d906d2 0x314074400f8066 0x62c3b2866d09d6 0x95c3d68499091e) (w 0x43c0e4426d85b2 0x2d7c30b83e10ef2 0x8e413684e70b1e 0x8fc00b8131001e)) (q (w 0x123401982570f5a 0x200c3e38c4e801f 0x31bc5244017905a 0x1c4c37182e11886) (w 0x210c25684e707ba 0xb8416c86948067 0x1b0438e831b09ae 0x137444087750ee6)))) (q (q (q (w 0x94c1f387668263 0x72211fc7970ef2 0x8e4360814f0486 0x220409887750ee2) (w 0x137411f8303047a 0x1dec3cb8a990f5a 0x1a52098c79b1692 0xb8416c80ad0b1a)) (q (w 0x13ac50f823f16be 0x1eb45a4877b0606 0x1ad2056c79b1532 0xb8416c814f8482) (w 0x13ac1818a1f16be 0xcc1c183e3015a 0x62c2fb87970262 0x12340078a990f5a))) (q (q (w 0x3e4c9886901f2 0xbb436788950721 0x106c22e847f142e 0x1d9410b88508067) (w 0xc0c17082d90782 0x287a056c499091e 0x12b41ee86e31576 0xf8c05541319086)) (q (w 0x10e462241c9873a 0x2e3a10bc303113a 0x1dd434386750072 0x47c50480398cf2) (w 0x85c12f814f0c8a 0x1e5c03587a3037e 0x1eb416c82e10606 0x11ec54c87a70aba))))))) (q (q (q (q (q (q (w 0xb640e48131070e 0x136454c87ad084e 0x1ac24682e50f56 0x144a11fc00f0f2e) (w 0x1e3c08c827b010e 0x3d454b87a301a2 0x1eb411f8563147a 0x3c24684d91532)) (q (w 0x1e9c3c182e50f56 0x90e25587aa847f 0x6fc01c426d85ca 0x1e8c322811f1412) (w 0x85c2ae825f029e 0x724098838708f6 0x13ac18182e105b2 0x109c172826d0f5a))) (q (q (w 0x8fc1ad879700d6 0x2aa01cc00f0f4e 0x4c60988397073a 0x7e3608667003d) (w 0x9643ba81210236 0x4c42f3847b1102 0x1ac18182d90782 0x1e5c13687ad09d6)) (q (w 0xe421382e5001e 0x14dc18e86c88263 0x1e8c068878f086e 0x158c51e80f508ba) (w 0x12343c180390262 0xb943d5841b001e 0x4c62ae87a28073 0x4c201cc2e30071)))) (q (q (q (w 0x1e9c2af87970cae 0x53e00780390f36 0x97c3ba89a30d19 0xb644bc889d023e) (w 0x12640c287ad05c2 0x53c24e8783091e 0xb943d580390f36 0x2d244344039801e)) (q (w 0x1dec172879b0f56 0x110401f414f8072 0x4c43cb803f8a1a 0x1e9c0a7800f0abe) (w 0x85e0d688968393 0x1e3c3d182fb0cd5 0x2b43d682570c06 0x1e0c17287ab091a))) (q (q (w 0x724007814f093a 0x17741c983ec815b 0xed4237878f06f2 0x1abc4288779185a) (w 0x22743ba825f04d6 0xb8416c8979023e 0x6143d6850d0606 0x1104056879710d6)) (q (w 0xb943d5800f091a 0x126424780390ef6 0x7240a7849d0f06 0xe612681fc801f) (w 0x1e843cd817b1325 0x1d742ad40ad801e 0x1e8a0a7c62d0642 0x11843cb865716e2))))) (q (q (q (q (w 0x29920a7c77b029e 0x3e43d1879704d2 0xe441ff877904e2 0x72631683210eba) (w 0x9d407688fd0801 0x12043bc81cd0362 0xc8c4ba877b01ce 0x11843cb82710f46)) (q (w 0x1dec316814f0392 0xc6c4908484829f 0x1e84246814e8393 0x2b64c980ad001e) (w 0x92c29683fd01d9 0x6bc4c9823f8c5a 0x1e84056824d88c6 0xe42007c48d001e))) (q (q (w 0x18b440583210eba 0x3e0078868815b 0xff41c8874f051d 0x9a615687610806) (w 0x12e02583c70169 0x2d61ee882318a9 0x1e5c3bc82530c5d 0x13ec27f83f684a7)) (q (w 0x1f603e837884db 0x2c8c22984890721 0x104420788fa851f 0x23ac1768a3e855b) (w 0x3ca019c45d0066 0x106c1c5838d06aa 0xbb61818ba481e7 0xd6e48784c71531)))) (q (q (q (w 0x264a1c1c00f08d5 0xe0c1c3c7ad0dda 0x1f6c18543838f42 0xe0c3cd82e50f56) (w 0x90408d85648617 0x199c18d815902ba 0xb8450087210d82 0x3c18184eb173a)) (q (w 0x112c0ad411b8f2e 0x228c12085650d1a 0x280439086c10cce 0x13ac5ce82e105b2) (w 0x46c07180d50606 0x46e3cb87a1001e 0x46c3d682571325 0x1dec434830b0f1e))) (q (q (w 0x61417687ac8237 0x46e07c811a8483 0xd5436785990011 0x296c591828f1806) (w 0x117411780f30bba 0x30c3d640f38836 0x1eac28d86ed07ba 0x199c17286bf0e42)) (q (w 0x1ac3dc815d0cca 0x1e3a061c00f0f2e 0x43c07a87e31052 0xb9418184eb0f56) (w 0x158c01987a30f5a 0x46c3d0877b0186 0x2ae45ce40c390d2 0x1c84090801e81eb)))))) (q (q (q (q (q (w 0x1ac1c38b9d01ea 0x264a00fc00f0f2e 0x35400f845d0f16 0x106c43480c301a2) (w 0x7e08d87a10ef6 0x1e0c17282410f55 0x7c3cd80e705c6 0x7e3d0877b001e)) (q (w 0x118422b88f10721 0x12f413680ac8187 0x53c3cd410f88b6 0x21a400f84c502f6) (w 0x9cc05b401f9326 0x46e283805a816f 0x264a054c5970151 0x108c1d7414f9692))) (q (q (w 0x29dc428422f92ba 0xf042d987190b1a 0x145450082e105b2 0x13ac18189c513be) (w 0x53c00f42418f36 0x3c120814f90d2 0x9063d387ad0f2e 0x61617281850f55)) (q (w 0x9063d0824110d2 0x239a12bc5790459 0x1e8a099c133025a 0x54397425784ae) (w 0x1a743e489110e6a 0x78444c86a70d56 0x1d8c3bc401584f6 0xd045e782c70e5a)))) (q (q (q (w 0xe042b1831d0f46 0x21a41c583ef06ae 0x5fa13dc01f08ca 0x200c38e888107ca) (w 0x227435b86bf0b16 0xc0c275826b165e 0xe4c13d83ec82ff 0xb640bf87790106)) (q (w 0x1774079830305c2 0x1eb400a878f0286 0x11943d08869001e 0x1e9c12080f9003e) (w 0x46c2128390801f 0x21a40c2800e802b 0x3ce2318b58801f 0x6bc4c984c5047d))) (q (q (w 0x3c434801f08c6 0xfc0bfc293001f 0x23a201fc7a10f2e 0xfc0984185965a) (w 0xfe007814f0f36 0x25ac15f825503f5 0xd7c27f8b330263 0x93445889e30b2e)) (q (w 0x7c01f846302fe 0x3c2af800f10d2 0x7e18e88b2801f 0xfe0ee823b0421) (w 0x10b20a7c8b90865 0x1974416887d12be 0x26f40ae836b0cbe 0x10b415688e282ff))))) (q (q (q (q (w 0x197c331882d0daa 0x53e0bf806b029e 0x5fe27f892b04d9 0x53e035814f02b9) (w 0x154a0fdc6fb134d 0x4263be81b30212 0x6940d382470141 0x24f45f9884308f6)) (q (w 0x194417284e50796 0x19c31986750e2e 0x310411387070faa 0xb8c3e887cf0596) (w 0x1e9c1a4812509ca 0x1e8400787970f3a 0x1e9a050c2930ef6 0x1e743d580571736))) (q (q (w 0x1e843bd800f0f2e 0x7aa050c2e50142 0x1eac0508877097a 0x1a820f5c00f0f3a) (w 0x89c03080d501d6 0x1dec09282cb0f9a 0x2843168877097a 0x1eac02b87a70692)) (q (w 0x7ac3cb800f0f3a 0x28643889b680c3 0x27f2030c2e500c1 0x3ae43b84bd0c5a) (w 0x13643ce87ab1982 0x7ae007806105ca 0x246c1cb87d509d9 0xc0c65582df0cba)))) (q (q (q (w 0x89e0cb81250562 0x1a34637858d0451 0x17602e88e70c76 0x1dec434818b044d) (w 0x1eb2113c00f0f3a 0x21dc26582271532 0x89e434800f0f56 0x199c13e805d02a9)) (q (w 0x177c49f87750ede 0x49417082d90c0e 0x243bc87ad005e 0x6240cf83c30c9a) (w 0x1e84075862d0a42 0x158c3d18537044e 0x15c43b84cb0f4e 0x1dec007879d0f56))) (q (q (w 0xb9443481eb00c2 0x1d0c09d8bfa81d7 0x246c1a887d50e42 0x56c3e6865d0cce) (w 0x15602a805c8277 0xd745f986cb179d 0x59c38387210e5a 0x17606a80e7037e)) (q (w 0xc438386750355 0xb6402a806f0252 0x494181813b05c2 0xda402b87a700ba) (w 0x1e8c06a80e303d6 0x1eb403080eb0ac6 0x264c3bd800f0f3a 0x1fdc31686068063)))))))) (q (q (q (q (q (q (q (w 0x264c3cd84bf08ce 0x21a403080310f42 0x1dec07580e701a2 0x1e6c37688688063) (w 0xc43bd80eb01ce 0x1c540b540319326 0x1a2a02ac08108de 0x1c0c49b873507c6)) (q (w 0x16941e5834909b6 0x208202bc79d0f2e 0x37c3ce405d8d6a 0x152030c00f0f5a) (w 0x132c26b8779035a 0xb9443d87ab0e2e 0xd24160879b020a 0x1e743cb87ad09c6))) (q (q (w 0x1843c782c5001e 0x8f417187830062 0x1be03c84f280ab 0x3561f3826b143d) (w 0x107c1d983d70011 0x1c4419e843d17de 0x1c54047813f0aba 0x1134237819d0342)) (q (w 0x176c06a8779035a 0x1e5c030878f0f5a 0x414265879d00aa 0x3c17287ab10ee) (w 0x15601882e30f06 0xe5c62c88a11101 0xf0438b879f15c6 0x1543d3830310f6)))) (q (q (q (w 0x1e5c17182e5032e 0x156007879d0f5a 0x171c5a585a70f69 0x1e6c40684cb168e) (w 0xb8c12487ab0f06 0xc4007879d05ca 0x15602a83690f5a 0x32bc29c88c90445)) (q (w 0x131c1d9859d0c06 0x175c5d78295124e 0x1864a186270bda 0x1544c986ed10ed) (w 0x15600782e30f06 0x21d2047c991032d 0x21da030c061157a 0x19345e540e3897a))) (q (q (w 0x6cc31584690d1e 0x6bc1e4899281cf 0x1543d08869001e 0x245c649400f8062) (w 0x1452018c1af191a 0xf8c3754055931e 0x139c05a40eb893e 0x4161fe83f0816b)) (q (w 0x279c4ec8a030d31 0x123451e41298ff6 0x4ee0ac851501a2 0x159a09fc7fd155d) (w 0x7bc18a4155893e 0x108c49480cf0572 0x1cca0b3c5dd051a 0xe420c4c8790dd2))))) (q (q (q (q (w 0x18ac1e8868f095e 0x6ce09485e4833f 0x106c00788ab0541 0x42c1bc8b230b86) (w 0x7fc42c84c70ac6 0x1eac007845f0836 0x1ad436087fc837f 0xed417382db0e42)) (q (w 0x12342638a010a2a 0x7be362878e83d7 0x20ba113c00f01be 0x2a94301878f091a) (w 0x3c113810b0f5a 0xdb43d342278f3a 0x4dc17d87ad08e2 0x1e5c205878f01be))) (q (q (w 0x11a40c487330d8a 0x42c13882270f42 0x6fc007879d0ac6 0x173c15041898f56) (w 0x6fe0078111142a 0x89e26587f71641 0x1e820b8c11302e1 0x6243bd410f821e)) (q (w 0x1ac0f089588453 0x1e9c5e687ad0452 0x158c3cb87ab0aba 0x1524150423b84e2) (w 0xa143d5811111f2 0x8fe007823b0f1e 0xe4441b83db0c31 0x17bc2f88335118a)))) (q (q (q (w 0x15e43048a830bbe 0x226a120cbcd0f5a 0x3d43dc858d0242 0x1de4120848d1402) (w 0x6dc275830301aa 0x1434138806b0312 0x1eb42b187970452 0x1e0c2ae87a7179a)) (q (w 0x1e3c1428573047e 0x3d600787ab0476 0x2444390803f0365 0x198c333887d1006) (w 0x34407a403f8cba 0x8fc3c1803f02ba 0x2f342ae87ad0f4e 0x8a4138806b0f56))) (q (q (w 0x1eac08785630f2e 0x3c088822681eb 0x1ff444d815c821f 0x1c2439086c10cce) (w 0x1ac27182cb03be 0x6ce3f6804e82bb 0x5743d680610f1e 0x1e5c2bc810f0f06)) (q (w 0x158c28684750ac6 0x3d43ce81890ef6 0x2dc2030c2710f56 0x1eac03087a1097a) (w 0x2c8c2e182a080c3 0x117c42c810b1482 0x1e0c455800f0836 0x158c085837905d6)))))) (q (q (q (q (q (w 0x18420d845f03fe 0x1dec06f879d001e 0x24bc4c382ae81eb 0x205c1bc880082bb) (w 0x2fdc20d856b03fe 0xc6a0c4c00f0f3a 0x2fcc16e8a730fea 0x139457f86b70e2e)) (q (w 0xbec09b87a10e96 0x2cbc073877883ff 0x1f5c20c8998844f 0x1eb417d82270d6e) (w 0x1842b1879703fe 0x32e3eb80ca844f 0x9c43d682270311 0x5c207ac77b01ea))) (q (q (w 0x233419c4171801e 0x10a40ac868d116e 0x24bc32e82e902b6 0x6261a4812b05ba) (w 0x116c4a088f102fd 0x1ac0f0895682ff 0x3d42b182710f2e 0x2f1c53d40f5809e)) (q (w 0x634333831d0e42 0x89e007812302b6 0x8a63cb806b12ad 0x25c211dc00f0d89) (w 0x177422d817f02e2 0x1dec07a81ee82e3 0x31437c417f801e 0x12440aa82dd0cda)))) (q (q (q (w 0x13ac18189c5093e 0x178405a80c58bc2 0x1843cb855d0f4e 0x3d43c781710f42) (w 0x1843ce82eb0ac6 0x44414282a083df 0x8fe00780f50f1e 0x253416e87f51581)) (q (w 0x1c7435e8c5f079a 0x83c34289110dae 0x7544b88c8f03b2 0x9c4035823f0376) (w 0x1e842b1817f0f2e 0x15cc43a806102e2 0x3d43c78111050a 0x7bc3d68a91001e))) (q (q (w 0x1e9a030c79d00c2 0x9c4035855d1732 0x158c3cb806102fe 0x5fc3f7827082e3) (w 0x158c3cb80610692 0x2820f7c55d0f4e 0x197433186430daa 0x15ec1a481250eb2)) (q (w 0xcb4315896703a2 0x1ac0f787ad0bae 0x1841a4817f04e2 0x15743d385630f2e) (w 0x5c43d080f50f1e 0x12fc3c64061801e 0xd2416940a1801e 0x5c637c838881eb))))) (q (q (q (q (w 0x2d420980eb0b1a 0x17841a4806b0aaa 0x3c413877a816b 0x1eb424d831881d7) (w 0x5fe03087ab0f36 0x2ca0f7c1291009 0x99c0108779035a 0xc741d6833b0daa)) (q (w 0x16b426688a70d56 0x213c4e488990a9a 0x40c15082790b9a 0x3c03087970af2) (w 0x16d45a087208043 0x83e4e28b9d0167 0x1a6438c831f0c81 0x277c24e880503de))) (q (q (w 0x1274107423f85fa 0x1843cd80210f06 0x5a405d402183c2 0x29c2df83f5045e) (w 0x1ac4304839104de 0x1452120c1ad08da 0x90424689c50166 0x1e5c27580d50ef2)) (q (w 0x14ec12b87a703c2 0xde414c81d10af2 0x15743d3802103aa 0x2ce007878f0f5a) (w 0x64c18f83e30745 0xb6c34c83270e32 0xb9c0f787fd047e 0xbf44ef849d100a)))) (q (q (q (w 0x834094809c81ab 0x1afc3eb88b50e3a 0xf0406a86b70d76 0x840dd80b30f06) (w 0x15743cb87a703c2 0x1e3c3d682fd0ac6 0x14ec0bf85f70f36 0x52010c27100c2)) (q (w 0x1a0200ac46506d2 0xb204ec06904d6 0xaa400486a701ba 0xa8400082790512) (w 0x40c030879b0a1a 0x2f3417d800f035a 0x194a059ca91005b 0x5a4200839107ea))) (q (q (w 0x8bc0c188370446 0x108c31f80cf035a 0x40048a91001e 0x7440ea829906f2) (w 0x1e5c04e87790166 0x126c3d381e10ac6 0x1e6c3c787ab0aba 0x18401085d5179a)) (q (w 0x22000c00f04e2 0x6b40ea848b059a 0xc643d68103005a 0x126c3cb809d0ef2) (w 0x2a4400780610f36 0x1eac2ae87a703c2 0x9c4000878f0ac6 0x1de40d6848a8043))))))) (q (q (q (q (q (w 0x15743d381e1013a 0x7544e48009091a 0x40c4c689b110a6 0xb600785790f2e) (w 0x2f343d681e1041d 0x1e0c030879b093a 0x158c010804f005a 0x1e7413880010f1e)) (q (w 0x10bc0cb40018ef6 0x1e6c047878e8043 0x662000c00100c2 0x27a44e9402d80e6) (w 0x2f3423587ac813b 0xb61fc802c8167 0x99426c88030c8d 0x12140e48b4f0cba))) (q (q (w 0x9bc051802d08ee 0x143c35887790472 0x2a2406881d10012 0x272417e881b0536) (w 0x214c3d6822d0c12 0x1eac3ce8bcd0af2 0x1434246849b032e 0x62c030879b02a6)) (q (w 0x1944ab402d801e 0x28e000878f0832 0x295c416875f0731 0x28dc49189f10d4e) (w 0x28dc28a83b90146 0x54c5d6802d0832 0x413880610f36 0x1ec2051c3690f1e)))) (q (q (q (w 0x199c48f88a505ba 0x33e39083f30d82 0x33c05185750f2d 0x2eb401680610f36) (w 0x43c7827102a6 0x28c05987aa8147 0x1e3c1388bad005a 0x11aa016c00102a6)) (q (w 0x28e030879b093a 0x1eb41758bcd0f55 0x401687830146 0x2a5400440018f1e) (w 0x3c08181ad15be 0x21c32e89f4805b 0x16f2051c123146a 0xba42a883010506))) (q (q (w 0x24045c380d70736 0x178427182c90582 0x272059c00f081a 0x1afc330871d12da) (w 0x1ec004409d8d76 0x1843cd40cf80e6 0x376007829a81ab 0x1eea0bfc00f053d)) (q (w 0x3c14e4183801e 0x66600782a08327 0x4420e8c00f0545 0x3c07b4111801e) (w 0x3fe00780fe81ef 0x44a083c00f020d 0x3c14c4113801e 0x836007828883df))))) (q (q (q (q (w 0xa12107c00f05dd 0x3c0ea422d801e 0x8be007885c83ab 0x235a11fc00f11e9) (w 0x3c4cb4241801e 0x92600788be848f 0x206a126c00f1381 0x3c0454255801e)) (q (w 0x95e00782828117 0x196210dc00f0435 0x3c00c4267801e 0x9b600788728033) (w 0x2a1a13dc00f12a9 0x3c528427d801e 0xa1600788588507 0x852144c00f1519))) (q (q (w 0x3c2d14215801e 0xa3e0078c20851b 0x2a7214ac00f0e01 0x3c54f4299801e) (w 0xa760078aa08537 0x71214fc00f0d3d 0x3c11541c5801e 0xa86007898c8457)) (q (w 0x15f2151c00f10a5 0x3c1b142ad801e 0xae600784a28563 0x224a15fc00f10a9) (w 0x3c1b042c1801e 0xb1e0078912858b 0x230a0cdc00f0335 0x3c1d542d3801e)))) (w 0xb860078a8a85b3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15369420897),(2,8117549279416625111173),(6,1531277205459083332),(7,53),(8,77077507516136843392909465),(10,9408807863675432149142),(11,8458787381582317729345535205687316),(12,1026874047126118425),(13,689131016531509288),(14,123709488275657),(15,7268454064788322459656),(16,572010484829167671),(17,68010268698601747129802897),(19,8117540287062052216884),(22,7969822188495894102161),(24,9445881507352818196633),(25,1148536116775297181),(26,3468379729263224496135),(27,138552692973661),(28,1035927981732978729),(29,7768700182563646550120300613918744),(31,695760689273622647452553420808),(32,7674638256168252833927),(34,1013427026496037017),(36,13825794191),(37,569512871704780454913102643334),(38,9076694405056833142919),(39,1876070),(41,106390084248995094684090412),(42,871547267936407505181686218780),(43,4340930869282135424891569582612502),(45,8191322756456647934024),(46,21103969139626272919885149391475294252),(48,1876181),(49,5192928277476399767500127567454249),(54,402911437705313977339673357268952100683780),(55,84122438606985),(58,9408807852128613900340),(62,968358042658742312),(63,631414709962808406561548083348),(64,84122371432488),(66,8301940143016330559528),(67,1860056471401062422),(68,900803498022608937),(69,1026939476592099475),(71,53332153114679),(74,1013422626637553797),(75,8117504253867792375965),(78,794795892195038100115367059481),(79,10552109610749409837073),(80,1013428677710069917),(81,314466089897982976543921987609),(82,4422080338314117699579800034803847),(84,9445773420962701238425),(85,3579091732649990455304),(86,9335065933273747882199),(89,2576175535807002426716026774667289),(90,314474552710815723167764783129),(91,7674624737122832187528),(92,534850852282945979700842012808),(97,9076811512392449597590),(98,4686036001307006451740),(99,31133566412661804285370376),(100,9335065932723656401095),(101,124825391219775708923764774),(102,6383294111765681569937),(103,110510717673609),(105,423386195674996755),(106,1876052),(108,176480139796535),(109,589864),(110,12349489316),(111,8523538487),(113,139103322218710),(115,1148541614333042833),(116,1646694),(117,12415467544),(118,123710025162956),(119,15385147566806989971524),(120,9445746397716004708497),(121,1013428127551135879),(122,3800421132487614603286),(123,10268876947),(124,1646632),(125,86321663205428),(126,328796860410282001),(127,14295408787),(128,945824578020953225473837973548),(129,86321931657268),(130,15101280465),(131,10268876933),(132,77380587521266242058133649),(133,117108257234996),(134,86321663090740),(135,1139540462594072733),(136,14295474325),(137,14295408773),(138,140204713033943),(139,3800484190580992712726),(141,9408807865321478340680),(142,15090697706924220538905),(143,210015244632161),(148,14943448036599069745181),(151,93694038664121072536961028),(152,323987199331203578151958569429752955846697),(153,218256749289476),(154,4686022490508392587311),(156,436900846740611092),(157,7140101491895009824721952095543318),(159,792366254635872232557011869721),(163,968374534258720808),(164,31133566534276588088254502),(166,572024228724490265),(167,272377941877222492844866084884),(168,117659959222405),(170,1837537373954220110),(171,1148557008301654231),(174,68627683438511852894578252223651176470),(177,4503229787094710572013413173723188),(178,3320765255821773955076),(179,5152264409161756918952342985007144),(184,562999436679675950),(186,65288783381669163501133864),(188,101717106917416),(189,139103322169557),(190,14611406626779422212174),(191,101167016476820),(193,101166680875141),(194,42373828166828584826128711068798918804),(195,121508518396059),(196,170158299035692594033030062956771704774662),(198,2951807851951399550984),(199,13134568225872584286281),(201,12349489300),(203,8322211925),(204,11946721428),(205,14295531667),(207,9408852906269581377696),(209,1585320401322893335),(212,1445708812404727833),(217,8449000639062421610521),(223,1139529467276066973),(225,633901768398830472286380916744),(226,1315111021287088132),(227,95118829191208),(228,7378976879051748352020),(229,90718635196456),(230,1139534415682314385),(231,1130498624762978356),(232,12349374612),(233,1130529414310109317),(234,15369281669),(235,1026915284114505769),(239,119989466688488441722937369),(241,10920936384940078211079),(244,886453927976544622506294968326),(245,42041318306621215393664044089035005981),(246,9445746393866438967453),(247,12416491669),(248,100616522227752),(249,127005875298344),(251,3137823),(252,1022608294705032899583736995880),(253,130567383102138367604850694),(254,1035927981531652137),(255,8264704342808955641897),(256,1035927981061619753),(257,797231701709414441),(259,100616924201000),(261,139103321825437),(262,1466515),(263,1423205655862673436),(265,1771072098453726347272),(266,140754468642973),(267,64987179102553213584441489),(269,558478242718515228),(272,17047216310),(275,4361245474695762161698366868889608),(276,900750164795637785),(277,391828562287697924),(278,1499315),(279,12349530260),(280,16980385997),(282,138554371768461),(283,828762947018973236),(285,14295687321),(286,835624),(287,12349530276),(288,101167351963781),(289,17113776221),(291,972894631594852505),(292,118211795779737),(293,77380587521266242058584224),(294,15385413275336714133572),(295,31133566403654604560826376),(296,77380661335269082463379663),(297,7379346201162784751641),(298,16845832340),(299,2324532975707915386898),(300,4686022485557972779030),(304,10330559521883244797977),(305,792319407395285100820739719226),(307,3099179116718851145732),(308,1148541614803321047),(310,117110337847453),(312,1876008),(314,11879456808),(315,871612556682206555180565241881),(317,12349489285),(318,118207836004499),(320,15385147562958229413924),(321,118211795820677),(322,120960709206169),(323,102815344263220),(324,7969961814928219381907),(325,9408668240540165390376),(326,125906363555973),(327,1033125767164584837124),(328,7933005263191407755399),(329,1892392),(330,9335183005970855198870),(331,1148557008301629623),(332,12282208409),(333,1139534411790000276),(334,1148518521434742934),(335,1153061709319749811),(336,101166076895385),(337,12349317267),(339,222109737820201),(341,1072094461990952336090133135382),(342,123709488275613),(344,120960776315027),(346,855785096552431766),(348,65289853518005418479853661),(350,250093207855174734044836995108),(351,14295695507),(352,968375087236694166),(353,101717107744820),(354,1107994922022281365),(355,7969961830872748556422),(356,572010484829167636),(357,423386198627786759),(358,101165338615860),(359,77379554490088964775714969),(361,1013427027905683609),(362,8043753304171084284040),(364,139102516609181),(367,4685909894469454905366),(368,1139534415213011097),(377,1819630175479349289),(380,175925551816745),(386,1720444884026351671),(387,9445881507353623863456),(388,4686022494356817502249),(391,828746453001601064),(392,423368603220484115),(393,423386197419827220),(395,3800421130838347137049),(396,69827377766492),(400,9445872500154771898583),(402,139104060448925),(406,1004350550357254152),(408,1585320401457307733),(409,68010047175511386971242548),(411,5192928279894472848735160969584790),(418,436896997912944648),(421,1130522268155822230),(425,3579060207452598640665),(428,65289669037080275546341511),(429,140204712845525),(434,1148541614467506348),(435,9445804935162359029924),(439,279245718563242001),(440,10367534088020646502422),(441,64987179224154252015337524),(442,9076766458802043297844),(443,2555893126203498307718970454753288),(444,118207768879236),(450,828760198239723604),(452,224306412503116),(455,9408852905717811847220),(458,841883854916015371039973515284),(460,14021056788617746849869),(463,9408852909568585629841),(464,15385048483766427336781),(466,5172638440232512420829926620635289),(467,1148541614467653789),(468,4612104899927413997584),(472,9408852909568586064073),(479,12987985061900918005828),(480,4685936918815461417022),(482,1860047126156582982),(485,436896997912944662),(486,193522435891291),(487,77380661420849020725223623),(489,227059285614679),(500,106397868775004646683508752),(501,3542180230654153293840),(505,1589821251701121029),(508,14631444681),(511,9445746394416463192209),(514,14611406642172786229324),(523,140754468692125),(524,125897772703783),(526,463901001410486294),(528,572025878528753710),(532,153933305790469),(533,31133566489239492302782500),(538,140202833731774),(541,210015244525627),(545,110511187443849),(548,1540278906820042759),(549,218254736023556),(551,9076798001594171441305),(552,999917878962077846),(554,8301827553025110147208),(555,1013428127551529110),(556,68009936571630681253355656),(565,572010485164466201),(566,8117490716677745311889),(568,255041945254959779763485745174),(572,463918594066161671),(574,8523368657784918974599),(577,17114833079),(578,1261117849578184724),(579,217711691284524),(600,68010268698601747599532177),(601,1824151369641795657),(603,15385071002865149583433),(604,9076766462650870865972),(605,140204712845502),(611,139103053717710),(612,9335065933273747873993),(615,26576134190),(616,633901470742785173434417143961),(617,631418941572179510276503748808),(618,9445746396616023285905),(619,1585320401457192977),(623,9445804946159421489325),(624,1153045214095122592),(638,77379554472072916932067488),(642,1148541614467678398),(644,5172583969359515909093658970955817),(645,7416370328338242347144),(647,279245718563225617),(648,108313439338637),(656,1139534415078727881),(663,140204712927447),(672,195719848542253),(673,9335160511064878801074),(677,436899747228958745),(681,139103322218702),(684,5839167517),(688,1819630175210799121),(690,180754056774254434499455762441),(692,13135221312141459759172),(693,968391031631585332),(697,1031422182813761588),(698,4612122914325386305561),(713,12819284141),(720,3468379739160842674201),(722,12618536826695666352150),(741,999917878962077875),(744,9224480048822248685746),(753,96724396128683970884083737),(754,27112357917),(757,1711436585126035507),(762,77077544414123640489361580),(785,1153061708313116862),(792,139103322161207),(794,153935319080968),(795,11437445230550092947481),(796,213858904293420),(797,222652312633348),(806,140202833862860),(810,8296213658008639173179419511619590),(813,279249567927812104),(816,3449113),(818,3514649),(819,3547417),(820,188022595969049),(823,3383583),(825,3514655),(826,3547423),(827,3252517),(833,1585335794821341257),(836,68916741670855888258367620),(838,217707194990636),(841,224854020571180),(842,2140043014223769698320),(844,222657145061452),(845,107603733124224153482199076),(848,140754468700334),(849,1072094462027980937174175784985),(852,1042367578262142146858711195670),(855,3547447),(858,4095636594410358423596),(864,3547457),(865,210015244755031),(873,3449161),(874,3481929),(876,945824576877196547209141010476),(878,1878068121400131634),(879,217709342736460),(880,1265563178176782358),(882,227057674674198),(883,9408979012007151444116),(886,140204712829085),(892,27448549422),(894,572017632124321840),(901,9335065928324669931654),(903,1261055727171215367),(906,100615582834820),(910,3514721),(914,1878069770868924493),(915,14056905429558061867081),(917,2924897),(920,108210962383546307593183300),(922,3481959),(924,2941239),(925,572024230267830320),(931,1892424),(933,227055661408311),(934,3579082729298288107545),(935,140203236532443),(936,9408668240540568223894),(937,3468379745755899019284),(939,17047142463),(941,4685896376522069377071),(943,3416445),(944,1148541614803321039),(946,1837521980522930254),(948,1860056472475123774),(949,1261117852665323545),(950,77379554458557169307951257),(955,1013398437112283152),(969,977365238222061640),(970,64987179143083960426365063),(972,15238046466886936633369),(980,572025877991596049),(983,571983542633021448),(985,62870636662084321626095751),(987,13134536697924534214661),(991,1720444885033271358),(992,1720444885033271351),(993,1540282755446382614),(996,3416421),(997,1824004580007124998),(1000,1540284404713701401),(1001,9408812373322977894598),(1002,3383639),(1003,3383607),(1006,1720444885033295927),(1007,4686036004055785652309),(1008,4612235513113774637133),(1009,1720444882952634419),(1010,1261055728110739476),(1011,1153061708313116883),(1012,193528878342238),(1014,3800421132487614603289),(1016,15385147562958632165449),(1017,140754468774075),(1019,1130524467246309524),(1020,77380587570808037050065044),(1022,175930383654953),(1025,3383679),(1029,1139534415682797773),(1031,119302649348120),(1032,1333156204310241297),(1033,119303454654488),(1034,1013430326977044532),(1039,3579091739247999860758),(1043,101715093651496),(1045,15385039471619370197028),(1046,3416405),(1047,53332488675383),(1051,12483698833),(1055,1720444884831944759),(1056,210564999929897),(1059,1013427027905683604),(1060,119996218165268932454457362),(1062,1445725305884565583),(1064,3320765255823988736044),(1071,105015844151461),(1074,140754468577437),(1077,119307279974472),(1078,15237582613719651172374),(1082,140200551833772),(1083,16980295892),(1084,9335065929974743072916),(1086,3383655),(1088,1720444883154198590),(1089,950360688727212182),(1092,74356280539203979342659716),(1095,139104999973021),(1100,1396185707164614694),(1101,207181527455539206),(1102,69826371133488),(1103,3449175),(1105,21475876912),(1111,4685936918815998140441),(1112,123709890871453),(1114,3449129),(1117,9408852909568585605265),(1118,85772108210197),(1122,69827176439888),(1125,3514711),(1130,1540282755445891091),(1132,6957178486075989373994572802785353),(1134,1531278304836354068),(1136,122414069741441198682423302),(1139,218254266122244),(1140,564565947767651439914572292244),(1142,65289669010057028514914437),(1143,1261030437330010129),(1145,986407079945412756),(1147,3800466178930859647044),(1151,32644723813294625893433412),(1152,4686035998008270356542),(1155,572010484359159833),(1156,2287643984011888607240),(1159,140204712845519),(1160,3481897),(1162,3210116313280386637844),(1164,56829324605287432133439569433671221335),(1166,3394583760612538630164),(1169,170427993604121),(1170,841827035144207538489986850822),(1172,968375087236694163),(1174,7969952822022145908869),(1175,15237402456538739040278),(1176,123709890928846),(1180,9224480046622218576019),(1186,26297272838396777641328665),(1187,945888953394594157173219557438),(1188,14093884498192760496183),(1191,1771072099553237975048),(1193,1441221703438245905),(1195,30239120105480),(1196,571987391796158472),(1197,10920801280799883444249),(1200,4219246330294658315468693994274948),(1203,1153061707239055532),(1204,17047216301),(1208,118209782145156),(1211,9076694401758298259591),(1212,38387490413869084560539692),(1213,37782363340203724858834988),(1214,12544240881519320178708),(1215,1860056473481756727),(1216,2924825),(1221,7969822190145161576581),(1226,140754468946149),(1228,170430141227046),(1229,1153060609606500526),(1231,9408852906269715513494),(1235,102762089251001896586608646),(1236,9408668240540165390388),(1240,828760198508388404),(1242,4686035998007800291353),(1243,1130533264211607716),(1244,255041339906525182220868722709),(1245,3579051193653321211926),(1246,3394583752915957219336),(1247,609133602681357536392912240786),(1250,69827176439900),(1251,2576175538225296837350346971365420),(1255,4612140935321771155529),(1258,8302003220901925413017),(1259,1788082989398564889),(1260,1824027674583752780),(1261,4685896367176019271718),(1262,38386973864499874327928857),(1263,572010485097603134),(1264,1531277205727518788),(1266,1396149973036507155),(1270,1783457341564616745),(1273,153937332346899),(1277,3394583749619435642900),(1279,140754468700347),(1280,4685968444013859799102),(1282,1585335794821480533),(1283,13208332681418425950249),(1285,7708157486396601479427820104515600),(1286,1585335794821341201),(1287,1585320400853245969),(1292,572025877991956505),(1297,62870636594536924620849285),(1298,14094708658021262041135),(1299,99135643833552435346219033),(1300,62871559003799854209179781),(1301,534838459797035636284502196369),(1302,7220805244477473225539285718351918),(1303,1032497607963850357529677168692),(1304,3137817),(1306,13023973324872827199510),(1307,1585335794821406800),(1308,21475287088),(1315,981902929958609095),(1319,4575283472122811891761),(1321,3800308532600855928854),(1322,13134536697925339521029),(1323,3320778767723590647824),(1324,1639378441399271473),(1326,7969952819276588228761),(1327,4685936895723636596744),(1328,1396146124343336982),(1331,1612345298225864751),(1332,9335025395928023670917),(1334,1639378441399312433),(1335,37782732329132243875717145),(1338,8191327264457543311495),(1343,31133160660864922755940356),(1352,1278077),(1357,21475221521),(1365,13134644785966536564809),(1366,170427993702425),(1368,84629419441873729664393241),(1369,4612122914323775692825),(1370,170429872791577),(1371,1067478469435760772),(1373,222105241526313),(1375,1720444885033271343),(1376,11806479206610792710192),(1377,1288081174165659662),(1378,1396172513025081391),(1393,193520556761168),(1395,572010484829126678),(1399,33249260510085932839911446),(1407,563003285842878486),(1414,62871559003799854209081360),(1420,1153061709118496990),(1429,693271812246254257468029861894),(1430,9408879927867479834831),(1431,175926021529617),(1433,8191327264457945718919),(1439,1261048029516054545),(1441,14314894102872073764880),(1443,9335025395928627650713),(1457,126459139653673),(1458,193520556802135),(1462,68010047175511386971357332),(1473,125359158239381),(1475,4686036005155297280085),(1481,4612122919274128515094),(1486,193522570109020),(1490,4685909894469320687636),(1491,140754603188429),(1494,101717040627753),(1497,1585320401322975249),(1500,1130524467044843668),(1501,76473265944737115373019284),(1508,140754468700333),(1510,17114833125),(1512,139103590686877),(1528,153937466564616),(1529,193520556818509),(1531,119311306506264),(1545,999917878961954963),(1547,309517956776577237110430744620),(1548,140204712927389),(1554,1842018978516606982),(1560,1153061709118496958),(1561,954875284611965077),(1571,14610393324560448962604),(1574,10920801280799883427865),(1575,12544240880419607224340),(1582,1333121018059104264),(1596,792310944914547797315796959249),(1607,9408695262138332397718),(1608,1783494178157273166),(1611,12101455965657785245703),(1614,15385039471619370270793),(1621,153937466564628),(1631,2064413),(1633,572025877991931929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2748102 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ea171c00f1029 0x3c51740fb801e 0xb0e00782c285cb 0x42a081c00f0205) (w 0x3c013410b801e 0x436007810c804f 0x58a143c00f050d 0x3c4d84163801e)) (q (w 0xbbe007882685db 0xdca166c00f0599 0x3c0e5430b801e 0xc5600789a88397) (w 0x5e203ac00f00e9 0x3c0e34179801e 0xc760078374838f 0x212187c00f061d))) (q (q (w 0x3c1994085801e 0x8de0078236864f 0x51a103c00f040d 0x3c0e74147801e) (w 0xcce0078572839f 0xe3a19ac00f0ad5 0x3c25c4339801e 0x118c3168108801f)) (q (w 0x26541a1834a8213 0xaa408c85b9140e 0x19f43eb887d055e 0x1de413580690422) (w 0x18b423187970212 0x78417e85630f42 0x406a81970f3a 0xcee3bd82710f56)))) (q (q (q (w 0xcf63d58bcd0f59 0x43d0433b8676 0x13644bf86b68003 0x22c43bc852b165e) (w 0x3dc23181af042e 0xd0617e813d08ae 0x2f21a8c1031455 0x7540468287106e)) (q (w 0x40c037835106f2 0x29c45881a080df 0x88c41b825b0162 0x804199818102da) (w 0x1c106827d027a 0x3f43bc840900de 0x18343cb84630442 0x2a4408181af05fa))) (q (q (w 0x153c2f083090b12 0x2a42003c56303c2 0x158c00387ad074a 0x1e2fb854f00c2) (w 0x3d2018c62b0061 0x32a037c797026e 0x158c037408d83c2 0x9c400080070f3a)) (q (w 0x1e027877b0676 0x5c2037c133025d 0x129424a858d0b16 0x15944dc89588163) (w 0x28e416e82e901ae 0x26e205ec2fd13f6 0x32e4fd82dd05d2 0x155c24b84a712f1))))) (q (q (q (q (w 0x16e413f89a704ca 0x49c44c83470422 0x1f5c43e808d1222 0x19743318909105a) (w 0x1e5c242806b0cbe 0x2f443c188bd0ac6 0x1840f0879b0f56 0x2207ac2fd02a6)) (q (w 0x3d4027410d821a 0x1f2c0fd40f5867a 0x99415381270d46 0x1ac17e865b1212) (w 0x1e5c184858b0162 0x1e6c2f081e10ac6 0x413880f500c2 0x13e40434133800e))) (q (q (w 0x76c132865d12f6 0x25643d7863505ba 0x4cc027413d8246 0x8a41d38a90809f) (w 0x3d402787ad0832 0x6003800104e2 0x7944dc897b1239 0x1e740d98796809f)) (q (w 0x1c00082710ac6 0xb43bc40018f1e 0xb61068008800f 0x245207ac8770f55) (w 0x65c4dc804f069e 0x5ba099c12b081a 0x40c0d7832700fa 0x266a03ec2ef08c6)))) (q (q (q (w 0x118c18e88890696 0xa341618715046e 0x1fcc00085dd045a 0x12745d2416f8c5a) (w 0x8bc3c182f101a2 0x17741618299001e 0x5c63d0800101aa 0x198438e89d702f9)) (q (w 0x227435d86bf0b16 0xc0c4ef84eb1146 0x1c5c1ca851a82fb 0x12120c0c65d0de6) (w 0x1d943338121184a 0xb444e2877504b2 0xc0c27585e90876 0x4fc01f821a8367))) (q (q (w 0xf043fe82650366 0x1ac18181a902fa 0x1e9c13885630f2e 0x5c43bd87a10aba) (w 0x265201fc33d01aa 0x162418186110bbe 0x9ac3bc84090b5e 0x200c2bc862d04ba)) (q (w 0x2f4445e84850cba 0x158c06a816f0ef6 0x30cc4db413f84e2 0x6ec11889950332) (w 0x8b4030813f189a 0x24443cb85790c5a 0x2f4445e84850cc6 0x158c06a816f0ef6)))))) (q (q (q (q (q (w 0xfc3d582710002 0x27b418d403f867a 0x4fe13089d705ba 0xb0c11781031521) (w 0x275a0b7c001007e 0x5c634681011462 0x1dec2ae87a705ba 0x9c4132825f02de)) (q (w 0x5f606a803f094a 0x3943e581c503c5 0x198c4de80ef1222 0x5c44eb831f0cbe) (w 0x19dc138806b0a76 0x5f416e8abb0d1a 0x97c13285630f2e 0xfc2ae87a701aa))) (q (q (w 0x3be138816f0ef6 0x163433082e91561 0x3bc18d873b0d76 0x1e9c01f85e101aa) (w 0x9c40b7877b0aba 0xe641f440ef8606 0x20b43af8721146e 0x9c20b8c65f0cce)) (q (w 0x5f601f80d51566 0xee41cc89d70809 0x198438e8a370a2a 0x1aec35f882d0ebe) (w 0x1dec0be831b0d72 0x1e8424d827102de 0x1e820b7c0d5007e 0xbc4007877b02fa)))) (q (q (q (w 0x5f600085dd02de 0x28dc1e68a0d18f1 0xba409f86670e42 0x1c740d188ee827f) (w 0x4fc35d86bf0cc2 0x5c209fc2f50936 0xba437c85e30dde 0x282a0b8c5750936)) (q (w 0x28dc28a83cd0772 0x1afc416875f0e3a 0xbfc09f81710d72 0x1dec0be849b0aea) (w 0x1e840b782f1001e 0xfc00085dd04e2 0x12a40a7413f81aa 0x16bc45e87830b12))) (q (q (w 0x9ac3bc84090a12 0x18ac280803f04ba 0x1dec06a83650af6 0x3bc3d6813f0672) (w 0x42ae87a70f2e 0x344199403f84e2 0x7220a7c001045a 0x53c3bd8271007e)) (q (w 0x409f833906ca 0x323a0b7c0ef0f5a 0x256c0e981d912e2 0xbc448885050c42) (w 0xfc242816f0cc6 0x1dec0a785630f2e 0xce4280862b06ca 0x1774138822d027e))))) (q (q (q (q (w 0xfe07787ad0002 0x8b42ac82ed0f05 0x1e7406a877b0586 0x1daa000c001007e) (w 0x158c092879706e2 0x1e6c3ce840d0f4e 0x401f855d00c2 0x874052400184e2)) (q (w 0x1e540dc81fd0072 0x66a01cc29100ee 0x9f40c3821f03ae 0xe201fc001050a) (w 0x240a08b3307aa 0x42c14183ef007e 0x12d42638b63066a 0x2d8a01cc001050a))) (q (q (w 0xbba01fc0010a9e 0x1a22030c54f0072 0x42c20d80f9061e 0xe601c800100ef) (w 0x132c052c3190f55 0x18206ac285091a 0x7ac3c1406188be 0x1364177860d0eae)) (q (w 0x131c1af85d9089e 0x29403087a7050a 0x1dec142848d01aa 0x422f807680c3) (w 0xa14246831880ef 0x11f416340a58f56 0x117c0528b470072 0x1843bd841b0216)))) (q (q (q (w 0xe63cd87a10f3a 0xc443cb805904cd 0x10a40ac813b032a 0x21c32e846b0c6a) (w 0xbf409184eb146a 0xe43ce879b0f1e 0x44c00440398f42 0x72c0bf405981fe)) (q (w 0x3fc11740618226 0x5e40a380610012 0x1e6c11d877b0032 0x1e740008039045a) (w 0xbbc03b40398f42 0x6ec246869a80ef 0x40c150824d04aa 0x1f242a040a58f92))) (q (q (w 0x163444c821b0d4e 0x1d1c3d340d583c2 0x1f8c2d880d501df 0x1e8c08f843b107e) (w 0x1e84275836905fa 0x85a06ac0010316 0x9943bc82ab0232 0x1b0445189530ffa)) (q (w 0x40c0c580d50eea 0x2c1bc40d58ef6 0x133c3bc806f042e 0x1b0435789530ffa) (w 0x3543ee82e90eea 0x1e3c17e87a10206 0x14fa005c77b01f2 0x1d0428b88a314da))))))) (q (q (q (q (q (q (w 0x1f2438e86b70652 0x1ab43eb86990d26 0x22642f282e70d4e 0x13ac0f0858d0b16) (w 0x16c4077849d05d6 0x47c21d883f0fc6 0x1e3c17e87a31102 0x1e8427580f906d2)) (q (w 0x295206ac0010f06 0x157c03787a70a6e 0x1ff417382db0d1a 0x1dbc36086af0f92) (w 0x2c3c180d50eea 0x3e43c782fd0f46 0x89410d400b8002 0x1dbc56288a30876))) (q (q (w 0x29413c86b90d4e 0xf0406287ab05da 0x2960c5832305fa 0x3163d580371201) (w 0x1e3c3d180a50479 0x296000877b05de 0x127428a824d0e31 0xc8c27580a50f06)) (q (w 0x43bd82ef0f46 0x293c3e48546814b 0x23143b7820507ba 0x86c2f4843b13b6) (w 0xbf445187fd04ca 0x1fa42b440d589d6 0x200c3e4871d107e 0x35435b86b90d7e)))) (q (q (q (w 0x1e8c0c580c50bee 0x4275878f05fa 0x1c642d98c9c818b 0x1e0c24e8b9d138a) (w 0x1e8c1918427018a 0x43c782fd13be 0xe40058797014a 0x7dc561400b8f42)) (q (w 0xc6c057815a814b 0x28d435b865d0a32 0x185a043c2fd010e 0x295c1dd83bd014a) (w 0xbf40918907010e 0xbf44ef849909d6 0x1e3c3d0846b0f1e 0x28e17e80a2810f))) (q (q (w 0x864182818f0b21 0x197410787c91006 0x47452c82250cbe 0x1acc39f87490636) (w 0x139c4ec809d0eca 0x1e8c24d84990146 0x11ac000818b05fa 0x21e3d080870f1e)) (q (w 0x214431d83f3141d 0x27624e82db0bca 0x214409383291375 0x27617382db013a) (w 0x20b4330871d04ed 0x28e35c86bb0d7e 0x289431c809d1685 0xb6c17380a30636))))) (q (q (q (q (w 0x6043eb880313ca 0x22f424e89dd09ce 0x644ef80870f06 0x1e8417e800b02a6) (w 0x401c878f0f46 0xb5c0e382228017 0x2407b827d03a2 0x25a40eb4087861e)) (q (w 0x3c1178107047e 0x27600085dd0586 0x28e15182410011 0x3c1618147010d) (w 0x21e2ee877b063a 0x1dec043860d0139 0x51c0bc80a2810f 0xc0c27589dc813b))) (q (q (w 0x21c00c809d0f06 0x401c800b0f42 0x72c0e8400b8f3a 0xafc00481130073) (w 0x27601581d6810f 0x2952051c0fb0219 0x1a0a052c32b11ba 0x12da057caab0e56)) (q (w 0x3163e0876f0bf6 0x25ec1a383b911fd 0x14dc16e82e90bf6 0x178409a80c50646) (w 0x35616e897a818b 0x195207dc0010f45 0x9140f383890cea 0xf041f3870715de)))) (q (q (q (w 0x1e5c2d283490292 0x124c2508ae701f2 0x1e0c29b84e30882 0xb7c005813705fa) (w 0x3ac16c80fb026e 0x65c3cd800b05fa 0x1a07fc00b0f56 0x3e43cb808b09ae)) (q (w 0xec38e8a910002 0x3ac27189490ee6 0x843bd879b0016 0x22bc00580fb01fe) (w 0x1e3a003c23d0016 0x1dec3cd80218476 0xee003800b032e 0x16342b882570db9))) (q (q (w 0x240440f80bf0e32 0xb241988b870fbe 0x8ec3cd840d0936 0x1dec2f084e30a6e) (w 0x8f4000878f0f46 0xee003800b0076 0x144412982750081 0x22c21b83490012)) (q (w 0x220c07c84750f2e 0x21dc03082d902a6 0x5e4103822d0882 0x7c404340bf8002) (w 0x123405f408782f2 0x49457382df07b6 0x138c15a81b705e2 0x21c0bc82d902a6)))))) (q (q (q (q (q (w 0x2fe005844110ee 0x19ec39a802f03d1 0xd2409487030296 0x11d43cb85a50116) (w 0x4641e9871701f2 0x54c2718537017e 0x5e416c87830f46 0x1e3c005844110ee)) (q (w 0x9d405d402f8002 0x52c3bc80470086 0x11d43cb808b09ae 0x6dc28c83db01f2) (w 0x176c0fc82bb0e2e 0xb64043802f0f4e 0x1e3c43b822d02f2 0x1c27184410f56))) (q (q (w 0x4005803b02a6 0x5e4116826c805f 0x1c5c0fc87a68087 0x1e6c24d8a050166) (w 0xbac0bc87830086 0x1c01d802f0f1e 0x75a003c00b09c6 0x29a408781bf0afe)) (q (w 0x15fc04e402f8002 0x132c08781bf087e 0x37c005403b8002 0x1b7a010c77b0042) (w 0x2fcc0cb80551092 0x169c1be8bba8087 0x11e10a84cb005e 0x1565dc837d0fed)))) (q (q (q (w 0x15430485a70c0d 0x280416d8c4680ab 0x77c02a848d010f 0x1a3202ac2e709c6) (w 0x15404ec30105ee 0x11c3c181df05ce 0x97c37e404789c6 0x124c16d89790d1a)) (q (w 0x138c04384e30942 0x77c173809d05ce 0x138c02381110f06 0x1c744408042808f) (w 0x1afc42688030cc2 0x1a343fe86b70d76 0xb9c27180d305b6 0x138c0ef82e7013a))) (q (q (w 0x2c02380e88087 0x11c23a803a808f 0x1eac02187830222 0x8400581530882) (w 0x2c0cb879b000e 0x8b416183848043 0x2c3bd80df0f1e 0x151201dc021084e)) (q (w 0x111402f85b71656 0x14641db81bb11ce 0x664346870f11aa 0x1f2444f871d10a2) (w 0x124416e85fb0cce 0x1dd43b787710ee6 0x1f8421387bf1202 0xc0c2f082e909c6))))) (q (q (q (q (w 0x4444da878f045a 0xda43d182eb0f06 0x210455f40438002 0x1be40aa805c808f) (w 0x1ac05a834505ba 0xba402380430f2e 0xec00585e109c6 0x2712003c021000e)) (q (w 0x1c2f0879b0936 0x226c3f240078042 0xc5c23c865d03ca 0x2e0958349125e) (w 0x154a003c0070f41 0x8bc35082c513aa 0x1c31682c3063a 0x140eb40218bba))) (q (q (w 0xbbc02240058536 0xe4407980088077 0xbbc118830f059a 0x10e231862d0642) (w 0x6e0b9898b0035 0x11e316832109f9 0x58416a802b02fd 0x1db42e5837902be)) (q (w 0x2b42a980c900b6 0x100c12583690642 0x3b202ac62d08c6 0x15602a805b8462) (w 0xd0c0b1815f08a1 0x1e9c12780c70376 0x202c2a980470152 0x16c3168463015a)))) (q (q (q (w 0x1543cb832300d2 0x4243cd877904d6 0x843c7800705c2 0x3ec00387ab0086) (w 0x1c03e8a908043 0xab454840438042 0x9741358b0c808f 0x240b6811914a6)) (q (w 0xa441a087a70886 0xbf423184030abe 0x15600381af0206 0x102423680ed0961) (w 0x19bc04f405b8206 0x1adc52f81db0d6a 0x2cbc03480fd0e76 0x5dc02d877904d6))) (q (q (w 0x6bc08182fd033a 0x1c9c2fe405b800e 0x165c1af813080bb 0x3b4079803f0f4e) (w 0xb7402d84c31162 0x178417482a508c6 0xbac3c180550f2e 0xfe0218021000e)) (q (w 0xb0c548810316d9 0x1c231878f0286 0x1e743bd8021007e 0x106c04589be8043) (w 0x7cc2e8403f8002 0x108c0a28929052a 0x51c103827b0012 0x411685dd02f2)))))))) (q (q (q (q (q (q (q (w 0x15602c870a8087 0x1de40c78981167d 0x3b414981cd0f4e 0x18b419288650ada) (w 0x16e3d580f90f2e 0x20b43eb8ab5189d 0x22f40ac865f0cba 0x48c0bd879b00b6)) (q (w 0x1eac07c879702a6 0x219407684c880b7 0x37202fc62d098a 0x17245d6827b03ae) (w 0x4152820b111e 0x294173812e810f 0x197441687c90fae 0x1e0c07081590cbe))) (q (q (w 0x21c091817b0f36 0x54c3d582fd00b6 0xc8c0e1405b800e 0x54c3cb88bd00d6) (w 0x8402d80fa810f 0x1eac021878e80b7 0x177411880c2813b 0xac0148198813f)) (q (w 0x100c1188a470702 0x1ec31684610642 0x17c0da809f12e2 0x18b423084030496) (w 0xa63c7822d0f56 0x1ac0e180d10009 0x1e6c4ff87970646 0x5ec262820b082e)))) (q (q (q (w 0x1e6a002c0010c5a 0x140bd80fb010e 0x2743d5862d01f6 0x16c00381530052) (w 0x402002c79d0042 0x672014c5fd0ade 0x147c291825902ee 0xa202dc00709b2)) (q (w 0x1abc058875f0eea 0x178431b83090d4e 0xba416e80ef05fa 0x1c00e879b06d2) (w 0x1aa435d402981f2 0x4d402e80bd0ae2 0xbf42f080fb018a 0x1e6c11e80210246))) (q (q (w 0xa43cb8007055a 0x2a44002802101f6 0x93432f405d800a 0xc8c09e805f8c6a) (w 0xa945d6806b0f36 0x3ec003804702a6 0xa43cb805d0042 0xa607d8021000a)) (q (w 0x11e41687251249 0x2202ec3231379 0x28c0bc897102ce 0x51c0518039028e) (w 0x17f201cc60d02f2 0x14a424682dd138e 0x1d7c3df84d909e2 0x1cec35b86b91006))))) (q (q (q (q (w 0x6c43bc826b165e 0xba4003846103da 0x23b203dc3030bc2 0x22c41ab81990056) (w 0x17f2015c00708c2 0x13c406a82dd182e 0x162c401875f0f7e 0x1cec35b86b903ba)) (q (w 0x1941358b2f0cb6 0x2401580230ef2 0x8b453a8c130146 0x1c23082ad0f36) (w 0x8e18185e105d2 0x24402d80410145 0x1a343bc825d0896 0x1ff459788a314aa))) (q (q (w 0x1dbc16e86c10f92 0x3b429186130eea 0xc0c03d802309b2 0xab43cd85e105d2) (w 0x157c3d38537000e 0x289a011c0070806 0x1b4c1c4802b87be 0x143c35d8121184a)) (q (w 0x3c43bc8b2f06de 0x1062468495094a 0x484369802b008d 0x2cbc1b786b90d76) (w 0xac36c405b8646 0x1aec12288030da6 0x3f459786fd0d6e 0xae18180fb04d6)))) (q (q (q (w 0x121432f80170cb9 0x13e40b240178f2e 0xdbc287802b01ca 0x1082015c3030042) (w 0xc0c0e4801704be 0xba42258486802f 0xea41dd876880f7 0xc8c0ad818d0cba)) (q (w 0x97c3ad408781f6 0x21c225807b1922 0x63203dc30300d6 0x1ec27c83a902ca) (w 0x1294015801701ca 0xc8c010806b092a 0x5e07d82e90f2e 0x2aec32d82450df9))) (q (q (w 0x484225863b0d1a 0x200c4a3402b8606 0x56c32f865d105a 0x35c07283030056) (w 0x1ae43fe402b937a 0x48422580470d1a 0xfaa023c2dd05d2 0x56c0c6865f0e4a)) (q (w 0xac27c84f1008e 0x26f402d82dd01ca 0x14341748303002e 0xc8c010806b000e) (w 0xe401180fb0f2e 0x3ec00382ad0f36 0xa43c780050042 0x22f4254805c802f)))))) (q (q (q (q (q (w 0x863c181530f36 0x1e7400280171521 0x9c07c8ab6800b 0x18b407188790ff2) (w 0x4085846905de 0x1143c18cbf002f 0x1dec1778441000e 0xa3c00982808047)) (q (w 0x1e5c4be87c30892 0x1dc4042882d113e 0x156436187830ede 0x1dec07d800709ee) (w 0x1e6c002840d032e 0x12009c0050046 0x9e3c7802381be 0x23842f2402982f2))) (q (q (w 0x21b406982cb0cba 0x1e5c27b81250606 0x85411c878301f2 0x18b407188770d42) (w 0xae22080070f56 0xbac0c981110f05 0x8c3c78039845a 0x1400980290056)) (q (w 0x1e6c206814c8047 0x4c01585e10046 0x3643c74013800a 0x1de411d8303165e) (w 0x18b4071887709aa 0xe2011c441000e 0x20c05c40298586 0x1dec16187971026)))) (q (q (q (w 0x40c0e881bb0502 0x1de43c187770ede 0x14343d485590d86 0x1e6c16180fb000e) (w 0x9c002877b0052 0x143bd80230f56 0x33c3d940238026 0xc0da826f0132)) (q (w 0x14cc3508bc90562 0x18b4071852100aa 0xe3c18cbf0806 0x2843d5840b1985) (w 0xc0038467005e 0x1b9432e876b08ce 0x4940a98441000e 0x1e6c50c81968007))) (q (q (w 0x8c00980050006 0x16370815a8007 0x6c1bc810702e9 0xd6c3d640078512) (w 0x15a009c0030f3a 0x1e843c184e501f2 0xbbc00b813705b2 0x4c220877b0f1e)) (q (w 0x5e00187ab01f6 0x150a00dc0a712c1 0x2e9c30d8391053e 0x45425d8627121e) (w 0x153c29c80238baa 0xc00080278f5a 0x5e3d5801701ea 0xc3ce80270f55))))) (q (q (q (q (w 0x65418940278002 0xa617d84e50e9a 0x1974188842904cd 0x1394014874b0626) (w 0x11e43d080298256 0x9c22081970c62 0x5e00b878f0f56 0x5ac1ed8a2306f1)) (q (w 0x2a4408181ad0a36 0x2ecc3bc82750102 0x126c19182e50e32 0x3e43cb80770f36) (w 0x1dec07580fb002e 0x149c1e740278f3a 0xa1422782550722 0x14042ea810b066a))) (q (q (w 0x1bcc1a183c48057 0x3440af8431133e 0x102c3f381930b12 0x18ac26884d30b9e) (w 0xac3cd83230952 0x1c07c87970022 0x1f428084630f06 0x1dec3ce80270f42)) (q (w 0x17dc2a780eb0f5a 0x1e00180fb002e 0x4603383e7044d 0x1a54533873914c1) (w 0x28e41748011004f 0x1e3c00b82dd0246 0x3e407d87970f3a 0x79c1334011800e)))) (q (q (q (w 0x248c0ac842913ca 0x1f5c330812305f6 0x109c00886b70d76 0x460c580070f1e) (w 0x1e3c0088a6f0f35 0x1c07c80170f2e 0xfa008c0171522 0x1754003815308b6)) (q (w 0x443d0850101f2 0x4600187ad0f3a 0x63406583df01a9 0x48c0338a9b12ae) (w 0xba401382e905f6 0x443cd83231472 0xb7407c879701f6 0x1e3c00b80070246))) (q (q (w 0x16ec174804e804f 0x1b4c55689230e62 0x1adc35d87d710fa 0x14dc09182dd004e) (w 0xc8c003878f002e 0x1e5c07d80110f36 0x1d841c8400781f2 0x28b2008c84711e6)) (q (w 0xf2c39185fb03ca 0x20bc0a48aff05ba 0x3ec29b81370e96 0x3e43cb878f002e) (w 0x4dc08b4027800e 0x9c3d0803b0f36 0x1dec3c7800701f6 0x5c54880f90f2e))))))) (q (q (q (q (q (q (w 0x2bc46c85a4804f 0x4dc2728aff0796 0xc3cb84410a6e 0x27cc3348a7e8057) (w 0x1c9433288cb0852 0x26644a286a70d5a 0x4ac16e82e90266 0x2c0c4402f85f6)) (q (w 0x79423c812b022e 0x5c17d8349062e 0x3e43cb8007004e 0x24e2003c78f01f6) (w 0x175c02c800904aa 0x21d40e3823e8017 0x18400581f1056e 0x2e2eb8179045a))) (q (q (w 0x71c0e589710515 0x5e00187ad02f2 0x5c54880a303a1 0x1e740a380430f56) (w 0x74200bc00702f2 0x7c40e3800901ee 0x5e438a829d062a 0x1dec18780030f5a)) (q (w 0x36a004c00702f2 0x243d18125022e 0x1c3d6800b0f36 0xc00b854f0a72) (w 0x90a003c23d0002 0xc3d6882f05d6 0x197401a86348013 0x2e27280290e96)))) (q (q (q (w 0x119c29283591261 0x9e00187ac802f 0x2d92014c4410025 0x19cc38e81a70322) (w 0x266409b84e50d5a 0x7843ce878305f6 0x1c3d580290f42 0x9c3d586ed01de)) (q (w 0xcc3cb40298f1e 0x107201ac79d0067 0x6a01cc00704d6 0x75c1438223106e) (w 0x20c285816d02a2 0x4dc01c8779035a 0x23cc52e83f90722 0xcc088880f0f2e))) (q (q (w 0x4003879b006a 0xa4548877b01de 0x6e3c780270f36 0x6c014c23b0ef5) (w 0x80c1ec401b8f36 0x91c2c3837b0b5e 0x10d42cd87e70b26 0x140c201862b01ce)) (q (w 0x1c17182d30722 0x8ec08586e70002 0x6c28687930f2e 0x6e3cd877b004e) (w 0x2c00380010031 0xce3d0878f0036 0x295a01ac4830f55 0x1c5c0d28ae3077a))))) (q (q (q (q (w 0x1c1c3ea849f0cea 0x49457f84470a96 0x4003801909ca 0x10a413384150182) (w 0xd438788ef1956 0x6c00c8125004e 0x98a01cc001000e 0x2b8c1e68bf3076e)) (q (w 0x1afc39087d105ba 0x197433286670faa 0x6c00c84e50072 0x40038027006a) (w 0x9c01a8a910316 0x1e72019c7a10066 0x170c30e401d803a 0xec4498859b0326))) (q (q (w 0x18ac42382550c9a 0x19742af8798806b 0xbec01a80d11956 0x54c5d6801d0f1e) (w 0x1c01980270036 0x44425f8010803b 0x8cc0cc401188ce 0x24c4139859b0b5e)) (q (w 0x211c32683b112ce 0xd6201862b045a 0xcbc5c1864d0761 0x20dc1b340398002) (w 0x21d40f7864d0c36 0x1344bb83b1061a 0x1cc01c8459002e 0x440da803500b2)))) (q (q (q (w 0x6c0a9862b060e 0x9c00e85d7045a 0x463cd87970066 0x64a00bc2f9000d) (w 0x5a403c8071005a 0x92415c801e8037 0x1a43ce8bf70836 0x1e9c015800707ce)) (q (w 0x1e843bc878f06d2 0x43d186ed0f56 0x2fdc20d8184803b 0x1e3c00e81ff0f3a) (w 0x1bb43d5811106d2 0x763bd80070002 0x5043e98b2d0095 0x1a24474892d004a))) (q (q (w 0x106c124808b06a2 0x1e3c0ff879d17ee 0x1eac0888369035a 0x1c000801d0dda) (w 0x4c65f401d8ef6 0x1e843c787830012 0xa40138011003a 0x64005878e8013)) (q (w 0x243d08001000e 0x14c12f8ac08017 0x1c8462e82dd079a 0x199c1f189110d7e) (w 0xd4c1a286630cca 0x1ac3d187ab17e2 0x1e8400080070032 0x44004800b0906)))))) (q (q (q (q (q (w 0x2a42004c79b004e 0x4140cf87ab035e 0x42c17184690dce 0x24013879b0ef6) (w 0x1714178815c8017 0x16542e98b190c46 0x14042ea803e8027 0xda40a9879d08b6)) (q (w 0x13643eb8012803b 0x1e9c0ad85a10cba 0x1c3f6812b00d6 0x57200fc62b0027) (w 0x7c3c740258fae 0x2c008879b003a 0x137a00ec009004e 0x944031401f84ba))) (q (q (w 0x13840da893104e6 0xab41b2845b04d2 0xdda014c0070c56 0x1eac03587a7024a) (w 0x400387a3052e 0x7c2fa40038006 0x24640ec81f5129e 0xe4426c85c50b8e)) (q (w 0x18ac21a86231862 0x1c3a78595045a 0x6644088778803f 0x1c08884bf1176) (w 0xa5c3d5822d1522 0xacc02880588057 0x22411f819903b2 0x97441b885f129e)))) (q (q (q (w 0x6ac26f83430136 0xac26c864d065a 0x7c178830d10ea 0x198c33787d51222) (w 0x16540928bf10cba 0xda4014879d0006 0x44005806b02a6 0x8b400480270c56)) (q (w 0xe3cd8007003a 0x1c00080190f41 0x2e21380028013 0x6b42038a2906f1) (w 0x2cbc12e8779042e 0x1c08182fb1472 0x1b429e84308023 0x4b42dd85eb051e))) (q (q (w 0xaa452a82dd007a 0x1f243af88b5055e 0x1aec3eb808d105a 0x1e0c00886b70d72) (w 0x78429b82fb05d6 0x1e5c3bd849b05d2 0x400380030f46 0x14e43d380230f56)) (q (w 0x9c3cb878f0abe 0x1bc36f40118002 0x24008879c8033 0x1e3c3d0808f0f42) (w 0x1fc438c40118006 0xb7400b805310a2 0xa3a00bc00305d2 0xabc1a684330f6e))))) (q (q (q (q (w 0x1f5c046882d0f92 0x23dc00b86b70d72 0x7843d580af0936 0x14e43d380230a6e) (w 0x9c17d87a30646 0x760008003000e 0xf7415e82090155 0xc8c51c801709d2)) (q (w 0x5e0018007139e 0x27840e083bf0031 0x20b441586d30e3a 0x1ae435d86bf0fae) (w 0xba44e780170d6e 0x165408a87ab006e 0x1e8c19182fb003a 0x2c0018007004e))) (q (q (w 0x32fa00bc18b0002 0x401385390046 0x165408a8cbe8033 0x5c3c180270032) (w 0x1e84004879d0f1e 0x1e843c7808f0022 0xfec05b40118006 0xc2c22181b90126)) (q (w 0x40c08380f70092 0x1fc16080150236 0x21ac161814300ea 0x443ce80090ef6) (w 0x65a00ac0270f2e 0x5e00184e51726 0xcac00b82eb0455 0x4e438c882d001a)))) (q (q (q (w 0x126c3d184e516ca 0x540008003032e 0xb7417940158f42 0x1ae438c84b3000e) (w 0x120c3d5849b049a 0xb0c3d087a30646 0x243bd800f05e2 0x400185d70f3a)) (q (w 0x2601380150022 0x126c416871916c9 0xc8c0048197001a 0xc3d080150f46) (w 0x32fc3c140098002 0x2423083a702ae 0x2a42006c0270f2e 0x3e00580f50062))) (q (q (w 0x1e5c3d1802f01d1 0x3c3bd80010006 0x1e3c07a879d0f2e 0x1934298400f8016) (w 0x2142008c1b107fe 0x13d427781bd0742 0x84c32f82f505fe 0x9ac477836f000a)) (q (w 0xc092840d00ca 0xdfc2854005800e 0x18ac00881b112ce 0x3440d040158806) (w 0x193428e87530122 0x6c4008801509b2 0x100c3d180050ef2 0x1dec3ce81250c56))))))))) (q (q (q (q (w 0x2a4400080030062 0x1e5c007855f0f4e 0x9c00680f50012 0x41429840058016) (w 0x3623181af059e 0xc8c17d804100bd 0x1c001806b0f46 0x343bd8bad0002)) (q (w 0x14040028c190f56 0x9c3c780090c56 0x14bc3d5400d800e 0x3c0068a90801f) (w 0x16a006c0270012 0x1c00187a30082 0x130c04b40158002 0x18841fe81cf067e))) (q (q (w 0x18ac28085d50a0a 0xcda00bc0010016 0x142406688b10b2a 0x1de406881b1073e) (w 0xbc40208015137a 0x1dec0358021002e 0x3c006833906ca 0x1419183690c56)) (q (w 0x9c00485010f46 0x40058003000e 0x4bc29a87b6801b 0x1ae43eb80250f92) (w 0x1152007c0070d6e 0x442d782350036 0x2cbc18d877904ba 0x3d43d182e9001e)))) (q (q (q (w 0x174c081862b10ee 0x1e9c3a781050b2a 0x103417d813708e2 0x2c000878f0f3a) (w 0x340028003000e 0x1dea007c009004e 0x24315800f0026 0x1e3c002800d0f3a)) (q (w 0x764215400f804e 0x2c640dd829d0f4e 0x60c12a82a10e2a 0x40c16187a312ce) (w 0x1d42009c0010006 0x130c19f8715012e 0x4c32683fd012a 0x18ac11683690586))) (q (q (w 0x1582009c0010016 0x325c16e87790f96 0x1afc008897d18ba 0xf6c41689110daa) (w 0x63432f86630cca 0x11cc03581250ed6 0xda431580130ef6 0x1e7407a87a30646)) (q (w 0x4003800b0006 0x340138009001e 0x3407a8a91000a 0x16) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h116 h120 h122 h124 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2748102 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z986 u81 81),(R u120 Z2053 120),Z3198⟩,⟨Z184,(R u57 Z1251 57),Z2299,Z3510⟩,⟨Z496,(R u32 Z1562 32),Z2414,Z3719⟩,⟨Z650,Z1866,(R u120 Z2795 120),Z3954⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1066 85),(R u121 Z2102 121),Z3260⟩,⟨(R Z323 u5 5),(R (R Z1339 u94 94) u122 122),Z2344,Z3569⟩,⟨(R u15 Z517 15),Z1724,Z2465,Z3764⟩,⟨(R Z723 u94 94),(R u37 Z1913 37),Z2851,(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1133 21),Z2170,Z3331⟩,⟨(R u1 Z411 1),Z1422,Z2369,Z3619⟩,⟨Z547,(R Z1763 u97 97),(R (R Z2563 u52 52) u58 58),Z3817⟩,⟨Z899,(R u37 Z1970 37),(R u121 Z2937 121),Z899⟩⟩,⟨⟨Z156,Z1188,Z2254,Z3434⟩,⟨Z472,(R u32 (R u30 Z1511 30) 32),Z2387,Z3666⟩,⟨Z596,Z1809,(R u120 (R u116 Z2680 116) 120),Z3875⟩,⟨Z945,Z2020,(R u57 Z3106 57),Z945⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1001,(R u120 Z2057 120),(R (R Z3209 u94 94) u122 122)⟩,⟨Z192,(R u121 Z1271 121),(R u101 Z2317 101),Z3517⟩,⟨Z500,(R u15 Z1572 15),(R Z2430 u79 79),Z3733⟩,⟨(R (R Z670 u69 69) u79 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2806,Z4033⟩⟩,⟨⟨(R u65 Z70 65),(R u30 (R u21 Z1081 21) 30),Z2135,Z3293⟩,⟨(R (R Z347 u69 69) u79 79),(R (R Z1363 u28 28) u59 59),Z2348,Z3575⟩,⟨Z521,Z1729,Z2482,Z3780⟩,⟨(R (R u15 Z748 15) u16 16),(R u101 Z1936 101),(R u120 (R u116 Z2897 116) 120),Z4152⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨(R u65 Z434 65),(R (R Z1445 u96 96) u124 124),Z2373,Z3639⟩,⟨(R Z559 u79 79),Z1773,(R u116 Z2583 116),Z3824⟩,⟨Z922,(R u101 Z1986 101),(R u121 Z2941 121),Z922⟩⟩,⟨⟨Z160,(R u32 Z1196 32),Z2262,Z3445⟩,⟨Z477,(R u32 (R u30 Z1515 30) 32),(R u15 Z2391 15),Z3689⟩,⟨Z611,Z1818,(R u120 (R u116 Z2692 116) 120),Z3879⟩,⟨(R Z957 u17 17),(R Z2034 u56 56),(R u57 Z3118 57),(R Z957 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1014 u28 28) u52 52),(R u57 Z2074 57),(R (R Z3233 u59 59) u64 64)⟩,⟨Z288,Z1288,Z2332,Z3524⟩,⟨Z504,(R (R Z1600 u79 79) u96 96),(R (R Z2456 u44 44) u64 64),Z3747⟩,⟨(R u30 Z681 30),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2829 u53 53) u56 56),Z4064⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1108 85),(R Z2142 u58 58),Z3318⟩,⟨Z380,(R Z1367 u59 59),Z2358,Z3602⟩,⟨Z528,Z1752,Z2486,Z3786⟩,⟨Z818,(R u101 Z1941 101),(R u57 Z2923 57),Z818⟩⟩,⟨⟨Z139,(R u85 Z1158 85),Z2218,Z3384⟩,⟨Z459,(R u30 (R u21 Z1455 21) 30),Z2377,Z3653⟩,⟨(R Z564 u79 79),Z1785,Z2606,Z3835⟩,⟨Z927,(R u101 Z1997 101),(R (R u121 Z2945 121) u122 122),Z927⟩⟩,⟨⟨Z172,Z1220,(R Z2272 u124 124),Z3463⟩,⟨Z481,Z1553,(R u15 Z2398 15),Z3703⟩,⟨Z615,Z1831,Z2771,Z3883⟩,⟨Z970,(R u120 Z2045 120),(R u121 Z3138 121),Z970⟩⟩⟩,⟨⟨⟨Z61,(R u21 Z1050 21),(R Z2086 u33 33),(R Z3237 u59 59)⟩,⟨(R Z298 u69 69),Z1328,Z2340,Z3557⟩,⟨Z512,(R u32 (R u30 Z1608 30) 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3759⟩,⟨Z708,(R u37 Z1908 37),(R u120 Z2839 120),Z4115⟩⟩,⟨⟨(R u1 Z99 1),Z1129,(R Z2166 u122 122),Z3323⟩,⟨Z403,Z1390,Z2365,Z3615⟩,⟨Z532,Z1758,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3792⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1960 37),(R u57 Z2927 57),(R (R Z827 u79 79) u96 96)⟩⟩,⟨⟨Z150,(R u85 Z1170 85),Z2222,Z3417⟩,⟨Z466,(R u32 (R u30 Z1501 30) 32),Z2382,Z3660⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1798,(R (R Z2618 u52 52) u59 59),Z3861⟩,⟨Z936,Z2009,(R u121 Z3039 121),Z936⟩⟩,⟨⟨Z178,Z1235,Z2276,Z3500⟩,⟨Z489,(R u32 Z1558 32),(R u15 Z2402 15),Z3713⟩,⟨(R u15 Z619 15),(R (R Z1844 u44 44) u52 52),(R u120 Z2790 120),(R (R Z3915 u60 60) u124 124)⟩,⟨Z982,(R u120 Z2049 120),Z3166,Z982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z989,(R u120 Z2054 120),(R Z3205 u122 122)⟩,⟨Z185,(R Z1256 u17 17),(R u101 Z2304 101),Z3512⟩,⟨Z497,(R u32 (R u15 Z1563 15) 32),Z2416,Z3721⟩,⟨Z651,(R u37 Z1873 37),Z2797,(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z67 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2106 121),Z3261⟩,⟨Z332,(R (R Z1340 u94 94) u122 122),Z2345,Z3570⟩,⟨(R u15 Z518 15),Z1726,Z2471,Z3775⟩,⟨(R u15 Z743 15),Z1931,(R u120 (R u116 Z2886 116) 120),(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1140 21),Z2188,Z3333⟩,⟨(R u1 Z415 1),Z1423,Z2370,Z3620⟩,⟨Z548,Z1765,(R (R Z2565 u52 52) u58 58),Z3820⟩,⟨Z903,(R u37 Z1971 37),(R u121 Z2938 121),Z903⟩⟩,⟨⟨Z157,(R u32 Z1190 32),Z2256,Z3436⟩,⟨Z473,(R u32 (R u30 Z1512 30) 32),Z2388,Z3668⟩,⟨Z597,Z1810,(R u120 (R u116 Z2685 116) 120),Z3876⟩,⟨Z946,Z2022,(R u57 Z3111 57),Z946⟩⟩⟩,⟨⟨⟨Z35,(R Z1010 u28 28),Z2064,(R (R Z3210 u94 94) u122 122)⟩,⟨Z193,(R u121 Z1274 121),Z2325,Z3519⟩,⟨Z501,(R u15 Z1573 15),(R Z2432 u79 79),Z3735⟩,⟨Z671,(R u101 Z1889 101),Z2823,Z4039⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1083 21),(R (R Z2138 u44 44) u58 58),(R u120 Z3298 120)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1364 u28 28) u59 59),Z2353,Z3577⟩,⟨Z522,Z1732,Z2483,Z3782⟩,⟨(R (R u15 Z749 15) u16 16),(R u101 Z1937 101),(R u120 (R u116 Z2898 116) 120),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1145 21),(R (R Z2195 u44 44) u59 59),Z3339⟩,⟨(R u65 Z437 65),(R (R Z1446 u96 96) u124 124),Z2374,Z3641⟩,⟨(R Z560 u79 79),Z1774,Z2586,Z3825⟩,⟨Z923,(R u101 Z1988 101),(R u121 Z2942 121),Z923⟩⟩,⟨⟨Z161,(R u32 Z1199 32),Z2264,Z3446⟩,⟨Z478,(R u32 (R u30 Z1516 30) 32),(R u15 Z2392 15),Z3690⟩,⟨Z612,Z1819,(R (R u116 Z2697 116) u124 124),Z3880⟩,⟨(R Z959 u17 17),(R Z2035 u56 56),(R u57 Z3124 57),(R Z959 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1015 u28 28) u52 52),(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64)⟩,⟨Z289,Z1296,Z2333,Z3525⟩,⟨Z505,(R (R Z1602 u79 79) u96 96),(R (R Z2457 u16 16) u44 44),Z3749⟩,⟨(R u30 Z688 30),Z1905,(R (R Z2830 u53 53) u56 56),Z4103⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1109 85),(R (R Z2143 u44 44) u58 58),Z3319⟩,⟨Z400,Z1373,Z2359,Z3603⟩,⟨(R u15 Z529 15),Z1753,Z2487,Z3787⟩,⟨Z821,Z1957,(R u57 Z2924 57),Z821⟩⟩,⟨⟨Z141,(R u85 Z1166 85),Z2219,Z3385⟩,⟨Z460,(R u21 Z1458 21),Z2378,Z3654⟩,⟨Z565,(R Z1788 u33 33),Z2613,Z3840⟩,⟨Z928,(R u101 Z1998 101),(R u121 Z3036 121),Z928⟩⟩,⟨⟨Z174,(R u120 Z1224 120),(R Z2273 u124 124),Z3465⟩,⟨Z484,(R u32 Z1554 32),Z2399,Z3707⟩,⟨Z616,(R (R Z1839 u44 44) u52 52),(R (R Z2775 u53 53) u56 56),Z3885⟩,⟨Z971,Z2046,(R u121 Z3143 121),Z971⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2093 121),Z3257⟩,⟨Z300,(R (R Z1336 u94 94) u122 122),Z2341,Z3563⟩,⟨(R u15 Z513 15),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3760⟩,⟨(R Z718 u94 94),(R u37 Z1909 37),(R u120 Z2840 120),(R (R Z4121 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1130 21),(R Z2167 u122 122),Z3325⟩,⟨Z404,Z1391,Z2366,Z3616⟩,⟨Z541,(R Z1760 u97 97),Z2541,Z3810⟩,⟨Z883,(R u37 Z1961 37),(R u57 Z2928 57),Z883⟩⟩,⟨⟨Z151,Z1180,Z2250,Z3418⟩,⟨Z469,(R u32 (R u30 Z1503 30) 32),Z2383,Z3661⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1799,Z2646,Z3866⟩,⟨Z941,Z2011,(R u121 Z3040 121),Z941⟩⟩,⟨⟨Z180,(R u57 Z1239 57),(R u37 Z2285 37),Z3505⟩,⟨Z491,(R u32 (R u15 Z1559 15) 32),Z2409,Z3715⟩,⟨(R u15 Z621 15),(R u116 Z1847 116),(R u120 Z2792 120),(R (R Z3937 u60 60) u124 124)⟩,⟨(R Z983 u81 81),Z2050,(R u30 Z3178 30),(R Z983 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z990,Z2055,(R (R Z3206 u94 94) u122 122)⟩,⟨Z187,(R u121 Z1265 121),(R u101 Z2311 101),Z3514⟩,⟨Z498,Z1566,Z2420,Z3722⟩,⟨Z654,(R u37 Z1875 37),Z2798,Z3959⟩⟩,⟨⟨(R u65 Z68 65),(R u30 (R u21 Z1078 21) 30),(R u121 Z2109 121),Z3262⟩,⟨Z333,Z1341,Z2346,Z3572⟩,⟨(R u15 Z519 15),Z1727,Z2476,Z3776⟩,⟨(R (R u15 Z746 15) u16 16),(R u101 Z1933 101),(R u120 (R u116 Z2890 116) 120),Z4147⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1142 21),(R (R Z2191 u44 44) u59 59),Z3334⟩,⟨(R u1 Z417 1),Z1428,Z2371,Z3632⟩,⟨Z554,Z1770,(R Z2566 u58 58),Z3821⟩,⟨(R Z908 u17 17),(R u37 Z1974 37),(R u121 Z2939 121),(R Z908 u17 17)⟩⟩,⟨⟨Z158,(R u32 Z1193 32),Z2258,Z3437⟩,⟨Z474,(R u32 (R u30 Z1513 30) 32),(R u15 Z2389 15),Z3670⟩,⟨Z603,Z1811,(R u120 (R u116 Z2686 116) 120),Z3877⟩,⟨Z954,Z2026,(R u57 Z3112 57),Z954⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1011 u28 28) u52 52),(R u57 Z2067 57),Z3211⟩,⟨Z284,(R u121 Z1277 121),Z2329,Z3521⟩,⟨Z502,Z1592,Z2435,Z3742⟩,⟨(R u30 Z677 30),(R u101 Z1891 101),Z2824,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z87,(R u30 (R u21 Z1085 21) 30),(R (R Z2140 u44 44) u58 58),(R u120 Z3304 120)⟩,⟨Z353,(R (R Z1365 u28 28) u59 59),Z2354,Z3578⟩,⟨(R u15 Z524 15),(R Z1734 u33 33),Z2484,Z3783⟩,⟨Z814,(R u101 Z1938 101),(R u120 (R u116 Z2903 116) 120),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1156 85),Z2215,Z3341⟩,⟨(R u65 Z443 65),(R u30 (R u21 Z1449 21) 30),Z2375,Z3651⟩,⟨(R Z561 u79 79),Z1775,(R Z2592 u122 122),Z3830⟩,⟨Z924,(R u101 Z1995 101),(R u121 Z2943 121),Z924⟩⟩,⟨⟨Z163,(R Z1205 u56 56),Z2267,Z3449⟩,⟨Z479,(R u30 Z1518 30),Z2394,Z3691⟩,⟨Z613,Z1822,Z2753,Z3881⟩,⟨(R Z962 u17 17),Z2042,(R u121 Z3132 121),(R Z962 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u116 Z1030 116),(R u57 Z2080 57),(R Z3235 u64 64)⟩,⟨Z291,(R u30 Z1305 30),Z2335,Z3545⟩,⟨Z506,(R (R Z1603 u79 79) u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3756⟩,⟨(R u30 Z690 30),(R u37 Z1906 37),(R u120 Z2837 120),Z4105⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1112 85),Z2161,Z3321⟩,⟨Z401,Z1388,Z2361,Z3613⟩,⟨(R u15 Z530 15),Z1755,Z2488,Z3789⟩,⟨(R (R Z824 u79 79) u96 96),Z1958,(R u57 Z2925 57),(R (R Z824 u79 79) u96 96)⟩⟩,⟨⟨Z146,(R u85 Z1167 85),Z2220,Z3390⟩,⟨Z462,(R u85 Z1484 85),Z2380,Z3656⟩,⟨(R (R Z586 u16 16) u28 28),(R Z1791 u33 33),(R (R Z2615 u52 52) u59 59),Z3841⟩,⟨Z929,(R u101 Z1999 101),(R u121 Z3037 121),Z929⟩⟩,⟨⟨Z175,(R u120 Z1227 120),(R Z2274 u124 124),Z3467⟩,⟨Z486,(R u32 (R u15 Z1556 15) 32),(R u15 Z2400 15),Z3708⟩,⟨Z617,(R (R Z1842 u44 44) u52 52),(R (R Z2776 u53 53) u56 56),Z3886⟩,⟨Z980,(R u120 Z2047 120),(R u121 Z3144 121),Z980⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1060 85),(R u121 Z2096 121),Z3258⟩,⟨(R u15 Z308 15),(R (R Z1337 u94 94) u122 122),Z2342,Z3564⟩,⟨Z515,Z1712,Z2462,Z3762⟩,⟨(R Z720 u94 94),(R u37 Z1910 37),(R u120 Z2841 120),(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1131 21),(R Z2168 u122 122),Z3327⟩,⟨Z405,Z1392,Z2367,Z3617⟩,⟨Z542,(R Z1761 u97 97),Z2560,Z3813⟩,⟨Z896,(R u37 Z1962 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z896⟩⟩,⟨⟨Z152,Z1182,Z2251,Z3432⟩,⟨Z470,(R u32 (R u30 Z1504 30) 32),Z2385,Z3663⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1800,(R u120 (R u116 Z2674 116) 120),Z3868⟩,⟨Z943,Z2016,(R u121 Z3041 121),Z943⟩⟩,⟨⟨Z181,(R u57 Z1245 57),(R u37 Z2287 37),Z3508⟩,⟨Z492,(R u32 Z1560 32),Z2411,Z3716⟩,⟨(R u15 Z622 15),(R u116 Z1858 116),(R u120 Z2793 120),Z3944⟩,⟨(R Z984 u81 81),(R u120 Z2051 120),(R (R Z3179 u58 58) u64 64),(R Z984 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z992,(R u120 Z2056 120),(R (R Z3207 u94 94) u122 122)⟩,⟨Z191,(R u121 Z1268 121),(R u101 Z2313 101),Z3515⟩,⟨Z499,Z1571,Z2425,Z3724⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1879 37),(R Z2804 u117 117),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1080 21),Z2117,(R u120 Z3292 120)⟩,⟨Z336,Z1358,Z2347,Z3574⟩,⟨Z520,Z1728,Z2477,Z3778⟩,⟨(R (R u15 Z747 15) u16 16),(R u101 Z1935 101),(R u120 (R u116 Z2896 116) 120),(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1143 21),(R (R Z2193 u44 44) u59 59),Z3335⟩,⟨(R u1 Z421 1),Z1434,Z2372,Z3635⟩,⟨Z558,Z1771,(R (R Z2567 u52 52) u58 58),Z3823⟩,⟨Z920,(R u101 Z1985 101),(R u121 Z2940 121),Z920⟩⟩,⟨⟨Z159,Z1194,Z2260,Z3439⟩,⟨Z475,(R u32 (R u30 Z1514 30) 32),Z2390,Z3672⟩,⟨Z610,(R Z1814 u97 97),(R u116 Z2689 116),Z3878⟩,⟨Z956,Z2029,(R u57 Z3117 57),Z956⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1013 u28 28) u52 52),(R u57 Z2070 57),(R (R Z3232 u59 59) u64 64)⟩,⟨Z287,(R u121 Z1280 121),Z2330,Z3522⟩,⟨Z503,Z1597,Z2437,Z3746⟩,⟨Z678,(R u101 Z1895 101),Z2826,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z88,(R u85 Z1103 85),(R (R Z2141 u44 44) u58 58),Z3317⟩,⟨Z372,(R (R Z1366 u28 28) u59 59),Z2356,Z3579⟩,⟨(R u15 Z525 15),Z1749,Z2485,Z3784⟩,⟨Z816,(R u101 Z1939 101),(R u120 Z2909 120),Z816⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1157 85),Z2217,Z3351⟩,⟨Z455,(R u30 (R u21 Z1452 21) 30),Z2376,Z3652⟩,⟨(R Z563 u79 79),Z1782,Z2594,Z3833⟩,⟨Z926,(R u101 Z1996 101),(R u121 Z2944 121),Z926⟩⟩,⟨⟨Z164,(R u120 Z1218 120),(R Z2270 u124 124),Z3460⟩,⟨Z480,(R u30 Z1525 30),(R u15 Z2395 15),Z3696⟩,⟨Z614,Z1825,Z2770,Z3882⟩,⟨Z967,(R u120 Z2043 120),(R u121 Z3137 121),Z967⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1044 21),(R u57 Z2083 57),(R (R Z3236 u59 59) u64 64)⟩,⟨Z293,(R (R Z1312 u28 28) u58 58),Z2336,Z3546⟩,⟨Z507,(R (R Z1604 u79 79) u96 96),(R (R Z2459 u16 16) u64 64),Z3758⟩,⟨Z698,(R u37 Z1907 37),(R u120 Z2838 120),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1128 u94 94),(R Z2164 u122 122),Z3322⟩,⟨Z402,Z1389,Z2362,Z3614⟩,⟨(R u15 Z531 15),Z1757,(R u57 Z2490 57),Z3791⟩,⟨(R (R Z826 u79 79) u96 96),(R u37 Z1959 37),(R u57 Z2926 57),(R (R Z826 u79 79) u96 96)⟩⟩,⟨⟨Z149,(R u85 Z1168 85),Z2221,Z3412⟩,⟨Z463,(R u85 Z1487 85),Z2381,Z3658⟩,⟨(R (R Z587 u16 16) u44 44),Z1796,(R (R Z2616 u52 52) u59 59),Z3854⟩,⟨(R Z932 u81 81),(R u101 Z2000 101),(R u121 Z3038 121),(R Z932 u81 81)⟩⟩,⟨⟨Z176,(R Z1229 u96 96),(R Z2275 u124 124),Z3491⟩,⟨Z488,(R u32 Z1557 32),(R u15 Z2401 15),Z3712⟩,⟨Z618,(R (R Z1843 u44 44) u52 52),(R (R Z2777 u53 53) u56 56),Z3896⟩,⟨Z981,Z2048,Z3158,Z981⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1062 85),(R u121 Z2100 121),Z3259⟩,⟨(R u15 Z309 15),(R Z1338 u122 122),Z2343,Z3568⟩,⟨Z516,Z1723,Z2464,Z3763⟩,⟨(R Z722 u94 94),(R u37 Z1911 37),Z2849,Z4132⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1132 21),(R Z2169 u122 122),Z3328⟩,⟨(R u1 Z408 1),Z1393,Z2368,Z3618⟩,⟨Z546,(R Z1762 u97 97),(R (R Z2562 u52 52) u58 58),Z3816⟩,⟨Z898,(R u37 Z1969 37),(R u121 Z2935 121),Z898⟩⟩,⟨⟨Z155,(R u32 Z1187 32),Z2253,Z3433⟩,⟨Z471,(R u30 Z1507 30),(R u15 Z2386 15),Z3665⟩,⟨Z592,Z1808,(R u120 (R u116 Z2679 116) 120),Z3874⟩,⟨Z944,Z2018,Z3105,Z944⟩⟩,⟨⟨Z182,(R u57 Z1248 57),(R u37 Z2290 37),Z3509⟩,⟨Z495,(R u32 (R u15 Z1561 15) 32),Z2413,Z3718⟩,⟨(R Z643 u5 5),(R u116 Z1864 116),(R u120 Z2794 120),Z3950⟩,⟨(R Z985 u81 81),Z2052,Z3192,(R Z985 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
