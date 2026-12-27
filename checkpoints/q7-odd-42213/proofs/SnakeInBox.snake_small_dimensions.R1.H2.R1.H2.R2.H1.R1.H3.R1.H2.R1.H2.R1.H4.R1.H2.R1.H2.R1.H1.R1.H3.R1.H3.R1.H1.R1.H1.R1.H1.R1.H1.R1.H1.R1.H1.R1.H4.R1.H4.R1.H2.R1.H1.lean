import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302156388) (lf 57349) (lf 57349)) (lf 8412490009117514285188) (lf 127007486173319) (lf 876643)) (node (node (lf 11342520455) (lf 126458065109076) (lf 11342520455) (lf 11342520455)) (lf 1433763) (lf 663631) (lf 16980549845)) (node (lf 10182836931262867980292) (lf 12282388627) (lf 8255152219) (lf 3227925)) (node (lf 33537319477275) (lf 33538661785629) (lf 59930162274341) (lf 85771570872336))) (node (node (node (lf 873787397950718084) (lf 117659019165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 1679555) (lf 139104127590573)) (node (node (lf 918828891648401540) (lf 136354475212896) (lf 918828891648401540) (lf 918828891648401540)) (lf 11611185293) (lf 6107603027) (lf 2056315)) (node (lf 117110136348821) (lf 99517749035156) (lf 53332555767837) (lf 3326245)) (node (lf 34636831121435) (lf 12819292335) (lf 61029808365639) (lf 86871887822876))) (node (node (node (lf 11074183301) (lf 12080472116) (lf 11074183301) (lf 11074183301)) (lf 31339370061861) (lf 6241755149) (lf 7449976881)) (node (lf 2951623176328392572936) (lf 11879702671) (lf 46734747664404) (lf 141304224768237)) (node (lf 10671546503) (lf 105015642841255) (lf 139103322218701) (lf 3277117)) (node (lf 1297089471455674396) (lf 680003) (lf 9076870067985174806694) (lf 10603487262))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 128104447385737) (lf 5302181903) (lf 2007219)) (node (lf 10134659219) (lf 11879702673) (lf 14967038103) (lf 17249018081)) (node (lf 10067542152) (lf 4228358203) (lf 6510313504) (lf 3342667)) (node (lf 55528894341157) (lf 125908377182341) (lf 66527500738601) (lf 11275624488)))) (node (node (node (node (lf 286727) (lf 1925155) (lf 286727) (lf 286727)) (lf 30239724216359) (lf 1035945575395639430) (lf 1925347)) (node (node (lf 756683911430455428) (lf 138552693194836) (lf 756683911430455428) (lf 756683911430455428)) (lf 1925307) (lf 6510223437) (lf 16443416757)) (node (lf 14295408787) (lf 33538661834773) (lf 14967070875) (lf 3227927)) (node (lf 51129505521685) (lf 11658617006051033448476) (lf 486445941139210276) (lf 92368640737296))) (node (node (node (lf 4630585349) (lf 11275165736) (lf 4630585349) (lf 4630585349)) (lf 100617059360903) (lf 1794255) (lf 1957999)) (node (node (lf 96216999387271) (lf 15772450916) (lf 96216999387271) (lf 96216999387271)) (lf 1433647) (lf 14698586323) (lf 1007707)) (node (lf 30238650327059) (lf 1098977826827436180) (lf 68725718556749) (lf 3326247)) (node (lf 122606218076303) (lf 105015642808479) (lf 495453140528414758) (lf 98966515908636))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 3837174995301750325284) (lf 14027432077) (lf 59380607877168)) (node (lf 97316511015049) (lf 16040452263) (lf 9003002017000365523092) (lf 1153060609606975708)) (node (lf 14429642887) (lf 855784546461073558) (lf 139103053652125) (lf 3277119)) (node (lf 417827) (lf 1728707) (lf 7047274597) (lf 100066161770526))) (node (node (node (lf 13355901063) (lf 15302418532) (lf 13355901063) (lf 13355901063)) (lf 1044928033423917192) (lf 14966989007) (lf 2023603)) (node (lf 10403111059) (lf 11879653521) (lf 15101255893) (lf 3195139)) (node (lf 102815008792731) (lf 4228341787) (lf 15101305041) (lf 3318163)) (node (lf 88255274414894044026257412) (lf 1630279) (lf 860201) (lf 12215148598)))) (node (node (node (node (lf 1204357) (lf 16644333688) (lf 1204357) (lf 1204357)) (lf 30239724199943) (lf 5436383241) (lf 7315693645)) (node (node (lf 95117487743109) (lf 14362173526) (lf 95117487743109) (lf 95117487743109)) (lf 4094042157) (lf 663569) (lf 16577781943)) (node (lf 10537312389) (lf 33538661720085) (lf 53332555817045) (lf 3211553)) (node (lf 51131384569877) (lf 4228341791) (lf 130307497435301) (lf 116557896908816))) (node (node (node (lf 2508919334607006007301) (lf 100067638165556) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 6715398561535624495238) (lf 1053962173398220994) (lf 909391)) (node (node (lf 96217938911367) (lf 15772467302) (lf 96217938911367) (lf 96217938911367)) (lf 4228243495) (lf 8043744303020015894674) (lf 1135045110511911098)) (node (lf 47830836371463) (lf 34638307680279) (lf 105180088500219139439820828) (lf 3260715)) (node (lf 999903581552459926) (lf 17181425840) (lf 128108608413863) (lf 117658213859356))) (node (node (node (lf 4764852231) (lf 125356540198966) (lf 4764852231) (lf 4764852231)) (lf 3837174995301750308872) (lf 15906611405) (lf 811091)) (node (lf 936845489248256140) (lf 8781505959783715618958) (lf 5839142934) (lf 8255299647)) (node (lf 100615985488007) (lf 1107989974220062870) (lf 122610245099679) (lf 3342661)) (node (lf 1466531) (lf 6778626117) (lf 7047274537) (lf 123155906297886))) (node (node (node (lf 1140924423) (lf 1925315) (lf 1140924423) (lf 1140924423)) (lf 368675) (lf 16040714439) (lf 1859795)) (node (lf 1220629) (lf 3959857203) (lf 2040023) (lf 3293443)) (node (lf 120409073885339) (lf 12819325083) (lf 6913040483) (lf 3309923)) (node (lf 99517145063557) (lf 6912925767) (lf 136904835915945) (lf 1597603)))) (node (node (node (node (lf 1335431) (lf 100066832859176) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 57179973910536) (lf 7315497005)) (node (node (lf 95118293049477) (lf 125359358771296) (lf 95118293049477) (lf 95118293049477)) (lf 7315365933) (lf 123159329751184) (lf 17249018101)) (node (lf 14295408773) (lf 270245118056103956) (lf 51133398294557) (lf 3178789)) (node (lf 120956816408724) (lf 4228243487) (lf 9003056068993060733092) (lf 126453501706256))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 7315529805) (lf 131407143362735)) (node (node (lf 927837190414786694) (lf 16644923512) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 46734814781461) (lf 68727664902236)) (node (lf 10256777031044682629126) (lf 279253966913945622) (lf 139103053766869) (lf 3211569)) (node (lf 53328528793629) (lf 2097328) (lf 9076870068535266394278) (lf 10469859356))) (node (node (node (lf 9597689991) (lf 136351656640566) (lf 9597689991) (lf 9597689991)) (lf 128104984289447) (lf 1695823) (lf 2023669)) (node (lf 1543675923) (lf 3288702993) (lf 14430134471) (lf 901182)) (node (lf 7896026205551422750854) (lf 66524279136297) (lf 1843297) (lf 3195211)) (node (lf 55528357437477) (lf 6778560517) (lf 8121032805) (lf 15771877406))) (node (node (node (lf 2751602697) (lf 16913031292) (lf 2751602697) (lf 2751602697)) (lf 1433773) (lf 16040714383) (lf 16980582645)) (node (lf 29139004465157) (lf 12282405043) (lf 2040033) (lf 3260681)) (node (lf 981886983818403986) (lf 1126004372998078618) (lf 1876069) (lf 3285391)) (node (lf 125906229502117) (lf 56630687883271) (lf 136355080077480) (lf 14362632278))))) (node (node (node (node (node (lf 155653) (lf 15435874339) (lf 155653) (lf 155653)) (lf 8412526037914533249156) (lf 127008023044231) (lf 1007723)) (node (node (lf 9731907717) (lf 14227955796) (lf 9731907717) (lf 9731907717)) (lf 1532079) (lf 6510223439) (lf 16980549813)) (node (lf 10182981046450943836164) (lf 12550824083) (lf 549489738181656602) (lf 3277077)) (node (lf 33537051025429) (lf 68723570810925) (lf 486445941139456068) (lf 86871082516496))) (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 100616656707719) (lf 1794253) (lf 139104127393965)) (node (node (lf 918828892453707908) (lf 138553498501216) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 5704933395) (lf 1024123)) (node (lf 117110136283269) (lf 134152566751396) (lf 68725987057741) (lf 3211559)) (node (lf 34636831121431) (lf 12819292319) (lf 56631493189671) (lf 10469269532))) (node (node (node (lf 13221666949) (lf 15772057652) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 14027432133) (lf 60480388137040)) (node (lf 2951695233922430500872) (lf 16040468655) (lf 50583239688212) (lf 141304224653533)) (node (lf 12282224791) (lf 100617327796375) (lf 139103322218653) (lf 3326269)) (node (lf 1335331) (lf 811075) (lf 1908841) (lf 10940039198))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 128104984289417) (lf 7449731087) (lf 2056439)) (node (lf 10403094675) (lf 11879686313) (lf 14430036119) (lf 141304157634784)) (node (lf 17044376608787) (lf 4094124083) (lf 6510215200) (lf 3178845)) (node (lf 55528357404677) (lf 954875284410613892) (lf 7047258153) (lf 12080021539)))) (node (node (node (node (lf 286739) (lf 1335403) (lf 286739) (lf 286739)) (lf 56628003282983) (lf 5436399685) (lf 2056427)) (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 1053944579064430754) (lf 5436448785) (lf 16712130791)) (node (lf 99516339626131) (lf 29140480991253) (lf 14698569883) (lf 3277079)) (node (lf 51129505521677) (lf 11658900734477227884572) (lf 130307497681061) (lf 98965710602256))) (node (node (node (lf 2483200005) (lf 15771959336) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 1925327) (lf 909415)) (node (node (lf 113809185431687) (lf 136354743648356) (lf 113809185431687) (lf 113809185431687)) (lf 3288719399) (lf 14295916691) (lf 1007675)) (node (lf 47830836371475) (lf 134152566636692) (lf 51132995575837) (lf 3162411)) (node (lf 122608365592731) (lf 860289795624386718) (lf 468430992672604198) (lf 100066027552796))) (node (node (node (lf 1543577607) (lf 116560447045686) (lf 1543577607) (lf 1543577607)) (lf 3837138962656239321096) (lf 14832738501) (lf 1007715)) (node (lf 97316510998665) (lf 12819226767) (lf 1761367) (lf 1153060609606910172)) (node (lf 14429905047) (lf 1107989974220161190) (lf 9298167940976811344076) (lf 3309887)) (node (lf 811043) (lf 1859779) (lf 57731273498665) (lf 13087522846))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957384) (lf 16040730831) (lf 2056419)) (node (lf 12013756563) (lf 797232803100295312) (lf 16711868629) (lf 3227907)) (node (lf 120407194837147) (lf 8254906427) (lf 17248821469) (lf 3162467)) (node (lf 99517413531813) (lf 5839118407) (lf 8121032745) (lf 548899)))) (node (node (node (node (lf 1335429) (lf 16912449571) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 57179973926980) (lf 7315693613)) (node (node (lf 95118293082253) (lf 15772336214) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 6510223377) (lf 16577650871)) (node (lf 12147990677) (lf 270246767524986916) (lf 68725987057755) (lf 3244321)) (node (lf 86322065875085) (lf 34638307647519) (lf 9003074085041039229124) (lf 117657408552976))) (node (node (node (lf 9463472261) (lf 12080144436) (lf 9463472261) (lf 9463472261)) (lf 8486285992611741450374) (lf 1679437) (lf 909359)) (node (node (lf 113810124955783) (lf 136354877866086) (lf 113810124955783) (lf 113810124955783)) (lf 3154436111) (lf 1744981) (lf 2072701)) (node (lf 47832447049751) (lf 30239992635415) (lf 105181121531399715726917660) (lf 3309867)) (node (lf 999903581552459918) (lf 2097342) (lf 127008828350631) (lf 123155772080156))) (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 97318121824421) (lf 14832738445) (lf 811059)) (node (lf 936845489248256136) (lf 1450033) (lf 47834259308566) (lf 999534)) (node (lf 118208171532423) (lf 9076653868811560468630) (lf 122609976598687) (lf 3227975)) (node (lf 1859747) (lf 5167947781) (lf 8121032807) (lf 125354929586206))) (node (node (node (lf 2751537159) (lf 16643981379) (lf 2751537159) (lf 2751537159)) (lf 876591) (lf 13893165199) (lf 1859763)) (node (lf 29139004465171) (lf 3557187603) (lf 16711950549) (lf 3326211)) (node (lf 102815008776339) (lf 16845889723) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 125906229469349) (lf 5839052807) (lf 136904835899561) (lf 14227767331)))) (node (node (node (node (lf 1597575) (lf 11274838056) (lf 1597575) (lf 1597575)) (lf 88859811120685952352403462) (lf 876635) (lf 68726792429645)) (node (node (lf 112710479093893) (lf 126458870415456) (lf 112710479093893) (lf 112710479093893)) (lf 11879686309) (lf 123159329734800) (lf 16712114409)) (node (lf 14295670933) (lf 270246767524872212) (lf 68725718605853) (lf 3195173)) (node (lf 120956816408716) (lf 11732412989545260630046) (lf 9003074083391570215076) (lf 15771762704))) (node (node (node (lf 10000375941) (lf 123157382692916) (lf 10000375941) (lf 10000375941)) (lf 31338833174565) (lf 6241755205) (lf 131407344877742)) (node (node (lf 927837191354310790) (lf 16912449643) (lf 927837191354310790) (lf 927837191354310790)) (lf 4058562945784431820814) (lf 51132995510293) (lf 68727664902204)) (node (lf 10671546515) (lf 252231819058266134) (lf 121510733455517) (lf 3211577)) (node (lf 53328528793617) (lf 1597507) (lf 8781695141208057757862) (lf 15771861020))) (node (node (node (lf 10134560903) (lf 138550679928886) (lf 10134560903) (lf 10134560903)) (lf 128104447402121) (lf 5436465223) (lf 2056437)) (node (lf 3422740499) (lf 3288670225) (lf 14430134423) (lf 141304224751841)) (node (lf 1237141) (lf 66524279119913) (lf 53332555735073) (lf 3244363)) (node (lf 29139809902597) (lf 55531042086981) (lf 860261) (lf 136350046027806))) (node (node (node (lf 9740061023700435124228) (lf 117661971955796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1417379) (lf 8781650092566125265038) (lf 16712114405)) (node (lf 46731190509573) (lf 12550840499) (lf 136354475983060) (lf 3211535)) (node (lf 981886983952621714) (lf 33539064504349) (lf 59930162520133) (lf 3252619)) (node (lf 125905692565637) (lf 98531217821735768159698950) (lf 1925227) (lf 15033172003))))) (node (node (node (node (node (lf 286725) (lf 15436374118) (lf 286725) (lf 286725)) (lf 8412526040113556504708) (lf 963883583311200390) (lf 1941739)) (node (node (lf 11342520453) (lf 15772319828) (lf 11342520453) (lf 11342520453)) (lf 1925295) (lf 6510223437) (lf 16443547861)) (node (lf 10537312403) (lf 6863008549520194945170) (lf 14967087323) (lf 3162391)) (node (lf 51129237069845) (lf 68723570810909) (lf 486445941139456036) (lf 9663963152))) (node (node (node (lf 1409359877) (lf 125355600674856) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 1925325) (lf 1067481769849749676)) (node (node (lf 9961593105864873598982) (lf 126459138850916) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906218125) (lf 6107619411) (lf 8389615707)) (node (lf 7822230220957683957892) (lf 134152566751380) (lf 53332555702301) (lf 3227943)) (node (lf 34636696870935) (lf 12819226783) (lf 61029808136231) (lf 10940022812))) (node (node (node (lf 13221798021) (lf 136351522422836) (lf 13221798021) (lf 13221798021)) (lf 31339370061833) (lf 14832771277) (lf 60480388137008)) (node (lf 2951695242168969052172) (lf 12819226791) (lf 14295916693) (lf 9445872513900345131228)) (node (lf 14429708439) (lf 105015642742935) (lf 139103053717709) (lf 3162431)) (node (lf 303139) (lf 1614019) (lf 7047274597) (lf 92369580261406))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 792726454291169416) (lf 495439944778039310) (lf 2023651)) (node (lf 12013707411) (lf 97318390276241) (lf 122609976533143) (lf 3162371)) (node (lf 32437673631771) (lf 8254890043) (lf 53332488618016) (lf 3277149)) (node (lf 55528894275589) (lf 1026932878448541828) (lf 991337) (lf 12080930868)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925283) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239321546759) (lf 4765294601) (lf 1941613)) (node (node (lf 42333143965709) (lf 125358687682646) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 794705) (lf 16712130743)) (node (lf 117108525670547) (lf 33538930286613) (lf 9224371956933029675162) (lf 3326231)) (node (lf 51131384602653) (lf 1564735) (lf 130307766132901) (lf 100065222246416))) (node (node (node (lf 4630683653) (lf 136350717116456) (lf 4630683653) (lf 4630683653)) (lf 127005338427527) (lf 1794243) (lf 7449927759)) (node (node (lf 96217938927759) (lf 138553766936676) (lf 96217938927759) (lf 96217938927759)) (lf 4228259887) (lf 14698602707) (lf 16980599003)) (node (lf 47832446984211) (lf 1499191) (lf 68725718556701) (lf 3195179)) (node (lf 855771350710796430) (lf 17248542897) (lf 495453140528185382) (lf 13087506460))) (node (node (node (lf 2617319431) (lf 117659958689846) (lf 2617319431) (lf 2617319431)) (lf 3837174991453258285064) (lf 15906480325) (lf 1007699)) (node (lf 792713258540826760) (lf 16040583343) (lf 47834326425623) (lf 1139548161054703836)) (node (lf 100615985488019) (lf 1107989974220161174) (lf 8265136760400524181660) (lf 3350935)) (node (lf 1351843) (lf 1613893) (lf 8121032807) (lf 116558836432926))) (node (node (node (lf 7305658333200028598407) (lf 1925187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044931881915941000) (lf 14027448463) (lf 2056403)) (node (lf 14161240211) (lf 1466419) (lf 1761493) (lf 3252619)) (node (lf 102814874558611) (lf 4501284810151336230938) (lf 17248821457) (lf 3195235)) (node (lf 95119098552453) (lf 6912860231) (lf 136904835916005) (lf 1597475)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (lf 56628540137479) (lf 57179302821896) (lf 8389501005)) (node (node (lf 112710479126669) (lf 136353804124246) (lf 112710479126669) (lf 112710479126669)) (lf 4094009381) (lf 123709085573265) (lf 2039929)) (node (lf 14295474325) (lf 270246767524986900) (lf 53332555816989) (lf 3293473)) (node (lf 121506572181645) (lf 4228309039) (lf 9003074085041039229092) (lf 123154966773776))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 5436448837) (lf 7449927759)) (node (node (lf 113811198828687) (lf 138553901154406) (lf 113811198828687) (lf 113811198828687)) (lf 7449468967) (lf 51132995625029) (lf 68727732019293)) (node (lf 47832446984199) (lf 34638307581975) (lf 105181121517887267174711324) (lf 3326251)) (node (lf 999903581552427150) (lf 17181425840) (lf 131407143297191) (lf 125354795368476))) (node (node (node (lf 4764917767) (lf 12214689846) (lf 4764917767) (lf 4764917767)) (lf 92919941079177) (lf 15906480269) (lf 679987)) (node (lf 936845489248239752) (lf 3288719401) (lf 5839044630) (lf 8188182590)) (node (lf 118209782210711) (lf 31339772813353) (lf 1008928926708973774) (lf 3342663)) (node (lf 1351717) (lf 6778691653) (lf 66527500754985) (lf 126454441230366))) (node (node (node (lf 1140924421) (lf 16644595832) (lf 1140924421) (lf 1140924421)) (lf 483363) (lf 16040845519) (lf 1728691)) (node (lf 46731190509587) (lf 3959873587) (lf 1843413) (lf 3350935)) (node (lf 981871590655615122) (lf 12550824091) (lf 15504023779) (lf 3309933)) (node (lf 125905424130181) (lf 6912794631) (lf 136355080093924) (lf 14228414548)))) (node (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 12175328519692063703106) (lf 110016824868412175078228012)) (node (node (lf 112711552966797) (lf 15033262176) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 1728595) (lf 17249018089)) (node (lf 99516339626117) (lf 99517816152213) (lf 53332555767885) (lf 3227941)) (node (lf 120956816359564) (lf 12819325111) (lf 9003074085041038983332) (lf 136349106503696))) (node (node (node (lf 11074117765) (lf 125356405981236) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 7315497029) (lf 131407344681134)) (node (node (lf 1187857) (lf 16913358972) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 50583239802948) (lf 68727664771132)) (node (lf 12282159251) (lf 279253966913847318) (lf 139103053766813) (lf 3178813)) (node (lf 53328528777233) (lf 565315) (lf 9076843046387410583718) (lf 136349911810076))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (lf 97318121808009) (lf 7449747535) (lf 2007267)) (node (lf 5570224147) (lf 11215841098488869093392) (lf 14967038151) (lf 17249050873)) (node (lf 1237129) (lf 1405189058262908980) (lf 6510313552) (lf 3260747)) (node (lf 55528894308389) (lf 97926681115943859833552900) (lf 7047258153) (lf 138549069316126))) (node (node (node (lf 9731907719) (lf 123159530176596) (lf 9731907719) (lf 9731907719)) (lf 1532077) (lf 1712209) (lf 16712114357)) (node (lf 46732801187861) (lf 12148170899) (lf 1794139) (lf 3244303)) (node (lf 1286173) (lf 68723570860085) (lf 59930162520101) (lf 3187075)) (node (lf 125906229436549) (lf 127008023109831) (lf 893035) (lf 15033720928))))) (node (node (node (node (node (lf 155655) (lf 876579) (lf 155655) (lf 155655)) (lf 1368103) (lf 1035941177349128326) (lf 1958123)) (node (node (lf 11342585993) (lf 136353669906516) (lf 11342585993) (lf 11342585993)) (lf 1532067) (lf 663629) (lf 16443547829)) (node (lf 12147925139) (lf 1482805) (lf 14832853147) (lf 3211543)) (node (lf 33537319477269) (lf 68723570745373) (lf 468429893160960036) (lf 10939924496))) (node (node (node (lf 2483101701) (lf 126455112319016) (lf 2483101701) (lf 2483101701)) (lf 127004935774343) (lf 1695939) (lf 1135037413930401964)) (node (node (lf 87420906365063) (lf 15301697636) (lf 87420906365063) (lf 87420906365063)) (lf 1062946280693858444) (lf 5839151123) (lf 8389615675)) (node (lf 1237015) (lf 1098977826827436180) (lf 68725987057693) (lf 3309863)) (node (lf 105014032031895) (lf 105015911309471) (lf 495453140528414790) (lf 92369446043676))) (node (node (node (lf 7231862348606289805445) (lf 138550545711156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57728186064937) (lf 15906513101) (lf 60480119504944)) (node (lf 2951695242168969035784) (lf 11745419407) (lf 14832804037) (lf 1153060609606975724)) (node (lf 12282159239) (lf 135802505322663) (lf 139103053717661) (lf 3211583)) (node (lf 319523) (lf 1630403) (lf 66527500755045) (lf 98966650126366))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (lf 1044931881915957412) (lf 14027448519) (lf 2023635)) (node (lf 14161191059) (lf 11879686289) (lf 9076798001593970114710) (lf 3187075)) (node (lf 87421711769747) (lf 4228341811) (lf 17248821471) (lf 3342685)) (node (lf 88255274378863047984037892) (lf 1026937276495052932) (lf 8121032745) (lf 12214255651)))) (node (node (node (node (lf 1106053) (lf 16643981347) (lf 1106053) (lf 1106053)) (lf 56628540153895) (lf 5436399625) (lf 8389501029)) (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 6510223377) (lf 16577781975)) (node (lf 117110136283283) (lf 31339638464533) (lf 1810525) (lf 3178785)) (node (lf 33537050976269) (lf 4228341815) (lf 128108474179749) (lf 13087408144))) (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 127005875298439) (lf 1925339) (lf 7449927727)) (node (node (lf 113810124972175) (lf 15435915366) (lf 113810124972175) (lf 113810124972175)) (lf 7449485359) (lf 14430134419) (lf 16980598971)) (node (lf 30238650327047) (lf 34638441930775) (lf 68725718491165) (lf 3244331)) (node (lf 999886538786652302) (lf 1556656) (lf 135805324288167) (lf 116558702215196))) (node (node (node (lf 4764803079) (lf 123157516910646) (lf 4764803079) (lf 4764803079)) (lf 3837174995301750325256) (lf 13758931085) (lf 1007667)) (node (lf 936828446616682632) (lf 16040452239) (lf 5839142982) (lf 1153060609204256988)) (node (lf 118209782145171) (lf 1107986125593821334) (lf 123710025162911) (lf 3178821)) (node (lf 1368227) (lf 5704884293) (lf 860263) (lf 117658348077086))) (node (node (node (lf 1122313) (lf 1597547) (lf 1122313) (lf 1122313)) (lf 385069) (lf 14966972615) (lf 2056371)) (node (lf 7748434236364146507923) (lf 3691421747) (lf 1843415) (lf 3260675)) (node (lf 120407060603027) (lf 12819325107) (lf 1859683) (lf 3228003)) (node (lf 125905692598437) (lf 5302181895) (lf 128108608659625) (lf 1335363)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 57179973926920) (lf 8389500973)) (node (node (lf 112711552868493) (lf 138552827412566) (lf 112711552868493) (lf 112711552868493)) (lf 7315234853) (lf 123159329751244) (lf 17249018103)) (node (lf 12147925125) (lf 252230719546621972) (lf 68725718605909) (lf 3326241)) (node (lf 86321998758028) (lf 4228309023) (lf 8707908163813707907236) (lf 125353990062096))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 6241787981) (lf 7449927727)) (node (node (lf 927828394321764486) (lf 16643981419) (lf 927828394321764486) (lf 927828394321764486)) (lf 4228243471) (lf 51132995624981) (lf 68727731888189)) (node (lf 10256632915856606773254) (lf 279253966913945638) (lf 139103322218715) (lf 3178801)) (node (lf 18144022470673) (lf 17181425840) (lf 9076870068535266394310) (lf 126454307012636))) (node (node (node (lf 4765048839) (lf 15772074038) (lf 4765048839) (lf 4765048839)) (lf 97318121824393) (lf 8707854109071898083468) (lf 67076786634802)) (node (lf 1204243) (lf 3288703017) (lf 14967038163) (lf 999486)) (node (lf 118209782145159) (lf 66524279136309) (lf 1008928926708908190) (lf 3162443)) (node (lf 29140078370853) (lf 5704818693) (lf 7047274537) (lf 10604077086))) (node (node (node (lf 2751537157) (lf 16912449603) (lf 2751537157) (lf 2751537157)) (lf 10994736881380318609442) (lf 14966972559) (lf 9224480056518695862450)) (node (lf 46732801122323) (lf 3691405331) (lf 2040021) (lf 3178761)) (node (lf 981886983952629915) (lf 16845856923) (lf 8634112179769926238370) (lf 3342701)) (node (lf 99517413499013) (lf 56630687948871) (lf 136355080093864) (lf 14362001443)))) (node (node (node (node (lf 1597587) (lf 116559507521576) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 1695949) (lf 139104127590605)) (node (node (lf 918820095555379332) (lf 15772418144) (lf 918820095555379332) (lf 918820095555379332)) (lf 15906250925) (lf 5839167571) (lf 1153058410315284712)) (node (lf 117108525670533) (lf 134702322458773) (lf 68725987057749) (lf 3309861)) (node (lf 1302559) (lf 12819325087) (lf 1892455) (lf 138548129792016))) (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 7315628109) (lf 7449976913)) (node (node (lf 26940249612297) (lf 138555109113976) (lf 26940249612297) (lf 26940249612297)) (lf 12819243183) (lf 50583239802900) (lf 68726725247036)) (node (lf 14429642899) (lf 279253416822489110) (lf 139103322218709) (lf 3244349)) (node (lf 1297054836638056464) (lf 581699) (lf 9076870068535266164902) (lf 138548935098396))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (lf 128104984289445) (lf 7449731143) (lf 2007251)) (node (lf 3025491222364862709779) (lf 11879702697) (lf 16577716439) (lf 17249050849)) (node (lf 1220745) (lf 1531963) (lf 53332488618016) (lf 3293515)) (node (lf 55528088969221) (lf 125907840311429) (lf 8121032805) (lf 11274616867))) (node (node (node (lf 92918464454791) (lf 125358553464916) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 6510223439) (lf 16980549861)) (node (lf 46732801122309) (lf 12550856883) (lf 6241869907) (lf 3178773)) (node (lf 18143888236565) (lf 68723570860061) (lf 55531981545509) (lf 3219847)) (node (lf 6641602578041397330052) (lf 118211393151111) (lf 909419) (lf 15301640227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82460c3f1099d 0xd42461c07d0106 0xcaa1a4c3490cd2 0xd32190c3210cc2) (w 0x7c4190435185f2 0x1b5a08ec11d118b 0x23261cb88c78d46 0x65a465c49f09a1)) (q (w 0x193425e48cd8542 0x176c2c448cf8d72 0x1b5a468c60f07aa 0x113c05048d38c9a) (w 0x1b3c32d86ca91ab 0x1b3e1f884d48d97 0x165e2cb865d0b39 0x9dc1ca8209066d))) (q (q (w 0x1bb438c872f03ce 0x3437286eb0dce 0x235e12b83ae8b3b 0x16e246cc2cf0171) (w 0x1b5246dc6690ce6 0x193c19c48dd8c56 0x195426848df8dae 0x238e177833891c3)) (q (w 0x127c25f48e58266 0x41c08b802091cf 0x23ae35186bc91d3 0x23b609d81410041) (w 0x127c477c13309a1 0x23ce32c832491e3 0x23d618082ff02f1 0x23de33e8683117d)))) (q (q (q (w 0x23e636e86e11145 0x23ee1cf83a50515 0x23f640f84f51045 0x161a47fc5cd0c8d) (w 0xd5c18b49018ca2 0x2416349834c9207 0x133c483c64d0da5 0x7cc454828a9213)) (q (w 0x4da485c1cd03d6 0x46c3d7490d8e0e 0xb8c145490f8f52 0xadc15983369223) (w 0x244e22a86cc8567 0x240a48ac09d0335 0x1834366490385de 0x205a48cc50f122f))) (q (q (w 0x211a48dc81f0236 0x212a48ec67d0cf2 0x221a48fc8310236 0x1b1a490c8450236) (w 0x1a0444349238cde 0x46c42349258cf2 0x1da43af49279112 0x24a613b841d0e66)) (q (w 0xc92495c223069d 0x24be087892d85fa 0x118623084631211 0xd32231c1eb0641) (w 0x1a0c3644931871a 0x9dc37a87349267 0x24d611183488e6b 0xd3249bc10502c1))))) (q (q (q (q (w 0x194c2c349398602 0x24f6357828a9277 0x20da384c77b0e11 0x243e4878113022a) (w 0x1c3249fc2f90649 0xa6c145470d8dea 0x204443a80209283 0x251610e83489287)) (q (w 0x9a24a3c6210515 0x1b2a4a4c1cd039e 0xa7c145494b8c1a 0x1b5a4a6c3a5073e) (w 0x19d41a7494f8d52 0x1ab428649518cce 0x255632a84c092a7 0x1b62399c73304ed))) (q (q (w 0x89c13549578c56 0x24ce2a1893292b3 0x256e17181eb04d9 0x9aa4aec8d309a1) (w 0x1f2c010495f85be 0x52409f87cb8f86 0x23b43e74961828a 0x25864b087f910c6)) (q (w 0x1fa44b1c693069d 0xc924b2c1cf03a2 0x824b3c2f90d06 0x1af24b4c147027a) (w 0xaf41d7496b8a4e 0x414010496d858a 0x1134313496f8222 0x25ce284855492e3)))) (q (q (q (w 0x25d60da81ad08de 0x824bbc6550629 0xf34209497981c2 0x25f63bd86ea92f7) (w 0x189a4bfc00d0e5e 0x26062c985990546 0x189c14f82a304d9 0x261635886769307)) (q (w 0x1d6a4c3c50f0991 0x25f620e800d12fa 0x14324c4c2ef0625 0xa2a286c16b0a7a) (w 0x187c2ca498b85f6 0x263e1778336931b 0x1bca4c8c1dd0b0d 0xa7c4b846f38dea))) (q (q (w 0x7cc2ca826d0b32 0x25c632885828deb 0x42c4964993897a 0x265635086d6925b) (w 0x7741244997871a 0xa2a4cdc5dd1333 0x1a8c35c499d85fe 0x26863568676933f)) (q (w 0x268e29080fd097d 0x161a4d2c1d5062d 0xeca4d3c1dd0bc6 0x183c42849a9873a) (w 0x26b624f84ce9357 0xeca4d7c48d0ac9 0x12f24d8c2e311f6 0x19f434f49b387aa)))))) (q (q (q (q (q (w 0x26de30686b8936b 0x1bac00649b98b2a 0x19ec4dc46eb8dda 0x26e633d85928ddb) (w 0x7540ee86ed1119 0xc5c32a84be8ddb 0x26f60b481b09377 0x21424dfc3d51079)) (q (w 0x10f435c49c187aa 0x8ac4ce834c9387 0xbe4191499d839e 0x271e1b98676938b) (w 0xa2a4e4c2fd0041 0xe3436a49cb8442 0x12342f48416939b 0x27460b4819a939f))) (q (q (w 0x9da4e9c2e9075d 0x7e44e2497f92fe 0x275e1ea84c293ab 0x9da4ecc48d0825) (w 0x194c19b472f8e5e 0x2776325858293b7 0x27223adc75b0839 0x277e195832503e2)) (q (w 0x27861ea85db0825 0xc924f1c955062d 0x3ac18249e58082 0x279e047819c81d7) (w 0x1b5a4f4c6210b29 0x147425e49eb8c9e 0x1b9c372800c93db 0x1b9e29084be8dcb)))) (q (q (q (w 0x25b411849ef8f7e 0x27ce290856093e3 0x12f24fac12709a9 0x14843d549f7879a) (w 0x27ee177833a93f3 0x16624fec0230dd5 0x59c0cc49ff87c2 0x280e04980d09403)) (q (w 0x281618a864f0d79 0xd32503c3a312e9 0xc0433b4a0985da 0x59c0774a0b8956) (w 0x125a507c10d141b 0x284606680d3012a 0x1a7a509c0ed0961 0x14844734a158dba))) (q (q (w 0x22244d68896942f 0x286e34f86dd1433 0xfa450d86791431 0x286634585b109e2) (w 0x286250dc0fd142d 0x112424b4a1989ee 0x285250ec0d3019a 0x5ac0cc4a1f8d16)) (q (w 0x288e0b381ac9443 0xe14512c0fd0629 0x28a62468416944f 0x1ae2515c1b90ac1) (w 0x11cc5034a2d8c1e 0x13c43e78a07880a 0x28be2ac806b078e 0x3ac3588a130ced))))) (q (q (q (q (w 0xf1c4ba81af06e2 0x284e202842908e6 0xf1c0e784f11126 0xc1c359855900d6) (w 0x11bc2024a318966 0x13c43e78a311467 0x26b4517806b078e 0x1a642d983e90d16)) (q (w 0x13c45034a2f9432 0x1ac1e384f70f9a 0x13c45094a078ab2 0x73c27b88850f9a) (w 0xc1c2ac806b078e 0xf1c27884049427 0x281c509846f00d6 0x1a6435985b30d16))) (q (q (w 0x2612503ca2f1432 0x135443d4305860a 0x49c1f487cd028a 0xddc1ba86769427) (w 0x6cc1b789c6945f 0x4ec2588305145e 0x11cc4d687cf0286 0x284c27884050852)) (q (w 0xfa434581cf09ee 0x1acc2d9806b078e 0x281c34c83071432 0xf1c2728a32860b) (w 0x514202436f80d6 0xdbc182842b0fb2 0xc1603583c7140e 0xdbe30b83830d75)))) (q (q (q (w 0x68c272c48d0ac5 0xfa426a86a30dae 0x1572182c3051432 0x281e28f89c7891a) (w 0x13dc1828a1390f6 0x582182c4f11432 0x28ce0938a3180de 0x134a51ac2c70171)) (q (w 0x13dc41b4a37824e 0x20e44d688369473 0x13dc278830507d2 0xc9417c89f0860b) (w 0x1ac0e788e913be 0xc16182867d078e 0x23aa4efc8d11119 0x26c41d549f18a3e))) (q (q (w 0x6641dc83b306e2 0x149c2ae49b192de 0x20e251dc7af091a 0x1ec251ec385135a) (w 0x28ec4f88a3d135a 0x107c214854b1362 0x13dc27884050856 0x1a2c0e78231136a)) (q (w 0x16c403583c707d2 0xc1450c86b30ab2 0x277c37688209363 0xfa435189ad1072) (w 0x2342376c51f09e2 0x18cc36949df83ba 0xe344fa834c93e3 0x1bb443d86a30dae))))))) (q (q (q (q (q (q (w 0x198433d867d09e2 0x1a2c11284f70d3e 0x28642d985b107d2 0x13c443d45b1860a) (w 0x26c415e83b88b67 0x1652182c3050b62 0x16522d8c599089a 0x50c1a646ed8c1a)) (q (w 0x286629686bc9363 0x194c2c24a3d870a 0x14b44734a3f862e 0xcfa521c0fd1483) (w 0x2ea19fc3970266 0xa6c1dc4a45858e 0x291e19280410402 0x292626986510b4d))) (q (q (w 0x292e363858d0645 0x1b1c337829b0645 0x7e447d4a4d853e 0xc8c1d98a47149f) (w 0x294e248841694a3 0xbe44e2804111e5 0x18ac3694a558cb2 0x296629684be94af)) (q (w 0x1a2c2f685750b79 0xe741d0828a94b7 0xbe44f289c494bb 0xf5448084c093cb) (w 0x29861e6859a94bf 0x2862531c5710b51 0x8041914a198d46 0xc8a532c27d05f6)))) (q (q (q (w 0x1ac1a74a47948e 0x7541904a6780d2 0x7e446888aa94d3 0x384020894294d7) (w 0x29b617c8325138a 0x672537c4710c79 0x18ac3224a718542 0x29d62ee860f14e7)) (q (w 0x29de31a86371251 0x16b253cc6510b55 0x298a53dc62b041e 0x18ac2d44a7d8c56) (w 0x2a061ea89a694ff 0x8ec2c24a838ae2 0x8ee2b88a7d0c1e 0x2592542c6a30da5))) (q (q (w 0x51c11949658296 0xd2c1a681cf057a 0x2a2630786ba950f 0x18a4545c3e90b81) (w 0x2a3e1c688c6951b 0xf54548c60f0b11 0x2a5620885889527 0x2a5e14582e70771)) (q (w 0xc8254cc63d0b81 0x1a42e04a9b8226 0x2a7e2488418953b 0xb9c47d4aa180f2) (w 0xc92551c3b30772 0x2a9e3648aa58cde 0x12f4260850f01e2 0x2aae14f83b89553))))) (q (q (q (q (w 0xa2a556ca7909a5 0x2ac60fc8aaf873a 0x23ca559c16906f1 0xd2c1a48a5512f2) (w 0xf342c3497985f2 0xd401b832094ab 0x2ade0788a68956b 0x28c22784550b25)) (q (w 0x19942b680cf0bee 0x8cc543806300ba 0x1eb255cc2eb05f2 0x21e442f88631482) (w 0x8bc1a888e90296 0x46c1008ab90d22 0xa6c0788113022e 0x8dc17c89c5064a))) (q (q (w 0x2aee46487da9573 0x2afe45f8abd90b2 0x216c4268a410f55 0x6d455f83591096) (w 0x13bc2b380f10226 0x18c02e816109ea 0x1b7c55c823100ce 0x8dc4b683af0766)) (q (w 0xf2c21689849573 0x17411849858792 0x2b06192816105f2 0x1834211809f054d) (w 0x1a8c0d786b902f2 0x22fc55f80d30a5a 0x1b7c1d6856d0ace 0x22fa561c9210f7a)))) (q (q (q (w 0xee414f86c71482 0xbec18e828b1586 0x45c07888b90cde 0x1ef41838921020e) (w 0x2b0e27788950226 0x23ec562c8f10fb5 0x2b1e45c83b90536 0x22fc55f8a6b11f5)) (q (w 0xc8c0ea8ac70dbe 0x248445c88591586 0x2afe2778895060e 0x22ac36f8a75117d) (w 0x22cc14d81f90772 0x27141ce822f0516 0x23a4031805d157e 0x22e443a82371582))) (q (q (w 0x19c1184a75858a 0x216a55fc2c5068a 0x251a563c6df1482 0x270436486cb0d5e) (w 0x215c47384c10a1e 0x2b1c520885b093e 0x247c27787ab109a 0xc1c56080f10226)) (q (w 0x247e11b8abf058a 0x182c30286c71179 0x27141dc829b0516 0x19dc27784b0928f) (w 0x182c217860910e2 0x46c14d828b1593 0x2b044e283b9020e 0x41c5644acb85f2)))))) (q (q (q (q (q (w 0x18ac4404ac98236 0x2b3e4ab88b4959b 0x2b46440849f111d 0x23a411788c7159d) (w 0x1b7c5608ac9130a 0xbe41ce83471596 0x2afc53a8359123e 0x8dc55c838d058a)) (q (w 0x247e0ad8324868f 0x29d617c8985869e 0x223436f823b112d 0x271414d81f90772) (w 0x224c1ce83a10516 0xd240a38978957f 0x1a445688979957e 0xd642f5884d14ea))) (q (q (w 0x13d4277889510c6 0xd2409386ce957f 0x251c36f89269583 0xe741d08325118e) (w 0x1a445688ac1071a 0xd6442582f914ea 0xc1c55f849f110e 0x2b3a493c4ef09ea)) (q (w 0xe741c689470dbe 0x2afe1c688c70742 0x49c564c3f109a5 0x2afc48f83489597) (w 0x261248fc34705f2 0xd1c17c891f0d22 0x22e41ac8856923f 0x10c405580ce930b)))) (q (q (q (w 0x14dc2b480a305d6 0x45c0af88e90c3e 0xc9452386c70d92 0x293414582fb06e6) (w 0x216c36f83b9057e 0x24ca2b4c849151e 0xafc4a049338dbe 0x24cc463885a948f)) (q (w 0x15a408983250cde 0x15a61c6823706b2 0x3c40898a590f79 0x2cc0328a989267) (w 0x56c0af88e91586 0x19cc33483a510ea 0x2afe02f85bc9533 0x23b401085f902c2))) (q (q (w 0x2a6419581f703f2 0x8dc334867305fa 0x29aa54cc8fb10ea 0x23ec54c832303aa) (w 0x1b7c45f88c90fb6 0x29ae42c84f5110e 0x13d44438a511589 0x2a641d54a5190b2)) (q (w 0x294417d83b9057e 0x291a528ca6b046e 0xee4192832b05f6 0x26142b48a5094d7) (w 0x17e40fe88ec94a3 0xb0c16088db036a 0xcac17d829b0516 0x23243ed83af064a))))) (q (q (q (q (w 0xecc36f8567117e 0x22fa54cc875046e 0x2a641d986df1266 0x261427a888710b2) (w 0xd1c493891f14a2 0x44c56387aa924f 0xbec4a0493381e2 0xecc49983250656)) (q (w 0x25061f484168657 0xc9433486730b82 0x23a44a0806c9533 0x124454c815b02be) (w 0xb0c160878d00f2 0x212c424832b05c2 0xd641d785eb09ea 0x26141a38a51124e))) (q (q (w 0x1e45294927923e 0xebc19582e10f1a 0x15a4425885307e2 0xcae27a83590bd6) (w 0x25061f885d714f5 0x249c19588b310b2 0x223a195c91f130a 0x213453a869112f2)) (q (w 0x225443183590bd6 0xcae1a384ef0656 0xd1e0a5886312d1 0xe7435986df128d) (w 0x13e4195491f8742 0x251e2e085f6924f 0x25e61928ab51391 0x23424e4c52d0f79)))) (q (q (q (w 0x56c1908a5183aa 0x44c4e486b894a7 0x294e52981609393 0x59c3de852d0979) (w 0x294c0ae88c301de 0xf54550879d1392 0x232445587db0c1e 0x197c3308687093e)) (q (w 0x13bc1958887112a 0x1a8c42c887509ea 0x1622461c5e909f2 0x21444d589c114d2) (w 0x212c42686871266 0x13e427a84ef0656 0x230e46183590bce 0xc8a499c50f11d5))) (q (q (w 0xc9a4e4c65d0ce6 0x1702529c65d0ce6 0x11540514a758d1e 0x1bce379800c94f7) (w 0x106254cc29f0b35 0xe341d94ac380f2 0x2b462488648958f 0x230c569ca8f0765)) (q (w 0x23dc1ac885a9187 0x230e46189270d06 0x121c20e85170979 0xf5430786490902) (w 0x1a1c24f88ab0bc6 0x13bc1958887112a 0x1cec3bf875909ea 0xc1c45b887306ba)))))))) (q (q (q (q (q (q (q (w 0x1d66461832d09f2 0x49c0a588cb1125 0xd1c465885e924f 0xd421a3c12712d2) (w 0x10a45224969951e 0xbac1bc80cf02ea 0xebc1a5896d0516 0x7dc01e819d14ba)) (q (w 0xd1c52ec2f90642 0x50c0a3815d027a 0x11cc2db4ad5846e 0x3445228ad788f2) (w 0xc8404482330542 0xeb455a805d0516 0x58416283a3073a 0x8dc56a834f06a2))) (q (q (w 0x56c4b44ad585f2 0x2a541254ad595aa 0x81c474832103aa 0x18a42db85b914ce) (w 0x8ec44086450c92 0xbe442f887f0c1e 0x8bc202424b8bce 0x249c458834f0b6e)) (q (w 0x10ac43888a90476 0x17e41258ad50c0e 0x2b4c2b5856d0bce 0x196432d865d0d0e) (w 0x1d6427a84ef0656 0x230c17c84f9046e 0x1b7c48f83b28477 0xd3a125c8bf11ee)))) (q (q (q (w 0x23a45678759845e 0xe74523832102b6 0x22f41d983b9071a 0xcac32c868310f2) (w 0x13e4461823b05f2 0x52c4658896923f 0x16dc45a4a95824e 0x133c314862b07d2)) (q (w 0x17e41a8838d0db2 0x19743438a95093e 0xcac44488970cb2 0x247c36f84f509de) (w 0x8dc27c88c30476 0x18ac1f885ac8477 0x1ef41bf8a188657 0x22ac343893f0226))) (q (q (w 0xb5c13b824b11a2 0x22dc407888705aa 0x1dfc39684f909ea 0x904183835d0e76) (w 0xd22125c32d0476 0xd7612586951572 0x297239dc2db0f21 0x51c0a18237124e)) (q (w 0x56c32d8659027a 0x221452e48c382ba 0x8dc32c865b1186 0x5740ad81470286) (w 0x56c1928347027a 0x2b5c05d434785f2 0x22410082a101a2 0x1741198321156a))))) (q (q (q (q (w 0xd3c2fc83a30742 0x196432e868706a2 0xbe40b0832505f2 0x247e32c89689187) (w 0xd1c48f8a8f06b9 0x13d41dc856d0ad6 0xa2a1a3c23b05a6 0xe7432c83230542)) (q (w 0x18c0548349069e 0x57c47480d501a6 0xb6c54a879f1186 0xd1c45e88791112) (w 0x13d41dc86df0ada 0x8dc17c824b0d2a 0x2b22125c23b05a6 0x7f41904347893e))) (q (q (w 0x2b40da435d91da 0x58403e89789187 0x34a1aec68706ba 0xd740af88e9014e) (w 0x1f6c3ce88d11156 0x15b445f88c905b6 0x216444383b90dbe 0xb4c27c84f510ea)) (q (w 0xd76125823b0482 0x21444e089ab0b11 0x15a4341868710b6 0x261427a83af1096) (w 0x92c1ae869506b2 0x8ec1698241048e 0x1a1c0fe83268477 0x92e164834a848f)))) (q (q (q (w 0xbe41a882c5069d 0xd763158646858b 0x1a441a845698922 0x81c1c6834891d3) (w 0x247e1c6834a91db 0xea41a482c70369 0x25e615e834892d3 0x26ae1f885710b55)) (q (w 0x1b3250cc1f90645 0x1b2a52ec60d0d42 0xb6c3cf4a958546 0x2b3e16983ae9573) (w 0x2b4e02e80630199 0x1e5a56ac0e70ced 0xcb44b24ad785b6 0xd2c547881495b3))) (q (q (w 0x7344e286590d06 0x204256dc1cf03a2 0x1fa41ac8add89f2 0x20da11dc23b15b6) (w 0x49c4654adb89ea 0x2b86277883895bf 0x1a84363867f137d 0x1b2c28786d7097a)) (q (w 0x2b6c24f88c7108e 0xe741d0828b053e 0x210c1dc83b3071a 0x26fa571c23b06b6) (w 0x124420c83cd0b36 0xa6c14f878b00f2 0xbfc15e828b05ce 0xd341a486610ce6)))))) (q (q (q (q (q (w 0x210c56f8a8f075e 0x2b8c2f386df108e 0xd6c56d823b06b6 0xa7c3634adb8476) (w 0xe84547828b108e 0x210c1dc83b3073a 0x2b963518a5695c7 0x196457186df108e)) (q (w 0x2b6c348883f0cc6 0xd6c570823b06b6 0x3f452c4adb8476 0x2b8e46388be95c3) (w 0x221a573c12709a1 0x2b6c56f8ae989ea 0xe844bc83b695d7 0x1ef407e88e6876f))) (q (q (w 0x2b8c365850f0a86 0xa2c14f84f5110e 0xee41d9838d073a 0x211457583b71172) (w 0x17024bccadb0476 0x18ac4594ae38c52 0x6744b78a85045e 0xbfc4b6828b053a)) (q (w 0x22e41a68349075e 0xe3436b487590ea 0x22fc351887512df 0x290c3de856b0dbe) (w 0x1b7c45f84f5110e 0x8ec4228aeb12f2 0x2b2c459487595b6 0xd224bcc49f0d22)))) (q (q (q (w 0xa7c2ca4acb8746 0xe742fb828b148e 0x25e41db83b90766 0x199432c88b9046e) (w 0x81c2d649798d22 0x28dc4e688b30692 0x1b7c45f86a30c56 0x127c54188ab12f2)) (q (w 0x13d444385d707e2 0x211443a86911166 0x22522ebcadb0476 0x13e456d85d709de) (w 0x21141ac88308baf 0xd6c1aa885890eb 0x175c27c887590ea 0x1a8c36a45d78476))) (q (q (w 0x1f941ad8adc92f3 0x216a11dc23b0bae 0x166a2ebc7dd0266 0x18143634a378cd6) (w 0xecc1928a6b0cde 0x1f54099885294d7 0x293449e86c895b7 0x2bae1ea88ac95bb)) (q (w 0x2bb601e82a10401 0x235246cc47911b1 0x18c52248d5807e 0x28d60318a34948b) (w 0x1ac2576c1cd15d9 0x181c31d46b18c16 0x101e1e384068c77 0x10122bbc3cb0aed))))) (q (q (q (q (w 0xf242584405878e 0xf8e1e283e28963 0xf9a1f2c3c507c9 0x73c11843e7878a) (w 0x8d60e782348463 0x1022119c1cf0465 0x181c31e4409878e 0x189630286248c7b)) (q (w 0x802313c6050c4d 0x7340ff4201839a 0x80e0e6820283ff 0x2712102c1cd0409) (w 0x1a341a84aef8cfa 0x3ae1ba80ea95e3 0x29ba1bac1cd148d 0x44c1924a478c0e))) (q (q (w 0x18762fe861c94df 0x85a579c66911e5 0x71c10d4217838e 0x8660e382188437) (w 0xfea1eec3bd07b9 0x18042b943fb877e 0x79e0e281e68ae7 0x26320f4c1c503d1)) (q (w 0x19fc4f4498d8cfe 0x26c634689b093d3 0x26aa4ffc68513fd 0x1a444ce45c98b92) (w 0x260e3028982933b 0x29f24d5c28714c9 0x149c5154a658b8a 0x2bd62e7832a94fb)))) (q (q (q (w 0x1bd253bc5ff14ed 0x173c2b446f58cfa 0x2aa63418aa88ad3 0x322cec1c50b39) (w 0x1ba400646f18de2 0x36377800c8dd3 0x9da377c72b04ed 0x1cc413b472b8e5a)) (q (w 0x1cb63ab841c84ef 0x1072398c75d0839 0x1d8420e47578ebe 0x1d763b78572883b) (w 0x15ca3afc7730ae5 0x1dc42b947618eda 0x15ce3b585728edb 0x1c123a2c77d0e89))) (q (q (w 0x1df437747058efa 0x1cb63be872c8ddf 0x1c6a2b9c77d0ae5 0x1dfc374471b8efe) (w 0x1cae3bf872a8dd3 0x1c023b0c77f0ec1 0x1dec38e47018ef6 0x1c963bd87248e3b)) (q (w 0x1d723a9c77b0ea5 0x1de437c475d8ef6 0x363bc800c8df3 0x1cc213bc77904ed) (w 0x1da438a47318ef2 0x1bc63b486f08e2b 0x1c823abc7690ead 0x1d3439447218e9a))))))) (q (q (q (q (q (q (w 0x1d0e3a687428e53 0x8238bc74d0e2d 0x109c010474d90e2 0xf261e48020884f) (w 0x821e2c3c50041 0x21bc01047698fda 0xeee1dd80208ed7 0x821e3c3c70041)) (q (w 0x108401043cb8796 0x10b621680208843 0x823b7c81d0041 0x217c010477190d2) (w 0x1de643c80208ee7 0x823bdc8630041 0x21ac010477d9092 0x1fb643380208eff))) (q (q (w 0x8240ec8350041 0x1eb4010478f8f1e 0x7e00f84308043 0x10c23d6c7f10861) (w 0x6c2184015802a 0x10c640687ac8037 0x15da3a6c80d0e99 0x744075457783a6)) (q (w 0x1da60e1876881d7 0xeea3b5c80b0ed5 0x74c1e543bb8fde 0x1eb633e89e48797) (w 0x1db23afc1cb0ebd 0x72c2b9476d8396 0x1d860e587608ae7 0x1dba3aec1cb0eb9)))) (q (q (q (w 0x20043b8476f8fc2 0x1dce3fa87728ee3 0x1dea3bcc8150ef1 0x1fa43be477b8ff2) (w 0x1dfe402877e8efb 0x20723f6c7fd0fd9 0x1e1c3c747f18fca 0x863d280208f0f)) (q (w 0xd223c7c6831499 0x17a4550481d933a 0x1bd62f986f4906b 0x166a424c1dd147d) (w 0x7742c4485f8c1a 0x77449d831290c7 0xbcc178897e90cf 0xc6c18a81db10d3))) (q (q (w 0x6c00f894290d7 0xf12437c8b9002a 0x250a438c147027a 0x16f243cc147027a) (w 0x23924bfc2250d22 0xc52472c39706ae 0x27961ab899d85de 0x28fe0f982fd064d)) (q (w 0x1baa526c3f1107d 0x134426a84a707e6 0x2bde315883e9543 0x21fa57cc1f1064d) (w 0x88c1e44afb8bbe 0x4f43b74afd92a2 0x4f43f84aff828e 0x17945684b01828e))))) (q (q (q (q (w 0x2c0e0ee831295a3 0xecc17082e7155d 0xf342644b058772 0x2a243278b02960f) (w 0x55c569834e9613 0xb2c0664b0b8d26 0x1041914b0d857e 0x26ae4d582fb161f)) (q (w 0xecc3c782bf0516 0x672588ca6b0772 0x1ae2589c32115da 0x25f258ac5850c96) (w 0x10624bec4a30942 0x7542c34b17891a 0x3c432883211633 0x189258dc4c3097a))) (q (q (w 0xc8c228c4510546 0x198c33486c70d92 0x25564aa8314963b 0x1b2c364829f1279) (w 0x2c463418b10927b 0x26ae17d89ab0649 0x2c7e17382e10515 0x16a2590c38d075d)) (q (w 0x2c8e2b8862b041e 0x2c9624184890839 0x190a593c66f0d99 0x1a843644b298c22) (w 0x2cae2ae86d70a1e 0x2cb62fe85ff0c89 0x2cbe0e381c50491 0x1ab42a884ad0a19)))) (q (q (q (w 0x2cc6288841c8a1b 0x204445c8b1f0f39 0x215c3f48b1e9667 0x1dd430e4b358f1a) (w 0x128425f47758eae 0x2ce617b8338966f 0x22aa59dc3a30699 0x12f259ec5e70bba)) (q (w 0x143c4a54b3f8a22 0x15ee2bd86569297 0x1b225a0c06f04a1 0x14542b04b438d5e) (w 0x8025a3cb25168b 0xf342c44b498536 0x113402283e49697 0x2d3e10785aa969b))) (q (q (w 0x21ba5a8c3970db1 0x1b4a5a9c5530aa2 0x2d563218a5d94ba 0xcda5abc08f01a9) (w 0x14744944b598c9e 0x1b5c2ae86310d56 0xcea5adc94f0db2 0x143c25f4b5d841a)) (q (w 0x18ac2d34b5f8d9a 0x24c0664b618ae2 0x2d961d183ae96c7 0x190a5b3c3910dad) (w 0x1ffa5b4c5fd0bfe 0x2dae0e281cb0b0a 0x22ea5b6c60f0b05 0x2dbe2fe86030d76)))))) (q (q (q (q (q (w 0x21fc5b8c6a31511 0x1cf41c44b739112 0x2dde37183b896eb 0xf925bcc38d0769) (w 0x1af25bdc44f007e 0x2dfe1bf8b7d8d4e 0x2e0615682af0da9 0x2e0e15682af0db1)) (q (w 0xab41558b591701 0x2e16016858896b3 0xcda5c3c6010b09 0x7141264b89855a) (w 0x277435c4b8b838e 0x2e3e2b88584971b 0x160a5c8c02d0b0d 0x77c5c24b938ae2))) (q (q (w 0x2e5623f875a970b 0x16225cbc6831389 0x1b4a5ccc43b087e 0x160a5cdc6030bfe) (w 0x1a244444b9d887e 0x2e1e2fe8b86973f 0xf125d0c9dd0d75 0xac1264ba3808a)) (q (w 0x7c00d8770974b 0x1a0c5cf4ba7802a 0x2ea63498350973f 0x1b525d1c1cd1745) (w 0x26ac1454bab8d56 0xfec3a9875a975b 0x2ec635286bc975f 0x7c00a801b0ef5)))) (q (q (q (w 0x81c1264bb39126 0x2ede25084bc976b 0x2ee62a4853d10dd 0x9325ddc6af0d99) (w 0x18a43694bbd841e 0x27143d68200977f 0x128459f4bc18cfa 0x2f0e3078648967f)) (q (w 0xc8a5e2c467092d 0x216a5e3c1d1039a 0x11443634bc98a3e 0x183c4c944518cde) (w 0x48c0104bcb8a3e 0x18cc5ad41238242 0x1f345518790979b 0x1ae25e7c7f5110a))) (q (q (w 0x43c0914bd18d4a 0x7444d08430821f 0x8c2091c3cb078e 0x2f4e2de85b70592) (w 0xc922bbc6090aed 0x2540ce4b0f961e 0x2f5e05380cc97ab 0xf92235c46b0c79)) (q (w 0xf6c4674bd9889a 0xfa4209461b8c36 0x2f7610e834a97b7 0xc925efc0e902f5) (w 0x246c1924be18236 0x29bc3d383070a42 0xd225f1c6590cd2 0x6540514be5824e))))) (q (q (q (q (w 0x34c14e803b08a6 0x1e3c1754195819e 0x2fa61dc82bf17cf 0x1b7c535c68314d5) (w 0x2fb628788e697d7 0xee41db8b0517cd 0x2f9e3f0882b0dbe 0x2f9c57f811712cd)) (q (w 0x2fbe14f82ea97cf 0x150c1d986cb0742 0x1f8436f8b050772 0xe8c1d94bf19056) (w 0xee45f786ca97e7 0x49c1dbc3b717df 0x20ac3f08b051196 0x23f441080fd17da))) (q (q (w 0x1b7c5f887a709de 0x2f9e2ac8be7102e 0x1f405584950329 0xecc3b78be90036) (w 0x20ac5f58107022e 0x150429b86df0fc2 0x2fa627c882c832b 0x20640ca881706ae)) (q (w 0xafc56e419597ce 0x205c34183b30772 0x65427c882d06ae 0x2f9c40c87e11056) (w 0x1a443ac41958dbe 0x2fb62ac88fc97cf 0x18ac2d688ed0da9 0xd225f8c3f10d46)))) (q (q (q (w 0x209c1178bf5951e 0x1dbc1ab881917e2 0x44c0828111102e 0x56c4108a410f4e) (w 0x65441780f109de 0x13bc56f882097e3 0x13e44168bf102c2 0x17945f44bed97da)) (q (w 0x205a5f6cbed17d3 0xdd440c832106ae 0xecc1dc839f0746 0x3240444bf19056) (w 0x2fde1d681b500b2 0x23ec0fc8a931049 0xc840ea8bf7075e 0x2a4e3f0882b156a))) (q (q (w 0x6d401980590edd 0xe8c0ce819902ce 0xd5c52188190f4e 0x15ac2b38a93102e) (w 0x57c0ae882d17e2 0x6544178bed09f2 0x1cbc4fe876e9527 0x20741a6828d0602)) (q (w 0x1741f888270d22 0xe641c88349099e 0x49c098812b071a 0x232446588c71032) (w 0x20a440d87df1056 0x2fb454987c5093e 0x10520cac195105e 0x13bc41049fd87aa))))))))) (q (q (q (q (q (q (q (q (w 0x2afa0cac1951527 0x2fa40ca4abf80ba 0x160a0cac55911fa 0x17644124be98c1a) (w 0x2fc628f856097db 0x1ac16485b50465 0xecc4a686c68b6b 0x124c324494d8772)) (q (w 0x2fe6041876e97ef 0x18b631683ed0b4d 0x49c0a488cb1041 0x2ff6334832497f7) (w 0x163e022858f0401 0x20842de86cf104d 0x49c0a4806900ce 0x3006249856497ff))) (q (q (w 0x3c44734c03837a 0x301e04980d4980b 0x1b32573cae702c1 0x279c57f4c098c42) (w 0x2c7c17f834d02b6 0x302e1d787e11056 0xbac606c29f0d99 0x17345394c0f8cde)) (q (w 0x18cc35589289823 0x133c36c86d708be 0x2f365e686d89827 0x1e2460ac1bb09c9) (w 0x207c08a819d0126 0x20a440d87df179a 0xa2c146838d091a 0x1f841d0882b073a)))) (q (q (q (w 0x5825e6c3a30f8a 0xbac04780cb15fe 0xd3260bc19d053a 0x13ec3498c0b181e) (w 0xebc60b815b022a 0x1322605c3b30dba 0xfc27d817b0952 0x52c0a1819d0332)) (q (w 0xd240ad813d15fe 0x1b74605828312da 0x52c27d44a98766 0x19643308681069a) (w 0x2f341d986dd0952 0x271c41144a99046 0x12a6254850f15ff 0x12a25e6c6ab0dad))) (q (q (w 0x6e42b144a9832a 0x302e24683a30f8a 0xb9c40e835d104d 0x13921aec82b05a6) (w 0xd743c48c0f837a 0x17942468143075e 0x20b427281b90f8a 0xeba1aecc0b09ee)) (q (w 0x14844e34c0b85ce 0x208c1ae881f182f 0xd760ca84a90f4e 0xeca254c1b909c9) (w 0xd740ca8c198dc6 0x306e1ae882f151e 0x207c60ec51f0ab9 0xd744178c1b09ee))))) (q (q (q (q (w 0xd760ca8823091a 0xd241038a791181 0x231c367838d024e 0x1a7a53cc3f10ba6) (w 0x13c44104c1b8d16 0x2bfe0ca8afe983f 0x308627b8a07103d 0x235403e8bff02c1)) (q (w 0xbf4264876f0b1e 0xf419286730cea 0x67434483210542 0x147c3d3881f1236) (w 0x2f8c28783070a4e 0x1142c88bd88b1f 0x19bc33a86cd0992 0x246c19088d5864a))) (q (q (w 0x2f8e3418307103e 0x58422a807d0141 0x7f40fc876f17f6 0x44c1908b13033a) (w 0x29bc33782fd0d9a 0x1a0c5f185210f4e 0x2bfc287858f105e 0x208a2c7c1951046)) (q (w 0xd5c41681951842 0xd7440c858f102e 0xa7c4ca86c6832b 0x1b743f086790516) (w 0x23bc3e24aff9056 0xe3415f8aff073e 0x20bc36e83b30772 0x208440f849f032a)))) (q (q (q (w 0xd5c41684f109ee 0xd7440c858f102e 0x16dc18285b8832b 0x163e1f489ac86bb) (w 0x582477c49f1181 0x26e257fc1110106 0x3324dcc5ed0aea 0x2f8e11880ad057a)) (q (w 0x296a125c2cd0495 0x19c1194bfb845e 0x3086246864897ff 0x1a2c2f6857506b9) (w 0x1a2c2f6869e9847 0x309e31886d2984b 0xfac230c46108c9 0x2c7c1dc44658c62))) (q (q (w 0x30ae1ea85869853 0x2c52616cb1f075d 0xe741ba4c2f83aa 0x25c42604c31938a) (w 0x15c42e2858492e3 0x71c0e483369867 0xecc1b88374986b 0x1a8c32b4c378772)) (q (w 0xc9417e8ba29873 0x308a5d1c4c90642 0x17944ec4c3b8c52 0xc8261ec3bd077e) (w 0xefc2674c3f83e6 0x94c2dc4c418782 0x30f661e88649887 0x13bc61e4c4589ea)))))) (q (q (q (q (q (w 0x1bc2f28414987b 0x2184269812702c2 0x30f41de83c1077e 0xf0442e84c101e2) (w 0xc8261ecc45077a 0x16442644c37986e 0x1a042a386cc8b23 0x311e30f86cc988b)) (q (w 0xc92624c08702c1 0xb4c5bc4c4b8cfa 0x8b423a863c96f3 0x139a626c5bd0b6e) (w 0xf8c2cc4c4f82a6 0x31044304c51931a 0x2041354c5389e2 0x315e1ff84e698ab))) (q (q (w 0xc5262cc8fb075d 0x30f44394c5b870a 0x317608d8160987b 0x30f262fc08102c1) (w 0xbbc32b4c3d98a6 0xbbc1ab8c5a98a7 0x31862ba859898b7 0xee2631c6df0d91)) (q (w 0x1c0439f4c6585d2 0x319e08981988e03 0x9a2634c301069d 0x3c40b04c6b844a) (w 0x31be112834e98db 0x31c608d8689064d 0xd3a639c4230aad 0x46c4b34c758ce6)))) (q (q (q (w 0x31e628786cc98ef 0x31ee17c8687064d 0x1a1c0f98107064d 0x31fe392821a98fb) (w 0xde20b7c16f01dd 0x7cc63d417382e6 0x3206470833a98f7 0x6c00a801f0ee5)) (q (w 0x45c3b94c83910a 0x4443b94c85820e 0xb0c31e4c87820a 0x7cc17d83229913) (w 0x244616f89109917 0x134a646c6910695 0x1a3c2024c8f893e 0x24a2648c5b90b76))) (q (q (w 0x7fa649c38f072a 0x15d44bf4c95808a 0x9dc3a0838a992f 0x18b264cc2b906c2) (w 0x2eec145462d8b9e 0x3dc07f86f29777 0x32761b881789937 0x2da64fc8e10671)) (q (w 0x28d41a480610286 0x10401a8264816f 0x21a64348314806b 0x29aa64ecc9d035d) (w 0xe144b54ca18dba 0xe0c35e496b8d46 0x32960dd85629947 0x1b1a64bc5ef192d))))) (q (q (q (q (w 0x79a653c65d0cd6 0x1bc438e813516ba 0x1afa654c7330e5e 0x32ae1c18313052e) (w 0x4d419d805709a5 0x1fcc24f8656995b 0x72427884f70fee 0x32be40986a30396)) (q (w 0x2040428a3f0ed1 0x1f7c63d87fe947f 0x1da2658c5d50b8e 0x91a659c32501c2) (w 0x4f43b48247822e 0x1da265ac2f9028e 0xbe419280e1028e 0x2b5265bc7ad0cfa))) (q (q (w 0xa2c3b4857706e6 0x70c0f58223044a 0x1a3433e82f91012 0xa6c36e83b88aef) (w 0x32dc1a78577175a 0xc8c19287ad0d1a 0x19f40e188090742 0xe841918ab105f2)) (q (w 0x19f417c88090386 0x2bc40ad89668aef 0xe845ee45778aee 0x71c1f885aa9563) (w 0x183c2c24ad58396 0x15de2bb8cae95e3 0x1ffc5d6c60f16d5 0xe7450c828a97bb)))) (q (q (q (w 0x2f7465a8351058a 0x1a4c17c88090386 0x170c32b849f0fee 0x1a1c0e481cb0d46) (w 0x28645f087f29433 0x2f8250cc2f90d0e 0xf543f94bdd8d12 0x28643ff858717ba)) (q (w 0x170c17c81cb038a 0x24ae0ab892a9433 0x30aa65bc2f917c1 0x32ca65cc1cb038a) (w 0x170c65c4cb3961e 0x32f663b87f29977 0x2e5c0f987ff1976 0x234a65dca191026))) (q (q (w 0x12fc3fb8ba9071a 0x1da4290814711ce 0x3c408381170f46 0x1a0c17c896714de) (w 0x204c65e8a191026 0xb6c5974cbd9432 0x70c36f8b050f0a 0x32ec3ef823b1012)) (q (w 0x1fec50c88130b86 0x4f43b44a19997a 0x30c41354cbb828e 0x1da411180810692) (w 0x28644048107022e 0x2b543fb4a198cb2 0x1a444018cb10d26 0x28662bb880f1432))))))) (q (q (q (q (q (q (w 0x286465d811715f1 0x231250cc2f90cb2 0x2aba57cccbb022e 0x20240e1832103d6) (w 0x286457c8351058a 0x41c08b8768955f 0xd3c1118aaf1863 0x286617c8a1915f2)) (q (w 0x1fea557c60f1629 0xbe44794af989ea 0x32c646587f291e7 0x1a4411583a10695) (w 0x26de28789b69977 0x24fc1a7822f1861 0x1ffc3488687196a 0xbe42ea85e11006))) (q (q (w 0x28643ef8577101e 0x1fdc3448cb08aef 0x49c0a3814b1966 0x285c3f94cb185f2) (w 0x1fdc078811b0f46 0x196434988f314de 0x1f7c11d87fb05f2 0x148451548f39432)) (q (w 0x29bc3f987a3142f 0x231c409868318ee 0xd441c683a30f82 0x8ec3fd8cb111e6) (w 0x23ce50c87df05f2 0x71c2bb81cb14fd 0x30c41178cb39006 0x1bc0b082f9069e)))) (q (q (q (w 0x7140e388f3049a 0x15de50c87df0aee 0x32c42bb86911965 0x23ce48384d08aef) (w 0x241e0e581c714fd 0x28660e481c70675 0x29fe2a086250d8d 0x244456e83731916)) (q (w 0xee41d9878f05be 0x30d45bc8b2e95bb 0x15dc3f383590bd6 0x32c456e87de9963) (w 0x203c34188090386 0x1fca56ec6df09f2 0x1e3c47d4cb189ee 0x20240e183b90766))) (q (q (w 0x32d627887f69967 0x2caa65ec5e5101d 0x1f043418397091a 0x1f9c56e87fb1966) (w 0x7ac4c54b2b8aee 0x20240e18321064a 0x32ce21e84129317 0x236a65fc6dd1655)) (q (w 0x44c537898b12da 0x89c618898a9983 0x26b43fb498b8442 0x46c61887f30806) (w 0x236c2df832507d2 0x143c2ae4c318d06 0x19bc662c6cd1987 0x18343f9811b064a))))) (q (q (q (q (w 0x1ffc5b5848d1972 0x2b743fd86830bde 0x1fdc2c787f2998f 0x1994347811b0b76) (w 0x331c46d8c31064a 0x1f9c1ac87df1316 0x1e12618c6830aee 0x330417487a3181e)) (q (w 0x1fec3418cc7075e 0x2b3c5974cc195ba 0x30d41c68cc10fbe 0x32fc40786291862) (w 0x15dc3f389071006 0x191c24987849863 0x2cba3c2c2d305d2 0xb4c3c287df06b2))) (q (q (w 0x331c0f582668f0b 0x30d41ac87df1316 0x20240e1838d11f6 0x30c43c28b510f82) (w 0x241c4018cbf101e 0x1f9c56e87fb0d06 0x30c43c283af0aee 0x15dc3f38cbf101e)) (q (w 0x32f23c2cadd0ff6 0x1e163c28b2b0dba 0x200a4c5c44d07c5 0x32ba56ec5ed15aa) (w 0x147c4734b2b8f0a 0xf542ef8b1a9863 0xcec5198b8a995f 0x1f9c1ac81c9038e)))) (q (q (q (w 0x32fe595880f0aee 0x1e144098a070fe5 0x330627787fb09da 0x2eb265ecb2b1979) (w 0x1e1440987ff0bb2 0x1e8a663cb2b101e 0x46c08987f31482 0x32f465f8cc981e2)) (q (w 0x33043fb87851026 0x1e146648812997b 0x332e22689829993 0x33242ca8599147e) (w 0x32f43ef85ef03e6 0x1e1466386870aea 0x166251fccc10fee 0x322a65ec5951996))) (q (q (w 0x102c2ae4c8b8d0e 0x13bc26185ab0ff6 0x1e8c520852d0fee 0x3c408d81130fe6) (w 0x204c0e581c7187e 0x2cac40785cd0f0a 0x32fa205ca3f1006 0x203c51f88030baa)) (q (w 0x10342614cbf9656 0x44c3f987a30a5a 0x16ac65f80f10236 0x204c0e581c71716) (w 0x15dc3f383590f0a 0x200c20587df0baa 0x102e595880f147e 0x171c3c28bad1025)))))) (q (q (q (q (q (w 0x28fc401840b0ffe 0x1e8a205cb2b101e 0x3c408a8319070a 0x102c3f181c50392) (w 0x4dc0dd807a8aef 0x1426a84170ac6 0xfac2f2800b0012 0x1c1439686f908fe)) (q (w 0x149c08186ff0e06 0x1af421f84f50ff6 0x203c1ab835b0d76 0x2c002831909ee) (w 0x1fcc40387eb038a 0x102c3f18657094a 0x10122d5c1c90396 0x317a37cc5b908e2))) (q (q (w 0xc043b44703828e 0x1c0c0b0834f010a 0x27d43c2c691044a 0x1c0c26583e90812) (w 0x1ffc2ef8af08813 0x49c3678803192e 0x2b523f5c1cb038a 0x10243f548078ba6)) (q (w 0x201c40187850813 0x240c1ad87e70fbe 0x15dc20587e3038a 0x28fe27b880e8fd7) (w 0x1fcc2d5830d0fd6 0x3062186c40b0fc6 0x13d461a85ab871a 0x9323f5c6b309ee)))) (q (q (q (w 0x1e1403787df0bd6 0x1e160e281c702c2 0x2cbc16984f516ed 0x1f7a56ac6950bd6) (w 0x200c3c28ad50812 0x1f9c51f86b3100e 0x1fcc2bb830d0fd6 0x102637c897e861b)) (q (w 0x1f9a186c6a30619 0x89c20245778676 0x72c0e48c388fd7 0xd2a186c30d093e) (w 0x26a44884a3f85fe 0x26a640481c30772 0x1e8a56ac5df1971 0x143c2a184bf01fa))) (q (q (w 0x1b223d1c40b0fc6 0x1a8456a87ff0cfe 0x195c36f830d1026 0x127c3d181cb0392) (w 0x1f9a3d1c30d1026 0xd6c1ab87df1352 0x1892578c40b0fc6 0x13ea595c455054a)) (q (w 0x1e8c2598b2f8996 0x1a8432b47a3901e 0x1e8a0e5c1cb0392 0x2dac56ec5c315ba) (w 0x72c363860d0b86 0x19e424f868d0d3e 0x72e18688130f46 0x170c65c8add0ffd))))) (q (q (q (q (w 0xcfc4a687c095bb 0x71c56e869f0cc6 0x19e440481c30392 0x1f9c18688130f46) (w 0x204c3d186dd0396 0xcfe65881cb861a 0x30d23d1c66d0991 0x1c0408147c1958e)) (q (w 0x9c400580050716 0x61c2b0400584ea 0xc340e580050322 0x7140e48313062e) (w 0x1fcc57c840b0fc6 0x1aa432b40058396 0x1ffc2ec8b6a8e03 0x2b1e17f8ab2929b))) (q (q (w 0x201e19f8807101d 0x299c62a82ff1221 0x17bc2dc8471080a 0x1a4464b8575044a) (w 0x200a0e1c8090386 0x1f7c26581c3100e 0x141ab87e706b6 0x102c3f1833f101e)) (q (w 0x135454688f28387 0xd241a581270ce6 0x18fc66248078d22 0xe3436b86d90d42) (w 0x241c4018225100e 0x1ffc2ec894d0c1a 0xd6c3ef86810386 0xd5c3f384f50ff6)))) (q (q (q (w 0x1fcc20587e3000a 0x203c18688130396 0x70e65a8005867e 0x9240e5c2d30771) (w 0xcfe1d08348861b 0x15de093814b0aed 0x70c40785cd120d 0x7240e385768ff7)) (q (w 0x2bf22bbc0050fee 0x3f418b4809895e 0x102c3f181c50392 0x70c578880e9027) (w 0x26a43e087e6929b 0x71c2f3830c8f83 0x71e0e1880f038a 0x25340e387c10fbd))) (q (q (w 0xc0401b8768838f 0x138c1a7826b04ce 0x1a3c64b82250806 0x19da186c0050fee) (w 0x28bc075816b0d62 0x30d41cb81388ed3 0x1400580091432 0x243c287e68013)) (q (w 0x1cf43fd87051006 0x15dc13a82710716 0x3c40e1880f0d66 0x7244098313062e) (w 0x1fcc20587e3038a 0x2600287f709da 0x240e381c30dc5 0x2600287f709de)))))))) (q (q (q (q (q (q (q (w 0xff42dc8c890619 0x15d464b82250bde 0x2b5448387ff1006 0x1a4c1ad87df0bca) (w 0x13b43f983570fce 0x1f8c0e1880f0012 0x1600287f70816 0x1d72004c3c30ed9)) (q (w 0xf0c3af400b8786 0x7161e185728387 0x32120e3c3c30ec1 0x1a2c1ae41c98236) (w 0x9d63418c6284e3 0x2c8a186c6931255 0x17145b0435d8ba2 0x15ce294861a8817))) (q (q (w 0x1dd22bbc6591639 0x1a245d1461b8bfa 0x1d7636f8b048e0b 0x126624d841f0931) (w 0x126e2dd86650b7d 0x11922ddc2fd18f9 0x77448144658902 0x326c59884bc8b7f)) (q (w 0x121423f807312fa 0x1407f8413082a 0x144428e841c8ebf 0x171c2b889908ec3) (w 0x26cc4a588628b8f 0x2cac0ce476d8bbe 0x195a3c2c6cb0eeb 0x4b419886f30386)))) (q (q (q (w 0x134446383f307e2 0xf5c0028c3d099e 0x127c25e849f07aa 0x1f7e0f283168f83) (w 0x1a7a3f1c49f1365 0x326c3b047e78d1a 0x1fce00289b30982 0xabc15689db0b51)) (q (w 0x1fde1f885a6855b 0x133c209849d160d 0x1ffe4548ba68ff7 0x19441e886110b05) (w 0x4b417b833a9007 0x14a44e184bc901f 0x1b9437f81009027 0xa3c0f44101800a))) (q (q (w 0x24ae0de8564920f 0x23124a5c5271805 0x149c35f494d8236 0x23ec0dd87ca9323) (w 0x143c1d78787135e 0x31541358705010e 0xc9417e8675178e 0x46c19081eb0d12)) (q (w 0x2a723e5c2df050a 0x5841d78159059a 0x9844d4c5f518b2 0xa1416f896d0f96) (w 0x30fc27b84ed129a 0x19cc334893f178e 0x7ac344832505fa 0x1322130c11b0642))))) (q (q (q (q (w 0xf943e5c48d1986 0x2534130828b084a 0xbec33a8bc7187e 0x46c19081eb064a) (w 0xe5c4ae42618d12 0x26a462a43e58266 0x24441458081043e 0xbf417d81eb0fda)) (q (w 0x24fc19086690ce6 0x46c3448c3f064a 0x13b43fe889f129a 0x1fb2130c4f704c2) (w 0x1e824a6c1410276 0x1e024d4c783037a 0x26a64d481b90376 0x6c00a801f0f0d))) (q (q (w 0x13fc2ae49af8f36 0xaac15a864689ff 0x276e3268c269387 0x190c32382930c35) (w 0xcdc02981389433 0x184c4944a9d8672 0x142c38585087a 0x2b5635486d2887b)) (q (w 0x132256ec5df0825 0x1582578c65d0ce2 0x29da57cc563086e 0x145ad4a77800a) (w 0x21ae002886a95fb 0x32372c0050dc9 0x14374400d800a 0x25f6002897c8dd3)))) (q (q (q (w 0x1baa379c0050de5 0x1437846eb800a 0x1cce00287328de3 0x1cba39ac0050e69) (w 0x14377472f800a 0x1cae002872a8ddf 0x2a8213bc00504ed 0x144944aa1800a)) (q (w 0x2c1e0028c129253 0x324a58ec0051931 0x144344b23800a 0x2cc60028c9a90d3) (w 0x2252002c0051951 0x250a5adc4f709da 0x8625b0c1050222 0x1d925b5c6f10e4e))) (q (q (w 0x1bc43994b8b8e62 0x2e9e09884d09747 0x16ce34a8b5b0b65 0x16e25d6c8db069d) (w 0x304e2ba82250bde 0x1e7a61ac08704c9 0x2cc420e4c63891e 0x3216246864698fb)) (q (w 0x1fb2649c5711855 0x227c00f80150036 0x326e379841c9933 0x32a623f83eb0825) (w 0x672658c1dd062d 0x73c4e54cb5854a 0x3b428581789397 0x2c7c04880cc9973)))))) (q (q (q (q (q (w 0xfac2674cbf8106 0xfcc59881c29983 0x1ba44864cc787e2 0x89c20185bc921b) (w 0x3640804cc98d1e 0x14b407e8a049997 0x333e1e78c9a999b 0xde2637c69118dd)) (q (w 0x2a2a668c66b0ce6 0x14b435c4cd3840e 0x13dc08988850f76 0x10bc3ff860f0642) (w 0x1a8c612842b084a 0x182c33e86c7117a 0x221266ac3ad0c0a 0x170420284eb11a2))) (q (q (w 0x754100800f0462 0x1824142860704fe 0x109421787ff0d16 0x22f45e08cd50856) (w 0x26d43638c250be2 0x1814305827f0cfa 0x22f2275c68b075a 0x1a6c41586c713be)) (q (w 0x308c13887ff0be2 0x10ac21286070c16 0x1a6e3048605085e 0x1a6c4dac4f9113d) (w 0x1a6c27b88848d37 0x13ae2758843075a 0x150c3dd80fd0985 0x2f0611285c08d37)))) (q (q (q (w 0x1b1a66ac0a1032d 0x335e302860b0cfe 0x17e44cd82070b71 0x1b1c66b86590ffe) (w 0xb4c2468c1d117a 0x10ac21286070c16 0xeb43048605085e 0x13ac45c882b06b6)) (q (w 0x10bc212842b1932 0x18444be87f299b3 0x1924038807508be 0x17ec20c89e1190a) (w 0x336e1ea848f10da 0x22a466b8c1d1179 0xba44d7848f19b6 0x32641d682d319b2))) (q (q (w 0x179421784250856 0x304a66cc4eb1172 0x1a043634cdb8d22 0x101266ec6050c16) (w 0xf345ed4cdf80be 0x33641ea869a97b7 0x335c28788850ffe 0x182c36586c70d02)) (q (w 0x1814217842b084a 0x3c4481469b875a 0x263c093823d02c2 0x1bc1ad82ef0672) (w 0x336654788bc99af 0x774128469b8d36 0x1a2465b898499c3 0x1a442628676996f))))) (q (q (q (q (w 0x182430582f9127e 0x28cc19c44c58d12 0x20ac0ea82ed04a2 0x46c1308321064a) (w 0xe3427a868905a6 0x1a6c42184c510ae 0x28ce27588b90bca 0x28cc1ac82611055)) (q (w 0x22e4262885709ea 0x131634d884309d6 0x1824303825f1885 0x16e403585b69467) (w 0x338e30486071887 0x181c1178a670b81 0xe2435d4a678c12 0x13040ec8a590b02))) (q (q (w 0x3c439f87ff117a 0xc8437586870d06 0xbdc0ea80270646 0x93c327865505ea) (w 0x20ac4c283370492 0x1094169820704b2 0x210c436842f0856 0x22f20ecc8570b86)) (q (w 0x44c34187bb1482 0x12c40b0867701e2 0x100c02f80691126 0x338c53381d90b82) (w 0x181c30580170092 0x210c1c68609085e 0x39c3a641d9910a 0x182c58783250cee)))) (q (q (q (w 0x44c3dd40e78c12 0x231c45e43899482 0xe340ec80e70d06 0x131434d884309d6) (w 0x766078838881cf 0x1b1c1928893117a 0x182c07386590d1e 0x1a6c42183ad0c0a)) (q (w 0x313a073c4c5110a 0x1b1c66c43898806 0x18141d6860b0cc2 0x10142e040e781ce) (w 0x13dc1a38884898b 0x172610785c889d7 0x1a6e32c8669161d 0x1b1a533c14b069d))) (q (q (w 0x313e302860b0d06 0x76608d81d91109 0x1f02672c20f066d 0x23bc4424ce78d46) (w 0x33961778ce499d3 0x215c471c35711c5 0x4f40a3874c99d7 0x2214477889299db)) (q (w 0x3212677c4f709e2 0x337466c4cf18c56 0x33c464c4cd999d2 0xb4c66c8bb309de) (w 0xeb4217842b084a 0x22c266cc0e71162 0x33a60738cdd99de 0x33a445c85cd19b1))))))) (q (q (q (q (q (q (w 0x2372073c0e71162 0x14842b24cd98d46 0xd2c42b4ce9837a 0x16b2677c207041e) (w 0x93c3158647081e 0xb4c32c866119de 0x33be41585d101ce 0x33ce2cf86950bed)) (q (w 0x1654679869d1171 0x1824302824903aa 0x17da679c82b0ba2 0x1146764cf58d3a) (w 0x18243028cf50b2a 0x83c42b83490b3e 0x164a67bc2071056 0x18243028cf719ea))) (q (q (w 0xb4c6778cf30b3e 0x22f2677c8a901ce 0x33ce31586dd150a 0x29bc2a686cd0dc5) (w 0x210c3438cb705f2 0x33cc45c898506b6 0x10943058cef0476 0x22a44158605085e)) (q (w 0x33be07383b2996f 0x185c4944cb7996e 0x33d62788bb299e7 0xcf267bcc851931) (w 0x215c4c2820f072e 0x49c0a2814b0fb2 0xd64107824e867b 0x2ea41ae885699f3)))) (q (q (q (w 0x22141ea89a71086 0x15c4073833d09da 0x2ecc65b86951056 0xcf6212842b085e) (w 0x2ffe1a58bff0699 0x33d267dc14b0691 0x33d6212842b085e 0x22f219ec33d1172)) (q (w 0xbe45cb832703b2 0x76434d820083b3 0x215c17c8a870cb2 0x167c073827f0b92) (w 0xcf44158cb70af2 0x9241038ac083b3 0xcf42e580e705a6 0x20ac1ad8cb703ba))) (q (q (w 0x13aa2e4c1d91086 0x81c53244eb824e 0x172445c84eb0692 0xcf665b833d01ce) (w 0x215c10783550491 0x76442181dd067a 0x20ac65b85cb05a6 0xcf6169856883b3)) (q (w 0x10bc21582e9135e 0x27d20ecc1d9084a 0x1a442e0835307d2 0x172602183e289d7) (w 0x109434383210b36 0x326234dc6090c0a 0x28ca4fac4f904e2 0x18142cb85930cb2))))) (q (q (q (q (w 0x183c6104a338c12 0x1b7437088bd1932 0x10bc215842505a6 0x182c33c86c494cb) (w 0x29941d94a878c0a 0x313c45e4a6581ce 0x313e32c85949583 0x7540ee85b91152)) (q (w 0x181c1278251040e 0x164a65bc6090c0a 0x9fc64ac595192a 0x22e267ec6090c0a) (w 0x22c44fa8cff8bca 0x10ac217860903b2 0x313a680c607084a 0xfa424d85b704a6))) (q (q (w 0x28cc1e684910826 0x22c430486050c0e 0x10ac17489af03b2 0x1f7a129c425085e) (w 0x1ccc378816101e2 0x224c4078135071e 0xcdc43685fb0d1e 0x28ce177833b024e)) (q (w 0x2784627c4ed1109 0x28cc2db83e9080a 0xd5c17783370572 0x89412b822710ae) (w 0x22c44fa88b9040e 0x191c303860903b2 0x26bc24886490c26 0x94c3ff82d305d2)))) (q (q (q (w 0x10ac212842f1a02 0x3c10282689a07 0x340c24d8c9100be 0x1824215860704fe) (w 0x340412981d91162 0x323c4494253860e 0x8c41a681270296 0x16dc671888507d2)) (q (w 0x165432c86610d0a 0x9244cd81d51152 0xd6c3028285040e 0x18244fa88b91056) (w 0x181c212842b085e 0x5840348c90991f 0x182424d806f0856 0x1ffc2df80f10c0e))) (q (q (w 0x19643488cfd10ae 0xd6c65b8c8f0b72 0x22e468082531056 0x109430382d313ea) (w 0x39c304842f0856 0x94e18381d91162 0x1bc4647c4a70cad 0xdf439a87330386)) (q (w 0x8f403b83130706 0x37400586569923 0xe541c7859d0e5e 0xcdc0eb81db00e6) (w 0xbbc124824f0676 0x1b442778cf681bb 0x167440780dd1766 0x75c0ed804b071e)))))) (q (q (q (q (w 0x93c4cd833b066e 0x10bc21584250492 0xd542e1886d0bf6 0x123466240dd85de) (w 0x182c64c86e31337 0x1814217842b084a 0x22f43518c90996f 0x170432c8cb70dbe)) (q (w 0x181c2fc84050af2 0x21b430485fb0856 0x82467782ef1162 0x5144498141041a) (w 0x8f448180f102c2 0x1bc16981d901ba 0xd5466b83970fb2 0x324645c82531056))) (q (q (w 0x4b465bc4a709a1 0x335e1f489ce998b 0x1a3c27785c11932 0x10943038cc51766) (w 0x22c4304842f0856 0xe3c5e64ce383b2 0x76c671859d179b 0x324412881dd03ae)) (q (w 0x17ec16980dd041a 0xbbc2e181d910da 0x3246129882b06aa 0x10942f68a650ffd) (w 0x764458842f0856 0x94c6488a658b86 0xfa426a88929923 0xd242e081270296)))) (q (q (q (w 0x181c64888570d22 0x76445880e70c12 0x338e08881609923 0x221451e89270f76) (w 0x24e251ec6a309ea 0x11a49cc74d19da 0x444047888507c2 0x12344b587bb183a)) (q (w 0x109445e8a3d1932 0x221251ec42f0856 0x10c1f08161124e 0x22a451e867f0b36) (w 0xbac0ea81dd00de 0x22e41ad8249049e 0x1824302828504fe 0xb4c103882b0b86))) (w 0x32442d7822f1272 0x39c12981d91162 0xb5f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(4,222108194734179),(5,218259904036963),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(26,792726454291046533),(91,927845989125062799),(110,581902242156504799508548624422),(115,15772147889),(117,100067639189659),(128,19949194611137382822494212),(135,959366236432547868),(142,99517144998021),(145,42041825443638678169279933591151755396),(183,66196437058138960729112723),(185,9224227823600260079763),(202,11274756136),(225,224307217989731),(226,213861857525859),(227,216060880781411),(228,99515802632276),(229,2097201),(236,15772033127),(243,10773348923201055662084),(244,10773348927599370608644),(255,810742502202318980),(256,1026915284316102788),(257,1026919682362613892),(258,1026919682631049348),(267,10846928735012546469894),(268,10847144907794660253702),(269,10847144912193109417990),(280,819750800968704134),(281,1035923583082487942),(282,1035927981531652230),(285,15099961385),(291,125906229543045),(293,1108016912255041711),(297,129208186970165),(304,123159597981865),(312,9187550532977523703905),(314,1139548159779504309),(315,1806001728584532012),(342,31435871591491361701224486),(345,252231819058339855),(354,1107986125795221654),(386,1121523314164293729),(390,968374537145360519),(400,12148048020),(405,57181517570086),(414,11879112721),(415,100617059352726),(419,56630687997974),(420,104465886920854),(424,1107989974220185750),(430,56631627276329),(439,68727664451629),(442,1053947328648847525),(452,74357461301979076927676551),(475,77380587498730098825281680),(477,80273342496835),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(494,11953940565911115702276),(497,116561924366468),(498,5838921759),(499,125358554259588),(509,12027736550504854511622),(514,117661570228358),(515,126457663250566),(516,4990047236500344315675665480597638),(517,6913040454),(526,15053020595190753755202),(528,923326993851793540),(531,932334193106534532),(534,986377388634980484),(536,119860593524899),(542,17614380564842425028692158333682303012),(552,77380587606841232450805925),(560,495443793135919174),(561,99517413531796),(562,712783),(565,16040730798),(588,15034097808),(589,1071984270166769830),(596,6509813789),(600,981902380739747986),(610,609138438938087858917432672390),(626,794656),(629,589329282504707861550000816215),(639,53332421533776),(646,1139531116677685405),(692,6912606225),(697,68726255427661),(699,1153060609405518005),(701,4501496501875354673202),(711,13355376725),(712,604186376475677435718452682900),(715,1062977070777794724),(718,1182075619436198885535255141489211091575685124),(725,138555109933119),(727,9150643507089563254837),(728,9003056068993060806820),(729,16710811732),(730,131404995559591),(733,125906229469331),(735,4464566959640202780692),(739,4464575992129231691817),(740,116561924366485),(747,9297978755151536250903),(781,307042076661112988414421516332),(782,13429788191944442740780),(786,130307430383788),(787,138554371571884),(790,6913015887),(797,16040902830),(798,16040706222),(845,1058471820742008996),(856,138555311210682),(869,140754468831452),(871,6912925718),(882,1751936540138848260),(883,436895898602283028),(884,1769950938648330244),(885,1787965337157812228),(886,9003056068993060470893),(887,1751958533056086060),(888,1823994134176776196),(889,1842008532686258180),(890,623997044066210344282984095880),(892,609136625549358436973200851078),(896,53882177339442),(897,100616656552071),(898,8117526774613701460102),(900,3252503),(902,3350807),(906,3318049),(907,3350817),(909,3219749),(910,3252517),(912,3350821),(914,3252519),(916,3350823),(917,1769972931565568044),(918,14352044320389790793794),(919,1783483730447679532),(920,14794766178158820032578),(921,1819512527466643500),(922,1842030525603495980),(925,954842291477291049),(929,3350845),(930,3187007),(934,129202415255684),(937,3252551),(939,14942340130748496445506),(940,9076838516396282527879),(941,14610298737421724516418),(942,9335106467317178187921),(943,17614380554934974967580569644680159253),(944,123314344747336099095494722),(948,41875671944170399535920279178701938843),(949,80273342496875),(950,5192923292768438699446070017433641),(951,756685010740740136),(952,1026900988382969956),(953,954843394345042004),(954,1067478470777610388),(956,1134987379439861884),(957,963850593599782998),(958,819735405523927094),(959,1035908187637710950),(962,9445872501804105965716),(963,657604719426961424),(967,1153060604975915181),(977,9261364524271848161428),(982,136901480063109),(992,4612235508165301149751),(997,9002970490152766570593),(1007,3726494533608875917317),(1009,55531511930965),(1011,1153058410180968631),(1013,8523359645637123842215),(1014,1008886589873487968),(1016,810728206269186100),(1017,17614319707706164455336192668613386246),(1019,495453140528414807),(1021,604181237950323944080945053766),(1023,1026940575633997924),(1025,57181383319629),(1027,1040435979809505367),(1028,64987548154537074985451652),(1031,391843957598109715),(1033,563017029335531597),(1038,8634116662475879710870),(1050,4563738641),(1060,32644834507256671550906388),(1071,9003042556542897651821),(1073,3984965149812410720297),(1075,31435797858561011640344617),(1076,17613609731753707957505723450309787652),(1077,17613609731753707957505723451719188486),(1079,1117012568181407864),(1080,887309742778802308),(1082,1116992775226073129),(1084,1116993323036344440),(1120,6912925778),(1121,8191210148874180280465),(1122,99517144924293),(1123,1024062),(1124,8389058591),(1125,5839167510),(1126,779213455781740692),(1127,563009333223923780),(1128,68726255427620),(1129,679998),(1130,76473561092642293719277716),(1131,104464947404937),(1132,131401304367238),(1133,1071984270166614182),(1134,8188125246),(1135,34088619008022),(1136,5838888982),(1137,544969643463712790),(1138,544983387359059999),(1139,50583374045204),(1140,1040435979809628310),(1141,8389361724),(1142,100615380787239),(1143,6912925781),(1144,47834460512287),(1145,7382687766),(1146,981885336094474395),(1147,134702322122872),(1148,141303955292256),(1149,1053947327709200543),(1150,92365419872296),(1151,544996034964226096),(1152,468429892154327076),(1153,544965795038658580),(1154,968378385771675798),(1155,10773348927599706152964),(1156,7382687814),(1157,6863004042621361627236),(1158,19949268407121976427069444),(1159,81919253839900),(1160,1053944579265732770),(1161,9335178535359059959949),(1162,990904629574475930),(1163,1139548161054572653),(1164,1139548161053663325),(1165,756686656652083240),(1166,136905640345652),(1167,1107986125593821247),(1168,1116974629257904180),(1169,1153060609204256947),(1170,139104663568468),(1172,262470492037476332793191841836),(1173,436899746758762513),(1174,134152566579347),(1175,134154714259603),(1176,1107986125593690175),(1177,14832083004),(1178,855784545856962695),(1179,86321730314376),(1180,9076856534643418120324),(1181,468429891147554852),(1182,633901773675270397284876402850),(1183,134152700993684),(1184,56630687752233),(1185,1116972980930379896),(1186,855784546259771542),(1187,614092617205154558101236809894),(1188,127554691555464),(1189,68725986533393),(1190,1008893737839919200),(1191,745534),(1192,116010759012502),(1193,9335052421375286984858),(1194,3136252770294392332308),(1195,843838),(1196,8560329678483520290951),(1197,1044934630963486856),(1198,5838979094),(1199,1044931332160143496),(1200,83021986971678),(1201,968374537145335958),(1202,118209782243382),(1203,139100503318676),(1204,999899734335545494),(1205,68725986730013),(1206,1433767),(1207,1564794),(1208,3984965149813551693844),(1209,1008928926440472731),(1210,67707742001203571594543246),(1211,373831758179115028),(1212,8389509182),(1213,108308875313222),(1214,262468981064678267941168398340),(1215,8560329705973257527465),(1216,623995532908949338447685451972),(1217,9298226493818341236872),(1218,1117021912418426921),(1219,9002970490152766570589),(1220,270246767659229220),(1221,130306356584580),(1222,9335097462319832735908),(1223,279253966913970214),(1224,563009333559263261),(1225,3984965149814021595204),(1226,2056254),(1227,2056383),(1228,31435797804513967284232230),(1229,1139548161054703713),(1230,270246767659229204),(1231,8389492828),(1232,76473634987712128990462130),(1233,436895898602479645),(1234,743124728398888980),(1235,454917442998018089),(1236,711654512695975969),(1237,1099003665954807976),(1238,5839167558),(1239,981897982155816976),(1240,1121500773102272671),(1241,55531511914578),(1242,16712032352),(1243,130306959974522),(1244,1121526065091354820),(1245,3394583746320766631956),(1246,8191210155471250104470),(1247,1026919676791791668),(1248,1026920776303419446),(1249,57179973738535),(1250,134152700993700),(1251,794716),(1252,15235195044),(1253,8634116660276118233255),(1254,12818792558),(1255,53331011903496),(1256,990894733030301836),(1257,12752068753),(1258,1099004215442186413),(1259,55531511914516),(1260,57181114777668),(1261,680015),(1262,554002134774620228),(1263,563005484463202345),(1264,55531042111558),(1265,3136252768095167610900),(1266,544968543952085012),(1267,990878239617589381),(1268,9335097462319832473764),(1269,507955),(1270,436895898602676292),(1271,76168082578372321199407124),(1272,999471),(1273,53332018462749),(1274,616566079210716153310258774220),(1275,108308070047826),(1276,6715317457704702353462),(1277,252231819259592726),(1278,468429892288561160),(1279,8560320698775009263749),(1280,990879339733221523),(1281,7674638263315883761806),(1282,4612100382582213353492),(1283,8389402709),(1284,1107989974219931699),(1285,75566940623001156706558099),(1286,63475173286816934754680979),(1287,64383048328718116948459667),(1288,67707446749697457930748040),(1289,963886876879233110),(1290,1139547611433173224),(1291,53332018454557),(1292,2515291169097210980392989583048770),(1293,436896998315434013),(1294,8265069183311872639112),(1295,1139547611298857191),(1296,990912325216346260),(1297,7010478906672111837326),(1298,3136216739298148761629),(1299,4612068855185597153309),(1300,57181114777608),(1301,53332488216605),(1302,68727664844892),(1303,9076897086833086128283),(1304,10067542025),(1305,336238029275836752467245381174332118892582),(1306,113260906021007),(1307,9261364533069014925476),(1308,136901277941812),(1309,954848891298914388),(1311,1107989974488637606),(1312,562997787881611284),(1313,562997787881807901),(1314,113260906135695),(1315,16040648878),(1316,4058752127208035762198),(1317,633901773896676369315980026034),(1318,1035926876180766772),(1319,70730609916528611399319711),(1320,90718098726997),(1321,124806717800596),(1322,887266307975430180),(1323,999527),(1324,562996688168656916),(1325,1121523316177813670),(1326,1139544860908175469),(1327,468429892288282644),(1328,9003074083391569952837),(1329,495453140528439334),(1330,136904970150065),(1331,1108003718115508390),(1332,12147916837),(1333,1153060604975792276),(1334,74962403651473226838622328),(1335,134152566751389),(1336,990887036851560596),(1337,59380608065584),(1338,8781690634858913120422),(1339,33551491928950896100589612),(1340,824227459406553175),(1341,1067447680156934276),(1342,68725986549789),(1343,633901773896676366566932848812),(1344,454917444138868777),(1345,463926292661051433),(1346,1024110),(1347,1153060609539793116),(1348,68727664844860),(1349,9076870067985174544455),(1350,9076838540034976899143),(1351,1564797),(1352,563007134804508708),(1353,123706333118504),(1354,1153060607593128101),(1355,9445786910318354776209),(1356,73752924623199418436657316),(1357,12148048029),(1358,688320656035441644330211852306),(1359,57179168186376),(1360,1787976885251260420),(1361,1153050158340235409),(1362,138005085331604),(1363,9445872510600199184532),(1364,9445872475956522401860),(1365,17181810861),(1366,3837386685926659637270),(1367,563007134804705316),(1368,1107986125593895081),(1369,9224227823600260079773),(1370,12147826821),(1371,12147007509),(1372,1134986279256465449),(1373,1116979577396068407),(1374,1116992773750235256),(1375,9076843046387410083975),(1376,140753260421244),(1377,468418346275381265),(1378,9150296695277598974007),(1379,9224227823600595624093),(1380,56630687973398),(1381,100616455315606),(1382,126458065182804),(1383,1556529),(1384,66527701630993),(1385,792725353370058887),(1386,901211),(1387,1026899886588960809),(1388,14429905059),(1389,8486322015906839584791),(1390,544991085618315332),(1391,10134151253),(1392,562996688168853533),(1393,9076838540037124833391),(1394,1024103),(1395,81372987973714),(1396,136354542321748),(1397,1135032458745126981),(1398,125355601207437),(1399,136901480063140),(1400,1022438075987951764),(1401,16577372308),(1402,6912925734),(1403,126455917699124),(1404,6510190624),(1405,1026937271394050132),(1406,262472607915933089824959217708),(1407,86321730297989),(1408,824257697989820468),(1409,3726512549656854413353),(1410,1153050159749546129),(1411,262470492369544753215823134764),(1412,4612140914978859687977),(1413,64986515114354796263473287),(1414,860283745827127432),(1415,134152566751365),(1416,77380587561805233492656290),(1417,8412706189046654935188),(1418,4612172464368527310884),(1419,57181114761224),(1420,743151119899574340),(1421,6678189784575616131140),(1422,37480796062654067147898908),(1423,1053944579265675409),(1424,1441855),(1425,262470492037476332793527459884),(1426,15053020599039849799746),(1427,1139544861982818483),(1428,495453140394049613),(1429,15906668685),(1430,7181500464),(1431,136354475966551),(1432,15089819494550180372486),(1433,1116994974048518160),(1434,837769598127751184),(1435,50583642480660),(1436,279253966913716243),(1437,1107986125593763990),(1438,136354743525417),(1439,53332421550148),(1440,5054876281347210813476),(1441,1153060609204125883),(1442,53332421115933),(1443,123314344747329500750282781),(1444,1026918033095172228),(1445,887268507200036900),(1446,130307430326437),(1447,3837386691973973729321),(1448,7382425631),(1449,9150589481488032718968),(1450,9335151500559773401168),(1451,7674638254518985359493),(1452,30790016966703),(1453,14295171158),(1454,2066283061725517496327),(1455,76473782561670207231377428),(1456,1116979029250982008),(1457,6494033123002691993736),(1458,12282364063),(1459,8187764767),(1460,7181500496),(1461,252559716987521837668862312452),(1462,563007134804754500),(1463,16912310332),(1464,8389435452),(1465,1135032464650698812),(1466,14314948152665208881180),(1467,138555109933232),(1468,17180385329),(1469,15302434957),(1470,68725651243067),(1471,68725651234845),(1472,8187682863),(1473,401455),(1474,3984965149810598518789),(1475,58830852235300),(1476,2066283061726054572070),(1477,12876304794493026664514),(1478,4612172464368527310916),(1479,486445941273698340),(1480,3837377684772437008389),(1481,486445941273698372),(1482,119687567288490562035482690),(1483,139100503318692),(1484,468429892825489444),(1485,107),(1486,3837377684776262672452),(1487,134702322122836),(1488,4612172464368527114300),(1489,262463237744553761983627837444),(1490,31434137529985090864611333),(1491,47834258989063),(1492,968378385771700374),(1493,7382483003),(1494,74357719601440899416244374),(1495,2150187984959095415146879673450502),(1496,68725651497020),(1497,981902380337037398),(1498,6161680925769314107400),(1499,50583642480708),(1500,9335169515514481582200),(1501,626471413061316077540284399778),(1502,31435871591491361164263432),(1503,1958010),(1504,74357719596934552016576681),(1505,563007134804607024),(1506,123159329734855),(1507,16376045731),(1508,9297978721614351212598),(1509,4612154448320481894468),(1510,483383),(1511,1153038058476781584),(1512,68726725247067),(1513,609136625549358428175966994566),(1514,990904628500660369),(1515,6493970066010503446663),(1516,130307430326404),(1517,109414628261968),(1518,14295670962),(1519,981886983952621719),(1520,134154714259634),(1521,450660955346230907172350394502),(1522,104465886920727),(1523,1040432131183132807),(1524,1067410293070250052),(1525,1139534412930891924),(1526,1026913082138239016),(1527,9445872497402972536976),(1528,68725986992160),(1529,17181368479),(1530,100616455241853),(1531,486445940870610961),(1532,6198763614035793461288),(1533,9187519006128649724039),(1534,135806062076052),(1535,74357424264358147099312296),(1536,53332488224785),(1537,53332488200209),(1538,81919790997589),(1539,7674638263315883761800),(1540,9335178535359664062637),(1541,12752101521),(1542,9335178535359059730605),(1543,6509797393),(1544,66527702081584),(1545,9076870067985376010409),(1546,6509813777),(1547,6510256157),(1548,138555109933246),(1549,1153058410180968679),(1550,68725986992208),(1551,136900472651816),(1552,59380608016432),(1553,1121527164602982497),(1554,1153058410180960485),(1555,999503),(1556,1153050159950872721),(1557,468429893161099300),(1558,1053946778892910737),(1559,6087988553658181394524),(1560,563003285574426644),(1561,59380540940324),(1562,792726454291169425),(1563,1153050159615271060),(1564,68726054076466),(1565,1121523316177100897),(1566,67),(1567,125906229469332),(1568,712771),(1569,9076870068535266394247),(1570,1139548160517644445),(1571,9335178535359664062669),(1572,92918800089233),(1573,136901345820820),(1574,74357498236005669179801735),(1575,15772344404),(1576,626471412913719610253556088964),(1577,549493036112338997),(1578,1044931881915957383),(1579,74357129229057803783684231),(1580,1053939081371992223),(1581,4612230984222426505236),(1582,117110136291464),(1583,92918800089223),(1584,9003056070092773687460),(1585,1134986279256858705),(1586,17181253777),(1587,120958427046042),(1588,1107986124788383891),(1589,8560329682331811217544),(1590,10067443733),(1591,1040432131183288470),(1592,117110136520868),(1593,1008928925903593630),(1594,1108010315185176726),(1595,139102516601013),(1596,1139548161054703709),(1597,1031424932129874068),(1598,2150158272886700134584118252052486),(1599,14647174191377277050886),(1600,391843957598109718),(1601,981901280825409620),(1602,60480119644208),(1603,954849442665644116),(1604,16040706225),(1605,125906632220841),(1606,1040435979809603750),(1607,549493036447842323),(1608,1058443230486773813),(1609,468430992874053668),(1610,604186074354943536044875022504),(1611,1040457421293019305),(1612,1008926177124515936),(1613,262470492037476332790507159556),(1614,549711270947250233615007760526),(1615,391847256200241174),(1616,1139547607070425236),(1617,563017029805056045),(1618,53331682910225),(1619,140754468831459),(1620,468427693399597124),(1621,4612100380382988746797),(1622,3210102794784923336711),(1623,815218059786289237),(1624,3726494533608876089364),(1625,490949539357368390),(1626,1067474069576982676),(1627,5838651411),(1628,116010960257179),(1629,127005875388591),(1630,623995532835148849700872159368),(1631,70729023415463032382406789),(1632,5839142991),(1633,14831853648),(1634,5838921747),(1635,247617931981227830882779701269),(1636,8560329705974398263431),(1637,19949194611138482535448580),(1638,4612068857384821760029),(1639,2150158272886700103058918511525892),(1640,124807321968794),(1641,9076870067985173766183),(1642,61661563187457257821569156),(1643,109407916859400),(1644,8389451838),(1645,1071983720276615337),(1646,16712032486),(1647,117661570228361),(1648,31435797804513967284232200),(1649,86321730224261),(1650,3800308533151081603113),(1651,563000536795357239),(1652,436895898468065297),(1653,8670789436300285354006),(1654,129204898422916),(1656,57181517652016),(1657,2535571103424878000936832075251758),(1658,16712032342),(1660,36573843430010865532084232),(1661,118210252169382),(1663,16644923497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29942d780dd10ad 0xb4c4158c91040e 0xc5a06ec25303b2 0x58420980f10b02) (w 0xcec2e0812707d2 0xbbc30486071466 0x2c740c8855c8b5f 0x49c36f83391932)) (q (w 0xc4c07881610766 0x249e1ab82ef1206 0x1a3c3748cc51125 0xfa410c85c10e46) (w 0x160420c8add00e2 0x18cc2d7892703ca 0x10bc21584250c0e 0x22c443686090bf6))) (q (q (w 0x183c45e86130922 0x98c12c823706ae 0x192432385f11172 0x170c17489af0922) (w 0x3742f787ff05a6 0x10ac212842f04a6 0x16be07381d91162 0x17040a581470809)) (q (w 0x16bc42b86910692 0x181c12980dd04b2 0x22c407386090856 0x91c2fc40dd83b2) (w 0x2994348835119da 0x210c17c8c8d044a 0x76445880e701ba 0x16dc1f484d484a7)))) (q (q (q (w 0x49c0a5889304a6 0x1824303869106a2 0x210c0ec88b101ce 0x45c3a6425381ba) (w 0x18c0da45af820e 0x8ec0ca492780ce 0x44c0838178935f 0x6d405c80c902c2)) (q (w 0x10ac14482850362 0x51426e80e7085e 0x210a064c42b080a 0x215a064c0c901ba) (w 0x1f64449825307ca 0x39e27780c98192 0xf1c09f810702c1 0x22a4343859b03fa))) (q (q (w 0x104c03783cd07aa 0x39c44f848d082e 0xfa43048605101a 0x22e42f280dd1086) (w 0x313c06484cb19ea 0x163c44940c98192 0x76445880c90806 0x37462e884281cf)) (q (w 0x2214064806900be 0x1740b040c981ce 0x16dc12c823100ce 0x182414286070b82) (w 0x94c06481d91162 0x2ff406e88430236 0x37442186890236 0x143c36688bc81cf))))) (q (q (q (q (w 0xc9407884bf1482 0x29bc44987bb093e 0x182c32c86690d1e 0x153436644dd8c0a) (w 0x22f456086df0d06 0x181421784250c16 0x28ce1ea88a88b1f 0x163c29684c30d36)) (q (w 0x29944c2824903aa 0x20ac16985c304a6 0x170410385b704b2 0x22c4073888509ba) (w 0x324304860703b2 0x210c08987bb01e2 0x19c02e816101ba 0x17042db82590462))) (q (q (w 0x374129884309ba 0x22c430482850c0e 0x39c44280c903b2 0x182c34086c480cf) (w 0x27ac19b40c98c0a 0x181c3488bc081bb 0x50c1a440e78c12 0x94e52a84c883b3)) (q (w 0x96614a82990b09 0xd2226ec14502c1 0x2a1c45e469b82aa 0x1d5637987548d8b) (w 0xfe61fc81351559 0x1b16287851f0d89 0x28f6082813b1891 0x1ae252ac71d0e5d)))) (q (q (q (w 0xc8a532c6a50a2e 0x2f92543c6590cd2 0x95c1194aad871a 0x1ac203425780ba) (w 0x183c0ee8c32963b 0x2ff635186ba97cb 0x10ac21289f519b9 0x27d63038609085e)) (q (w 0x224c44286c50fc5 0x27d2362c4f109ee 0x1b164da86c50d3a 0x1b1445485ed19b9) (w 0xe8c34d46c593ea 0x184c30889288d37 0x27d62438648936b 0x1572203c065080d))) (q (q (w 0x147c6574c5d8a26 0x337617883129923 0xf72676c6350da5 0x2eda3a8c6f30ea2) (w 0x283a5dbc3d50a2e 0x5362558301029a 0x1eea507c2b1049d 0x8343754cef8a42)) (q (w 0x19fc3664cf58e5e 0x1a9c1be86ba99ef 0x39a680c92919fb 0x322681c8b107d2) (w 0x18cc39740c98a7e 0x12fc28786ca9a0b 0xd2403484049a0f 0x39e215822501ce)))))) (q (q (q (q (q (w 0x342632382930c85 0x1824302867f0b35 0x343639587229a17 0x185435c84370c85) (w 0x343668682189a1f 0x2b0645e86df1581 0x28d42d78c490465 0xd240da8691124e)) (q (w 0x50c215828506a2 0x344624f8812924f 0x19c689ca8f075d 0x345e27788929a2b) (w 0x2b0268cc0671641 0x150c3654ac19a2a 0x127c6834d1b8dbe 0x1eec07e8d170c0a))) (q (q (w 0x1b7c06488851a36 0x32656088430c0a 0x22f2560c067075d 0x3260648d079a2a) (w 0x51419c83970fb1 0x32444f4d15824e 0x227e462874c8193 0x33fa462c28f0625)) (q (w 0x29bc2c74cff8d8a 0xbe4359868318ee 0x1b8c54783b08b1f 0x1564033858f117a) (w 0x271a1d8c6c50192 0x1a0c4cd4d178a1e 0x324302860b1a0e 0x347613084fa9a0f)))) (q (q (q (w 0x295c68fc64b0b51 0x81c4588d218c56 0x348e26581d901ce 0x234c4ab8d03099d) (w 0x348c692c38d1a07 0x24e457f88f49a47 0x18c1198691069a 0x6d40d88349016e)) (q (w 0x10ac14283a30286 0x76c00240b7885e 0x61c48185bf198a 0x17ec377873d0716) (w 0xbbc36288b910da 0x232a47ac395071e 0x221416b8249066a 0x75c1c087bb188a))) (q (q (w 0xe2a693c6050c16 0x23d439e8563168e 0x1acc69387350dde 0x21b42fd83b50dc6) (w 0x1b14064855900ce 0xe3c1c68d071086 0x4b455048f5872a 0x7740eb80050e5e)) (q (w 0x17ec4f283130056 0xbbc36288b910da 0x210c47a8395071e 0x182c4cd48f59a0e) (w 0x170432c80c90c0a 0x81c26788b107d2 0x234c6728b47917a 0x215c47a88c7131e))))) (q (q (q (q (w 0x15543048607016e 0x132c217842b0ab2 0x20ac68388430192 0x17e42878cf6816f) (w 0x324302860b138e 0x22c434885b70d8a 0x22f426783e91182 0x2b041c68a8f11a6)) (q (w 0x2dc3ec88e510ae 0x1b1445c86090c0e 0x2d1a05bcd071086 0x2a3c4c788d312ae) (w 0x18243038ac1071a 0x210c05b8d2310ae 0x340c1d548f59a0e 0x2dc47a8ac1071a))) (q (q (w 0x249a05bc289050a 0x10bc21585590aaa 0x221247ac0c90996 0x20ac493c8cb04c2) (w 0x23d442b8985065e 0x2dc06486c50ab2 0x348c42b432f871a 0x22e41ad83571056)) (q (w 0x22f247ac0b70d8a 0x210c19788c70b1e 0x3474415432f91ea 0x23d4421832f130a) (w 0x32436284cb0ab2 0x192c3fb432f816e 0x39c4588a570c56 0xec4421835b1056)))) (q (q (q (w 0x2dc26586c51172 0x210c1ad882b1a4a 0x2dc36288b90762 0x20ac493884281cf) (w 0x215c4c283570266 0x2dc19787d901ce 0x3242ac86c51172 0x39e0428ce2816f)) (q (w 0x1702197c1350dd5 0x8541fc458f99ae 0xac415c85a887f3 0x2a74006870a8fef) (w 0x13b401c83e2801b 0x1eea47ac42502c2 0x1caa493c7d91446 0x288e388838f072a))) (q (q (w 0x249a5a3cd1510ad 0x2e43a680fd182a 0x21c04088850f36 0xa140b084ed010a) (w 0x2e607880c90856 0x163a493cc490f35 0x81c10788b10d1e 0x224c06486090c0e)) (q (w 0x16bc0b0458f816e 0x1bc34785c10806 0x81c107858f1162 0x3464304860701ba) (w 0x1b141d8898510ae 0xeaa4c2c0b71126 0xa241428985028a 0xec456080b71126))))))) (q (q (q (q (q (q (w 0x275c48543b19056 0x57c3dd82650a42 0xa2414280f10226 0x1062142c0c900ce) (w 0x1d3424785bb1466 0x21404380810f36 0x1e6a144c0c900de 0x28c4f98ad3037a)) (q (w 0x44c2d782850f76 0x9fc1448161022e 0x9844428067084a 0x227a13fc0c90ab2) (w 0x9fc0a4813f0b5e 0x9fe05b88930762 0x1a3c2e083e91451 0xc4c10388b1047a))) (q (q (w 0x181c177898f19ca 0x2dc44980c90c12 0xa1636288b906b6 0x77445488f51a15) (w 0xc5418980f103aa 0x224c46388bd13d6 0x20ac1ad8d19016e 0x1b1445c827f1086)) (q (w 0xec633f88a88513 0xa240a5828510ad 0x346405b88931056 0x249a142c27f1086) (w 0xa261d187d9182a 0x2e606480f10172 0x2214454852113ad 0x44408c859b0f76)))) (q (q (q (w 0x88c33089390086 0x18243028349069a 0x2022212c6930192 0x2c7406684e70076) (w 0x21c1328225148a 0x155c3ec8c150f36 0x10ac40684250746 0x3242ac8067085e)) (q (w 0x2140b044258d26 0x1a4c1a482231272 0xc640ea84250512 0xa264f580c90172) (w 0x21c54e8c150f35 0xac37482650e0e 0x81c02980d903aa 0x27944c783390626))) (q (q (w 0xa2442b835705de 0x224c064806710da 0x9fc4218d19016e 0xa1614286c51172) (w 0xa14093814b19d5 0x210c68c80b71126 0xa1636288b904fe 0x182c32f849d16bd)) (q (w 0xbb44d242898c0a 0x3fc1eb84c2884b 0x1c1c0cc86e90a1e 0x21b43ec813902ce) (w 0x100c273413981ae 0x44408282890e9a 0x12ec14445af81e2 0xfa42ae841909ce))))) (q (q (q (q (w 0x58403789cf091a 0x1eec4ab88b10b5e 0x231c46988bd1346 0xebc1c683a30aae) (w 0x19c217842b0d26 0x210c05b88930ab2 0x1bba144c0c904fe 0x17ec1c5873d072a)) (q (w 0x10be14c86488857 0x1574290842b05ae 0x3241428361091a 0x1572142c0c9140e) (w 0xfa43af84bb0822 0x8f434785c11206 0x3394103858f1162 0x17ec3038285131e))) (q (q (w 0x2dc449886d0c12 0x324144885706b6 0x9fc42186c51172 0x2dc449882b189e) (w 0xbbc0a58b46850b 0xd6c142814b10ae 0x210c05b88931056 0xa1636288b904fe)) (q (w 0x143c1ea83b10d99 0x234c45e84bf0982 0x2e41d7838d118e 0x224c03386050c16) (w 0xa1413f8843016e 0xa26677855c8173 0x1e6c3a6848f020a 0x75413280870102)))) (q (q (q (w 0x19c07880351206 0xd606486c51172 0x305424781390511 0x21c040879b0e9a) (w 0x14c01a8161010a 0xe344c78339040e 0xd5c0648067075e 0x215c17786c51172)) (q (w 0x9fc42180b70172 0x2dc4498c4f050a 0x19c5908338806b 0x1b1445c8357024e) (w 0xd40a5885705de 0x9fc42180b71126 0x19e1ea8b1a806b 0x139a05bc3d51201))) (q (q (w 0x81c4c740b980be 0x4e607f86ea8193 0xd213fc35713f5 0x154665403599fe) (w 0x30f424f88cb099e 0xa2609a86f2850b 0xec61ed8b9d0979 0x133c215c45f1509)) (q (w 0x1cc43b285328b1f 0x1bcc5db841c8b5f 0x944155821a8bf7 0x15c1264605849a) (w 0x2c4c2878aae8c0f 0x18262bc832103aa 0x182e36686a10da5 0x86a362c6a70d75)))))) (q (q (q (q (q (w 0x241c0f4824f04de 0x1ca430241e98c0a 0x17fc2d2845f083a 0x1c8c38f81e88e9b) (w 0x19223afc6e90de2 0x241c12747658522 0x259c456479b849a 0x5a40d647bb90a2)) (q (w 0xe2c13b87408fb3 0x24a2404c2910e83 0xefc5428b9b08be 0x203654288c70572) (w 0x2c3c11781070fd9 0xbe449f8691069e 0x210e0898b129057 0xf5426048578f66))) (q (q (w 0x7a2442c49f10db 0x1cb43ad87190e4a 0x227e08989669127 0x22a632b83330f35) (w 0x70c38c872903d1 0x140444941c5838a 0x1d7c06d81c50cae 0x1c7c28088a8838b)) (q (w 0xfac64d41e98386 0xfac0e2450187ae 0x15421d849f07ae 0x127c26788ef081a) (w 0x1bc40f441c59196 0x127c1eb85010de6 0x15409683f1081a 0xb5c58341e98876)))) (q (q (q (w 0x7160f481c49127 0x7a6465849f099e 0x7a2454c6df0771 0x127c25f84c1187a) (w 0x1abc1ba41e9910a 0x1b7c45483230766 0x1ee452c88bb04ea 0x195c34382ed14de)) (q (w 0x180444e8841114e 0x143c44281e90c06 0x7a601a849f097e 0x82e1fb820b1251) (w 0x195a13acc7f0e5d 0x210c3df436586ca 0x116c22f86429163 0x22f617c8a6e9173))) (q (q (w 0x232c61e83d50389 0x9320e2c49f099e 0xccc0ea88f5881a 0x44c17688550652) (w 0x1ee432b8683113e 0x180c30088411176 0x7a428f8521038a 0x232c25f84c1099e)) (q (w 0x198c5ff41c5893e 0x2c1c366882b071a 0x9e414682a3028e 0x2c3c08382010fda) (w 0x228c3418b9712ce 0x1ecc28c852b0a5a 0x30f424f850f1086 0x255a0f4c2f9113a))))) (q (q (q (q (w 0x226c194cd2111da 0x1fb40a3882b0667 0x14b44518967020e 0x1a1c53787b3048e) (w 0x8bc2de424785f2 0x22f645e885a9057 0x23b62598695165d 0xeca0e2c1c50476)) (q (w 0xd32480c6c9132e 0x241e33186a112de 0xe741d081cf0515 0x242e01a834d069e) (w 0x3ec28c852b1935 0x24e60128ba4924f 0x2616012802b04a1 0x265e053807d00d9))) (q (q (w 0x269630186010cad 0x226a4f9c8a9109d 0x19a433986d915c6 0x83c55483250dbe) (w 0x1a0c4b389f3066a 0x81c24f84cf07d2 0x27ee343893e93e7 0x28a63df885b1086)) (q (w 0x14a428b874d1509 0x143c0788c3d1452 0x94015824d00aa 0x133c18381c5050a) (w 0x293a3a6c8cb093e 0xc8442183af039a 0xcd446387bf0bae 0xb4c4f9874d065a)))) (q (q (q (w 0x940158985049a 0x12ec28780f1050a 0xd418388cb038a 0x249c30688b88e9b) (w 0xbb433789a50d9a 0x3c461e8683064a 0x27ce24f84cf0a1e 0x22ec514c3eb124d)) (q (w 0x1543a6852d13e6 0x127c46580d9099e 0x1d3618381c5187a 0xd64427824703d1) (w 0x29aa0f4c74d0476 0x1a0c42786df178e 0x22a427d424792ce 0x27ce51882508e9b))) (q (q (w 0xc840ea874d05a6 0x3c426584b30d2a 0x232c0938307038a 0x28ce1f886048e9b) (w 0x267c57542398472 0x9343cd85790b02 0x49c0b0806f0472 0x127c2678055097a)) (q (w 0x29a412842399196 0x8e4093816100de 0x1c7c3748723060e 0x127c26780550de2) (w 0x253a11ccc3d1196 0xf3c3cd8501066a 0x154378871f07aa 0x293e465849f099e)))))))) (q (q (q (q (q (q (q (w 0x2aa62fe899f1175 0x49c0b0806f149d 0x2aa424f84bd1196 0x12f4016874d0472) (w 0x30f424f88cb01b2 0x7a418381c501e2 0x24fc32c835083d3 0x231c465838d024e)) (q (w 0xd6442782471146 0x71407881e90476 0xa4418d41e9860e 0x1aac5b3423983ae) (w 0x8e45c1872e8e9b 0x117c354841c9553 0x942560c6d90dae 0xe6439781d7081a))) (q (q (w 0x2aa63a68aa91582 0x1674280838f129d 0x4b448181dd03ae 0x232c267805505de) (w 0x127c25f84c10876 0xc4c1cc89ea968f 0x2d7e39f838b0e5e 0xf3c2808cc70e01)) (q (w 0x2d9e07b849f07aa 0x2e7601683d50ebd 0x249c14281cb1309 0xfac1f88b9d097a) (w 0x49c61e816100de 0x210424f84cf00aa 0x1b7c46580d901e2 0x133c2068a4e8397)))) (q (q (q (w 0x210461e802d093e 0x20ec0e588cb01b2 0x332a142c1e9038a 0x133c02a8c3d1452) (w 0x232c06c8841093e 0x59c00c87f09453 0xed465a819911f6 0x26143d482d31a36)) (q (w 0x143c514802301f6 0x23c43e38285097a 0x20ec07886df0396 0xd40f4849f038a) (w 0xa160ed8b468397 0x10ec5544a299206 0x1bcc37584bf0982 0x232c24f84cf00aa))) (q (q (w 0x133c02a8c3d121a 0x1f4a527c8cb093e 0x1cba554c85117e6 0x27c436b800b06c2) (w 0x19fc36486a10cae 0x7740eb83f11552 0xbcc0958317062a 0x1b7c26788cb149e)) (q (w 0x2e6c24f84bf0a1e 0x1c8c52b821a9553 0xbc414882ab0e56 0xc6c128824d0c9e) (w 0x2aa40ed8029062e 0x232c26780551736 0xa12554c49f0982 0x2aa41778903134a))))) (q (q (q (q (w 0x1b62142cc3d093e 0x1d3439783990c66 0x3fc5cd86eb03ae 0x127c267805501ee) (w 0x10345194aa99196 0x3dc07f86e90e46 0x232c24f84cf00aa 0x2b5421f8532968f)) (q (w 0x92410d85a514e6 0x1d345af826f05ae 0x24345548b47097a 0x1bac07e86b31736) (w 0x1ba43918b310ece 0x127c267805501fe 0x30f414280f71196 0x1db61ea876c84df))) (q (q (w 0xbbc4d28c3d16cd 0x75c2ce4a73893e 0x19fc3124aa985de 0x195c21986a10d92) (w 0x83c4a781c30a66 0xa341488249066a 0x2aa4189838b0d96 0x29cc25e850f179a)) (q (w 0x9bc17789a50eda 0x2cc437587670e7e 0xa1407e80ff01ee 0x133c02a8c3d0dbe) (w 0x72c35988cb093e 0x9be34a84fa8397 0x77455442858966 0x72e0e588ec8a67)))) (q (q (q (w 0xfc401585fb0ebd 0xd240378207049a 0x3c4420883102c2 0x1bcc2fd81c28ebf) (w 0xcc432b85a11272 0xe3422f875f066a 0x1a8c4638a851026 0x714420884701b2)) (q (w 0x15409381e9187a 0x72c465849f099e 0x145c1be880c838b 0x81c206824e8bf7) (w 0xe8c1d7834905a6 0xc542fd885b0fba 0x232c09382f30256 0x12fc260843b099e))) (q (q (w 0x2a1445d45fb893e 0x14641c5475f8bfe 0x18142d2820b150a 0x1cbc37787250e7a) (w 0x94417882ab0472 0xa418b831b049a 0x232c267805503b6 0x127c25f84c10876)) (q (w 0xc5c0eb85fa8417 0x30f41058a4f05e6 0x1aa43ad420b8ebe 0x12f420c8657086e) (w 0x1bc1f58b67198e 0x1bac078849f02c2 0xc2c61e80ff01ee 0x1543af812703ba)))))) (q (q (q (q (q (w 0x127c46584cf0416 0x5840378a328473 0x3dc37487230472 0x30f410580f101fe) (w 0x127c2678055024e 0xe54397420b9196 0x1b211cc8c70706 0x59c0478779014e)) (q (w 0x1e7c2878199033a 0x81c2068079097a 0xa44128824900de 0x8e43ee87bf0716) (w 0x1cfc5e685330626 0x3c407e80ff0dd6 0x23c4177812d1452 0x72c0e2875f0416))) (q (q (w 0x49c26783e900aa 0x71661e849f1196 0x71411d835b1075 0x68c2b141c583d2) (w 0x1b5a0e5cac108b6 0xe2a0f4c6ab06c2 0x1d82105c7610e86 0x72e5cd851d0396)) (q (w 0x8e60d184351581 0x71411dc55909f5 0x71626584b30d2a 0xfc4155c7570011) (w 0x17ee32b840d87d6 0x1cfe16b82d50e5d 0x1d6a3afc43f0c39 0x33723b6c5290a2e)))) (q (q (q (w 0x1ca410d480d86fa 0x204e1f583f1083a 0x28a607f81db1205 0x195a15bc2b70149) (w 0x2c5a519c33706d6 0xfcc2804a4f804a 0x13c3034a73879e 0x14c025824c8c0f)) (q (w 0xc6a303c60709a6 0x2c9a554c1d70702 0x1b7c27d4b278c42 0x2d7e5908978968f) (w 0x10525cec073139d 0x37a5d2c3f300e6 0x249a06fc1630256 0x4b459c40f581ea))) (q (q (w 0xbc014824c82c7 0xa2a014c80f0de6 0xd447d428b806a 0x207601a881c91f7) (w 0x260237ac0350de9 0xd454b4927806a 0xdd601a83749303 0x5254bc0351545)) (q (w 0xd45884015806a 0x2c1601a8b049547 0x2c7a49ec0351279 0xd400d4b11806a) (w 0x7e01a801e8037 0x30da58fc0351859 0xd43ae4b39806a 0x2ede01a8c288ebb))))) (q (q (q (q (w 0x2eea488c0351221 0xd462c4bbb806a 0x30a601a8cbe97ff 0x195a01ac0351395) (w 0xbd451949cb85ea 0xd9617a83649467 0x23b2616c4b309f5 0x3644864c378ab2)) (q (w 0xfcc2694c4f987a 0x4ec3bc4c59826a 0x2845888bfe98ff 0xc840b4803d0542) (w 0x1a1c5e38c67033a 0x272e35389ca8543 0x2b2624f81331591 0xd2265fc0150fe1))) (q (q (w 0x1a1c537415182a2 0x71611b81c4998f 0x29a63078a691629 0x15ea42bc8571075) (w 0x1bbc5ba457b8d6a 0x2c5629689b28d6b 0x1a0c5bacbc71545 0x337607a84c099af)) (q (w 0x1df2672c7850f51 0x1de2675c015003e 0xd5c6564cef827a 0x33de5988cad85de) (w 0x32fe00f801b197d 0x30b2038c071082d 0xeba616c4cb0ab2 0x340e47d8cff9222)))) (q (q (q (w 0x341e5ff81ef04d9 0x24f464586af14fd 0x22a416f878f1222 0xe744884a7f8d06) (w 0x6d2685c3b90766 0x32760a080b3193a 0x11a67bc49f19ed 0x30fc4284047811e)) (q (w 0x346639a81c29a2b 0xc9a630c5ef18c1 0x161a193c1d1039a 0x2543124d1d8ae2) (w 0x348e0ce86cd0126 0x349600e80130ef9 0x59c14580990ef9 0x34940ce819902d2))) (q (q (w 0x1a1c0f98c609a4b 0x24d60a389349a4f 0x34a608281110fd9 0x24c695c1690515) (w 0x1302696c19d0332 0x7cc4e24d2f9662 0x7ac4854d318d0e 0xa2a699c32115e6)) (q (w 0x348a1d3c3a9074e 0xc94190866f03e6 0x3fc62743a98d06 0x2ace3308ab29a47) (w 0x5400f801b0041 0x34de35285029a6b 0x127c1f58a7319b9 0x325c45a4cdd8a32))))))) (q (q (q (q (q (q (w 0x6c6754d3995d6 0x34e669c885a99d7 0x191a69dc39d0515 0xac410c4d3d8c5e) (w 0x203e40781631a7f 0x195c3d386090819 0x1f0419880f50a2e 0xfc441388e91032)) (q (w 0x133c1c6812700aa 0x1a8c68886d71196 0x30dc4118beb105e 0x33043f0881b01e2) (w 0x337207ac1c5093e 0x1e9c4f587c501be 0x23a4663838d0746 0x209425f881b05f2))) (q (q (w 0x209c24f84c107aa 0x44c5f540df87e2 0x337428b87a7105e 0x37c40c812d14e6) (w 0x49c02a8c371046 0x130425f88cb099e 0x206c3f0881701ea 0x244a06fc1c5093e)) (q (w 0xea40f580a10cde 0x1a0c190819d064a 0x89464640f5823a 0x6cc03081b08663) (w 0x18260b48d028753 0xea630488fb0751 0xb8c3e0c6090331 0xba40504913875e)))) (q (q (q (w 0x1f040cb83af08a6 0x29fa681c60911f6 0x259c4514a7f8dbe 0x29fc42d4d41909e) (w 0x259c3d54d438fd2 0x16840044d458f7e 0x1b141b3857b0cae 0x15ee35186d303d2)) (q (w 0xae41cd812b14e5 0x117c1de87570e96 0x168624f84cf0da6 0x15ec2d0812d14e5) (w 0x1b4c1de845f0eae 0x14a428b84c1099e 0x1a8c46388e71196 0x1a0c553457b893e))) (q (q (w 0x1b1636f8d0a8b43 0x1d2e040814102c1 0x58410e822504ad 0xe8c0a181d9075e) (w 0xee417188fa84af 0x351e36f8aa78766 0xeba69dc3a11a75 0x58412ec32104ba)) (q (w 0x231c465838d024e 0x33bc4854d4981be 0x91c6a182f90e06 0x7c40f58af31a82) (w 0x23ec12e42478642 0x73409385d702c2 0x29fc465832103d6 0x734123832d11da))))) (q (q (q (q (w 0x37c61b8d490642 0xfc40968d38848f 0x30f43df851914e6 0x2f1c53f425d87d2) (w 0x97426745d78d06 0x127c46588e70982 0x99212ec8ed0bae 0x97210fc21f0102)) (q (w 0x91c07881130af6 0x98c24d424781be 0xe3431483af11ae 0x20c212ec8c7150a) (w 0x1f1c131cd0b0266 0x9744238d470dbe 0x133c1f48a4d0fca 0x127c465812702c2))) (q (q (w 0x97612380df11da 0x29361238c371075 0x1f1c46587e504c5 0x211c5268d470dbe) (w 0x1f9412e80f10af6 0x86206fc0df048e 0xf5c6674247856a 0x98e31986d484bb)) (q (w 0x15ee11385ef04d1 0x127c35185170bf5 0x85c53145fb877e 0x29360e18700842f) (w 0x1a4464b8a471825 0x8841138d2494c7 0x30de51884189827 0x26f61d389bd0515)))) (q (q (q (w 0xef453982f30bf5 0x18cc32245fb87aa 0x3fc375876c999f 0x33be26084bd01ee) (w 0x1a8c68885170bf5 0x17ee542845f19de 0x127c61e84cf00aa 0x3dc07f8ba29a23)) (q (w 0x23ac25f8ca303d2 0x2a1402a82b91a22 0x231c61e88cb099e 0x2e8e06f849f0d46) (w 0x8940e786c51169 0x328e1c6834907e2 0x328c56084370831 0x154379816100de))) (q (q (w 0x133c07880f701fe 0x127c46581270982 0x328e61e8ba301be 0x34460e88c6f1009) (w 0x282651cca311d9 0x346c0ce8455196a 0x143c0b08085010e 0x130407880fd0f56)) (q (w 0x37c24f88cb024e 0x13ec5d18ca310b6 0x115634a84cb0966 0x15448686f30395) (w 0x130426780f701fe 0x37c24f8c3d1196 0x34e468886c48397 0x133c1f4812707e2)))))) (q (q (q (q (q (w 0x11545d1849f1196 0x1b7c48046c591da 0x11544e0867f0a1e 0x13ec5d186c510b6) (w 0x115634a84cb0966 0x2b0432781a50a05 0xf3c6608b6704ba 0x15459880f7097a)) (q (w 0x348c24f84bf099e 0x232c2678055034b 0x115424f84bf187a 0x127c2fd445581be) (w 0x1d7436f83b68bf7 0x206c06f85fb105e 0x15409388190fc2 0x1154465849f099e))) (q (q (w 0x12fa1dbc50f038a 0x206c06f83b7034a 0x232c24f84cf00aa 0x79a0d2c1c508aa) (w 0x1c8418b8315052a 0xf54539876105e6 0x144424f8cc107ae 0xe3456743b78976)) (q (w 0x23b636c86c58c8e 0x133c40d83b70395 0x127c0ca81a51046 0x72e0e2845501be) (w 0x157459882391a45 0x72c25e84bf0ac2 0x206c06f81a51046 0x232c24f84cf00aa)))) (q (q (q (w 0x104a0d2c1c508aa 0x7842c441cb886e 0x195c39781c30c26 0x2b043548395071e) (w 0x8e661e82ef0b5e 0x91e4c782470db1 0x1cbc06282911189 0x91c1ca838f056e)) (q (w 0x10dc220841900f6 0x1bdc39181c10472 0x1b9437486fd0e26 0x130407f8cf70dd6) (w 0x330447282ef038a 0x26b466e85fb07e2 0x232c096849f195a 0x69461e80df06ae))) (q (q (w 0x9743798a4c80f7 0x1ec062c3d707aa 0x32b41778cc107e2 0x4b44d68c3d093e) (w 0x15640d280df1196 0x1a5426584b309f6 0x12fc5b389ac80f7 0x32b4177807b097a)) (q (w 0x69406f8c3d093e 0xe345678b2c80f7 0x1ec2ff86030daa 0x37e1ea858280f7) (w 0x6962f886f90b79 0x2c5a0e0ca470b71 0x291a0e2c025005a 0xbe46254239859a))))) (q (q (q (q (w 0x7ac43c890a848f 0xbe41908af3023a 0x31ec4d988aa856f 0x22fc15b87bd0a5a) (w 0x91c078849f12ce 0x1b8468542b781e2 0x10de460883e876f 0x2143f8830118de)) (q (w 0x127c3818adf02c2 0xae414c86b48883 0x1106078844088ab 0x11022fdc4f91075) (w 0x16f215bc07b056e 0x47443c44418ade 0xbe469946f780f6 0x2a1c0f58d3a8df3))) (q (q (w 0x250c111834f0692 0x47437b86f90216 0x42e17c807b1022 0x42e0858113048d) (w 0x1bde4b38a59117d 0x3840a381171285 0x127c03d87bd0dee 0x127c52c88f68df3)) (q (w 0xde407189428dfb 0x25141a4828b0446 0x7ac4858d3b0cc6 0x1be437e8b0f138a) (w 0x127c40887bd0dee 0x91a071c2f900f6 0x2bba37bc0e302b6 0x1a3437b890b03d6)))) (q (q (q (w 0xadc17c810b01c6 0x236c11c897e81c7 0xd3c33983490be2 0xa34494410b8d1a) (w 0x1be628f84be8def 0x1be442386dd1a15 0x1f9424f83b71076 0x23163518a2c8dfb)) (q (w 0x1bf442249458a5a 0x38e03d82b701c6 0x27a215bc5f11835 0x5044a146fd83de) (w 0x118c6814a4d8276 0x2b060898463823a 0x216446487db1022 0x28b2577c07b01c6))) (q (q (w 0x1a8c57787bd0a5a 0x29fc4504aef80f6 0x2bbc45f823b1022 0x29fe265807b0966) (w 0x1d2c0b080851285 0x2cb621c841295df 0x1ef42968c05187d 0x204446487db1582)) (q (w 0x29fc45580e310b2 0x27a41454ac180f6 0x166c22583e296cf 0x45c33786210d9a) (w 0xc844e4832317fe 0x4cc3ed8c8b1222 0x7cc56088bf1196 0x12cc53f88ab0d0e))))))))) (q (q (q (q (q (q (q (q (w 0x38c03d881110b2 0x322c4e48b668897 0x29fe134826d057a 0x112a560c8fb0765) (w 0x147c4d94b6789f2 0x301628f8ce69747 0x1eca528ca511535 0x147c3f14b15962a)) (q (w 0x2d9c528849f162a 0x214040877894a3 0xd4488826b162b 0x17c453782fb05fa) (w 0x7540f58c93116a 0x31ee40a867d1536 0x324e14582fb14dd 0x31ec3df85211365))) (q (q (w 0x127c5b38a511146 0x44c68a4a518896 0x1fb404286f496cf 0x7cc2dd874b14a6) (w 0x301408988990fa2 0x38c5b384f91192 0x296237aca510896 0x21443d58c3f01e2)) (q (w 0x301444c4a53893e 0x16525b3cc3f09f2 0x29643d94c7b9316 0x3c427c86f9093e) (w 0x1bd4529849f16ce 0x1bd6071844b14a2 0x3c427c86e71145 0x7cc54d87bf187e)))) (q (q (q (w 0x127c52886f5115a 0x24441dc46e78896 0x1b745e3832305f6 0xb0c62a46f58cfa) (w 0x88433985b9034a 0x3282161cc9314de 0x112c37386f5039a 0x73433e82c28df3)) (q (w 0x2212161c5f103d6 0x229237cc6f901e2 0x1ed426582c31182 0x127c27c8899182e) (w 0x1b6e36d85768587 0x1ed436d8c171131 0x1be41618af30226 0xb0e373844b0dea))) (q (q (w 0x1b6e0f9894914fd 0x21404083cb18a1 0x17cc0f985bb0db6 0x112c33e84b30586) (w 0x2b9442942c38dce 0x2e04667444b90b6 0x1654021898a8db7 0x7ac14546e78b32)) (q (w 0x1bd6192832105f6 0x18be31782130b51 0x81237cc61519e5 0x9ac14d81a5001e) (w 0x221632e865904d2 0x20c427c8c051075 0xb0c422884701c6 0x18f42db40e380f6))))) (q (q (q (q (w 0x1a2c0d284050442 0x294636e82b69317 0x20fa529c64b0879 0x38c33c88ef14a2) (w 0x38e161807b108a 0x249a161c2b50da9 0x1fac2dc4a7f87c6 0x30fc4e486e68fd7)) (q (w 0xecc31088fa96cf 0xc2c2c34c518d8e 0x127c2b886570982 0x31fa185c3d501c6) (w 0x18a424d4c7f8282 0x42e112810a9927 0x2802650c3f10815 0x326a577caef0ad6))) (q (q (w 0x3c45774ca387e6 0x337611281a4995b 0x260a673c02f12a9 0x8d2226c44d010a) (w 0x81c19d4235857a 0x22ac18588b2857b 0x8945fa430b80f6 0x298a185c6a30616)) (q (w 0x22cc19fc225067e 0x1a8c56f830b14ae 0x295c44d430b80f6 0x1b8408589838d46) (w 0x662185c30b15be 0x15ac0d3c913034e 0x38c52187bd0222 0x23243ed8a4d1022)))) (q (q (q (w 0x244e03d88a100f6 0x22aa1d4c2e30751 0xea462a85ef10da 0x159c57288b3044e) (w 0x32b457781051286 0x244c52187bd01ce 0x228442c88c90fb6 0x1ec071849f1022)) (q (w 0x143c0d349138616 0x2bbe24f83d5097a 0x22640fa85751979 0x34a434c869d15de) (w 0x290c1a387b31136 0x1fb404287fd024e 0x23243e881410276 0xc2c48986e1109e))) (q (q (w 0x107c4c5434781c6 0xf5444c8575124e 0x1bc3ca8a9f079a 0x132c0b08c490e96) (w 0x2b9444d88c90fa2 0x6b40328c4c9317 0xeb41d4860919a2 0x89c13582e31222)) (q (w 0x1a744c58d2902be 0x1f443fe86990d2e 0x226c52187b31192 0xd1c370884f15ca) (w 0xc2e071830b1226 0x24a21a3c5ef18d5 0x145c49443a98c62 0x23e445f46978a52)))))) (q (q (q (q (q (w 0x30b4185c07b0616 0x244e503830a8d33 0x262e08588c11169 0x14443b085011a5d) (w 0xfac61e849f0a3a 0x133c62c812d0aba 0x216c24f848d1196 0x244c56f898b0a03)) (q (w 0x1a6418580e3093e 0x24441d68a3e8617 0x244e4088d0a8d33 0x23244c5caa70fb5) (w 0x22fc48988591022 0x337251fc07b0616 0x19ec3f34aef8d1a 0x2afc44245f38be6))) (q (q (w 0x1974346822515de 0x1f9e2f985f1056e 0xede44d8805076d 0x22162b883d516d9) (w 0x132c44287e7076d 0x2a9c3e843b7860e 0x13e442787fd1192 0x78449443b7876e)) (q (w 0xc2c1db80e28fcf 0xede24f8ba3147e 0xc620d2c68b0349 0x13e444c488583aa) (w 0xadc27c89829747 0x28fc1db8ba30cf6 0x200468549838616 0xadc2254c6b90a2)))) (q (q (q (w 0x3014635867b0be6 0x260c1db8a3f0616 0x140440a8d0a876f 0xc2c07184f91146) (w 0x324a185c3b7147e 0x1b7c45043b787d2 0x112e616807b0616 0x1e12280ca5503cd)) (q (w 0x3c407e87bd0a86 0x21645538ac48be7 0x1ec40889139226 0xa543a0444b8896) (w 0x308a51fc3611307 0x1b742254a55948e 0x121c2d7430b8616 0x31ae27c884e8b5f))) (q (q (w 0x23bc42988051a15 0x324e1858679056e 0x20145538adb09a1 0xc2c15b849f11de) (w 0xade649832d0cf2 0x32c2649c4f90ff9 0x14ca656c35505de 0xafc49e453383b6)) (q (w 0x226c61288989963 0x127c43684f9197b 0x143c25e4cd18cf2 0x1ecc2bc83d50f0a) (w 0x19e424f84f9197a 0x334666880fd01e2 0x13042888a73099d 0x232c24f812d097e))))) (q (q (q (q (w 0x1edc61287b494e7 0x1d8406284bc99bb 0x3dc177849f1982 0x31661e81351662) (w 0x232a660c2d304a1 0x30f46688a73018a 0xf40cb40c591de 0x1344093832894e7)) (q (w 0x306c346885299a3 0xfcc3f94c1b8d3e 0xf5424f8465099e 0x214c2f688508fe7) (w 0x3c468b878499e7 0x329c4fb859a99ef 0x34ec49e86210a1e 0xdd467b85ed100a))) (q (q (w 0xecc15f8cf3073a 0x306c3f98cdd0772 0x30f406280fd0cf2 0x143c3f147f3893e) (w 0x1ecc65e85ed0f0a 0x3f427c87f31136 0x19e40628c1b01e2 0x1fce2478ac2818b)) (q (w 0x19e4473850f1201 0x1612062c8ef018a 0xd544c7490183ba 0x1e44e74c1b841e) (w 0x18965558624994f 0x1f8c287852119c9 0x312a555c83b107a 0x2aac2d0832108a2)))) (q (q (q (w 0x248a228c4f90cf2 0x19e41908c4b0b1a 0x127c22885ed086e 0x20f2228c6790d3e) (w 0x2bcc21b45a18fc6 0x1146228868b093e 0x22a41d9878f11f5 0x1684287893c8fc7)) (q (w 0x19e45ba86790fca 0x248e1dc83b3057e 0xa2c35782fb1495 0x17b421b8bc70f1e) (w 0xecc1dc82bf1246 0x10de33c869f093e 0x20c22bbc5770b41 0x168640b883f1282))) (q (q (w 0x32f43db8a2b0fa9 0x44c27c8c511182 0x15dc2bc85a1178e 0x19e424f86c90a1e) (w 0x10dc346868b0cc6 0x1b7406282b708a2 0xade58883b4818b 0x181412887250e7d)) (q (w 0x9761de825c876b 0x17fc30189cd0765 0x2852062c0c50dba 0xef606285c30cf2) (w 0x10de176891f13d5 0x209c5538adb1195 0x1a3434588050bd2 0xef406285cf0dba))))))) (q (q (q (q (q (q (w 0xef6058828a818b 0x21b2228c0c51859 0x228455188450be6 0x204424f857908a2) (w 0x1146062807b0896 0x24f42cd850f13ed 0xafc2bbc6210536 0x20441d983b91582)) (q (w 0x127c47887db0cfe 0x34ea2d0c07b1156 0xecc1dc82bf0aee 0x127c2d088590cfe) (w 0x1ec45585751022 0x31403d88b308a2 0x15de4ca86cc88a3 0x1b5c319863114a5))) (q (q (w 0x16864a7874d0db2 0x11422f9cac510b1 0x31426584b3168e 0x120e241855c88a3) (w 0x20442f489131059 0x132c2598b47018a 0x176c4554603818a 0x180e30184508d3f)) (q (w 0x244e41185e11131 0x2fb248fc35b0329 0xbfc64649238bce 0x2524488826a927b) (w 0x26562ec88989293 0x99a4e6c5e7102d 0x7cc37e8911006a 0x20724fbc5751916)))) (q (q (q (w 0x180a50acd3b027a 0x1ea228c4510bca 0x114445b86038bca 0x34ec1d940c5818a) (w 0x83c690445183f2 0x294e2e6807a9497 0x93a062c8ef0189 0x7042de4aa380f2)) (q (w 0x2aae0f98b668383 0x21ba562c6911759 0x6640ce816b013a 0x2b1e563828a95b7) (w 0x1b322e5c5cb171d 0xeda356c6ad0a7a 0x81c24d43b7840e 0xa940cb4b478c52))) (q (q (w 0x2dd61d3881c96cf 0x1b3431083a7158d 0x16dc1178404958f 0xc4a5c7c63d0b72) (w 0x4444f34bad83ae 0x1426284817a93cf 0x3b6076850b0961 0x93a285cb610339)) (q (w 0xb3c2624bed80e6 0x321a05ac0b50162 0x176c40142cf822a 0x200e1e0897c898b) (w 0x33e2080cc3d0201 0x30f448645d58baa 0x25f661e8cca921b 0x285237ac3270de9))))) (q (q (q (q (w 0x4c6144a15803a 0xf0e1e1840c9853 0x1be2206c0171939 0x17f44da46f98bfa) (w 0x27de2f789f6936b 0x2d2555c6871555 0x84c15640b5858e 0xb1e3378906855b)) (q (w 0x204a003c007101d 0x894609480f87e6 0x241e33f8ac69027 0x10f2299c3550a65) (w 0x1a0c496443d970e 0x1a0c2a388d4958f 0x3332090c1210642 0x18041e148d5870a))) (q (q (w 0x1036214840c8787 0x203a609c1051401 0x176453443bf877e 0xa8608982a0901f) (w 0x326a534c11315e5 0x1b1a616c48700ee 0x230c4de46258c4a 0x30b420a43a7874e)) (q (w 0x1302461c5e90826 0x10dc4424c2d84ba 0x314634189aa886f 0x1ed2643c0fd0f6d) (w 0xa343974c9b81fa 0x32f62f38822993b 0x133c06e83b70db1 0x1994339834c9997)))) (q (q (q (w 0x1a0c5a1828a999b 0x33762ec87b49687 0x20fa672c2cd14c5 0x13410d4cf38b9a) (w 0x7440e7834e8437 0x33e621d83dc99ef 0x1bba688c2f1062d 0x27ac305873d0572)) (q (w 0x183430981e90716 0x774424831b062e 0x76c30248498d66 0x1a4467b8b749a2b) (w 0x23c08f819c96eb 0x34be05781b4823f 0x2bc0da846901a5 0xa5c14786489a67))) (q (q (w 0xecc65883b89a73 0x2bbc034897e9963 0x15144374aef8be2 0x119c2e04d438a72) (w 0x1a44204446788d6 0x121c3214409844a 0x15d40fa89fe9a93 0x14fc2a187ae9a97)) (q (w 0x33966728cda9a9b 0x353e25286a90a05 0x2b5420e86111a91 0xdec1c087329a93) (w 0x1f7c1ec893a9aa3 0x18cc6a4493b83ca 0x78437988691a93 0x354e18a831b05e6)))))) (q (q (q (q (q (w 0x2a8425284c50eb5 0xd4a6aac46509a2 0xbc418a4d5785fe 0x17043398c8c9ab3) (w 0x234c1f48629071a 0x1a4426884d511e6 0xede1db88f29ab7 0xaea086c10d1401)) (q (w 0xacc5ac86331386 0xe2c39e86ef072a 0x12344e384e5031a 0x332a39ec1e90bca) (w 0x15c26a4a0191a6 0x190a665c1350676 0x2efc2754d5d8bca 0x25bc335866f0d42))) (q (q (w 0x18a448444eb8d42 0x242664b8cdb07d2 0x328a4b7c1271ab5 0x2efe20c841707a2) (w 0x12651c0690691 0x30f417781dd03ae 0x1c624880709abf 0x40a6b0c4a509a1)) (q (w 0x358e61e86e50dfe 0x192432386191a09 0x18663ad873f090e 0x4c637581311541) (w 0x1cfe6b1802b0625 0x2be42b18b451729 0x358c6278cb695f3 0xe54104898e968b)))) (q (q (q (w 0x2a3654684ce972b 0x10042e0847900d9 0x234c54686d8996f 0xd3c1a48673071a) (w 0x1fb2682c691151b 0x269a6b2c1090232 0x15d4583889907a2 0x1b5c33b864b0d52)) (q (w 0xd341c682c711a6 0x28542558301051a 0x208c44e8691187a 0x1e5250acd05044a) (w 0x1bc041824f05b6 0x2a8e16d8aa29acf 0x28543f68d6702c1 0x35941128823040e))) (q (q (w 0x89465e8d05045e 0x2a8430c4a159a0a 0x32f46b3c4d1094a 0x134411289db1046) (w 0x1fb43a680231ab6 0x51c0a1813d0fa2 0x228444e8a15024e 0x28563408c3d09ea)) (q (w 0x285465ec4f51075 0x25bc1128d04942b 0x13d4450891f044a 0x33a50accbd142a) (w 0x1bc46a84d05814e 0x1bcc6a48b6a9ad3 0x23f42bd88990fbe 0x167c4c781630a66))))) (q (q (q (q (w 0x124177889d187a 0x15ec44c416383aa 0x14cc37888fd0fbe 0x58c1ca8d51198a) (w 0x30f40af85e508ca 0xdec02482ef113a 0x3c448181d513ca 0x240c662853282c7)) (q (w 0x35940b187b28af7 0x4d45ae4163822a 0x15ee177857b16bb 0x1fb41e684ab0991) (w 0x1bc04284910832 0x352662481610f2a 0x18622bdc1e90af5 0x60c0c886eb1a9e))) (q (q (w 0x60e1bd80f901e6 0x8c0c8ccc51ac5 0x60c3d9810d0fda 0x227461e80c50af6) (w 0x11942f288e50fa2 0x14ca6b5c2ef16ba 0x35b61778b5d179a 0x35ac6b7c313198a)) (q (w 0x1a0461e8d491046 0x35262f282ef113a 0x192416982a717fd 0x124454f8581013e) (w 0x1e5444c806f010a 0x312463081610d86 0x15ec0ea88fd154e 0x227461e89e51206)))) (q (q (q (w 0x179447287d10ffa 0xacc6b4409f818a 0x1244060841700a2 0x31240b0879500de) (w 0x146177889d187a 0x1444118b5d0305 0x227461e8187031e 0x14607980f905de)) (q (w 0x15fc5df84a50e01 0x22640378491153e 0x312463081610f2a 0x3060ea889d187a) (w 0xc4c0608d6d1045 0x27c07c80f300a2 0x151c2a284c70f66 0x22743408c3d1a92))) (q (q (w 0x11942f2816305de 0xfcc5b54051818a 0x27e6628d6709aa 0x1fb41ca838f0046) (w 0x49c09d83390676 0x167c2f2846500a2 0x1f44177889d187a 0x119404f405191ca)) (q (w 0xcec44e8c3d0bca 0xbbc19c838f072a 0x27c0968d62813f 0x265c3ca409f818a) (w 0x105454f820707d2 0x27c01680251272 0x227461e857b0306 0x23943e881410092)))))))) (q (q (q (q (q (q (w 0x30f46b784650bca 0x1d2c41182ef113a 0x23943e8816300a2 0x13d441d88a1109e) (w 0x14650a859f018a 0x13d44508357109d 0x14650a8051197a 0x207204fc22503b1)) (q (w 0x3e437840c19a76 0x13dc028416381e6 0x61e2b381b48307 0x31a0c7c0390b35) (w 0x1bc4046848b00ee 0x1ebc3998929036e 0x18cc5d3812b0d52 0x1b5c0f48d1b0c62))) (q (q (w 0xa7c36c88d312ba 0x1f341c68d3b051a 0xecc1dc87910e76 0x342c3ae8bf3103e) (w 0x1b7c3fa8883187a 0x58c6a8408d818a 0x1b2c65a8ac0818f 0x3c40638d4d0f5e)) (q (w 0x207c2bd8b9516ba 0xd5c47287cd154e 0x30f4046884b05de 0x1b7c41b87f51106) (w 0x2394425408d818a 0x1fd46a38d0b0f9a 0x9420b1c6df018a 0x183453041b780f2)))) (q (q (q (w 0x19fc2ba8ad1106a 0x6dc0ea81dd10fe 0x1fd43ae87910e76 0x35ba263c5e710fa) (w 0x131c425857f85de 0x207c4418c3d011a 0x20dc43e8163123e 0x3140c18887018a)) (q (w 0x3140c1887d09f2 0x58e1778b02811b 0x94e24e865104a5 0x34cc0d689730369) (w 0xc843f244c7815a 0x7ac19146c3839a 0x9e413e83aa8e03 0x25761aa819491fb))) (q (q (w 0x31a4b9c00f17b1 0xbbc5ca890316ba 0x4cc1cb8c9e932f 0x14e42a28c98942b) (w 0x8b420085c08a8b 0x1e43ca4a618c72 0x327e1c7873297b3 0x1b3c460833511a5)) (q (w 0x2c942ae4d338656 0x2be40bf81891a9e 0xc4c01586f30dd6 0x332c6628c3d13ca) (w 0x20244c2417f85de 0x7a466288099ac6 0x2d7461e8b95132e 0x1dc018498585de))))) (q (q (q (q (w 0x1bac018c1df07b2 0x14541f583f30eb6 0x1fec292818b0312 0x2e6c2bf49978aba) (w 0x2be624686428aff 0x86e128821b0491 0xb430381a31219 0x19544f582f311c2)) (q (w 0x219c0ee8b030636 0x15426748678afe 0xabc32a88e110d6 0x192418a8aa90bfe) (w 0x31042ad81890c86 0x2436115880690d7 0xc5430d864f184d 0x62443585151552))) (q (q (w 0x2b2a435cc410a4a 0x19346684acb8286 0x19344604b2594ae 0xc444c24d4994ae) (w 0x2e6c620857f0af6 0x8bc646457b8bce 0x19245bc86d68aff 0x1b2c364860d0d42)) (q (w 0x1b2624689c70a1e 0x5fa4c2cbc70fc9 0xe0439e417f9052 0x2de641482ef02fe) (w 0x102c66884cd11e5 0x50c504440b8c56 0x6243e283150746 0x15742b1818d0372)))) (q (q (q (w 0x102c4138691091a 0x1acc4128b791032 0x18345a54a099246 0x19d40ea86cd0992) (w 0x246c5f083210cde 0x282468b88170d02 0x246e4918825018a 0x31143368b7b0991)) (q (w 0x1a0408a8775033a 0x246c3d38a098a8e 0x2a8409581309237 0x4c666189968257) (w 0xc6a29acb8b0a69 0x271c4cbc18d0312 0xbfc58f4b4b83ba 0x2de634883a3069a))) (q (q (w 0x1e2c3e3883f1062 0x19cc03e8bd29717 0x2bcc0b0878d10a6 0x49c5c58c7717c2) (w 0xc66283e91aaa 0x1a0436181310ff6 0x143c0dc81bd187a 0x4c66508b9b0aba)) (q (w 0x2e2c66280310de5 0x1f1c3f880490282 0x46c08c81090fca 0x3284232841d0262) (w 0x248c34a85f91736 0x14940dc81bd187a 0x15740c4818b0a2a 0x246c2728b4b0063)))))) (q (q (q (q (q (w 0x9f458f4131891a 0x81c69088a5103a 0x20041d181430692 0x17e41c68a008317) (w 0x20f44528c51163e 0x62c428857b1496 0x4c440087970fa6 0x1acc27281bd0372)) (q (w 0x248c48d8695018a 0x62e03e81608263 0x3646b180770769 0x3c412984d10c0e) (w 0x1ee434080c51092 0x219c0f48d1703ba 0x15ec3d5840b09ca 0x94e61e80c50d66))) (q (q (w 0x143c3668b4d0991 0x19bc33a8321138e 0x94c3d4890f17c2 0x94e34080c51412) (w 0xed603b83d9162d 0x246a2bdc7751889 0x94e098892304a6 0x15ea303ca090f69)) (q (w 0x94c303457b8a8e 0x331414441318262 0x238466542539882 0x331462086f304a6) (w 0x1224292855c84a7 0x104c03b83dc8513 0x2c7a361c48d139e 0xe3440b8be105f6)))) (q (q (q (w 0x195446983151093 0x372433c7e10d02 0x1f84340817f1092 0x5fe27281bd0f12) (w 0x8640bf8b791031 0x133c26883f3024e 0x1f14319872710ce 0x62450c87570f12)) (q (w 0x14540de81b9031a 0x4c42bc86b30512 0x20a43f08c3d09ca 0x209c4e3848d08ca) (w 0x8b4168417f9a92 0x34b4588876f015a 0x6640b487e113ce 0xb6403a80c28433))) (q (q (w 0x1bec39786f1014a 0x195c0e3800b0012 0x29666282ef071e 0x2064163890d120d) (w 0x43410c8789014a 0xe3409381a30f8a 0x1294354894f09a2 0x20a43f08c3d0af2)) (q (w 0x3524413848d08ca 0x271c287819d0116 0x22e0908817022a 0x1bc5738b2111a5) (w 0x10ec3248b1705a6 0xfcc0458535087e 0x2d543fd86290c66 0x143c0bf87a7022a))))) (q (q (q (q (w 0x20a44e38465091a 0x4c434080c50d66 0x2c8a045cc3d09ca 0xbc128860505ae) (w 0x234c3798077162e 0x1c9c20e8d49094e 0xcd444940a58eae 0x2c5c017802904a2)) (q (w 0x134420e825300ee 0x21aa014c465014a 0x1f945c540c3831a 0x30c0b0811b02ff) (w 0xc1ee8b1700de 0x13440938029026e 0x1c2c36183f3014a 0x145439687310e9e))) (q (q (w 0x1acc14481bd0372 0x15745cd8c3d018a 0xe6a48465091a 0x1bac3a68713037d) (w 0x104c03b84cd1ace 0x10ec5d28b17106a 0x30f425284a70a6a 0xb5c1274029891a)) (q (w 0x30e374872b00ee 0x30c3888aa3037d 0x30f46628335071e 0xd9c32b40c38346) (w 0x1c3c0e387450736 0x71e0d181bf0e22 0x166c2cb85750bed 0xf3430681d50433)))) (w 0x1e4561864904a2 0x2d185b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,42041155777465297182292856210586869789),(2,9683563503006389360226722564636575695824484450308),(3,88859811269310238687559699),(4,222108194734179),(5,218259904036963),(6,14290539747243178506192709895837499396),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,1382790499314404681902328106602559501880270876),(24,23112537215196027744106610842784440194943739502621),(26,1040433780048076967),(35,59243416400319521383055493),(40,76473708716134479229091927),(51,815208713937453141),(56,57179302404103),(61,66527433515093),(69,5131977042959957193563718050840616),(70,1139537711398125655),(79,1040435979809530015),(82,1182081069105477218085282366031427379742973958),(90,74357461319992923332534415),(91,468429892288667684),(92,74357129229057799958372487),(96,1040432130780577942),(97,1182081067443394521534092832620077682448850950),(98,16979255381),(99,262463237855265752723526688774),(100,752135226389880885),(110,34088619008038),(111,486445941139456085),(113,761165517469425716),(115,92919269867653),(117,100067639189659),(118,117661972979867),(122,9335043392732199624852),(128,1918587496001439842308),(133,1121523313090568342),(134,990909026681462931),(135,959366236432547868),(142,99517144998021),(143,990909026547146885),(144,139102516584605),(145,42041825443638678169279933591151755396),(149,1787976885251334148),(152,626466576509190099626546094136),(156,119989023840511190087385094),(166,959367336615452819),(168,855784545655709831),(177,3726512549656988655657),(183,66196437058138960729112723),(185,9224227823600260079763),(191,54407196365277278022909968),(193,9335092949921024442455),(195,9482639868267144069262),(197,82473305383047),(199,73753182891143741054197893),(200,26297235877335941832032260),(202,11274756136),(210,75264155684703894810968198),(211,66497155807972079783043220),(219,3837174995301750308881),(224,9076843046387410387110),(225,224307217989731),(226,57181114376197),(227,166074744742808229421690291200626859892752),(228,99515802632276),(229,468425493705179204),(236,104465886920863),(243,10773348923201055662084),(244,499771),(255,810742502202318980),(256,1026915284316102788),(257,1026919682362613892),(258,1026919682631049348),(261,168797668231353642107220548741203415629852),(267,5963300801718105682453764661116934),(268,74962403890190398388502692),(269,5963285945831437142467741565132836),(271,792729753027379335),(280,819750800968704134),(281,1035923583082487942),(282,1035927981732978822),(284,16040648895),(285,136353804877921),(291,136901480063124),(293,1108016912255041711),(297,1842020080108888068),(299,100616656642196),(300,468429893160902701),(302,32039855016569794759639046),(304,123159597981865),(305,8187789359),(311,123159665344633),(312,9187550532977523703905),(314,262474118076966323544475885574),(315,1806001728584532012),(319,544965795038674966),(322,123159664599125),(324,6510190621),(325,102266259734690),(336,8449599689839330189469),(341,262474119626695511910847709250),(342,3837386668883222863919),(345,252231819058339855),(347,1153025970695061649),(350,752131927787847702),(353,67074370428967),(354,1107986125795221654),(355,16845824150),(359,86321663098964),(360,5030641765661987278077701222899729),(386,1121523314164293729),(389,9482387620504831451221),(390,968374537145360519),(400,12148048020),(403,134152566628500),(404,100615381123175),(405,57181517570086),(407,119989097627488584571437060),(408,1040435979809603753),(409,8486511180838305857632),(414,11879112721),(415,1040457420286271638),(419,8523427186985137373320),(420,104465886920854),(424,1107989974220185750),(430,56631627276329),(434,441397847553171511),(439,68727664451629),(442,105015844151461),(452,74357461301979076927676551),(467,549700692145365843257385468049),(468,274854728576330451827911147564),(472,3837377684775725842509),(474,468429893093629957),(475,8560329629548675391510),(477,80273342496835),(478,6862963503626974257287),(479,262470492369517728868474404903),(481,3689794720588882346055),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(494,11953940565911115702276),(497,116561924366468),(498,5838921759),(499,125358554259588),(508,468430991934283783),(509,12027736550504854511622),(514,117661570228358),(515,126457663250575),(516,70126220951341721758015622),(517,824215913326485591),(518,999912927401312391),(526,15053020595190753755202),(528,923326993851793540),(530,806235046767140884),(531,932334193106534532),(533,8389255239),(534,986377388634980484),(535,468418345805676589),(536,119860593524899),(539,74355690162318923820081172),(542,2109620692289712716714784967737380),(544,9076843046385531273315),(549,9150346227178059522133),(550,9298226493817871474821),(552,9445764390671420268706),(554,274855635860932423614562992156),(560,495443793135919174),(561,6678482552090996744340),(562,712783),(563,74357461319990176701071526),(565,16040730798),(577,6510313551),(588,15034097808),(589,1071984270166769830),(596,6509813789),(600,981902380739747986),(610,6778675277),(611,4543789646985258791548028705710216),(622,118208171507848),(626,794656),(629,1130530512345284695),(639,53332421533776),(640,262473513614020486333089488900),(644,1004404982089474194),(645,9150575938799018229880),(646,1139531116677685405),(665,2150098843603716500108249126813702),(666,2515281262251981731506388558430236),(674,9335061429123894853728),(692,6912606225),(697,68726255427661),(699,1139544861982818366),(701,9335178526562496782484),(703,1040435979809603719),(711,68725315878991),(712,604186376475677435718452682900),(715,1062977070777794724),(718,1182075619436198885535255141489211091575685124),(720,32040371597454855125631007),(725,138555109933119),(727,2515281263158786803705049862651932),(728,9003056068993060806820),(729,16710811732),(730,131404995559591),(733,125906229469331),(735,4464566959640202780692),(739,4464575992129231691817),(740,116561924366485),(741,486445391383175204),(746,4464575966839121977352),(747,139103321890985),(761,9150404802561591402581),(765,136901278040116),(769,8120885333),(771,1139536064345309212),(772,6346441158764224815259),(773,1139544861982818414),(780,980480551485569099576669323305),(781,307042076661112988414421516332),(782,13429788191944442740780),(786,9445872513900345065676),(787,138554371571884),(790,6913015887),(791,468430992672481327),(797,16040902830),(798,16040706222),(843,2535563671855448907461402672087084),(844,77682560532580239504883874),(845,118209782268063),(847,136354743648361),(854,1139544861982810269),(856,138555311210682),(858,32038784983802034472189980),(866,60480119504959),(868,1153060609203175521),(869,140754468831452),(871,6912925718),(877,67077457903663),(882,1751936540138848260),(883,73753035317191154599231637),(884,1769950938648330244),(885,1787965337157812228),(886,9003056068993060470893),(887,1751958533056086060),(888,1823994134176776196),(889,1842008532686258180),(890,1098977826559041684),(891,428359293447726618612752400430),(892,37782953658532082238308398),(894,9335097462319832473769),(896,1098977826827509929),(897,100616656552071),(898,8117526774613701460102),(900,3252503),(902,3350807),(906,3318049),(907,3350817),(909,3219749),(910,3252517),(912,3350821),(914,3252519),(916,3350823),(917,1769972931565568044),(918,14352044320389790793794),(919,1783483730447679532),(920,14794766178158820032578),(921,1819512527466643500),(922,1842030525603495980),(925,954842291477291049),(926,2515318404382427357484324816830508),(927,1703870976438371615916554602037254),(928,37480611392548597035008028),(929,3350845),(933,92919404068999),(934,483359),(936,247613398103503846055725809668),(937,3252551),(938,1472713363241877508),(939,14942340130748496445506),(940,9076838516396282527879),(941,14610298737421724516418),(942,1139534413065109649),(943,13429788191944442880044),(944,123314344747336099095494722),(946,486445939729866797),(948,41875671944170399535920279178701938843),(949,80273342496875),(950,119688268305299409180672066),(951,756685010740740136),(952,1026900988382969956),(953,954843394345042004),(954,1067478470777610388),(956,1134987379439861884),(957,963850593599782998),(958,819735405523927094),(959,1035908187637710950),(962,9445872501804105965716),(963,657604719426961424),(967,1153060604975915181),(973,5922721126019670882801484392628228),(977,9261364524271848161428),(982,136901480063109),(989,8412530530516292370486),(992,66497266519963368833654932),(997,9002970490152766570593),(1004,7010605008561659625614),(1007,3726494533608875917317),(1009,9445872500152221319327),(1011,17614319690372888063741565640496234533),(1013,4990062092083231716643599101255849),(1014,1008886589873487968),(1016,810728206269186100),(1017,468427692124217361),(1019,468430992672546863),(1021,604181237950323944080945053766),(1023,1026940575633997924),(1025,32039670540121858879045636),(1027,1040435979809505367),(1028,11327819770381442509541805058016730126481459658758),(1030,562982392772861988),(1031,6678387956155306254428),(1033,571994795305676177081315262518),(1038,1040435979809554582),(1045,74357498236005667501957255),(1050,4563738641),(1057,1026941673467609245),(1067,68917036850263168278495260),(1071,9003042556542897651821),(1073,3984965149812410720297),(1076,17613609731753707957505723450309787652),(1078,55531042127892),(1079,1117012568181407864),(1080,887309742778802308),(1082,1116992775226073129),(1084,1116993323036344440),(1090,743126927422144532),(1103,139100503318685),(1108,16980385968),(1112,76170739341910684661153820),(1116,59380607868999),(1118,9298257990975031836726),(1120,6912925778),(1121,2150158270770784766324540019195910),(1122,8389435484),(1123,1024062),(1124,8389058591),(1125,5839167510),(1126,779213455781740692),(1127,563009333223923780),(1128,68726255427620),(1129,679998),(1130,562996686424023069),(1131,104464947404937),(1132,131401304367238),(1133,1071984270166614182),(1134,8188125246),(1135,34088619008022),(1136,5838888982),(1137,544969643463712790),(1138,544983387359059999),(1139,50583374045204),(1140,1040435979809628310),(1141,8389361724),(1142,7382827088),(1143,6912925781),(1144,47834460512287),(1145,7382687766),(1146,31434691058417988664606756),(1147,134702322122872),(1148,141303955292256),(1149,105014904504479),(1150,105015575683230),(1151,544996034964226096),(1152,3984965149814423986217),(1153,544965795038658580),(1154,968378385771675798),(1155,5132068668962635871980456785469597),(1156,1040457420286271575),(1157,1107986125593870486),(1159,81919253839900),(1160,102266461036706),(1161,8412724196295184293984),(1162,990904629574475930),(1163,1139548161054572653),(1164,1139548161053663325),(1166,136905640345652),(1167,92367097372725),(1168,1116974629257904180),(1169,125355600846953),(1170,139104663568468),(1171,76171329691790631067287748),(1172,262470492037476332793191841836),(1173,436899746758762513),(1174,134152566579347),(1175,134154714259603),(1176,1107986125593690175),(1177,14832083004),(1178,104465886945415),(1179,86321730314376),(1180,3837174991453258162181),(1181,3837377661683833667589),(1182,1040435980078080166),(1183,134152700993684),(1184,56630687752233),(1185,1116972980930379896),(1186,68726255427613),(1187,614092617205154558101236809894),(1188,1044937379474096264),(1189,68725986533393),(1190,1008893737839919200),(1191,745534),(1192,116010759012502),(1193,9335052421375286984858),(1194,3136252770294392332308),(1195,843838),(1196,8560329678483520290951),(1197,1044934630963486856),(1198,92362802389045),(1199,1044931332160143496),(1200,83021986971678),(1201,968374537145335958),(1202,118209782243382),(1203,139100503318676),(1204,999899734335545494),(1205,68725986730013),(1206,1433767),(1207,1040432130377834583),(1208,3984965149813551693844),(1209,130307430326407),(1210,67707742001203571594543246),(1211,373831758179115028),(1212,8389509182),(1213,108308875313222),(1214,1918587497101152796676),(1215,8560329705973257527465),(1216,1153023770866499729),(1217,37480611392548597034950684),(1218,16375898164),(1219,9002970490152766570589),(1220,270246767659229220),(1221,9445849951366483476510),(1222,9335097462319832735908),(1223,279253966913970214),(1224,563009333559263261),(1225,3984965149814021595204),(1226,1026943868463816800),(1227,3431346628428583673885),(1228,31435797804513967284232230),(1229,1139548161054703713),(1230,270246767659229204),(1231,8389492828),(1232,76473634987712128990462130),(1233,436895898602479645),(1234,7181320242),(1235,454917442998018089),(1236,711654512695975969),(1237,1099003665954807976),(1238,5839167558),(1239,15100870713),(1240,1121500773102272671),(1241,55531511914578),(1242,32946955232168386186657838),(1243,130306959974522),(1244,1121526065091354820),(1245,3394583746320766631956),(1246,549700692219197857197899096214),(1247,1026919676791791668),(1248,1026920776303419446),(1249,57179973738535),(1250,134152700993700),(1251,794716),(1252,15235195044),(1253,563003834994483255),(1254,810740300024455220),(1255,53331011903496),(1256,990894733030301836),(1257,12752068753),(1258,1099004215442186413),(1259,55531511914516),(1260,57181114777668),(1261,680015),(1262,554002134774620228),(1263,563005484463202345),(1264,55531042111558),(1265,3136252768095167610900),(1266,544968543952085012),(1267,120956816334981),(1268,9335097462319832473764),(1269,507955),(1270,436895898602676292),(1271,76168082578372321199407124),(1272,999471),(1273,45340178940199562872430628),(1274,59380607852592),(1275,9335092958717185171618),(1276,6715317457704702353462),(1277,125906363785364),(1278,468429892288561160),(1279,8560320698775009263749),(1281,7674638263315883761806),(1282,4612100382582213353492),(1283,8389402709),(1284,139103523479709),(1285,75566940623001156706558099),(1286,63475173286816934754680979),(1287,31434395851961616512131080),(1288,67707446749697457930748040),(1289,963886876879233110),(1290,47832514355231),(1291,53332018454557),(1292,2515291169097210980392989583048770),(1293,436896998315434013),(1294,8265069183311872639112),(1295,1139547611298857191),(1296,990912325216346260),(1297,1301598570654654508),(1298,3136216739298148761629),(1299,4612068855185597153309),(1300,4464494902046164852741),(1301,53332488216605),(1302,68727664844892),(1303,9076897086833086128283),(1304,10067542025),(1305,3615931166055868063782),(1306,113260906021007),(1307,9261364533069014925476),(1308,136901277941812),(1309,954848891298914388),(1310,761195758737318033),(1311,37480611401557445557133340),(1312,562997787881611284),(1313,562997787881807901),(1314,113260906135695),(1315,16040648878),(1316,4058752127208035762198),(1317,57181517307945),(1318,1116980128896811128),(1319,468427692124053509),(1320,1139547611298848937),(1321,66527366406229),(1322,9187519006128716759137),(1323,999527),(1324,562996688168656916),(1325,1121523316177813670),(1326,1139544860908175469),(1327,468429892288282644),(1328,9076838540037728886919),(1329,1040457420286312617),(1330,68726725238869),(1331,1108003718115508390),(1332,16577372317),(1333,1153060604975792276),(1334,74962403651473226838622328),(1335,134152566751389),(1336,990887036851560596),(1337,743180260514889861),(1338,8781690634858913120422),(1339,33551491928950896100589612),(1340,824227459406553175),(1341,1067447680156934276),(1342,68725986549789),(1343,623995532835148849703758168196),(1344,454917444138868777),(1345,463926292661051433),(1346,1024110),(1347,16577372324),(1348,68727664844860),(1349,9076870067985174544455),(1350,9076838516395477221463),(1351,1564797),(1352,563007134804508708),(1353,123706333118504),(1354,1153060607593128101),(1355,140748361293969),(1356,73752924623199418436657316),(1357,12148048029),(1358,688320656035441644330211852306),(1359,57179168186376),(1360,1787976885251260420),(1362,138005085331604),(1363,140748831080607),(1364,2066274051777483743252),(1365,1044961021859897513),(1366,100616454529047),(1367,563007134804705316),(1368,1107986125593895081),(1369,9224475523229636878493),(1370,12147826821),(1371,12147007509),(1372,1134986279256465449),(1373,1116979577396068407),(1374,1116992773750235256),(1375,9076843046387410083975),(1376,140749032407199),(1378,8781695141205171814550),(1379,139100368904339),(1380,463918596079673375),(1381,12282282143),(1382,126458065182804),(1383,1556529),(1384,66527701630993),(1385,792725353370058887),(1386,901211),(1387,1026899886588960809),(1388,14429905059),(1389,614084758006465189480156528760),(1390,544991085618315332),(1391,10134151253),(1392,562996688168853533),(1393,9076838540037124833391),(1394,1024103),(1396,136354542321748),(1397,1135032458745126981),(1398,125355601207437),(1399,75264155684703895750516887),(1400,1022438075987951764),(1401,16577372308),(1402,6912925734),(1403,126455917699124),(1404,60480388137057),(1405,1026937271394050132),(1406,262472607915933089824959217708),(1407,86321730297989),(1408,824257697989820468),(1409,3726512549656854413353),(1410,140749770604689),(1411,262470492369544753215823134764),(1412,4612140914978859687977),(1413,64986515114354796263473287),(1414,860283745827127432),(1415,134152566751365),(1416,102266460979345),(1417,8412706189046654935188),(1418,1135000024628928636),(1419,57181114761224),(1420,743151119899574340),(1421,6678189784575616131140),(1422,126457663250599),(1423,104466088214673),(1425,262470492037476332793527459884),(1426,100612294107223),(1427,9335151505514958315693),(1428,495453140394049613),(1429,15906668685),(1430,490949539155984452),(1431,136354475966551),(1432,15089819494550180372486),(1433,1116994974048518160),(1434,837769598127751184),(1435,50583642480660),(1436,140749636329620),(1437,1107986125593763990),(1438,136354743525417),(1439,53332421550148),(1440,5054876281347210813476),(1441,77380587498728999716487330),(1442,215426956270251558389141258244),(1443,1044962120431427623),(1444,1026918033095172228),(1447,3837386691973973729321),(1448,7382425631),(1449,9150589481488032718968),(1450,9335151500559773401168),(1451,7674638254518985359493),(1452,30790016966703),(1453,14295171158),(1454,3209985700644520271879),(1455,11812184174),(1456,1116979029250982008),(1457,6494033123002691993736),(1458,12282364063),(1459,1067448229979963540),(1460,7181500496),(1461,252559716987521837668862312452),(1462,563007134804754500),(1463,16912310332),(1464,8389435452),(1465,1135032464650698812),(1466,1040432130780553366),(1467,138555109933232),(1468,8523220009856735035537),(1469,15302434957),(1470,68725651243067),(1471,68725651234845),(1472,8187682863),(1473,401455),(1474,3984965149810598518789),(1475,58830852235300),(1476,2066283061726054572070),(1478,4612172464368527310916),(1479,609136625549358436973670752430),(1480,3837377684772437008389),(1481,486445941273698372),(1482,252231819259666473),(1483,139100503318692),(1484,468429892825489444),(1485,107),(1486,53331011903495),(1487,134702322122836),(1488,4612172464368527114300),(1489,136904499298400),(1491,47834258989063),(1492,968378385771700374),(1493,7382483003),(1494,2213861519564692889641),(1495,2150187984959095415146879673450502),(1496,68725651497020),(1497,981902380337037398),(1498,6161680925769314107400),(1499,140749971931281),(1500,9335169515514481582200),(1501,76473561164703735578198178),(1502,31435871591491361164263432),(1503,144297005587169337887797071298041693143044),(1504,74357719596934552016576681),(1505,563007134804607024),(1506,123159329734855),(1507,16376045731),(1508,9297978721614351212598),(1509,4612154448320481894468),(1510,483383),(1511,1153038058476781584),(1512,68726725247067),(1513,609136625549358428175966994566),(1514,990904628500660369),(1515,6493970066010503446663),(1516,1008885487810977801),(1517,109414628261968),(1518,14295670962),(1519,981886983952621719),(1520,134154714259634),(1521,450660955346230907172350394502),(1522,563006585048571945),(1523,1040432131183132807),(1524,1067410293070250052),(1525,1139534412930891924),(1526,3837174995301750325255),(1527,9445872497402972536976),(1528,68725986992160),(1529,17181368479),(1530,100616455241853),(1531,486445940870610961),(1532,6198763614035793461288),(1533,9187519006128649724039),(1534,8389492796),(1535,96768567296159),(1536,53332488224785),(1537,53332488200209),(1538,563003285574426679),(1539,7674638263315883761800),(1540,9335178535359664062637),(1541,12752101521),(1542,9335178535359059730605),(1543,6509797393),(1544,66527702081584),(1545,120956950651027),(1546,6509813777),(1547,6510256157),(1548,138555109933246),(1549,463904850171043881),(1550,68725986992208),(1551,136900472651816),(1552,59380608016432),(1553,1121527164602982497),(1554,1153058410180960485),(1555,999503),(1556,837764648178663557),(1557,468429893161099300),(1558,262470492295757778017409187846),(1559,6087988553658181394524),(1560,563003285574426644),(1561,59380540940324),(1562,792726454291169425),(1563,675621314946007108),(1564,68726054076466),(1565,1121523316177100897),(1566,67),(1567,125906229469332),(1568,712771),(1569,9076870068535266394247),(1570,1139548160517644445),(1571,9335178535359664062669),(1572,92918800089233),(1573,136901345820820),(1574,74357498236005669179801735),(1575,1992383480595245744132),(1576,1139536062601142440),(1577,549493036112338997),(1578,1044931881915957383),(1579,74357129229057803783684231),(1580,47834259185671),(1581,4612230984222426505236),(1582,68725987041360),(1583,92918800089223),(1584,9003051565391419875492),(1585,1134986279256858705),(1586,17181253777),(1587,120958427046042),(1588,1107986124788383891),(1589,136901412257846),(1590,10067443733),(1591,1040432131183288470),(1592,117110136520868),(1593,1008928925903593630),(1594,1108010315185176726),(1595,139102516601013),(1596,1139548161054703709),(1597,604184865318429938479120285828),(1598,2150158272886700134584118252052486),(1599,1134994527406293116),(1600,391843957598109718),(1601,981901280825409620),(1602,60480119644208),(1603,8486204891529061244949),(1604,16040706225),(1605,125906632220841),(1606,1040435979809603750),(1607,549493036447842323),(1608,6678284371163511267413),(1609,16711442528),(1610,604186074354943536044875022504),(1611,1040457421293019305),(1612,1008926177124515936),(1613,8412417914134711410709),(1614,1783520567308533806),(1615,14905446627756126617644),(1617,896320791733649543),(1618,53331682910225),(1619,53331011903505),(1620,468427693399597124),(1621,4612100380382988746797),(1622,454893802491289620),(1623,815218059786289237),(1624,1153060609204125858),(1625,490949539357368390),(1626,1067474069576982676),(1627,609136323133350497794323972231),(1628,116010960257179),(1629,127005875388591),(1630,117110068740148),(1631,981897982156111924),(1632,6530615807243505139720),(1633,14831853648),(1634,5838921747),(1635,125906229543069),(1636,8560329705974398263431),(1637,391843957598208007),(1638,124807321936022),(1639,59380607615023),(1641,9076870067985173766183),(1642,61661563187457257821569156),(1643,1153060608130064552),(1644,8389451838),(1645,1071983720276615337),(1646,1026906485068472348),(1647,117661570228361),(1648,31435797804513967284232200),(1649,86321730224261),(1650,1040457420823257257),(1651,25691887528330433782775813),(1652,436895898468065297),(1653,981897982156128310),(1654,8188125263),(1655,2535563669437486587768802113921030),(1656,57181517652016),(1657,1035926878462746676),(1658,17613609726801645310645872814238875652),(1659,135252212474006),(1660,11953940570859454898180),(1661,118210252169382),(1662,68726724976693),(1663,104466088272034),(1664,20771378196846996932004104412875571244),(1665,51990045972596529686544516),(1666,7674561686727914750087),(1667,70126146939160705130291336),(1668,60480119504941),(1669,140749770662050),(1670,262474118076930293647676858374),(1671,563017031013433421),(1672,265743167897501716),(1673,1441917),(1674,48851238468251133071118254148711137285),(1675,1810529),(1676,32040297805993102333558828),(1677,139104060448925),(1678,468430992873914404),(1679,554003234286264358),(1680,6980165670),(1681,25691666153878105062809606),(1682,544748629830542882896335650870),(1683,1040457421158785193),(1684,1008892638194090080),(1685,6420241645857945133211),(1686,66497340275412816878534801),(1687,8191286718314182787217),(1688,125906363785385),(1689,57181517570103),(1690,981897982155915292),(1691,563000537063768090),(1692,57179973722149),(1693,105015642783906),(1694,468430991464464431),(1695,10847144917140509089798),(1696,8264956577926615924790),(1697,9335169515514951745656),(1698,6678423997596909879324),(1699,1139534412125585567),(1700,843863),(1701,8560329707623531487365),(1703,50583642497050),(1705,144297005587139620979255700345354071359492),(1706,3911164655021974536196),(1707,9076653871010919268502),(1708,270248416993779732),(1709,1040432130377310230),(1710,66527836340304),(1711,144294180105450492389471091393669242175492),(1712,6107619350),(1713,3099179116718851145732),(1714,1008923424519667808),(1718,2150150839503255027810997251645458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186216cc0c301b9 0x582302c74d0256 0x1cac0f4831b121e 0x18140df8c4f0e22) (w 0x8fc037807705b2 0x2c5c31982d70486 0x10fc21d86430c92 0x133c1f98c3d0a6a)) (q (w 0x119401484d1024e 0x3145cd848d0aba 0x30c0e342d98d66 0x1aa44a78ad50572) (w 0x13441f982d105b2 0x35240018029099e 0x2e6c246855d08ca 0x1a5434080c50d66))) (q (q (w 0x22c27281310af2 0xce41c68b1e8007 0x22e0a18b788053 0x2302001c5e50005) (w 0x31dc42940c391a6 0xc42724131907e 0x282441e87a90063 0xc0ca891f091a)) (q (w 0x1eec0188d44838f 0x1acc24681c70236 0x28240ca8359123e 0x22c3e340318006) (w 0x1f940de81b90f16 0x23c0dd878a838f 0x23e0a18b010f8e 0x3114044866f0eb1)))) (q (q (q (w 0xcc06086210126 0x151c0ce808f02c2 0x13940e387a9121e 0x21d46a481310d22) (w 0xd6448f87e50d2a 0xc40628003032a 0x2cd45ff87c8811f 0x7e427281bd0372)) (q (w 0x31dc6a2832105f6 0x6541ac86b317c2 0x48408d8681064e 0xe018808f0006) (w 0xc60c6818913c9 0x1394246808f8aba 0xc9e07c893a85b3 0x240c4f281e10e79))) (q (q (w 0xf64527460585de 0xb6430386051ac6 0x2e6c66280c50d66 0x2b52302c2ef1996) (w 0x2c8c36b46c38c56 0x161c2c4864b0c26 0x94c1ec8b17004e 0x11944e38515083a)) (q (w 0x20f43d482891736 0x98461e8a090c0a 0x1b22129c0030ab2 0x195426746058d02) (w 0x35546a9831500aa 0x1eac193818d0312 0xc9e2328b9b10a2 0x1c2c2678055026d))))) (q (q (q (q (w 0x1cc432a82f311c2 0x6340c48515062a 0x4de61e82890372 0xe8c1518c351351) (w 0x13ac34c86cd1a76 0x1edc1128691100e 0x143c19381370f4a 0x30f44e38d4908ca)) (q (w 0x1a0430284e51736 0xc9e1298a090006 0x102c09881c709c9 0xc9c41e88310f52) (w 0x156413082531412 0x1cfc4f241318006 0x7160e28d62838f 0x352441f85ef1a0d))) (q (q (w 0x1f943c582e9010e 0x156413082d90f8e 0x6f40dc81310006 0xa5439e425389ca) (w 0x2e6c0e289e51206 0x94c66280c50d66 0x1fc2193c2ef1996 0x151c0d3810d01ce)) (q (w 0x26143d487c70e96 0x314193890f187e 0x4c412983e50d02 0x17fc09b40e78006) (w 0x195426783eb1432 0x6241448c3d062a 0x12342ae8515031a 0x50c6a4817e826f)))) (q (q (q (w 0x156413088310f8e 0x6f409b817f8006 0x15e435984e50372 0x1eda09bc0e70262) (w 0x69e3d58d491212 0x58411380e902b1 0x214c04385ef0936 0x201469d41598f1a)) (q (w 0x1e641748093075e 0x67c0dd8159192e 0x325c12b87d482b3 0x17bc409849a84a7) (w 0x56412987c910a6 0x6740cc8b550c52 0x4543fd83e907e2 0x12342ae850f034e))) (q (q (w 0x139409886810996 0x39e00180e7026e 0x7340e78c350f0d 0x4c600e80130032) (w 0x4ec37980230fe1 0x1fec3a58c4907e6 0x11245e24137987a 0x89c06980cd00da)) (q (w 0x4243f880a70282 0x20fc20e81370232 0x21c1748d4908ca 0x1a043e388410f16) (w 0x149428a8261187a 0x15742878559037a 0x98450487a8826f 0x4ec24681368277)))))) (q (q (q (q (q (w 0x15641ab8cc507ca 0x4de27280e70006 0x9940d181d50b41 0x35243db82251ab6) (w 0x1ee43c0808705d2 0x6e461e8a090f56 0x13940dc86070376 0x2c1a09dc003026e)) (q (w 0xe3447d88d3051a 0x1fa43c687c913a6 0x99212bcc3d10aa 0x1f541128691086e) (w 0x1e0c04382e91a92 0x274c1958798864f 0xe8c0ec8207044a 0x764193817e83b3))) (q (q (w 0x4ec001813704ae 0x6340c48525037a 0x5fe4e3851509ca 0x35241d1809f0f6d) (w 0x5fc50487ab0f42 0x27e09b80030276 0x18409bc4291421 0x3a41b887f102f6)) (q (w 0x21c1748161075e 0x1e2c2a38199023e 0x6ec4878c3f0f52 0x4ee2ac819f0372) (w 0x17bc04382e91a0d 0x243c68187a882ff 0x1bf40bf878b037a 0x20fc2ba85ef1a96)))) (q (q (q (w 0x4ec3e387e51a92 0xd5c09dc261018a 0x5620bfc0030ab2 0x2d540ce81990c52) (w 0x4543fd83e907e2 0x6e424681a70a8e 0x5fc00186810996 0x566073809f09ca)) (q (w 0x145412b81d9064d 0x6f40c682890312 0x34920ecc48d0aba 0x1f24304874b04f2) (w 0xfa41f882530fd2 0x69c08a87fb0332 0x12342ae850f03b2 0x13940bf80030d02))) (q (q (w 0x4ec0ac80e7013e 0x27c27280030ab2 0x27e096832e8007 0xa073c2ef038d) (w 0xe7449e40038bca 0x13d444d413b9292 0x5fe245864282b3 0x5666a4800302b1)) (q (w 0x56434a830700a1 0x25cc26441a78006 0x19bc33a86cd0e0a 0x69c41d811b17c2) (w 0x6ca0e3c0030d02 0x2f4c47d846f08e6 0x10320ecc00f03ee 0x7643f68401189a))))) (q (q (q (q (w 0x1a542fc8a150fa2 0x5e441183590ffa 0xc84579867305fa 0x31dc5f08d4118a2) (w 0x15140d3883b0236 0x1acc50481c70a72 0x69e00181590d02 0x56434a826100a1)) (q (w 0x14627a81a70006 0x1b620d3ca951685 0x3646b141c78c52 0xc0c1815881b3) (w 0x19d42c886cc8307 0x1a045f083210cde 0xa2c53087ec84a7 0xbf417d81f903fa))) (q (q (w 0x15d45f08af30642 0x1a0412985450ffa 0xc0c1805102b2 0xe27a81830236) (w 0x13dc028cd491165 0x1bbc39b41598006 0x271c4cb85628307 0xa8c4cd4253891a)) (q (w 0x762100c6810402 0x14e46a187db02f2 0x804007870507ca 0x19bc339867505fa) (w 0x21646288af30642 0x31463b892117c2 0xc1c00188110d02 0x76600188a10242)))) (q (q (q (w 0x6f43ed808b0f39 0x123440885630372 0x80443a82528403 0x7744508a090f7a) (w 0x76400188ab108a 0xc41681590bf2 0x766279815989ee 0x2f2a0acc4f502b1)) (q (w 0x229a100c5db07aa 0x12345b442539202 0xa2626d895084af 0x33d2193c977097d) (w 0x146c6b1432f8412 0x30f4375875b0eda 0x5960b2836c8803 0xd4a205c5e91909))) (q (q (w 0x177432244378296 0xf64548446f8c1e 0x136e32d8ab28917 0x16e42db806b0461) (w 0x105c1f58bbe89d7 0x26fc4b8883c89e7 0x20dc06288388a73 0x225406289248a8b)) (q (w 0xc06287728b23 0x181e27c88948c0b 0x1fe4304c0c50fe9 0x11462288b968c8b) (w 0x251a34cc3d51725 0x282364c3e90c52 0x1bee0cd81990076 0x2252385c39904c5))))))) (q (q (q (q (q (q (w 0x1c4e27c88210bce 0x1c9e5d980c51905 0x1d745f783a10765 0x1912398c6df1a16) (w 0x13d4398864595b2 0x223433f82d08e63 0x124403c8a9f07aa 0x31441087130f26)) (q (w 0x342c4d7875d09f2 0x1b7c398853f0c8a 0x342c2288cd68e27 0x1b7c398853f0c8a) (w 0x2342b4888088a3 0x31440f873b0f22 0x15a4389887a8ad3 0x1b7c685875d08a2))) (q (q (w 0x1564398853f0c8a 0x18c436c445189de 0x78e0f185848a7f 0x5ca2b4c3a31209) (w 0xe0c5d646458d5e 0x6460c88b448e27 0x212a398c5130839 0xb4239ec84d018a)) (q (w 0x18c44da473f8922 0x1ddc30e47458c66 0x1224594475d8e6a 0x16cc6a488808913) (w 0x56c3ac81c88f13 0x1a3417c8789048e 0x13e4254887c848f 0x1d6459d87cc8eb3)))) (q (q (q (w 0x8bc16787af0d1a 0x2c123acc68d069e 0x1fd40de87910dba 0x16623ddc48d0ac6) (w 0x1eec44447c58bda 0x5f427c887d1476 0x192c355843c8f77 0x1b6436b894f0c66)) (q (w 0x7742e1885d0a7e 0xd241c685f1103e 0x1eec3d782cf045e 0x1702409c247106e) (w 0x212602f81c7838e 0x16f2433c4f910f9 0x1a344098ac50472 0x8bc1a487590ce6))) (q (q (w 0x8e63dd87af059e 0x13c423882cd171d 0x21fc2f68bfb158a 0xb3c11783490472) (w 0x19cc34687bb0f5e 0x1e4211cc15b0eb2 0x158c0dd81610106 0x2fcc3e64759891a)) (q (w 0x8bc3b987590f77 0x21240b048138692 0xe8c3e687590ee6 0xc04409838d0682) (w 0x21f411c868d0ce6 0x2240b0434189f2 0x1f343ac89811027 0xd041a78b3b045e))))) (q (q (q (q (w 0x1fd4060827904fa 0x21f42f882390d1a 0xd146ad434189f2 0xd061a081270b66) (w 0xeca1a2ca3b1111 0x287a1a0c69d0682 0x32943c847598cf2 0x1ebc4e3850f13ce)) (q (w 0x50c3e68a7d091a 0x22240a3813d0ee6 0x2a12424c3410eb2 0x2afa435c2710c52) (w 0x24c044822f18ea 0x3040b0819d0132 0x42c1a082390d1a 0x2b1211cc7f51092))) (q (q (w 0x9e4115881d059a 0x8e668b82388457 0x20dc11c896b0f5d 0x1d644444239848e) (w 0x8e643383410472 0x2dfc35e86a50df1 0x8e43c442478a4e 0x314001887c8473)) (q (w 0xbe43808d3a8683 0x322c2fa47019752 0x1d6613282691222 0x1e2641c80030a89) (w 0x21260e981cf14e9 0x4c00e89650ef9 0x295452d48678032 0x72a140c281039e)))) (q (q (q (w 0x74463841cb8876 0x12b42184893839a 0x3dc07f800c914f 0x3dc09c400d85de) (w 0x1cd43b0855c8273 0x30da470c80b0fde 0xfd42d64901891e 0x128c25f4905842a)) (q (w 0x123c2ae490981ee 0x279414a8316921b 0x2434287819d01e2 0x1e1c050848f11c2) (w 0x2bc0bc838f072a 0x10a42a981b50362 0x64009801d04f6 0x5e61c682ef050e))) (q (q (w 0x130c1c083cf1251 0x8407e852113ca 0x6c41c7839502d6 0x5e421884fd0aa2) (w 0x1fbc00c8013003a 0x24a2010c38d1016 0x1fbc32884a10fee 0x147c105416b9016)) (q (w 0xa540b589a3097e 0x1fbc4f2831706c2 0x1e1a0b5c2ef1016 0x143c25d890117aa) (w 0x3c400c8013003a 0x82e486878682f3 0x742a4819d012a 0x82a143c0190026)))))) (q (q (q (q (q (w 0x82e00c8013003a 0x202c2b08a23037d 0x2054655820b017a 0x3c41778179050e) (w 0x174c0b580fd0f4a 0x1dec4b080210866 0x1f0c00c801d0026 0x5e627888108043)) (q (w 0x1dec27787fd0042 0x860098019003a 0x33c2105c5d3082d 0x1ff413285d305a6) (w 0x13c4277815f1286 0x743bd81cf039a 0x1bba143c0190026 0x79c401871906ca))) (q (q (w 0xa541eb83cf07aa 0x168c4f283171202 0x1ff42e9848f0416 0x13c4277806f1286) (w 0x202c3c3828702c2 0x1f84109821505de 0x6400989610ef6 0xba40984287803a)) (q (w 0x8540068287017a 0x8460d898f0fc2 0xd5c0bc40218fde 0x6400e877b0042) (w 0x13b43b940218026 0x743bd8021042b 0x1ff2010c0190026 0x3524010428789ea)))) (q (q (q (w 0x21c54f87868043 0x64009801d00de 0x2b24278877a86cb 0x8400c8013003a) (w 0x13f627b87728863 0x64009801d0862 0xd5c50a87f88863 0x74009877309da)) (q (w 0x10c44a180210032 0x1f0e00c801d0026 0x168c40186a918a5 0x82c1eb83cf04ba) (w 0x994248806f06ca 0x202c0e781cd0262 0x4bc094898f0f86 0x1f8401082ef0672))) (q (q (w 0x250c1ab85d31836 0x6400e80130862 0x13bc60a87fc8417 0x1f8410582e90f0e) (w 0x294c3bd80211836 0x4c21889430f86 0x841cb8019003a 0x82e6a487f88043)) (q (w 0x64009877d15b2 0x2ab45244365803a 0xd92218c62b19b2 0x1a1c4c240218042) (w 0x13bc3fe8c911002 0x7343f28c710fea 0x294c3bd881503a2 0x843f28c710fea))))) (q (q (q (q (w 0x7400981d1039a 0x1a0c4c243658032 0x19f45e345a38fca 0x1f942d183651022) (w 0x192c67640218042 0x18d41f685d30b4e 0x13c410540218042 0x1dea010c0211022)) (q (w 0x7342d8420b89de 0xd962ca862703a6 0x17041fe88a70245 0x73c00c8013003a) (w 0x1a4c21b412383a6 0x1dfa21bc1cf03a2 0x74400e8c8d1a92 0x1fe40e780190026))) (q (q (w 0x2b643bd4437886e 0xe3446388150c0a 0x4c00e8019086e 0x35246ad8804886f) (w 0x33dc09388670ff2 0x1df421b88110d1a 0x73c00c8013003a 0x202c3f78d54886f)) (q (w 0x7660ec86088b4f 0x20422d8c0210efd 0x743028159034a 0x74c0e780190026) (w 0x2db440a41a58996 0xfc41ec8805034a 0x13542d386510ee6 0x15e42ed84d11196)))) (q (q (q (w 0x69600c8013003a 0x4c00e82810b61 0x169e0d288010032 0x74c0e6827b06c9) (w 0x1dbc1ac80a484f7 0xfcc291827b0bde 0x129426a855d07d6 0x1acc36784d1100a)) (q (w 0x10dc246880b0fde 0x179403d87730d0a 0x7400985a71286 0x2960d288010032) (w 0x250c05286051029 0x64009801d0b4e 0x294414081d8814b 0x181406289251022))) (q (q (w 0x69600c8013003a 0x1dc427b82010fe9 0x64009801d0502 0x8440281a5102a) (w 0x210c2df87f083b3 0x4c00e87710ede 0x24ec279427b8032 0x4c43f880bf06ae)) (q (w 0x1924169827b04c2 0x202c3f787710c1e 0x4c2f2807b0ee6 0x195a098c019003a) (w 0xf0c4f282ef0d6e 0x331c3fd87f1099a 0xb3c09885790d0a 0x148c28987a5038a)))))))) (q (q (q (q (q (q (q (w 0x13942ae850f0a4e 0x250c2f2807b0ee6 0x20140d2881503b2 0x29409a812d0042) (w 0x6400981d1003a 0x8621b848d0ab2 0x4c01082150ef5 0x166a052c019003a)) (q (w 0x212430f83e912f6 0x18a4402868f0246 0x205433f8b550c56 0x2942ae850f0a3e) (w 0x1dec24681d3039a 0x6400e80130042 0x212440241238bca 0x4c65aa862b0c52))) (q (q (w 0x2cc42d2816b131d 0x117c2e0841d0efe 0x64009801d0c52 0x202c3f781d3039e) (w 0xb720b5c35707d2 0x1cac3258739134e 0x2fc5e686d316b2 0x5ac3218c850c26)) (q (w 0x196434187f106ae 0x20541f4804f0262 0x278428e8511162e 0x1dec40583d50402) (w 0x157428784e50042 0x4c00e81230ee2 0x123421b85e50032 0x4c60c182dc8247)))) (q (q (q (w 0x1dec0bc81230149 0x6400e80130042 0x4c00e85b08043 0xe3c5d540a58032) (w 0xf3c30a88ce8247 0x5e648f8b0882d7 0x324a0c1c51317a1 0xe5c60d41a58042)) (q (w 0x113c22180d4838b 0x8414341cf87c6 0x74430187f483a3 0x4c00c81a51286) (w 0x74009820b003a 0x4e01087fd0032 0x1a4c0aa83a306a5 0x860aa83a6803b))) (q (q (w 0x2f020d2c6150d71 0x255c36c877f0c52 0x74600983c70796 0x24a20b5c52902d5) (w 0x192c1b582930c5a 0x23fc52b86430562 0x74e2f2862b1a42 0xa8439f835b0fe1)) (q (w 0x17943b785f90cfe 0x108469a87791286 0x33fc0098427085a 0x2f451a81ad02d2) (w 0x170420e8717037e 0x191c31486310b6e 0x34d40e9877f159e 0x147c28e85110a42))))) (q (q (q (q (w 0x1234272855d0a1e 0x250c3b9819f0bca 0x13b42708c990aae 0x1dac1e584ef09e2) (w 0x10b421383c70776 0x74e1c680130842 0x52c4b083970ef9 0x137c0e941d98996)) (q (w 0x192c316876083a7 0x1cd42468a570aba 0x18ac64286430526 0x1dfc246838f072a) (w 0x250c3b985e50efa 0x13b4349868f1932 0x74c27384ef09e2 0xf1c1dd876b03b2))) (q (q (w 0x108421684270792 0xb2431e41d38026 0x292a0ecc5bd0b6e 0xdd41dc420b8ba2) (w 0x231c3bc427b8766 0x74c36b428183a6 0xbe406e877c850f 0x1a3c2e08677040e)) (q (w 0x255c36c877f0c52 0xf1c1e582870d42 0xa0434181d30792 0x26d406f42878026) (w 0x13b469387730ee2 0xbe43be83590ede 0x1a3c2db86770b86 0x1aac3bf86290c66)))) (q (q (q (w 0x255c36c86a10c96 0xf1c1dd83cb0dae 0xf1414086830792 0x250c0e9894f0a7e) (w 0x37e143801309e2 0x74c34789570efd 0x20741468afc8503 0xe8c246877f0c66)) (q (w 0x139c2ab89570db2 0xf1c1dd876b0296 0x109c64c81d30792 0xa1e009842d0842) (w 0x255c36c8ae30efd 0xa1c3be898f040e 0xf2c06f87f109de 0xa040e98013078e))) (q (q (w 0x1a4c0e84215842a 0x1fc448f83570efa 0x13c44a1821501be 0x43c26440df83a6) (w 0x43e344850f0a4e 0x1dfc3ff8d270edd 0x10b42e785db0bd2 0x4c2108427078a)) (q (w 0xc1c07184fc83a3 0x109c06f8bb303a2 0x74e009842d0842 0x109c06f88ef1765) (w 0x856009842d0842 0x1dfa140c4f91931 0xa1e27b8773042a 0x183430789b90ffd)))))) (q (q (q (q (q (w 0xa0428f86b88543 0x19dc35082870542 0xf141e5868d05f2 0x1de43b9867d0792) (w 0x10b406f84f70e4e 0xa0600984270842 0x143c29688431a69 0x1a2c5e985ed0d72)) (q (w 0x74c14083c70796 0xf1439387790542 0x109c06f84f70ee6 0x2774009842d0842) (w 0x2f4c2f6877107aa 0xf141e5868b0542 0x1de40e981d1078e 0x108421680df0e4e))) (q (q (w 0x13dc3b98013084e 0x23bc3bf41d18502 0x2ecc27b877303a2 0x10b4213842101be) (w 0x29c42cd41d18026 0xc445d041d3996a 0xa061ea886d0b12 0x127c0e887f10bb6)) (q (w 0x1de410a877f0542 0x108406f8bb3018a 0x4c21683c5084e 0x19ec2f6892683a3) (w 0x8543bf81d10ffe 0x2ecc06283c50796 0x10b4210842701be 0xa6c54c41d18026)))) (q (q (q (w 0x176c3078280842b 0x7460e884fc850f 0xdfc1c386db1251 0x17e2150c52f0a36) (w 0xb262e085b7044a 0x144c1a9c4f51931 0x13d44e38c9886cb 0x179403d877306ca)) (q (w 0x37c5d986050ef2 0x4c2168421084e 0x1df21b2c1d11286 0xb2426a83d9013e) (w 0x24a43bf83eb1952 0x18a41578a770e5e 0x183c321864919fa 0x132432c86850ee2))) (q (q (w 0x1fc469a836f059e 0x143c291810f0a4e 0x1dac1e5848d138e 0xf241e383c50776) (w 0x1de42f2807b0ee6 0x109c06f8bb30c0a 0x250c009842d0842 0x1dcc1a9836503a2)) (q (w 0x37c5d985e500f6 0x4c2168421084e 0x1de435181d11286 0x2ecc0e889430c0a) (w 0x10b4210842701be 0x18c454240df8026 0x1be41c386ba821f 0x19344d941d18e6a))))) (q (q (q (q (w 0x309c1508a88855f 0xa8630786a3133e 0x2eba157c2af0d71 0x278458b88b9009e) (w 0xf5428e8511091a 0x41c08b877a859f 0x4f40a3877a86a7 0xdae089816086cb)) (q (w 0x1dea1bfc52d195d 0x2a921c3c08300fa 0x2dc25e43a78d06 0xeee03f8958816f) (w 0x3321e1c3eb0ead 0x274a1e2c0d508da 0xa2a1e5c1ed11f6 0xcc2213c90b05fe))) (q (q (w 0xcc6112894905fe 0xcba216c50702f5 0x345c0ce432f86fa 0x1d6c2008bb0886f) (w 0xf7621a83dc89c3 0x1f12279c4810b5d 0xf1a27ec67b0aea 0x257a072c04101ca)) (q (w 0x76431e830519be 0x1a5a182c4750d16 0x13c42a243c78c62 0x2b12283c84709ee) (w 0x1516271822b148e 0x278458b807307f5 0x10c22abc48d0bd2 0x30ca218c5ad040e)))) (q (q (q (w 0x169e3098c11051e 0x7d42ca844d0b31 0x123460e8506889b 0x80441b45af9472) (w 0x17a416b86488b63 0x1826516883c8c0b 0x30922d7c5af1089 0x3b43b446cf8cf6)) (q (w 0x21142d785fa81db 0x1a4c1ce8d568b5f 0x17ee18180ee873b 0x13d441c807b106d) (w 0x13bc3c4472789de 0x14fc31989b48ed3 0x13a441d476b8b06 0x10d41ed855d106e))) (q (q (w 0x141c42287890876 0x123441d43db908e 0x21143c4883709d2 0x19244df88470a0e) (w 0x160c1ed8929051e 0x16843198631136a 0x1b645e688411066 0xe5c36b86a90c96)) (q (w 0x139a1edc5791192 0x31ca21ac6750686 0x302c40e44e9883e 0x1dc61e789ec8edf) (w 0x1b4c3bfc45f0825 0x1f4682478788fe 0x106402783fa8f4b 0x115454247c38826))))))) (q (q (q (q (q (q (w 0x231c47583610d72 0x13b441b44558d46 0x15d42f78cc88f8b 0x9c3c388028fdf) (w 0x19343288c2b0fef 0x275c4368b17087e 0x16bc2f288410a72 0x1c9a3ffc9bf107a)) (q (w 0x201641d88018bca 0x24a2405c5e50b5d 0x169c31784890246 0xd3a244c62b0ae2) (w 0x53e3498301029e 0x336429f84891431 0x21044198af7091a 0x2c42244c94f107e))) (q (q (w 0x126422b45a793a2 0x18be166863c88af 0x1bf62ba85ef0df9 0x113e01f844f07c5) (w 0x21261ea860f12e1 0x219e25284a71185 0x1f66588839f0fb1 0x20ae34884031055)) (q (w 0x18f2453c4ad1341 0x34ea358c6b10852 0x2f9a467c68713aa 0x233c2bf48e1828e) (w 0x23a22bfc01305f2 0x37a474c013119e 0x15fc47480e1161e 0x38634382f913f6)))) (q (q (q (w 0x20822bfc44f0b35 0x1ec2474c81f018a 0x21ec41c8897144e 0x17942f4882c91df) (w 0x1c9e39388449203 0x20dc422807b1071 0x221c06288949237 0x24f61ea8992923f)) (q (w 0x251e25085171a6d 0x250a4acc2ff06e9 0x1f8a4afc1090232 0x108c2aa47e38dbe) (w 0x5040c54965883e 0xc9417e80de8317 0x25c6190868703fa 0x25ce19c8d3f0675))) (q (q (w 0x1bc44cf83d31659 0x18dc53b87330396 0xe3c66288c1094a 0x17fc1f883f9118e) (w 0x10e465943d3987a 0x2a120e5c1cb133e 0x6ca1fcc8c70572 0x19e42c841b382d2)) (q (w 0x25de33c8a508b23 0x24ba1b2c14b06c9 0x734072492f8d12 0x25ee13e8c2881cb) (w 0x69a4c0c01313ed 0x5542b441a7839a 0x19161cf86448ad3 0x2e52393c4f90e4d))))) (q (q (q (q (w 0x177c4fe498586aa 0x1d762fe875c932f 0x5e21dac5e30769 0xf5405b4179846e) (w 0x266e6208aa0816f 0xb22095cc410255 0x176415042c98d22 0x26861aa8d5e8543)) (q (w 0x18624e8cc411aa9 0x30f400646198bd2 0x16865c385a0801b 0xb4239fc2370e7d) (w 0xb0405d42d18bd2 0x22d2160c0d5019e 0x179c41749d58ba6 0x5600a80de93bb))) (q (q (w 0xaae4d282ab0cad 0x1a1c69381f318f5 0x38440b49a58aea 0x26224f6c5eb1032) (w 0x27de1c18bfd052e 0x1be40e88531133d 0x1cb43b1841d0d46 0x1d8e062887e83a3)) (q (w 0x9224fdcd3b0695 0xd8419c49fd9712 0x45c190436386c6 0x31400188809403) (w 0x11ec166863a9413 0xffe0a983ff036a 0x2a120d2c43b0349 0xd5c4fb447b88ba)))) (q (q (q (w 0x27de17083ae8c77 0x287e4178003103d 0xac615882b90b59 0x225a2d6c50f0339) (w 0x13d427788890c06 0x289e2f18ce09447 0x762516caeb0831 0x24441334a39880a)) (q (w 0x337a133c1f31916 0x25fc4a484710a8a 0x89433982ff11b6 0x298c2ed88ac9293) (w 0x173c45a89491562 0x22fa4a4c68d0b86 0x292627c8a3b8c06 0x1de2198cce50661))) (q (q (w 0x20ba527c117020e 0x1a44ba4a518bd2 0x11c405a82cd080a 0x3c53f4471948e) (w 0x15d40ec8bd3083e 0x308c2ba847112eb 0x12cc265867b0bda 0x1f7451d868b065a)) (q (w 0x294e52488a311e2 0x2cc42ae84650ec1 0x22ec575848d0982 0x2924451849f10ee) (w 0x127c62c88b514a6 0x22c2529cd49108e 0x228a458c50f0a42 0x228c4588a49138e)))))) (q (q (q (q (q (w 0x1f72458ca531492 0x132c5a8897508e2 0x294c47b832d0966 0x15d42f6868b0d2a) (w 0x28ec4588c230c52 0x22c652488a3116a 0x27be078811313dd 0x22c41078a510655)) (q (w 0x18f4138432b905e 0x22d4115822f196e 0x1de403e869d1a92 0x268c3df8b0515fe) (w 0x127c40a86730602 0xcac42d8a3b0d1a 0x10da458ca491146 0x24c5698779020a))) (q (q (w 0xb9c4d187bf15fe 0x127c458890b069e 0xcac42d8a3b0d1a 0x204a21bca491146) (w 0x672346c011020a 0x4440b080331986 0x1de2409ca491146 0x32943ee468d8d1a)) (q (w 0x22d411783490746 0x124c195885b1a92 0x1a32458ca491146 0x228c3cf84931026) (w 0x286c3df44939492 0x10dc3cf88b10926 0x10de56f8a491146 0x1f72249c3a31361)))) (q (q (q (w 0x1efc29084931456 0x141c48e82f914de 0x10dc52488a31476 0x228a195c32b10b6) (w 0x228a21bca4909ca 0x22d2249ca491436 0xc2c3bc85cf0776 0x22ec54b8a3d0796)) (q (w 0xeee19582e9102a 0x22d44568c3b16a1 0x25242e785db10b6 0x292445188bb0616) (w 0x1f741dc832b1476 0xcac174826d0776 0x31fc23c81ae8777 0xc1423881d901da))) (q (q (w 0x308c2ba867b089a 0x176c45a88ad0d16 0x2a9c18589490b9e 0x12cc26588151176) (w 0xcac51d8a491146 0x1e7c04383ba81db 0xcac07687dd0376 0x10dc1838a491146)) (q (w 0x22d2076c4930f7e 0x28ec07685f11a92 0x11344d240ed8656 0x176c45a88ad0aea) (w 0x247425985c30b9e 0x3b40718a3b0a0e 0x13e413040e38656 0x22fa076c0e31112))))) (q (q (q (q (w 0x38c44482611446 0x6f42b140ed81da 0x6d2182c79f18c6 0x24bc3bc432b92ca) (w 0x584182808300fa 0x38c4448a231146 0x13dc45f43058f7e 0x38c44483050777)) (q (w 0x1e7c631892a860b 0x205428780290f7e 0xbb41ac82fb1146 0x1c1417c885b105e) (w 0x49c07188890cea 0x38c5cf8325001e 0xa6511830501da 0xa463f84a90fb9))) (q (q (w 0xc143df8a231146 0xa607188890776 0xd5c4c480c71205 0x20c03e877881db) (w 0x52409f8778860b 0xf2e27a88a28777 0x18a42678a8b1169 0x1b6446980c3040e)) (q (w 0x19cc60c838d066e 0x29bc1ac866905da 0x46c1308029105e 0x22fc1e585590d12) (w 0x22f4276889709ee 0x266c39740c38d12 0x225c06180288797 0x28b2014c11b09da)))) (q (q (q (w 0x21c58a8c630b76 0xa444485e500de 0x38c44b83bb02c2 0xc840f880291112) (w 0x30c51188a28187 0xeee27888be8187 0x222407188970186 0x128c12e40c38052)) (q (w 0x130c24184378942 0x13bc451852113de 0x41c3df87790092 0x30c0788113022e) (w 0x222407188971176 0x10dc25f40c38052 0x7e447d44378986 0x318c2ae44938642))) (q (q (w 0x10dc0788161060a 0x12400b88bb0906 0x222407188970292 0x13bc45145bb8052) (w 0x38c44b85bb0d1b 0x228a2ddc0291112 0x44c27787bf0a42 0x2224071889702c2)) (q (w 0x2ae464247058052 0xbe44b1477988be 0xfec107879a9027 0x1d843ad87210ea6) (w 0x105c1ea83d70ef2 0x144428e8c630fe6 0x1e7c07188771176 0x204c42d868d06b2))))))))) (q (q (q (q (q (q (q (q (w 0x1c14037830500ba 0x277441783070b76 0x52402480170186 0xa444480e3112e) (w 0xc14248879e87f7 0x105422e825d01ae 0x35e45d806f082e 0x1f7412ec39711bd)) (q (w 0x2eba182c127028a 0x8343b880d708be 0x37446986d9041e 0x38c43b88bb129e) (w 0x58445185ab06b2 0x38c44b83051446 0x277401488890d2a 0x20bc1ac83fb149e))) (q (q (w 0x1aac3b540d78186 0x2cfc36b86d90c96 0x1a1c45188ad15d6 0xd4449f838d09de) (w 0x35c42d814b0d26 0x225c43b83fb149e 0x2774014888901c6 0x38c44b83bb0186)) (q (w 0x200a014c0291112 0xf54261886d087e 0x35e29684368187 0x1074591870d1539) (w 0xc1632a84a10946 0x115209dc2250275 0x11521ddc5610372 0x353c2b088eb0302)))) (q (q (q (w 0x1a542d741818a26 0x20fc1f482c887f7 0x16142e584170ade 0x19243148241048a) (w 0x17742bc848d0c86 0x8dc4d7883b10ea 0x30a120c60f07f6 0x192420580f10c62)) (q (w 0x1bc039824502c2 0x12341ea83b5162e 0x1e24276814b106e 0x211443a8241108e) (w 0x21044d7883b07f6 0x1e1a120c5dd046e 0x30e43680c30c9a 0x52c0b080f10a72))) (q (q (w 0xed458b806f00e6 0x20ec276883707aa 0x17742bc884108a2 0x211c28388450f12) (w 0x21142768788848b 0x21143b4884688ab 0x2104061445d8a0e 0x1a3c22040c387aa)) (q (w 0x83c11e883f0b0e 0x25f419d4441840e 0x161c05b86530a42 0x29dc2ab453987aa) (w 0x1d6c40187531466 0x90c2be840b08be 0x184430980c30a72 0x2cfc26588331082))))) (q (q (q (q (w 0xfa42208073076a 0x20ec58b848d15ba 0x20c41ea824108ba 0x17e44228789048a) (w 0x8dc2838579108e 0x1a6416740c38bba 0x117441d80c31326 0x1e2426588331082)) (q (w 0x211442385dd07aa 0x211c3c487c50a0e 0x32f2061c507108a 0x1774265891b1842) (w 0x30c2d786950c1e 0x916393883a8483 0x13b441b85dd0a3e 0x24f406182411072))) (q (q (w 0x20dc061860f0bba 0x906120883909da 0x1c9a167c4ed0b61 0xb3c41d43b58bba) (w 0x1774259891b076a 0xb3e06185af0d2a 0x273a1dac8c50185 0x161449482431172)) (q (w 0x20cc420864b0d4e 0x90416b82d50bba 0xed4291860f0306 0x7a435a44418186) (w 0x210429384411512 0x30c12082d705aa 0xb3c41b8cbd076a 0x1822120c83d0187)))) (q (q (q (w 0x114c0cb42cf8d46 0x107c214854a876b 0xcc455f84088883 0xcc634885750bde) (w 0x10261fd88051089 0x211c22ec67f1811 0xb1c2ae850f0a3e 0x246c0a580c1091a)) (q (w 0x1f9441b824113da 0x21142048237065a 0xf843e5450787f6 0x19d411787f10232) (w 0xe34505834d0692 0x102434888c7058e 0x21142768789108e 0x141c342857507f6))) (q (q (w 0x143c1dd45398482 0x2104268849d0992 0x211c41c868507c2 0xfec42284ed0f12) (w 0x50c3e382410232 0x102429c81271602 0x2a3c40342418a0e 0x18a466d82ce8777)) (q (w 0xd2428f838d0daa 0x20e4276814b106e 0x205c11286a30776 0x11d431742cf8482) (w 0x27841f482c909ce 0x19cc672848d107a 0x20dc637834912a2 0x211c3c484ed0296)))))) (q (q (q (q (q (w 0xfec4228691059e 0x9141208817044a 0x9061fd88450bca 0x1ae2122c6610d99) (w 0xb3e291855d0872 0x211c1208a79107d 0xfec42284cb0f12 0x10260a583288777)) (q (w 0xfec4228cf3107e 0x9061dd88390482 0xeee396870f037d 0x1aac1c782f506d9) (w 0xbdc15e85c085eb 0x2d544be81010c52 0x19fc03b807307d2 0x15d44238b170826))) (q (q (w 0x143c28f84bb0d1e 0x20c4105855d107e 0x90443a80c3107a 0x40660b848d07f6) (w 0x1dc03989db1005 0x130c58b84c10a3a 0x18140ff885e857b 0x18cc3188929051a)) (q (w 0x211c33f8b5513ce 0x143c28f85110aea 0x82c5e6855d107e 0x20f441888331082) (w 0x123412088170186 0x19fc39f420b8f52 0x82c28f878b108e 0xaf41e683cf0aba)))) (q (q (q (w 0x20dc4208c170202 0x2734061883d1236 0x2114120881710ea 0x30e41d848d07f6) (w 0x2c8c080c6170c09 0x231c167848d0c62 0x1a8c41c8a850302 0x20c4419884109da)) (q (w 0x30c12088171076 0xaf61fd84548417 0x30c15e820b108d 0x16dc5ed85928187) (w 0x18a457b868f0aea 0x1b5432687708417 0x15e433f820b1432 0x253c27688371066))) (q (q (w 0x20ea15ec48d108e 0xf6c418436d938e 0x31b43ff43db8482 0xf6c3e381451076) (w 0x278458b806f009e 0x202c1edc83d137e 0x20ec24684ed106e 0xe54149875c8873)) (q (w 0x122447f81231aba 0x17bc41f845595ee 0x202c28e84390af2 0x30c1b688370a3e) (w 0x211427682411062 0x10e641d848d07f6 0x904418859f08a9 0x115624683fb108a))))) (q (q (q (q (w 0x1d7410582931909 0x19fc2bc848d0c1a 0x20c41ca838f108e 0xff465f44898482) (w 0x18a410585b70c3e 0x1f1c28684891aba 0x211c33f848d072e 0x115441f85750d1e)) (q (w 0x211412088310af2 0x3940cc420b87f6 0xf34453817118c2 0xff401a8413197e) (w 0x18a42db85b907d2 0x14fc15e8a190c3e 0x1fbc2ba86fd0416 0x19fc22a883f0d1e))) (q (q (w 0x144428e88330af2 0x14843d4880b108e 0xdb428788370a3e 0x20ec24684ed0186) (w 0x202c24683db0872 0x30e41d84ed106e 0x1be4591876517f9 0xe3c1ca8465059e)) (q (w 0x179424688c70302 0x20c435188331082 0x211c1fd88450482 0x20ec06188390f12) (w 0x30b2061c3fb108a 0xa9453d40e58252 0xfec400884482e3 0xa4c09840c38186)))) (q (q (q (w 0x101a098c6430c8e 0x11a4206418188e6 0x34c0668449092e 0x312a105c0a700fa) (w 0x28a120c2fd020e 0xb8458680d30892 0x18c406b42a584f2 0x1b4c024887b1122)) (q (w 0x41c08b877b01e2 0x44c3d8811b0d46 0x2ac1c380ce81af 0x2ecc05182eb092a) (w 0x1e3c2a08537057e 0x22a465885d70766 0x35c01486830dbe 0x45c3bd81130ff2))) (q (q (w 0xd941a840a3820e 0x8244fe40cf9a76 0xaf664580c281af 0xb8629b85411765) (w 0x1d8a1a8c5211111 0x14ec510436d8006 0xfee241843687b7 0x101e46989db1645)) (q (w 0x2c4417388fb0365 0xc9408380de8367 0x225c0718888881b 0x231c1678b228873) (w 0xaea224c6a30c76 0xacc31b8213055a 0x2d6415d42ad872a 0xacc31b821308ab))))))) (q (q (q (q (q (q (w 0xdf45be4213872a 0x6c423b81ac88e7 0xbce1798c8e8913 0x2ff224ac13d01bd) (w 0x180c3d74507870a 0x180c44045378f62 0xc040b74539911e 0x2ff414b831a82df)) (q (w 0x7dc50042978706 0x147c29387ae83ef 0x1506504888e8a77 0x22322abc3411115) (w 0x1d1c1cd436d86da 0x11e450145af8e56 0x11ae13c846b0c7a 0x11e64668b670b29))) (q (q (w 0x16c627b84f10e79 0xf8c2ca81fd1929 0x101420f89270c4e 0x16e42db8279045a) (w 0x212a275c57509d6 0x172e28f85bb89ee 0x17762f6857510d5 0x16c663585b110b6)) (q (w 0x2fea304c4f11099 0x42a30bc22f1946 0x189c64a410b95de 0x325c2a2810a8c4f) (w 0x42e2f68575044a 0x10122a2c5b50a89 0x4453f45b58c2e 0x1ac433b84f10962)))) (q (q (q (w 0x107c214862704fa 0x384345824b0c7a 0x15d4138810b09ee 0x19ec2f686cf0dba) (w 0x107c0078a388497 0x13f449382a303fe 0x15d433d868b1372 0xd0c0b044b18bda)) (q (w 0x189c13c8a470b7a 0x1a2c1ef80430072 0x15d413880e10cf6 0x42c36786dd0bda) (w 0x107c115863c8073 0x12c401c8a7f10e2 0x42c27b801301c2 0x1b3c36e857504e2))) (q (q (w 0xe6125867b0bda 0x16f40ec84750869 0x42c12580390a8a 0x17b42ba868b04e2) (w 0x152c0ce40398b62 0x113c20f84290b92 0x18bc2da81d88087 0x17b42ba868b0086)) (q (w 0x10e36786e10dba 0x34a420284410339 0x10c2dc85b7045e 0x222c2278a430f66) (w 0x13dc27882390962 0x30c2f685750d16 0x23e437086dd01c2 0x13e445140438d9e))))) (q (q (q (q (w 0x92e062888a8457 0x42c01c80430b61 0x138c57740398b62 0xd2c1a4867312fe) (w 0x10e2f882250d16 0x31bc085c15d0275 0xb34523897f0ce6 0x42a021c0430be2)) (q (w 0x8940218ac50be2 0x183c15740438be2 0xe442885bb0217 0x10c427885b0b96) (w 0x24a2021c4f912ee 0x804071413b93e2 0x31ac01c8851018a 0x289a138c5bb0c12))) (q (q (w 0x3143d842af80f2 0x56411c43438f5e 0x194426043df818a 0x11943ab44359502) (w 0x157439985230a26 0x110624686a313e2 0x10e211cc4f70471 0x9c41ef84f109ee)) (q (w 0x8e2258c0390086 0x12c613884b10402 0x2dc271c50f1961 0x277c44b86790dba) (w 0x4c25885b303ba 0x8e2258c4f10bd2 0x22341ef88ad140e 0x9c402180390962)))) (q (q (q (w 0x13dc474423989e2 0x13dc100881e87bf 0x8e441283df105e 0x8e627880430072) (w 0x19f447087ad0819 0x8e406183df85f2 0x277c411423984e2 0xf7e1ef80c31132)) (q (w 0x228c06284f11115 0x13dc43e43df87be 0x10c13883df0963 0xe611c84f90072) (w 0x10d2021c42d032d 0x1524641423987aa 0x15469142718a7a 0x107c23881d880ab))) (q (q (w 0x38a1efc44d14fe 0x2e3221ac0c51862 0xfcc26a44fd8c1e 0xf7c6114545826a) (w 0x17c4345867b0aea 0x152e1b78d0087bf 0x148c54286330c62 0x30f4246855d0a26)) (q (w 0x21fc2d8c60f0d46 0x21f4061888307be 0x16ce4bb888909f2 0x16cc2dac8c90f99) (w 0x16ce01c89771112 0x88416f8c550ee5 0x44c37a892d023a 0x17c427885b30cfa)))))) (q (q (q (q (q (w 0x21f44bb8344823b 0x47627b811d09f2 0xd1608e8c050071 0x1f3c1ef82011119) (w 0x10e42ac80391192 0x10e41a284b312ee 0xd1608e84b312ee 0x2a9a1efc4f91115)) (q (w 0x23242ed87d10616 0x4740098ba3113a 0x1faa2d9c4f90072 0x107c3e881d908e2) (w 0x15d42268a7f1192 0x1a2c27c85b30cf6 0x12cc4bb84390072 0x17c41a283df023a))) (q (q (w 0x19e2ed8066823b 0xce419b80530019 0x12dc140400d85de 0x176c30784fd1092) (w 0x476278811c8503 0x42c287852d10ad 0x474411857913be 0x232423887d0868b)) (q (w 0x15d42f684eb12ea 0x1a2c1a288990cf6 0x1acc08e8039065a 0xd1627c84f10966) (w 0x2c598876d086d 0xf7e61e8c530386 0xd161a284f90961 0x13e4278824b10f9)))) (q (q (q (w 0xd14115824b89ee 0x30f41c1832e8457 0x143c421853a865f 0x1b7468b8cb0868b) (w 0x13dc44487f50cf2 0x7740db444d8456 0x2edc061879312ba 0x189433786af14de)) (q (w 0xee41698cb10a92 0x8e20dbc88d0ff2 0x148403344b181fa 0x6dc1a184b10186) (w 0x23a4367888d0bd2 0x10e433c86dd018a 0x47401c844d0966 0x1f3a0dbc4f10456))) (q (q (w 0x308c4ba88c908e2 0x22341a1c5750bda 0xcb4345867d0402 0x47435985590072) (w 0x8ac27b84f110f6 0x1a2c33d8342889b 0x13c43598559065a 0xe408e822b09ee)) (q (w 0xd0c4ef888c8687 0x208443d844d0186 0xd0e27b84f1023a 0x13dc08e83450ab9) (w 0xd1611581b7091a 0x2c241c1837d0881 0x8ac61e8883103e 0x6dc01c811d12ba))))) (q (q (q (q (w 0x13dc1a1822b0402 0xe61a280c3036e 0x8ac01c8a0710fd 0x8ac2ee81b709ee) (w 0x3fc1974039836e 0x312c061411d81ee 0x8ae1ea881e836f 0x5600f801b0029)) (q (w 0x3324134856f1631 0x2adc548401b844e 0x7e2ed83d51092 0xd0e2de84710b71) (w 0xd1629e85490029 0x24a2220c4c51005 0x2904071444d8942 0x352460f4471818a))) (q (q (w 0x2d42258c039104e 0x2c3c06144eb8c56 0x16ce3018a9289fb 0x13bc41145b7903e) (w 0x12c42d9882c8b77 0x172632d87a28b67 0x68423d89471251 0x157416782990732)) (q (w 0x267c46386bd0ac2 0x6863a6851f0d46 0x1f2a1ccca6b0185 0xf3425c881f0d02) (w 0x14d225cc0f1093a 0x13942ae84ff0312 0x15720c4c8291036 0x184431f8189096e)))) (q (q (q (w 0x30c18a84b90b06 0x195c2288b971046 0x1b5c5b88367105e 0x18c40ca86ab03d2) (w 0xbc440c831303aa 0x14444da8b2303d2 0x18cc318863f0aba 0x20a440d86d70da6)) (q (w 0x184c30881950bb2 0x1daa0c4c4b1105a 0x23b435586a90da2 0x193c40d83130b02) (w 0x20b40ca85d90312 0x2e0c32341e98962 0x7a43a083678c66 0x268c35586131052))) (q (q (w 0x20b42ec81890c9a 0x23a42dd848d0962 0x20820c4c82f0966 0x207c50f81e989da) (w 0x183c258882d0312 0x207c03d88208313 0x209c01c882c8973 0x1606258882c89ff)) (q (w 0x30a089c1130185 0x196c51b42fd85fa 0x18cc5c086468b97 0x22ec00188828bbb) (w 0x155c3f1808c8bdb 0xf943e687f50996 0x132c34a823b0006 0x2c92046c07b0006)))))))) (q (q (q (q (q (q (w 0x17bc555423b8b9a 0x74424681008be3 0x121c20c41d19252 0x36c2694609834a) (w 0x1bac15888670556 0x343c237840f0822 0x2e0413185dd0c32 0x1a8c2f582730c66)) (q (w 0x30f403b807308ca 0x95c27a889c81b7 0xbca139c5eb1106 0x1ad439a88630386) (w 0x121c297862b0c0a 0x74437581a51a1e 0x2ff44cf82730c32 0x1a8c2f580db0df2))) (q (q (w 0x30f403b807308ca 0x27c3a4839a81b7 0x40439782770256 0x231c1fc84d1081e) (w 0x36c20d84a5099e 0xaea06dcc3d00ee 0x7ac06141a58566 0x7ae53780c283a3)) (q (w 0x30a139c3230185 0x46c0614277864a 0xac619080c28237 0x30a092c3070249) (w 0x45c0614107820e 0xaee33e80c2822f 0x30a179c6830185 0x1a1c06143218d12)))) (q (q (q (w 0xc7e18f80c28647 0x30a0f8c1f10185 0xc7406142f985f2 0xbee17d80c2863b) (w 0x30a0f9c1f30185 0x7f406141f983f2 0x7fe18381fe83fb 0x812101c3070405)) (q (w 0x23dc0614205860e 0xe6e4ad80c2864b 0x3aa207c9c50185 0x2ad406140eb860e) (w 0x134e53680c28837 0x30a297c9c90185 0x2c6c06146179356 0x189e5d480c28c4b))) (q (q (w 0x30a31bc9670185 0x2c4c0614679927e 0x19f661f80c28cf7 0x30a341cb390185) (w 0x724061468798ee 0x1a2663380c28393 0x30a130c2610185 0x2a1c061468b995e)) (q (w 0xb1616280c28d33 0x30a353cc910185 0x210c06146b1913e 0x1b3e40780c28d6b) (w 0x30a368ccc70185 0x175c06146d39a62 0x1b565f580c28baf 0x30a07ac0f50185))))) (q (q (q (q (w 0x118c06146fd95e6 0x1c1654d80c288c7 0x30a090c1210185 0x1bd4061470d9302) (w 0x1c3e55580c28deb 0x30a390ca690185 0x31440614727958e 0x1d1e5ee80c28e5b)) (q (w 0x30a0d3c1a70185 0x1c0406147498eb2 0x1d6644980c28e03 0x30a1b5c36b0185) (w 0x24bc06143a7874e 0x1d9646780c28ec7 0x30a3b4c7e30185 0xc1c477476b934a))) (q (q (w 0x1db64b880c2860f 0x30a070c0e10185 0x99c06147799026 0xa601480c284cf) (w 0x30a3c4ca010185 0x28c061437f86fe 0xd4e1a980c28147 0x30a249c4930185)) (q (w 0x103406141f783ee 0x33e06780c2881b 0x30a120c2410185 0x7c061406780ce) (w 0x30e2f880c2803f 0x22022f8c36502c1 0x1f323c5c8870072 0x22523c7c87b07ca)))) (q (q (q (w 0xbbc51245f38be6 0x1e8e16d82508f37 0x3f41cc47a98bce 0xd5c2eb47ad81e2) (w 0x1241a945d7935e 0x22443d684370732 0x143c43d86df0ff2 0xb8422c85430a6e)) (q (w 0x179416a8bec86a7 0x24a438f821103ce 0x10dc1ea83cf0eae 0x130c01788611122) (w 0xa541bd84bf0942 0xd4c07e89bb0f36 0x150c170853708b2 0x21ec39e85d70a1e))) (q (q (w 0xec43f3421188a2 0x192c46985d90b42 0x1b6431986310dae 0x1b7c1798cb085c3) (w 0x3f43c2853686a7 0x160c328886d01e2 0x21ec1b685df07aa 0x1b2c30687f906a6)) (q (w 0x32c21a9c2110dbe 0x1b7c3fc83530cfe 0x231444642118422 0x1b4c00f888c86a7) (w 0xe66108843910f6 0x1b6c2a543b1935e 0x1a8c3078c2714ca 0x22442b9c5730a87)))))) (q (q (q (q (w 0x84421c887b10c2 0x235c2f845d78bb2 0x19445708537020a 0xd243bd82070b52) (w 0x18ac66c838d126a 0x10e41b2833f111e 0x22342f289af0422 0xcfe43d83b10bae)) (q (w 0x223a2f8c3911251 0x7d41a386cb95ca 0x10e44d7833f010a 0xec42eb888d0422) (w 0x7c33e888c867f 0x21341ab83478146 0x10e443d89af067e 0xd1c21c433f8422))) (q (q (w 0x238a1a3c87b0422 0x15ac3e043b1872e 0x1f3c4b082e30222 0xe341cb83b3075e) (w 0x19f63fc812711c6 0x24440b485670361 0x1f3c5478aa7075e 0xc1c3fc867d0872)) (q (w 0xcfc1a3821105de 0x10e442688c9109a 0x17642b943078422 0x1ad40a0876c868f) (w 0x94403780a306d6 0x2c8c37c86bb052a 0xebc16985e7021e 0x208419f88611122)))) (q (q (q (w 0x145c28786a3060e 0xe3c1ca838d0a52 0x14dc42683970f9e 0x21ec10884390a5a) (w 0x18ec613869686d7 0x22441ca838f06d6 0x10e4351884d10c2 0x10e4463887b0422)) (q (w 0x1a0c344436b8422 0x7540a089f28ae7 0xebc158876d05a6 0xc1c41085e70146) (w 0x1f3c1c688c5111a 0x84421c836b072e 0xcea33ec84d067e 0xbbc08e81390096))) (q (q (w 0x128c03985328097 0x1af402584bf1206 0x10ac20b404b8d46 0xc4425f830508f6) (w 0x240c08e824c860b 0x1cbc33e804b060a 0x22441cb8395071e 0x1af414c884d10c2)) (w 0xc1c41085e70d46 0x21ec1b5899f0c2a 0x231c1088439067e 0x25c2110872)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139102516093015),(2,9683563503006389360226722564636575695824484450308),(3,88859811269310238687559699),(4,222108194734179),(5,218259904036963),(6,212951378718400715111855800341),(9,163),(10,14631420108),(13,4706091021331335800389771000062020),(14,968374537145335967),(15,68726255427636),(16,549710363957796167558068674705),(20,16912449588),(24,4464530930843183751197),(26,1040433780048076967),(28,2040039),(33,66800014434158744576344204),(35,59243416400319521383055493),(37,8301998720050002862166),(40,136354877866071),(42,25692293347692855668432917),(51,55531511914548),(56,57179302404103),(61,66527433515093),(69,1040432130109464721),(70,9335092899338389217335),(71,36573585072011042504319005),(79,14647106643980540108804),(81,1013427573902458932),(82,1884323),(90,74357461319992923332534415),(91,468429892758446116),(92,74357129229057799958372487),(96,1040432130780577942),(97,1040457422232428596),(98,16979255381),(99,262463237855265752723526688774),(100,752135226389880885),(103,74355690189338877148971060),(107,31434137593042084462665764),(108,3099179117818564100100),(109,37783396366882350383308809),(110,34088619008038),(111,9798992004),(112,127008962437172),(113,138546787311701),(114,17614096571489056502070135954432229382),(115,2454379554104405642466611991560198),(117,100067571884085),(118,2454434025279486026121456887504902),(122,9335043386134324478004),(128,68724845813801),(131,10000425012),(133,68726255485013),(134,990909026681462931),(135,1024079),(137,10537312308),(139,10000310324),(141,14295408692),(143,990909026547146885),(144,139102516387892),(145,7382458423),(146,7822122130718134927413),(149,218258896838660),(152,272378849014286535341637959696),(155,67707926365043374379090056),(156,14647097636781151133702),(157,302089409440617830573041729580),(166,959367336615452819),(167,118209782268051),(168,855784545655709831),(172,1139536064345866327),(177,3726512549656988655657),(178,36874525164759746403885085),(181,8389304397),(183,66196437080656958865965203),(184,130302598029444),(185,9224227823600260079763),(188,4612231009511663902761),(191,495455339618607121),(192,15436669071),(193,68726725288027),(195,9482639868267144069262),(196,6198596956657707032616),(197,87421107708039),(199,73753182891143741054197893),(200,26297235764745951147769860),(202,11274756136),(208,4612163453319907917855),(210,272365549059270748956002738214),(211,9445872497402972512308),(217,67101913865684573723173006),(219,136901144248372),(224,9076843046387410387110),(225,224307217989731),(226,463901001746030623),(227,9076838540037124833342),(228,81922609545268),(229,68726456688710),(231,7822306793146197016708),(232,95119098552372),(233,604183958513357732669514031252),(236,9076843046387410649286),(241,3984965149814423920645),(243,10773348923201055662084),(244,117109263351848),(245,134152365252660),(248,92919806599220),(249,125905424130100),(251,11610923060),(252,125905692565556),(254,125905155432500),(255,774711505958502453),(256,68726255525973),(257,1026913085091250229),(258,1026915284114505781),(261,8264934065977940910215),(264,9335065928875163721814),(265,463901551636135983),(266,9003042556542897758381),(267,5963300801718105682453764661116934),(268,74962403890190398388502692),(269,5963285945831437142467741565132836),(271,792729753027379335),(277,954855486757838888),(280,819750800968704134),(281,1035923583082487942),(282,1035927981732978822),(284,454910295165706260),(285,100613434957911),(288,16711311412),(290,1139548160517701811),(291,309517956628949234728290336797),(293,16980582496),(297,68912756696696125531791401),(299,7181500513),(300,468429893160902701),(302,30790016819222),(304,123159597883444),(305,8187789359),(307,8560320667435773739060),(311,123159665344633),(312,9335047913376740253780),(313,134152365310004),(314,262474118076966323544475885574),(315,134152365178932),(317,17181393061),(319,544965795038674966),(320,563005484463325237),(322,123159664599125),(323,563005484463439925),(324,118211661455526),(325,102266259734690),(331,562980743304028180),(336,4612231012263194542109),(338,57732664949665607428669572),(341,2474706541639984282934696663859250),(342,3837386668883222872111),(343,3726494533608741871633),(344,11007066164),(345,252231819058339855),(347,1153025970695061649),(349,16712114228),(350,125906632122420),(352,62871743390167550533894278),(353,67074370428967),(354,1107986125392363572),(355,16845824150),(356,74962182506742967994728631),(359,68727664812109),(360,614092012409910543210219118609),(364,544988884917198877),(368,20106723621755931557566929076213948447),(377,16980549684),(378,32989308706842),(380,12282388532),(381,12550823988),(382,12013690932),(389,9482387620504831451221),(390,968374537145360519),(398,98417364869172),(399,134701248585780),(400,16443416628),(401,16443547700),(402,134698496884788),(403,3394583748519991353364),(404,100615381123175),(405,67707742028225169358766222),(407,2535563662182935433296210846433284),(408,1040457422366761129),(409,8486511180838305857632),(414,11879112721),(415,8301998720045908934713),(416,1139533859148005463),(417,609136625549358442471765622943),(418,139103053660317),(419,37783396452460090964328501),(420,104465886920854),(424,9298113844446847803421),(425,1026938371174006870),(430,56631627276329),(433,274752016621166614),(434,100615448461398),(435,6979977263),(438,1139536064412590180),(439,68727664451629),(442,105015844151461),(447,4612231009513341616157),(451,963850594338021462),(452,74357461301979076927676551),(460,557137703032014245266964791348),(461,1044930232648269876),(462,968376736504135830),(467,139105066450996),(468,274854728576330451827911147564),(472,544965795038617622),(474,995408228128080020),(475,8560329629548675391510),(477,2150158270771006118228082599100432),(478,6862963503626974257287),(479,262470492369517728868474404903),(481,122407650351096630683951170),(482,932341889620869256),(483,2535576055185145854442073225543724),(484,950348591616016516),(485,32039744214490568699592708),(489,37783027508572517164310572),(493,986405427054092436),(494,11953940565911451246596),(495,170161456337592939680122175484355519356934),(497,116561924366468),(498,5838921759),(499,125358554259588),(508,1024047),(509,3911146643373519175686),(511,569519521387300352600518541447),(512,2535563671855190644012429787316228),(514,117661570228358),(515,32039855007561495792246828),(516,118209781760103),(517,60479649480745),(518,1098976174606942260),(519,134152700854324),(525,9195003956),(526,15053020595190753755202),(528,923326993851793540),(530,806235046767140884),(531,9076622338665963864214),(533,8389255239),(534,995397782834733202),(535,468418345805676589),(536,55312968428840852659036230),(538,53332153114644),(539,3911124121526621863942),(540,138552828133500),(542,2109620692289712716714784967737380),(544,32040260844942165752725508),(548,2535600813986079158524756628004917),(549,9150346227178059522133),(550,2150145892881844370974055009206316),(551,14228693133),(552,16980385975),(554,33247747687899261145759758),(555,71334888489512774304661644),(558,1139548160047939757),(560,495443793135919174),(561,6235729167475174178868),(562,712783),(563,74357461319990176701071526),(565,1076457079575912593),(567,563010433339228201),(568,47834460299284),(569,68725651234869),(572,604184865318429917035959107732),(573,8389271631),(577,6510313551),(580,932349587141902486),(581,563007134804246533),(585,8449469062358915776564),(586,100615448477828),(588,15034097808),(589,1071984270166769830),(596,6509813789),(600,16711483432),(604,7896161319035788394536),(610,6778675277),(611,4543789646985258791548028705710216),(617,74962403651456733023240244),(621,1103486374861070493),(622,118208171507848),(624,539028040540329225041730897541738329587716),(625,1153060609203650653),(626,794656),(628,123160269267102),(629,6912663583),(633,307041169819187842249151496220),(638,134152365056052),(639,92367030632488),(640,262473513614020486333089488900),(643,68726724927517),(644,1004404982089474194),(645,9150575938799018229880),(646,1139531116677685405),(663,15235055668),(665,2150098843603716500108249126813702),(666,2515281262251981731506388558430236),(667,963886878959804444),(668,1035945576267456614),(669,954848891298914397),(671,647230),(672,1139537163924217958),(673,309517050192942534026206920757),(674,5838921735),(677,20771662155538044358540889757403488302),(683,1139533865389334624),(692,118209782366367),(697,1153042461423206452),(699,1139544861982818366),(701,9335178526562496782484),(703,73753182891143744275644557),(704,11275272232),(711,68725315878991),(712,139104664338552),(715,1062977070777794724),(718,1182075619436198885535255141489211091575685124),(720,3837377667181995917343),(721,16979877940),(723,66497450955877259135819916),(725,138555109933119),(726,86321596039261),(727,32038858770779428822024222),(728,563008234316374069),(729,123706333110312),(730,954849990810435639),(731,1013426475666186280),(733,118208775061544),(735,4464566959640202780692),(739,4464575992129231691817),(740,1130524467044843668),(741,1130533264211607716),(746,4464575966839121977352),(747,68009973514616087000039477),(750,67077189271599),(758,558512881428783188),(760,2150158270771006118244576347389983),(761,9150548930946357198933),(765,7748474768760792842387),(769,8120885333),(770,59378996977705),(771,123709420404822),(772,563017030610558984),(773,1139544861982818414),(779,1099003665954701364),(780,119687567256958766567342121),(781,307042076661112988414421516332),(782,13429788191944442740780),(786,3837377681477190844468),(787,968378385771446324),(790,6913015887),(791,16040706239),(795,139100503048244),(797,563016477566214189),(798,16040706222),(802,1139513522008613011),(828,134152700723252),(829,8412706181899091083316),(833,140747891441716),(835,139102516600884),(836,120956816408628),(837,544991086423744564),(838,138552894521440),(843,2535563671855448907461402672087084),(844,16577232948),(845,118209782268063),(847,136354743648361),(851,4612231009514147192884),(854,1139544861982810269),(856,139100503121972),(858,1026941672595103796),(865,843867),(866,60480119504959),(868,614092617020655560278764544071),(869,126458199515222),(871,5460799262298680819764),(872,125906028044340),(874,1139534411655708724),(882,1751936540138848260),(883,73753035317191154599231637),(884,1769950938648330244),(885,1787965337157812228),(886,9003056068993060470893),(887,1751958533056086060),(888,1823994134176776196),(889,1842008532686258180),(890,1098973977932628020),(891,428359293447726618612752400430),(892,37782953658532082238308398),(893,8117486221324723634320),(894,16577101876),(896,73752407920695726178484276),(897,100616656552071),(898,11007139892),(900,3252503),(901,8187666463),(902,1139537714687057972),(903,1044961021859799092),(905,4611938249146934599721),(906,3318049),(907,3350817),(909,3219749),(910,3252517),(912,16577175604),(914,3252519),(915,139098758209588),(916,3350823),(917,1769972931565568044),(918,1139536062601035828),(919,1783483730447679532),(920,1010196854899879905402200621122),(921,1819512527466643500),(922,1842030525603495980),(925,954842291477291049),(926,1139528367697477686),(927,74962403858596472123891729),(928,37480611392548597035008028),(929,3350845),(930,4095668132254281383994),(931,14295646260),(932,614087778955923642150309396532),(933,92919404068999),(934,483359),(936,247613398103503846055725809668),(937,3252551),(938,1472713363241877508),(939,14942340130748496445506),(940,14295523380),(941,14610298737421724516418),(942,37480722248663321169739820),(943,13429788191944442880044),(944,123314344747336099095494722),(945,14295392308),(946,1031429330310545460),(948,1139534411655798836),(949,70126220964851420188672052),(950,125904014590004),(951,1040435979809374353),(952,53332018872397),(953,954843394345042004),(954,1067478470777610388),(956,968374536339898420),(957,963850593599782998),(958,819735405523927094),(959,499956738612125764),(963,549496335654051908),(964,11006943284),(965,116556286443604),(967,963886879093719095),(973,3136216739298283003933),(977,3837174991453123911688),(978,936836143399403655),(980,4464364289959248666632),(989,1153038065121001502),(993,98531291680774055686422596),(1004,53500944979185885357678734),(1007,3726494533608875917317),(1014,1008886589873487968),(1017,468427692124217361),(1019,166075409437972905145574040372159472279558),(1021,604181237950323944080945053766),(1025,32039670540121858879045636),(1028,11327819770381442509541805058016730126481459658758),(1030,562982392772861988),(1038,1040435979809554582),(1045,8560329705974398378119),(1050,4563738641),(1067,68917036850263168278495260),(1073,3984965149812410720297),(1076,17613609731753707957505723450309787652),(1078,55531042127892),(1079,1117012568181407864),(1084,1116993323036344440),(1090,743126927422144532),(1107,76473634987712128990503090),(1116,59380607868999),(1120,6912925778),(1121,2150158270770784766324540019195910),(1122,8389435484),(1123,1024062),(1124,8389058591),(1125,5839167510),(1128,68726255427620),(1129,679998),(1130,562996686424023069),(1132,131401304367238),(1133,1071984270166614182),(1134,8188125246),(1136,127005875388551),(1137,544969643463712790),(1138,544983387359059999),(1139,50583374045204),(1141,8389361724),(1144,47834460512287),(1145,7382687766),(1146,31434691058417988664606756),(1149,105014904504479),(1150,105015575683230),(1152,16644374633),(1153,544965795038658580),(1154,495453140528062471),(1155,5132068668962635871980456785469597),(1156,50583239565331),(1157,1107986125593870486),(1158,6510313489),(1159,81919253839900),(1160,102266461036706),(1161,8412724196295184293984),(1162,990904629574475930),(1163,1139548161054572653),(1164,1139548161053663325),(1167,1139547059529613432),(1168,1116974629257904180),(1169,125355600846953),(1170,139104663568468),(1172,262470492037476332793191841836),(1176,1107986125593690175),(1177,14832083004),(1179,86321730314376),(1180,3837174991453258162181),(1181,3837377661683833667589),(1182,486445941139406933),(1184,56630687752233),(1185,1116972980930379896),(1186,68726255427613),(1189,68725986533393),(1190,1008893737839919200),(1191,745534),(1192,116010759012502),(1193,9335052421375286984858),(1194,3136252770294392332308),(1195,843838),(1196,860288146155643045),(1199,1117009815576559736),(1200,83021986971678),(1204,999899734335545494),(1205,68725986730013),(1206,1433767),(1207,1040432130377834583),(1209,727939572774486836410090438662),(1212,8389509182),(1213,95117487751301),(1217,37480611392548597034950684),(1218,30240126918697),(1219,9002970490152766570589),(1220,270246767659229220),(1221,9445849951366483476510),(1222,9335097462319832735908),(1223,279253966913970214),(1224,563009333559263261),(1226,1026943868463816800),(1227,544991085953859592),(1228,31435797804513967284232230),(1230,270246767659229204),(1232,17614035657403322253988199937570127876),(1233,436895898602479645),(1235,454917442998018089),(1236,711654512695975969),(1238,5839167558),(1239,15100870713),(1241,55531511914578),(1242,32946955232168386186657838),(1243,130306959974522),(1245,3394583746320766631956),(1246,549700692219197857197899096214),(1248,1026920776303419446),(1249,57179973738535),(1251,794716),(1253,563003834994483255),(1256,477437091677126660),(1257,12752068753),(1258,1135033558257049705),(1259,55531511914516),(1260,57181114777668),(1261,680015),(1263,563005484463202345),(1264,55531042111558),(1265,3136252768095167610900),(1266,544968543952085012),(1267,120956816334981),(1268,9335097462319832473764),(1269,507955),(1274,59380607852592),(1275,12752117905),(1276,6715317457704702353462),(1277,9076622340864987152546),(1279,8560320698775009263749),(1281,7674638263315883761806),(1282,4612100382582213353492),(1283,8389402709),(1286,63475173286816934754680979),(1287,31434395851961616512131080),(1288,67707446749697457930748040),(1289,963886876879233110),(1290,47832514355231),(1291,53332018454557),(1292,2515291169097210980392989583048770),(1294,8265069183311872639112),(1295,6198664521646495924264),(1299,3726494533608741871624),(1300,4464494902046164852741),(1301,53332488216605),(1303,9076897086833086128283),(1304,10067542025),(1306,113260906021007),(1311,37480611401557445557133340),(1313,562997787881807901),(1314,113260906135695),(1317,57181517307945),(1318,1116980128896811128),(1323,999527),(1324,562996688168656916),(1326,1139544860908175469),(1327,468429892288282644),(1328,9076838540037728886919),(1330,68726725238869),(1331,1108003718115508390),(1337,743180260514889861),(1339,33551491928950896100589612),(1340,824227459406553175),(1342,68725986549789),(1343,623995532835148849703758168196),(1345,463926292661051433),(1346,1024110),(1350,9076838516395477221463),(1351,1564797),(1352,563007134804508708),(1355,140748361293969),(1358,688320656035441644330211852306),(1359,57179168186376),(1363,140748831080607),(1364,2066274051777483743252),(1367,563007134804705316),(1372,1134986279256465449),(1373,1116979577396068407),(1374,1116992773750235256),(1376,140749032407199),(1381,12282282143),(1382,126458065182804),(1384,66527701630993),(1385,792725353370058887),(1386,901211),(1387,1026899886588960809),(1388,14429905059),(1389,614084758006465189480156528760),(1394,1024103),(1396,136354542321748),(1397,1135032458745126981),(1398,125355601207437),(1400,1022438075987951764),(1402,6912925734),(1404,60480388137057),(1405,1026937271394050132),(1407,86321730297989),(1409,3726512549656854413353),(1410,140749770604689),(1412,4612140914978859687977),(1413,64986515114354796263473287),(1414,860283745827127432),(1416,102266460979345),(1419,57181114761224),(1422,126457663250599),(1425,262470492037476332793527459884),(1426,100612294107223),(1427,9335151505514958315693),(1429,15906668685),(1431,136354475966551),(1432,15089819494550180372486),(1433,1116994974048518160),(1435,50583642480660),(1437,1107986125593763990),(1438,136354743525417),(1439,53332421550148),(1440,5054876281347210813476),(1443,1044962120431427623),(1444,1026918033095172228),(1447,3837386691973973729321),(1448,7382425631),(1449,9150589481488032718968),(1451,7674638254518985359493),(1453,14295171158),(1454,3209985700644520271879),(1455,11812184174),(1456,1116979029250982008),(1457,6494033123002691993736),(1458,12282364063),(1460,7181500496),(1461,252559716987521837668862312452),(1463,16912310332),(1464,8389435452),(1465,1135032464650698812),(1466,1040432130780553366),(1467,138555109933232),(1469,15302434957),(1472,8187682863),(1474,3984965149810598518789),(1480,3837377684772437008389),(1484,468429892825489444),(1485,107),(1486,53331011903495),(1491,47834258989063),(1493,7382483003),(1498,6161680925769314107400),(1500,9335169515514481582200),(1501,76473561164703735578198178),(1502,31435871591491361164263432),(1505,563007134804607024),(1508,9297978721614351212598),(1510,483383),(1511,1153038058476781584),(1514,990904628500660369),(1515,6493970066010503446663),(1516,1008885487810977801),(1519,981886983952621719),(1521,450660955346230907172350394502),(1522,563006585048571945),(1524,1067410293070250052),(1526,3837174995301750325255),(1528,68725986992160),(1529,17181368479),(1530,100616455241853),(1531,486445940870610961),(1532,6198763614035793461288),(1534,8389492796),(1535,96768567296159),(1536,53332488224785),(1537,53332488200209),(1538,563003285574426679),(1539,7674638263315883761800),(1540,9335178535359664062637),(1542,9335178535359059730605),(1543,6509797393),(1544,66527702081584),(1545,120956950651027),(1546,6509813777),(1547,6510256157),(1549,463904850171043881),(1550,68725986992208),(1552,59380608016432),(1555,999503),(1557,468429893161099300),(1559,6087988553658181394524),(1564,68726054076466),(1566,67),(1569,9076870068535266394247),(1570,1139548160517644445),(1571,9335178535359664062669),(1577,549493036112338997),(1578,1044931881915957383),(1579,74357129229057803783684231),(1580,47834259185671),(1581,4612230984222426505236),(1582,68725987041360),(1583,92918800089223),(1586,17181253777),(1588,1107986124788383891),(1590,10067443733),(1591,1040432131183288470),(1596,1139548161054703709),(1598,2150158272886700134584118252052486),(1600,391843957598109718),(1602,60480119644208),(1603,8486204891529061244949),(1604,16040706225),(1612,1008926177124515936),(1613,8412417914134711410709),(1614,1783520567308533806),(1615,14905446627756126617644),(1619,53331011903505),(1622,454893802491289620),(1624,1153060609204125858),(1626,1067474069576982676),(1627,609136323133350497794323972231),(1628,116010960257179),(1629,127005875388591),(1632,6530615807243505139720),(1633,14831853648),(1634,5838921747),(1638,124807321936022),(1639,59380607615023),(1641,9076870067985173766183),(1642,61661563187457257821569156),(1644,8389451838),(1646,1026906485068472348),(1649,86321730224261),(1651,25691887528330433782775813),(1652,436895898468065297),(1653,981897982156128310),(1655,2535563669437486587768802113921030),(1660,11953940570859454898180),(1661,118210252169382),(1662,68726724976693),(1668,60480119504941),(1670,262474118076930293647676858374),(1672,265743167897501716),(1673,1441917),(1674,48851238468251133071118254148711137285),(1675,1810529),(1676,32040297805993102333558828),(1677,139104060448925),(1678,468430992873914404),(1679,554003234286264358),(1680,6980165670),(1684,1008892638194090080),(1685,6420241645857945133211),(1686,66497340275412816878534801),(1687,8191286718314182787217),(1689,57181517570103),(1692,57179973722149),(1693,105015642783906),(1694,468430991464464431),(1699,1139534412125585567),(1700,843863),(1708,270248416993779732),(1709,1040432130377310230),(1710,66527836340304),(1712,6107619350),(1713,3099179116718851145732),(1714,1008923424519667808),(1718,2150150839503255027810997251645458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47607f8ce70635 0x197410386c90b2d 0x7543068647082e 0x124439f824f079a) (w 0x1e454f87a915a2 0x8dc2f2869505b6 0x93c66984168533 0x11e0888046860b)) (q (w 0x11c1b289370ef5 0x15d42cd866111c2 0x11c1e68cee808f 0xc1403780731006) (w 0x18ac31f888f0aea 0x183443088910c52 0x33ba023c1db03aa 0xc1603984111006))) (q (q (w 0xd941c38b1116ad 0xd2c1a4830105fe 0x11f4182824f040e 0x11c4bc8647071a) (w 0x21843fc889103b6 0x11e2f2810f02d6 0x1774323862b04e9 0x9440268077060a)) (q (w 0x136351880d0492 0x11c5328ccf0a95 0xdbc196810f009a 0x223414c87930d46) (w 0x21840b585e50a86 0x309c2a540479122 0x2d7a182c6a314ca 0xb4c5c083050c82)))) (q (q (q (w 0x5ac182c8611122 0x1bb460843078d46 0x1a440ea888f0bee 0x11c02686590cca) (w 0x14dc4468307021e 0x1a5446a854306de 0x12c19688611122 0x21ec19f816b0bca)) (q (w 0x84421c82370d46 0xbe40518276808f 0x7c44683230096 0x84421c887b008e) (w 0x11c1cc8820808f 0x1a8c182404d8096 0x12444e987928147 0x18ac66c8647071a))) (q (q (w 0x2234198888f0146 0x11c410804d0bae 0x10e443d85e502d6 0x14ca023c04b0422) (w 0x13d4023404b871e 0x222c303888b009b 0x1f32108c5590147 0x223a182c003018a)) (q (w 0x30ba183c78b018a 0x183c33d82b10a1e 0xcfe222886e8663 0xedc26a434b8a0a) (w 0x194c5a7436b9902 0x17943c54399866e 0x1e2c440887b011a 0x9241498bfc876f))))) (q (q (q (q (w 0xa4e1ad81d70706 0xd061a08d470609 0x1702071c0c501c5 0x83c1cc44118c5e) (w 0x10e629b87bc8733 0x1bc2222c08717f1 0xc2432b8009174e 0x35242bc849f0d7a)) (q (w 0x3dc07f80e30d46 0x133c1f584008013 0x3dc0048529174e 0x26071849f01fe) (w 0x2a143a683f90751 0x239c294851706de 0x22dc07186a30012 0x384028400990e6))) (q (q (w 0x1ad43de40098012 0xea6287852d01c3 0x38c2ed844b0216 0x22ac14388ab116e) (w 0x2164071849f0012 0x134c38040098c06 0x42e40882f9061a 0x9e405d833f1405)) (q (w 0x11a423b8a02850f 0x67414383fd09ce 0x57c044816f0126 0x250c257814b0d26) (w 0x5bc5b0816082df 0x13bc4508a170f7a 0x9e40a78233033e 0x1a4c4a183011216)))) (q (q (q (w 0x3054599416f8296 0x1a4c485827d02de 0x250c18084ef1142 0x255c459416f8296) (w 0xd341c6816f18de 0x52c4a183010d26 0x1e742908c0082df 0x6e4092816100fa)) (q (w 0xa1e00b84b302fa 0x157a186c5e3016d 0x6ec28481990a1e 0x17c3ce84e7091e) (w 0x5c0cf815f00fa 0x66a19fc4ef1142 0x19427385090696 0x24c06680d5078a))) (q (q (w 0xcfc60a879d1666 0xe7414483491a76 0x5c0a5819f0d26 0x20440b784ef1142) (w 0x1e745998b6280cb 0x8a42138c1504fa 0x2044032806300ba 0x228414387bd0d26)) (q (w 0x1960a5816f09de 0x5be13e80430339 0x34ec213896d0691 0x2d840b0803302de) (w 0x3c0088811033e 0x4425487bc8023 0x52c34984ef1142 0x2442c889500ca)))))) (q (q (q (q (q (w 0x834097833a8013 0x44408284208023 0x5be34a873e80cb 0x48444b42298bd6) (w 0x147c023888a850f 0x13d413042898966 0x1e41ac87a88677 0x46c15881d5067f)) (q (w 0xa9446382868697 0xe1c05489f7071a 0xa2c5ad834b0f26 0x7e417d877b109a) (w 0x9dc3b1867903fa 0x46c34287f90562 0x3482143c33b1042 0xe4365433b840e))) (q (q (w 0x754615434b912a 0x15743fc84e2873b 0x225c2c886dd091a 0x2254303888b0696) (w 0x9dc17e83868697 0x1086169840a8803 0xd5c15a82b9131d 0x109e13084fa8573)) (q (w 0x179c16a82b90c8d 0x21ec02382848897 0xa1e1a5828708d3 0x281223bc2d51a79) (w 0x287a247c3850a4e 0x13c37944d381c6 0x1a542d588c689c7 0x13d400184d30a0b)))) (q (q (q (w 0x145e3718b0489a7 0x7a2294cc271251 0x151c08f41e989a6 0x7a60f48580823f) (w 0x245c2e6862b15f1 0x295c35084ef1046 0x19fc41084b1105a 0x207c57280e3105e)) (q (w 0x281c2dd44d383d2 0x7a440f89010972 0x134c4138039105a 0x1a8431882aa8a5b) (w 0x262229bc6cd0c16 0xae44948291051e 0x183432186490c62 0x1dc42ae85110a6e))) (q (q (w 0x13bc5e68823091a 0x207c25c881b1052 0xe4416819503d2 0x2552147c2ef104e) (w 0x12dc2038903052a 0x12342ae851d096a 0x13bc14788230942 0x12e42bc881b1052)) (q (w 0x20b40f4881f1202 0x65426988270072 0xa3e296882f0cfe 0xa2c2c68a6103b1) (w 0xbec0fc86cd0806 0x7ac38283a70eda 0x157429087a70226 0x1f842778823091a))))) (q (q (q (q (w 0x240425c868f0aea 0xe441681e9103e 0x20bc33f84d3104e 0x30220ecc28f0a5a) (w 0x20640a580c1058e 0x14b4417867f03b2 0x7a43f089010972 0x134c4138039105a)) (q (w 0xa3e2468d5c83b3 0x12d603e814902c1 0x347a269c1fd0f11 0x14b631585dd1386) (w 0x12161e784850825 0x207a29bca4301c5 0x16da2a1c1e90b66 0x14c471455f83d2))) (q (q (w 0x345c0ec4053931e 0x1d520ecc5431046 0x1f0c251804f01fe 0x1dc424284c3162e) (w 0x13fa242c48d079e 0x76441289230b8a 0x13ce24684f289ff 0x104a2a1c1d90d69)) (q (w 0x123458b876109c6 0x150c07b84ef1046 0x143c613886d0056 0x24f42c4864b0ca2) (w 0x8ac40d88290b06 0x20942ed81e9103e 0x15f40c4454383b2 0x1d6a0c4c1d9104a)))) (q (q (q (w 0x161c09c864b0f0e 0x206c414818913c6 0x2c5c0278b3f0c22 0x654115848d0826) (w 0x207c0ec88250bb6 0x143c35a418983d2 0x207c0ec8825016e 0x754382419583d2)) (q (w 0x346c4118189032a 0x150c306860f105e 0x6260ec88250bb6 0x1b320cac1d51a39) (w 0x150e350864b17d2 0x116e20c845b132d 0x12c441689230971 0x6260f481d90312))) (q (q (w 0x132c27f84b90b01 0x157c41144b983d2 0x12c6258882d091a 0x275c25e80fb0881) (w 0x13bc41185210906 0x12c42098419009e 0x12e441081e9103e 0x20a40ec882509fe)) (q (w 0x7a411581890f4e 0x2fb2027c1d9104a 0x31402340fb8bd6 0x62606286070966) (w 0xd020ecc05700e1 0x1fd40238559142a 0x23020f4c4ef0312 0x7a40278b4f0ca2))))))) (q (q (q (q (q (q (w 0x11c1db83f10ba6 0xd5c27a84ef0312 0x13bc125891e83d3 0x7a627a855903d2) (w 0x1da436a811b0f1d 0x7a427781890b46 0x170c3878afa8313 0xac20f4c5eb009e)) (q (w 0x114442c41f183e2 0x92e04381588457 0x263a1a0cb2b0335 0x38a161c3950586) (w 0x29c0bd43b7980a 0xa62220c19b019a 0x8dc34a82d10cb2 0x11ec31a84608963))) (q (q (w 0x104c01284e288c3 0xbd4002447b8832 0x26744c480f9030a 0x1a8c475863b0586) (w 0x99a002c38505de 0xd62f782bd006a 0x6161ca863b193d 0xd62f7839b0069)) (q (w 0x1efa133cbc91095 0x212a17ac53b06a2 0x180c426435193f2 0x28d40d644b99096) (w 0x10a42a644898912 0x1144426441f883e 0x6ec3c944e38312 0x22342ec834a89ff)))) (q (q (q (w 0xa24462454d850e 0xa26143888d0696 0x1ec21a9c28706a5 0xa1c28785270d6a) (w 0x1564144887b04c2 0x12a43e7428986a6 0x7541cb85a086a7 0x1ec43588705109a)) (q (w 0x153461e87cf06a6 0xa2444b8287111a 0x75428780b686a7 0x118c382887b0d6a) (w 0x15343fc81210226 0xa2444b8287111a 0xd0c447446386a6 0x19cc2fc8be306ba))) (q (q (w 0x1bf40278aed109a 0x1d1c0c584010562 0x1e4c08d82610d0e 0x1ec41428c0f10f6) (w 0x156434a835308c6 0x2234144889705e6 0xa16051834b050e 0x9b4027428789da)) (q (w 0xa2614c889884db 0xac200fc01f1131 0x24642c4434383fa 0x226448983d50c4a) (w 0x7c433781d503fa 0x45c17982770562 0xdfc287885686a7 0x7c40fe88990d16))))) (q (q (q (q (w 0xd4c01481170562 0xa1443e84f11142 0xd4e14284ef050e 0x7a1aec2f304ed) (w 0xa443e82770646 0x1fb408382fd06ba 0xa14143835309de 0x174c1ac8398803f)) (q (w 0x13c061889886a7 0x174c2f585df1136 0xdfe1bf88988733 0x100632e867304ed) (w 0xac41d781d51981 0x20402785eb06b2 0x118e450816100de 0x153665b8c890b81))) (q (q (w 0x157e29784030d1e 0xbcc191837f0051 0x93c5888bd886ff 0x157c139820705f6) (w 0x157e02782d30032 0x9242ba82070a99 0xd642af81d51692 0x100c347800f009e)) (q (w 0x6a2afc8a105a6 0xbec1ea827304be 0x157c06189111132 0xe641d7815f06fe) (w 0x44c3d988a10032 0x13c4313884f08c6 0x9ca00dc14910fa 0x2c443d982fb06fe)))) (q (q (q (w 0x1e40ea87950e0a 0xd6410785d50492 0x29da12fc5d305a6 0x191c30986110a32) (w 0x124456887b300ce 0xaf43ca81131132 0x2444174816106be 0xb4c12f804f0102)) (q (w 0x6c44d85d3075e 0x6461e8627109e 0x21f427888a10292 0x9cc1ea81948037) (w 0x65615e82fb1132 0xa2c0e8833b0e91 0x44c3d9837f032a 0x52400c808102c2))) (q (q (w 0x6562cf84f11142 0x3c40ea88f50981 0x97e1bf827704e6 0x1b44382839d1131) (w 0x194c32a825f0f66 0x83c1a9833705da 0xe340ca804f06b2 0x1e8a0cac4f11142)) (q (w 0x75412fc79500de 0x44c38284b502c2 0x97c0b0433b8292 0x104212fc149096a) (w 0x1e5403e806d0156 0x944126820705b6 0x15d4201868f0292 0x97c0788a5f1132)))))) (q (q (q (q (q (w 0x2b4c2de40ab83aa 0x69c0b8858d075a 0x296428780290d9a 0x19dc3ca849d097e) (w 0xa2c055837300f2 0x297c44c857503f2 0x97c078831f063a 0x1a3c007801903aa)) (q (w 0x2ae19d87b30806 0x57c2e08cb70c5d 0x9cc1768337040e 0x1a3c1c681490646) (w 0x116a0b8c52f0806 0x14ac19b8803047a 0x297c312865503be 0x5c444c83d510da))) (q (q (w 0x1ecc05582b101e2 0x227402483590676 0xe640ca889b071a 0x21f400d84f11142) (w 0x14bc2a682648157 0x75452f4171844e 0x22640788171034f 0x13c04080c302c2)) (q (w 0x226c34784030156 0xe6400d8149032a 0x2ae43e84f11142 0x1704036815f0801) (w 0x5c60a4868f0806 0x20402783591779 0x7cc027419580de 0xfa452f83531132)))) (q (q (q (w 0x6540b0806d01e2 0xbb4139419583aa 0xd64107837f066e 0x87c089804f0f66) (w 0x5c444d81950562 0x25b416682cb057e 0x6c1c681490156 0x21f427888a10732)) (q (w 0x69c1bf840e8157 0x58407881130f66 0x1de43b2805d1132 0x641cc80ab109e) (w 0x21f427888a10292 0xa14143801f0036 0x2dda00cc28509de 0xb4c35986950ab2))) (q (q (w 0x7540af82b08037 0x6e00d8018803f 0x1bc00d801f04a1 0x13c2f3804f06b2) (w 0x1e344a587aa8037 0x7e01b80830e0a 0x41c100876d10a1 0x7c276877d1096)) (q (w 0x106c28b8088803f 0x1a542ac801f15b2 0x24343c6401f8d66 0x1f402e877904ce) (w 0x1acc00f814909da 0x6e00c82850036 0x44c08d853b138d 0xeb40da401f8032))))) (q (q (q (q (w 0x5c6053820b0157 0x7f40a480e90ee5 0x1a2438286b502c2 0x13b44e3850f05ea) (w 0x28ac3e941958d66 0x1a9c28f83430f6a 0x1c143418a72834f 0x1a542ac86e3034e)) (q (w 0x4fc0a480df0d66 0x6560ca8161028a 0x6520d3c14b02c1 0x64142801b003e) (w 0x1fcc29087808037 0x1e5a00fc3d50c4a 0x123400f87b519d2 0x22200fc019009e))) (q (q (w 0x13742a9841b0172 0xd140cb842d028a 0x1c8435a867515da 0x44c39381eb0e0a) (w 0xbcc142872d003e 0x28200fc01b0052 0x143c366819d0c3e 0x7f40fc848d0aba)) (q (w 0xbcc0898705074e 0xd6414c87808173 0x1bf42ae83510a42 0x123405c84b30c6e) (w 0xd642588780832b 0x33c2ae83510a42 0x12cc2d1804f09be 0x6c014801f0172)))) (q (q (q (w 0x33e00c848d050a 0x1eaa0efcd3b0c4d 0xfea0fec781067e 0x2da40fe82018a42) (w 0x12340ea81f903be 0x15743108c7883bf 0x17dc20184e7019e 0x9cc373866f0cea)) (q (w 0x5240ef852f0d32 0x45c08380df0092 0x168c179804f01e2 0xa400f80b90966) (w 0x123434a82850036 0x7c02781950032 0x7e00c801b0052 0xdcc363860d1841))) (q (q (w 0xecc1dc82d31622 0x1db205cc5a305e6 0x271c00c40cf896a 0x41c17e835c832b) (w 0x77e2878194820f 0x28bc139858b0d99 0x135c26f82fb06ee 0x5c41d68b11035a)) (q (w 0x524179820b014e 0x168c08384d301be 0x97431880e482e3 0xd645a8839711a6) (w 0x14841a887b90f42 0x77c0b881950a22 0x12cc02785590172 0x12d407880490032)))))))) (q (q (q (q (q (q (q (w 0xa408384d301be 0x2e600f82850036 0x52405c87650c4d 0x41c14284d301be) (w 0x2e600d80290b46 0x13f45768b0b0819 0xa92072c2f9081e 0x1f410583ab0152)) (q (w 0x2c3414540a9801e 0x7dc3c4803d032b 0x39405480df0836 0x2e43968b11075e) (w 0xbcc00c8559050a 0xa42d1801f020e 0x6541d740b98036 0x2c4420d81f7007a))) (q (q (w 0x1c1425a82fb01be 0x7c05c811303d6 0x41c2d182f3050a 0x10a00fc01b0052) (w 0x106c01e86b509ba 0x10e08987730eda 0x12d40b0873b1681 0x7541ac80430292)) (q (w 0x7ac382884b05f6 0x13c09086b10226 0x1e42021c10705e6 0x1d9407240b9981e) (w 0x2a658883af0152 0x1f345e78cc302e1 0x1ebc2ac872d0952 0x2a405e84ed091a)))) (q (q (q (w 0x156427687af0172 0x7c02185a305e6 0xa1400c801b0052 0x1ebc25487cc8153) (w 0x106c27684dd0173 0x10c05481c901be 0xa40838019050a 0x13b40f4801f0036)) (q (w 0x179c00f401b850a 0x15ca00dc04f0036 0x156437182f50226 0x44c07a401f8a1e) (w 0x37c0a48c5e8087 0x1ed2054c10703e2 0x234c3db886d0186 0x14843d0839712ae))) (q (q (w 0x150c3fb40b98172 0xf5452f886d162e 0x9cc5938bfe817b 0xbcc15e81f31222) (w 0x1ed428e80bc8187 0x17d205ec50f0f5e 0x7441cd8265044e 0x396040801317fe)) (q (w 0x3214324835f0e89 0x123407282d31222 0x2f4290851510fe 0x2e406185e504ae) (w 0x1240a4870106a2 0x2a4078811701be 0x143c0098c3d0086 0x98400f810705e6))))) (q (q (q (q (w 0xa9a054c6950ab2 0x744310852f0afe 0xbcc0098bff01ca 0x6c05489c68173) (w 0x22aa00dc019050a 0xa1400d84f1118a 0x1ef4515898a8153 0x7cc38284f10dc6)) (q (w 0x4c2ac86b30152 0x2a614280190036 0x37c05c84eb0fb5 0xaf426988b31222) (w 0x98408380130e1a 0x19c45540b98ab2 0x221c08588590172 0x2a4014832509e2))) (q (q (w 0x6400d855904c2 0x10c3de4067850a 0x98427888870a42 0x7a021c50f0ab2) (w 0xa14033804309e2 0x642ac82610036 0x13a42848cd4803f 0x19d417d805f09ce)) (q (w 0x7ac067816103f2 0x1ef408987050e42 0x5241918559142e 0x221c26981071286) (w 0x1ef2021c7db09da 0x19e00c801b182e 0x154c5a98bb9188d 0x13741d38059036a)))) (q (q (q (w 0x10c03381130926 0x6408389430292 0x22ac26983231022 0x6c14284ed110e) (w 0xecc17d83748087 0x1c1436880678772 0x130c1e682188153 0x124c47d80f103f2)) (q (w 0x285c35c87db0c1a 0x147c19188110766 0x1ef435184ed110e 0xa42ac86e30152) (w 0x7c00c82850086 0x250a021c01b1156 0x38205cc13f0292 0x189205ec50f0a42))) (q (q (w 0x221c05e85e307aa 0xa14021857909da 0x7c027801b0032 0x170200cc28509e2) (w 0x1db40ac401b845a 0x247c49082610316 0x204454b86e3018a 0x7e00c84cb0ab2)) (q (w 0x247c0908c0f0f79 0x7c3ce80190996 0xbec371827a803f 0x7c2ac82b10e8e) (w 0x6426588a109f6 0xc6898028803f 0xac400c8b49165e 0x6426584268087)))))) (q (q (q (q (q (w 0x1b8c00184fa817b 0x10c24980c38766 0xac40e680190996 0x23ec0614043817a) (w 0x64265804303ee 0x7e00f82b1039a 0x10e32d866f04ed 0x21f443f82f50d9d)) (q (w 0x28ac36787d2817b 0x1ec4ca8cdd05ea 0x10b435a40bd817a 0x12a43d740c3832e) (w 0x132c2ab83050006 0x35243c540c58032 0xa2a070c019019f 0x1db431483e90036))) (q (q (w 0x22cc5a884d503f2 0x100437e8d4902b2 0x1f6c42c8133039a 0xbec070826109ee) (w 0x18dc15880c506ba 0x6e014801901c6 0xe442988c90fa9 0x31600c8d49157a)) (q (w 0x38601c8d491135 0x2fc2062c0c50035 0x1f6c3de88870372 0xbe40db87471142) (w 0x9ea062c01b018a 0x2f419082610c2e 0x31434a86e30562 0x2f600c801b0d66)))) (q (q (q (w 0x213c072c8c90fa1 0xc8c033827681eb 0x31434a86e3017a 0x6e158801b0d66) (w 0x2bb42298c650141 0x9f43448197007a 0xac4054827b0d06 0x25b434e8c5480cf)) (q (w 0x7c437a891101be 0xaec03382b1039a 0x2a60db82fb0482 0x2f61588aed0185) (w 0x108c0bd83b50d11 0x134c27b869d14fe 0x90417d80a9017a 0x100437182bb036e))) (q (q (w 0x13ea054c01b00ce 0x19c05486dd0242 0x6e00c84cb0036 0x132c30185b50971) (w 0x2f62f988868153 0x64054c4cb0152 0x1c0c24a890a8187 0x13d406180c585f2)) (q (w 0xa437e81d103e2 0x1b8415881cd0daa 0x1b42083c01b00ce 0x13d433d80c305f2) (w 0x73436a80290ad6 0x41c03386e10562 0x10a40ba40678036 0xa2c17583790582))))) (q (q (q (q (w 0xecc1d7896d0ada 0x37c0fb8d3b13f6 0xbe40a3815d027a 0x5dc21480ba820f) (w 0x224077856d01a2 0xa6c02e80df04f6 0xb141a7803704fa 0x2bb408381611216)) (q (w 0xbe433c865f0646 0x1bf427a84f90186 0x73436a80290086 0xde033801b0562) (w 0xa40db87470185 0x19e15881cd0daa 0x9ec37084f50185 0x7c4062806705f6))) (q (q (w 0x1b54014803703a2 0xac40e686fd0036 0x244417e81728037 0x1d2c47d8bff01be) (w 0x73402181d103e2 0x22aa01bc01b0562 0x344a021c887128a 0xc8c1ae80291692)) (q (w 0x19e01b82b104ee 0x180c44182a110fd 0x19ec21c80430187 0x19c0fb8ac10ad6) (w 0x9dc014801f0646 0x30f41ae81b70e8e 0xac40e680190996 0x26ca021c0370036)))) (q (q (q (w 0x221c455849f0752 0xcc421c40678032 0x19c30180c310fe 0x1b5401484cb187a) (w 0xdc4808019039a 0x10c17d827b0dc2 0x2c40c340378562 0x124c06f828b0282)) (q (w 0xbf40e684d303f2 0xac402182fb04f6 0xde27a80370036 0x19e44c83b710a1) (w 0x19a061c695019d 0x754269806791a2 0x9ec36e802905f2 0x10c27b80c305f6))) (q (q (w 0xac401b801b003e 0xcac53f40c58032 0x58402c80670926 0x30c06280df0282) (w 0x1b7401484f70d3a 0xbf413d8037003e 0x10c33082fb05f2 0x100400c84cb0036)) (q (w 0x6e15881d5039a 0x91a00fc7590fe9 0xde29386bf0906 0x226a021c5e700f5) (w 0x1f3202cc0391282 0xfc4218406789ea 0x352400c40c38c56 0x33e040804e818b))))))) (q (q (q (q (q (q (w 0x170c34f876b1201 0x46c08b85e51166 0x2382068c0c50036 0x3c4238410785f2) (w 0x1ec00d81130f7a 0x34a068c01901a2 0x29c2b685670156 0x1f400f8141152e)) (q (w 0x2cbc054801b0392 0x212c2f2808d0052 0x3143c58881020e 0x6c08d80d10392) (w 0x26bc16840a98032 0xd2055c491009e 0x21fc19180ab0102 0x2cbc05487910542))) (q (q (w 0x30f42f2808d0052 0x1e2c441801f121e 0x2204083884b0032 0x46c06881c9018a) (w 0x11c43db401f8036 0x31400f80391102 0x6c07881130236 0xcf43ca40198032)) (q (w 0x226c4278b050772 0x281c01c80a509f2 0x281c37080e08037 0x7e602801b8036) (w 0x226c55385cf0615 0x23c43e8889d0072 0x6c01c80a509f2 0x7c02c4029803e)))) (q (q (q (w 0x13e400d8029009e 0x35423680ba8037 0x20c13c82e712f6 0xa6278834a803f) (w 0x1efa00dc6950036 0x38c014403581fa 0xd2a00dc6950036 0x1a543c584f11a92)) (q (w 0xe144c8401b8036 0x6e27b801a8053 0x1e6202cc269009d 0x230a040c7d5182a) (w 0x9fc24083dd099a 0x1b94197844b0e9e 0x2d740ed81dd1342 0x1294253835705de))) (q (q (w 0xf0c20a408d86fa 0x1ccc03b802d0c12 0x23448180d71ac6 0x129c25280e706fa) (w 0x2d742f58c3d0c9a 0x2361ab82ef0e26 0x121c32b86a50ead 0x106454881c307d6)) (q (w 0x24e4016820f082a 0x331437540a580ee 0x1cbc3998735014a 0x17ac48180d7101a) (w 0xd5c177871316ba 0x1cbc0058c38814b 0x2eaa054c1dd05de 0x194c12c40ab86c2))))) (q (q (q (q (w 0x2ee4c18741062e 0x3162a985511931 0x1e42068c02b01b1 0x34e3c9879d0c06) (w 0x38642680030e79 0x6d4066809311f5 0x1df403e80a70fb2 0x51460987e913ce)) (q (w 0x2540d5819a814f 0x39e2e586cc819b 0x25406685a7075d 0x14343f4855319d6) (w 0x13dc42c40a7814e 0x29e053873d01c2 0x3362a4853d19d5 0x17b2083c54704e1))) (q (q (w 0xc0c322410b81c6 0x45e2a083068227 0x58a062c54f0189 0x174423b411b86aa) (w 0x7e007801e8243 0x118201cc0390591 0x1764557413d87ee 0x5060ed89a0827f)) (q (w 0xffa0a3c5d307a5 0x17a412841498166 0x5761e0840682b3 0x13a0b1c2e3009d) (w 0x7b4027417185ca 0x5d616f804e82e7 0x13a0bbc2e9009d 0x21c02741878bde)))) (q (q (q (w 0x216042804e810f 0x13a03fc07f009d 0x874027419584b6 0x6de110804e832f) (w 0x13a0e4c227009d 0x7bc02741cd844a 0x77e0fa804e83a3 0x13a0f4c255009d)) (q (w 0x99402741eb8446 0x13e135804e83db 0x8ca0f7c2370461 0x8dc0ff41f1846e) (w 0x7d611b820283e7 0x17e20fbc23705d5 0x8dc2fb41f9846e 0x22611b808883fb))) (q (q (w 0x35b200bc0170881 0xa8c0f941ff86aa 0x16f2101c5990b26 0xd22107c691039a) (w 0x1a142cd4219839a 0x22e416b861c843b 0x37a10fc45f0c8e 0x299a110c085029e)) (q (w 0x177449442238d26 0x7742d6830c844b 0xd5416d8a26844f 0x31a406f422d80f2) (w 0x65604280cf032a 0x34ec20280691039 0xf40f94069841e 0xb7430a89f4807b)))))) (q (q (q (q (q (w 0x1bbc3b387370a62 0xd5c00c420f8e6a 0x180c1f280668463 0x23ac28d86f880cf) (w 0x2bc410e42338a0e 0x8f61b7872e846f 0x7346ad81271519 0x13d442742418d22)) (q (w 0x212c0d1c1a309ca 0x38442d88c700f6 0x91e2f283570996 0x18241c28075041d) (w 0x83e5fe86b9059e 0x17941ad86f91252 0x3582128c6a306de 0x1cbc0958251048e))) (q (q (w 0x216c35183f906de 0x1d345cd824101c2 0x132c2f2807b08ca 0x91e1ad8357187a) (w 0xd6c12382410f91 0x1dc68a424786ae 0x946392812b0002 0x49c06086331939)) (q (w 0x94430c8ad51ac2 0xcb4009874d1736 0x9662d788c684ab 0x1cfc3718b050f05) (w 0x2dc43e984f50d0a 0x1f742f280130d2a 0xdf41fc825884b7 0x1f34351836f04b6)))) (q (q (q (w 0x95418287dd0fae 0x119461e832d0482 0x144c22442558bca 0x1f2403380f5138e) (w 0x30f418287dd0fae 0x1aa411e406788ca 0x358207ac2510c32 0x83c3ab41a38346)) (q (w 0x1cbc09581a30df2 0x3d4351836f0e66 0x38442d88c707f2 0x23943a68b9b1096) (w 0x1794232825500ce 0x91c3018c3d0996 0x3d61c2823280cf 0x226c3718b050101))) (q (q (w 0x2204009869509ea 0x232442985e500f6 0x1f542658541116a 0x79a033cd4900ce) (w 0x203418a802b8056 0x1c6c395837d05e2 0x7ac0ab83488103 0x55e07f8b6a8257)) (q (w 0x49c0a583b1109d 0x5b60b685fa8347 0x61c2ba81df13fd 0x68e0d187d0841f) (w 0x882119c5531a5d 0x8d402c4221839a 0x2564027423584da 0x37a11ec349069e))))) (q (q (q (q (w 0x6d40b38169077a 0x90444d42478362 0x2fd445142559a92 0x28c212dc4cb0aae) (w 0x81c117824d1aca 0x226c3e8814304b6 0x640ee835b1a92 0x9542f0807b10fa)) (q (w 0x1cba12fc01b1142 0x2274103829304a2 0xd6c0ee880d065a 0x97c1fc85e10032) (w 0x155c4518d4904aa 0x97e265801b1142 0x226c12f896f04b5 0x97e00d88a11a92))) (q (q (w 0x22840cf80670031 0x26dc26442618036 0x21f46b283e1043a 0x1fb40fd85eb00f6) (w 0x1a8c33086750602 0x15d426585571146 0x8bc5ba825f1132 0x9843e8814304b6)) (q (w 0x226c00d88a104aa 0x1f440a18b3b1a92 0x352444d869104c2 0x70c046865683f7) (w 0x11945e6873501ea 0x18ec6a4889d10ca 0x213c11882c305de 0x155c45186a303f6)))) (q (q (q (w 0x3d6265801b1142 0x23ec14580b50359 0x5b407784790cd2 0x33c3f684ab02ce) (w 0x143d9811502c2 0x2044a68723000e 0xb0c07a8187041e 0x22743fe88650c76)) (q (w 0x8c41f287d10d46 0x155c45181fb109e 0x15e400d88a10996 0x1a146a4889b0aea) (w 0x3462002c01910fa 0x18ec1618c53179a 0x15e4002849f0032 0x8c46a486a3113a))) (q (q (w 0x155c45181fb109e 0x1600d88a10996 0x1bc40f283d90b11 0x21940028899000e) (w 0x1cbc39287331a92 0x227435182310586 0x228c0fd884f0c76 0x132c00d88a10aae)) (q (w 0x16fc5c28190816b 0x177c5fe8385016a 0x228c1f280051132 0x7ec42784cb0aae) (w 0xa2a05ac01b1142 0x2641d780ef82ea 0x6743f6838d02d2 0x2d7408a810d0332))))))))) (q (q (q (q (q (q (q (q (w 0x2d43d9804900a6 0x143c34b838510fa 0x1ff430786b917fa 0x1444c87d1113a) (w 0x1a8c16182ef0c76 0x228c11883e510ca 0x132c00d88a10aae 0x2e4205ac1fb109e)) (q (w 0x27c2ef87df03ca 0x163c215865109aa 0x226444e872f016a 0xb0c177863b000a) (w 0x213c43282310d46 0x22842ab88a303f6 0x213c5e684cb0036 0x582002c01903f6))) (q (q (w 0x5dc1d740b5810e 0x11bc15a899881eb 0x24400f416d85aa 0xbc0168902803f) (w 0xbe04680a4805b 0x240c4ce837d0281 0x2961be8d588123 0x1620c8c07f17ad)) (q (w 0x1444541fb847a 0x3f429089ba843b 0x2622118c1dd06b6 0x1144425423d86ae) (w 0x7440f642558312 0x97e103827e84b7 0x19fc31081d10b29 0x33c04280de84c3)))) (q (q (q (w 0xa7c151826c810b 0x99e0438c0684cb 0x2d2134c0930789 0x1ec42640b581e2) (w 0x12ec23d426b9096 0xa44217427181ee 0x1284279841884e7 0x240c26184c1004e)) (q (w 0x3fe61e80ff005a 0x1e343e480cd014d 0x21467140cd8f56 0x3ba13bc14b01be) (w 0x1d454f40ef82c6 0x9c012890280eb 0x314a012c02d162e 0x1ac11a427b8946))) (q (q (w 0xe0c280405980b2 0xd5c4f28903014a 0xa9c223849680d7 0x8d604980d5078a) (w 0x7340a5822103f5 0x7ee0c385751056 0x8860e688db0445 0x1c2140c3d50501)) (q (w 0xfd45ce407187e6 0xa1e09c8868850b 0x120403983ef082d 0x1cbc0e189ca8523) (w 0x27941438b31096e 0x2c13d86ea8387 0x70c1be86b70e5e 0xb541c981a48387))))) (q (q (q (q (w 0xbbc1ad82090572 0x1bac239872e834b 0x2a42104cc3d1212 0x70c2df81dd0976) (w 0x30f400881a50412 0xd6c2f387131452 0x3c411c41a585de 0x82604981c3844e)) (q (w 0x932113c2d316ed 0x128c32b424d80e6 0x35c076427b85ee 0x222206bc35905de) (w 0x22e42a540ed84aa 0xefa12ac16d0c1e 0xa4e24689c318ba 0x1c4a01bc385006d))) (q (q (w 0x54c62b42a185de 0x1fe03f844482a7 0x16e030805b1439 0x1a6a030c11901bd) (w 0x11d42e04119839a 0x88c4a8867309ce 0xff4347814b039a 0x14b410b8a188547)) (q (w 0x44406f42178c56 0x240c4c189e4854b 0x27431182a68563 0x1e3215dc01317fe) (w 0x9da053c85b014e 0x1a4c095834d0602 0x166413988848257 0x15d4494818704e2)))) (q (q (q (w 0x18cc42987610cfe 0x1b644ab853f10a2 0x73c1c689eb05c2 0x21c0bb89e701ea) (w 0x216c60a874d0f1a 0x144428f850f0f92 0x1bdc69d41cf8a3a 0x1b64355853f0c66)) (q (w 0x52c095838d0dae 0x1474288855b039e 0x73e00984e51736 0x15d40c386291885) (w 0x1a3c1ea89c11432 0x12410b88530f86 0x41415242178996 0x6640b38084820b))) (q (q (w 0x1d4c10b427789ba 0x147c3b0875b0e52 0x1b1210bc51d0a22 0x41410b853f0c62) (w 0x4aa082c50f04ee 0x73c0a281050746 0x13945cd855b187a 0x240c14a838a820b)) (q (w 0x73e3a1827113ca 0xac405f84bb162d 0x18c41ca86470262 0x2f3428f855b0a7e) (w 0xe5415c86d8817f 0x1d82152c2b1042f 0x4145e681cf017e 0x147c2ad8c3d02fa)))))) (q (q (q (q (q (w 0xac205fc4e51736 0x374029812902ae 0xe5c12e82b90c6a 0x3765e6835716a2) (w 0xac44a7805318f9 0x4161ab8a07072e 0x1ba205fc0bf138d 0x3438384c3005a)) (q (w 0xd5c61e8053153a 0xa920abc90905de 0x8d2152c51f179a 0x6543c88b9903aa) (w 0x8840dd887f0a6a 0x1f340b1845d0a7e 0x18a41d18d3b159a 0x231c16386d91112))) (q (q (w 0x220c0be85590a1e 0x253c0a5869310ba 0x99a0cac013071a 0x6ec2ae879108fa) (w 0xe8c69d87cd02c6 0x4c0a5812b032a 0x1e4409380b48257 0x23240dd825d0562)) (q (w 0x85c5e683571106 0xac40788276816b 0x11220cac88302fa 0x1f340ca8513021e) (w 0x143c5e68217016a 0x271c42e888302fa 0x2fc272812b1096 0x2fe1a889c6816b)))) (q (q (q (w 0x1ed43a6838d05c1 0x7340fd87a119f6 0x52c19487b70232 0x1a4c61e85110a42) (w 0x234c18089308233 0x3c401d84bf024a 0x52c04381a701aa 0x11f44d481770d26)) (q (w 0x58c1d7403b8aba 0xbfc0cb828b01ab 0xec1d1856919f6 0x2d405f8b9b0232) (w 0x1e8201dc01309ca 0x106406e806f09ba 0x73c07884bb0ec2 0x14ec3dc8bcd054a))) (q (q (w 0xec61e80310ab6 0xc64e384e5016a 0x12345b2808f1095 0x6f43e6879102ee) (w 0x2d401887af0372 0xa2a018c5e509ca 0x5a4244403b89b6 0x5dc0ba81c10516)) (q (w 0x15d41308bff11f6 0x154c010408f8026 0x12f413884c08043 0xfb403b8803083a) (w 0x2cfc20984190866 0x7c205ac3cd07c6 0xe841d6809315a6 0x19cc666890b069e))))) (q (q (q (q (w 0x164c02280b4817f 0x144428140458b2a 0x200c3558bab06d2 0xf3c1eb875d0c36) (w 0x18b42d4823f0832 0x342430680450ade 0x18ac090840b051e 0x12342bc8c3d050a)) (q (w 0x75407889e2808b 0xf8c2a4898d17aa 0x2fc33f8203079a 0x1a4c0a58b0515fe) (w 0x1143cc88530026 0xc41ad86950e7e 0x5205ac67f1736 0x187c310850d0042))) (q (q (w 0xc40fe80b48043 0x4c01040b58d2a 0x2fe582879e8043 0x216c37186930532) (w 0xc41ad8559016a 0x2d650380130d2a 0x214c42889c10b8d 0x2ae055874081bb)) (q (w 0x3c408cc14b1461 0x22941ea8239162e 0xc405a80dd0812 0x1acc33f8044816b) (w 0x281c01a8436808b 0xa1402282f50906 0xdec1e78224806b 0x130c241864d0942)))) (q (q (q (w 0x148455489a3064e 0x123401a87b7190e 0x1a540fe835b187a 0xd60188b9b016a) (w 0x2a0c3da8c9b0401 0x8c44524045850a 0x2d401a80450f6e 0xa3a01acb9b0062)) (q (w 0x75c10d404594ba 0x1864494872505ae 0x144428e80450c62 0x1d342ae83670a1e) (w 0xeea022c48d06b6 0xe342b28485129e 0x11642a98d2f0a1e 0x1f2406680a7028a))) (q (q (w 0xc461e878d008a 0xd42cf84cb1736 0x116359848d02fa 0x1172053c291050d) (w 0x143c06080b5858e 0x19fc022814b138e 0xc41ad848d0962 0x2fa022c013006a)) (q (w 0x4c1ad848d0962 0x1143718a0710b6 0x11601885590d2a 0x9c432587870ec1) (w 0x77411c89a7061a 0x33642889c1017f 0x1cbc08e80a70ec1 0x15741b387410e6a))))))) (q (q (q (q (q (q (w 0x1f4a053c48d0e9a 0x70a06ec7830412 0x22c1d78797053a 0x37600980dd0746) (w 0x102c1f48b47049d 0x47616d8ca700f2 0x30414680a701b9 0x376009817d0296)) (q (w 0xebc33786611819 0xe8c06085690243 0x1acc06e41258026 0x30f45cd848d019a) (w 0x1a5402281f9023a 0x336018835b006a 0x281c4568aeb017d 0xc461e848d019a))) (q (q (w 0x892022c0451736 0x1934250848506f6 0x2aa44d18483064e 0x2fe246852101fa) (w 0xa34053808b0f41 0x2fc0a580c10026 0x1e0400984cb0b3e 0x1eac3478299014f)) (q (w 0x114503859f017e 0x30f42658b9b006a 0x29a066c03106b6 0x281c06681f9023a) (w 0x30f434a80bf0f56 0x132c5cd803106b6 0xd602280350b3e 0x39a022c06f1769)))) (q (q (q (w 0x19ac22781d3007a 0xf633f86cd033a 0xe2a053c1dd016d 0x2de18a831703ae) (w 0x41425d847f0efd 0x147c5a8874d0562 0x87c3b040bf8a3a 0x12344ec81cf0eee)) (q (w 0x6d2066c51d0a3e 0x5145ea80150aa6 0x2b62868d2d015a 0x3425d838f0199) (w 0x261405f84cb054a 0x2c8a06ec35b02fa 0x3432586130f0e 0xf542df89a710c6))) (q (q (w 0x95c4c280bf01ba 0xc41ad8c3d0996 0x1474288817d006a 0x1bcc106824c81bb) (w 0x1444591876103ae 0x4c05641058a3a 0x2b41198344815b 0x3744e340ad828a)) (q (w 0x1e1c32589a681bb 0x341c78105019a 0xa9405f80f70976 0x132c29089850f72) (w 0xd4514835b187a 0x364e380dd0062 0x52c3b783291101 0x102a01acc150f22))))) (q (q (q (q (w 0xc5a05fc63305aa 0x922066c315147e 0x81c16b80dd83ae 0xbb4178801d0b5e) (w 0xe3401a87cd019a 0x3405f884b1106 0x1d0200ec03106b6 0x1dc43482431a22)) (q (w 0x2c5c302864900e6 0x14fc29a843b087e 0x30f4359801d129e 0x2fc246817d1106) (w 0x76018835b001a 0x294039c10f1251 0x222414b85230a26 0x2fc4418c3d003a))) (q (q (w 0x76018835b001a 0xa6401e80210f21 0x15a2010c69306b6 0x1d0203bc84b05da) (w 0x1dc581827306c2 0xd43e6802110fe 0x5f44258883071a 0xc41ad80bf091a)) (q (w 0x2c5a010c00d0d66 0x14fc29a40358232 0x30f43598021129e 0x10ec0be850f1106) (w 0x212c00e80f1006a 0x1d340394021801a 0x1b8c28981010f76 0xd421d80211112)))) (q (q (q (w 0x123405f801d01e2 0xc461e85590d2a 0x76006884b1106 0x8d2010c66f0489) (w 0x59c03f80df0082 0x9e4696819b0322 0xd6009809302e2 0x10647d8b53048d)) (q (w 0x5a426d83410d99 0xe8c5b280ef0d5e 0x1a3c1c440738026 0x1fe0c4822a80ef) (w 0x221a05fc633078d 0x3be26580cd96b6 0x61c3478145011d 0x5840e48b60811f))) (q (q (w 0x21c0bb80b9009e 0x30543ce410193ce 0x23c3ed8101020b 0x3bc29087bd030e) (w 0xeb412341018a1e 0x52400a82bb02c6 0x43e009850d028a 0xaec0b181751775)) (q (w 0x466009867f0c3e 0x6bc0d981930321 0x21bc087846d0932 0x19fc658811916a6) (w 0x2d84088850d028a 0x187c5a9410f8026 0x5d41238bbb0233 0x43c0e88bff11f6)))))) (q (q (q (q (q (w 0x1ef40a282770222 0x228428780ef0a42 0x22087c0130cfe 0x43c08ec7db09d6) (w 0x22fc07781011166 0xa6c10241019142 0x54c58e8059009e 0x18ac305404f89ce)) (q (w 0xd404e845680b3 0x23ec0ba803a806b 0x13c5a9803517fe 0x183402c86590cbe) (w 0x2d840af83e70b06 0x51403982770222 0x228429087bd0966 0x143c07783d50d3e))) (q (q (w 0x22ac45985710bea 0x3bc459811d0026 0x66a01ac101117e 0x1b3403b8b2b0352) (w 0x1704335865d0ce2 0x1b405980b10c7a 0x2d840af81c90806 0x1a3c287814504ee)) (q (w 0x13e3ba85768077 0x57c10281c903d9 0x13c02cc11116c2 0x412027c3af11fa) (w 0x1f6c027806d82ee 0x17041f489e0809f 0xdc414581b7059a 0x4c347848d0332)))) (q (q (q (w 0x143c1d788fd00b2 0xcb445585210f7a 0x197403687db0012 0x241968397009e) (w 0x14843de803b0fb6 0x40401a850f01de 0xeba01ac8a1117e 0x18ac60d838d0842)) (q (w 0x19bc4b689068077 0x21641d1856919f6 0x3bc29087bd0076 0x228428788bf006a) (w 0x464073403b8026 0x19fc10a81f3048e 0x20d43ce404f8026 0xf8c22187a500b3))) (q (q (w 0xebc02783cd089e 0x4442ba81450a1e 0x6ac48a404f96c2 0x1174336807716a6) (w 0x143c5b0804f11f6 0x1884020404f8026 0x67401e80330c3e 0x4c0a2850f09ba)) (q (w 0x12cc01d88b3009e 0xd407785210f7a 0x71a019c8bf1142 0x2da007c00f03de) (w 0x3c06f80491662 0x12bc0bd828306be 0xbbc1968521187a 0x22cc347839706aa))))) (q (q (q (q (w 0x1d0c3ed8009038a 0x24a410380dc801f 0x18a431986310b82 0xb4c59986d906be) (w 0x32da01dc5e9116e 0x1702020c3550192 0x104508862f148a 0x100c3ce803b075e)) (q (w 0x2d840af815b182a 0xd5428e8511187a 0x22cc2ba868f072e 0x14843de8009038a) (w 0xd407780330fb6 0x11643b0403b9142 0x19dc00a84d9001e 0x3ac30f86c1114e))) (q (q (w 0x32c401d8199007a 0x714459868f0aea 0x22dc61e8009065a 0x14843de867f0966) (w 0x22fc450803501de 0x4c01987db0a1e 0x2b41d28d2c801f 0x8b418b879d01e2)) (q (w 0x1ef428782ef06aa 0xce00981dd0a42 0x514019812510b1 0xce54188b30a1e) (w 0x2e40b0806f162d 0xc5c3ce80f113ce 0x241778355045a 0x143c1ea80330fb6)))) (q (q (q (w 0x77429087bd117e 0x3bc00788ab167a 0x332007c8a1006a 0x228400784cb0a3e) (w 0x1152007c01b09de 0xce1ca82b31386 0xd60098d2b0df5 0xee1be83830e5d)) (q (w 0xa2a020c1d1054d 0x4c47d40498026 0x1b60098b10809f 0x34ea039c0130791) (w 0x4c4de40778026 0x2b60098d2c813b 0x22a058c0130181 0x4c582408b8026))) (q (q (w 0x2de00985a68167 0x19205cc0130365 0x4c15b40658026 0x32600982468183) (w 0x1402009c01300d1 0xc5c161838106f6 0x1a617780fd0f36 0x13bc450800f138d)) (q (w 0xbb449889ea801f 0x139c0c081ae819b 0x3760a284af02ce 0x51426e8a0d0109) (w 0xeca073c6690cce 0x3be1dc8163009e 0x2bfc4a141018dc6 0x4a4375410f8316)))))))) (q (q (q (q (q (w 0x3540644119825e 0x3e00d800e81ab 0x16e413c86390025 0x61c34881cd0382) (w 0x148c09d40138aea 0x37a08ec6a30a26 0x6dc0e480490226 0x83c2ba849b13d2)) (q (w 0x7a40b04113830e 0x83c089849b149a 0x61c1b54113830e 0x3c44a8d491166) (w 0x2dac0f18d0c824b 0x2f3431989b50ca2 0x32046b084d1198a 0x494455869f11e6))) (q (q (w 0x22dc43983eb07e6 0x135400788951a92 0x2b2a092c00f112a 0x494095c859039a) (w 0x3c44a8d491166 0x279c43c8160824b 0x1e7408a8547010e 0x6e40dd88590f7a)) (q (w 0x247c09287db07ca 0x4960078895117e 0x126c08481c901bd 0x44e10781870226) (w 0x247c089862911e5 0x22546a488b3117e 0x7941e5412f801e 0x2f34319831903c2)))) (q (q (q (w 0x4bc45582ef11e6 0x3c44a83e9116e 0x6f40b387bc825f 0x21c46c879d035a) (w 0x5840278085019e 0x15d40898a4d04c2 0x3c48f8187041e 0x18cc328843c819f)) (q (w 0x23cc6b084d1179a 0x33c455869f10e6 0xfac09780f1061e 0x3524459812507d2) (w 0x13540078895117e 0x4ac00784e5112a 0x3c44a8d491166 0x250c214805a819f))) (q (q (w 0x5841b880e917be 0x21c4f3817701ea 0x1e7408a85470332 0x1f6c0dc81bb0f7a) (w 0x22fc48f8559019e 0x262202dc4e5001e 0xfcc19c8cc50096 0x3c44a835505de)) (q (w 0x225426a8873116e 0x1ef2025c05b001e 0xa7c5998c45037a 0xd3413e866f075e) (w 0x352445986910162 0x12c42c81430746 0x3c45f891f112a 0x21e4058404b89ca))))) (q (q (q (q (w 0x24c45983e510b2 0x151c4f3819d1a92 0x6ec3de879d022a 0x139402587db0372) (w 0x3c45f891f112a 0x58408680848097 0xdbc2328b2280b7 0x231c4e38c5d0a46)) (q (w 0x2164067c48d0d46 0x3c44a88b710e6 0x2cc08287da81d3 0x1acc37180e917e6) (w 0xf3458b40e98ab2 0x12e074804a820b 0x1e72074c9330339 0x4960bb8113981e))) (q (q (w 0x21c105895f02c1 0x247c3de81250226 0x22fc44a81330fb6 0x44e0078559024e) (w 0x16a092c08502c1 0x1f6c0898547022a 0x247c09388950266 0x216202dc00f117e)) (q (w 0x3524459805b0482 0x16e025800f112a 0x40635985590201 0x352444a411380b6) (w 0x2a3c10c412b801e 0x4cc42c812b1166 0x225402d81130fb6 0x16e0258127001e)))) (q (q (q (w 0x1b943a78cf91069 0x188405041138046 0x4142e440a18c3e 0x22ac08980a1188a) (w 0x21cc3ce8079045a 0x17a40718135025a 0x12c08a819d00b6 0x3c48f8547112a)) (q (w 0x131c0564105917e 0x1f404180728257 0x76c07c831a80e7 0x149428a875b013e) (w 0x434087407d86aa 0x247c0938115020a 0x12c09987db117e 0x20e287800f112a))) (q (w 0x20c3de846500f9 0x225402588b710e6 0x1f64e3805b001e 0x1a441d181210699) (w 0x838162 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,139102516093015),(2,15033172055),(3,88859811269310238687559699),(4,9150125539248090554399),(5,218259904036963),(6,64987584768766307017072693),(7,14429388853),(8,2066283061725517570055),(9,1040457422366761000),(10,14631420108),(11,4462669910882040492207319173628039),(12,52),(13,249),(14,4361242998816569142752942875918389),(15,95118360191109),(16,139104060407987),(18,4464580493528963391493),(20,563009333559205917),(21,10773348923201055662101),(22,544973491754409989),(23,170161290184056323528055124755973574787100),(24,7933054781343073214504),(25,33249297322488394097770543),(26,66498447134107581939949712),(27,4612122903878683705373),(28,8781690635959162945719),(29,14610384314609596538926),(30,5132034006641536011927802014507049),(32,8707894623874210431016),(33,66526292647977),(34,6161829570946303074340),(35,1013427578130604118),(36,12483674284),(37,9150125545845562974230),(38,123709420413014),(39,12819202207),(40,136354877866071),(41,4464391319804625461255),(42,25692293347692855668432917),(44,1116971880478703657),(45,9150125545845562974248),(48,117107988775046),(50,112710479159430),(51,86869539479605),(52,20272877118751653735873925302416809988),(53,20771641868174865869614831122021253124),(54,12483698833),(56,57180443254791),(57,116008275812489),(58,57179168186373),(59,12819292332),(61,66527433515093),(62,74957976149122574425972789),(63,139104865755256),(64,7971296491285151642513128854749224),(65,9335092953769516982422),(66,9799016488),(67,9731907624),(68,648593671881523241),(69,127005875232913),(70,20771641868170937930747352789853478940),(71,76473081517829871952437288),(72,170161290184056315065168550072900196139026),(78,67102135280663800726134934),(79,14647106643980540108804),(80,9335119980312466137220),(81,14362083414),(82,562982392772861972),(83,3837377681477190721577),(84,170158797800422201137370229743438962958373),(85,37480759169164819210534940),(86,8117351106189076889745),(88,127005875339414),(89,17181368465),(90,9335083946570262356118),(91,8117364616987958976652),(92,8191151593282797183118),(93,168797668373350309119117975302114004664340),(94,9150548947440642539640),(95,309518561423967999809823391788),(96,140750240563345),(97,824227458265702487),(98,1004420928095117408),(99,262463237855265752723526688774),(100,67102393526066486445260932),(102,135252212367411),(103,37782843009597785174892597),(104,3099219652964123844614),(105,1117010369560313872),(106,67102393467518591307907112),(107,20106723629176317131498320186482860038),(108,3099179117818564100100),(109,37783396366882350383308809),(110,74357424408490926086004883),(111,9798992004),(112,1139528365683712054),(113,8322211925),(114,1008893186338979895),(115,9113659933754114867240),(116,707146514753888316),(117,100067571884085),(118,123709286219860),(119,17181171752),(122,12751872040),(125,4464364293807875080199),(127,2515318404382685719987197917233157),(128,1116980127151693864),(131,1139532215585316948),(133,68177841971287),(134,990909026681462931),(135,614066320079831558322224504952),(137,2697808093404153898744592365395974),(139,1139537163924963430),(140,14647012062339440762884),(141,454896551404675113),(142,309517049934652084348292382764),(143,1139527814250373253),(145,7382458423),(146,82473305391144),(149,304929558871951074044677252988933596389512),(152,272378849014286535341637959696),(155,67707926365043374379090056),(156,14647097636781151133702),(158,68726389661775),(159,563016480653541412),(160,2150150837085366486082543937691666),(163,37783396474979188746936364),(166,959367336615452819),(167,118209782268051),(168,855784545655709831),(171,299609297974135983731527557150),(172,252227970163572744),(174,3911115113227721564204),(177,11879686184),(178,36874525164759746403885085),(181,8389304397),(182,37782769240618845543456809),(183,73752924150270871906623505),(185,95118829854760),(186,11879702568),(187,11879456808),(188,4612231009511663902761),(191,495455339618607121),(193,68726725288027),(194,122106120012089807289638965),(195,128108608659496),(199,73753182891143741054197893),(208,4612163453319907917855),(209,67707778710022691264135221),(210,2535600813986263603434850330419231),(224,9076843046387410387110),(225,5792908198623672967209),(227,9076838540037124833342),(229,68726456688710),(230,127005875298344),(236,57177222029319),(239,125905155432488),(243,10773348923201055662084),(245,100616522227752),(246,792724804889280552),(250,1026911433608568873),(251,797232803100098601),(253,9076838541687533264936),(255,262469584900295181312140288018),(263,1040457422299242536),(264,15101247574),(265,463901551636135983),(268,1040435979809374248),(270,15034138720),(273,118209782366374),(275,138555109933105),(276,9003042498809140944913),(278,454893802491289617),(281,7933032301282249064593),(282,67706339931546085571567752),(283,71335072956957909446852756),(284,454910295165706260),(285,100613434957911),(286,544968543952085028),(288,127005874642984),(293,9335079439119793856599),(296,8052374135008702903277376699179039),(297,68912756696696125531791401),(298,1393962650317601929156159179361519110950658089),(299,7181500513),(300,37782842833939256423317534),(301,8449401514412288835624),(303,752167661915774998),(305,8187789359),(306,1067480666646577192),(308,7637744775168464658568),(309,7896161326732369788982),(310,1044931881580167208),(311,123159665344633),(313,57179973853229),(314,262474118076966323544475885574),(315,8117535753773799079976),(317,549493036313665555),(319,544965795038674966),(320,68726255427637),(324,609134203638867993064917770257),(328,57179906580487),(329,2535563675180437673797297008721959),(332,9076829475103979151377),(336,4611938250246647554089),(337,1040449725315604520),(341,2474706541639984282934696663859250),(342,3837386668883222872111),(343,3726494533608741871633),(344,2515318404380988484423327835979796),(348,544996581498593327),(353,549469944556199983),(355,16845824150),(359,68727664812109),(364,544988884917198877),(404,100615381123175),(409,8486511180838305857632),(418,139103053660317),(419,37783396452460090964328501),(420,104465886920854),(433,274752016621166614),(434,100615448461398),(437,8560329629547668889622),(438,1139536064412590180),(439,68727664451629),(451,963850594338021462),(475,53332153114679),(477,2150158270771006118228082599100432),(482,932341889620869256),(493,986405427054092436),(495,170161456337592939680122175484355519356934),(497,116561924366468),(498,5838921759),(508,1024047),(527,1008927826794635420),(530,806235046767140884),(533,8389255239),(538,53332153114644),(548,2535600813986079158524756628004917),(550,2150145892881844370974055009206316),(552,16980385975),(562,712783),(563,74357461319990176701071526),(564,117661972242518),(565,1076457079575912593),(569,68725651234869),(577,6510313551),(581,563007134804246533),(583,4612122898381125427220),(596,6509813789),(600,8449153765298110013457),(604,963886880704634934),(610,6778675277),(624,539028040540329225041730897541738329587716),(625,139103322161238),(626,794656),(639,7895855035226115022879),(642,138553498509433),(643,68726724927517),(645,9150575938799018229880),(646,1139531116677685405),(660,302089409440608817875691880492),(665,2150098843603716500108249126813702),(667,47834460495901),(668,1035945576267456614),(672,1139537163924217958),(674,5838921735),(701,9335178526562496782484),(711,68725315878991),(718,1182075619436198885535255141489211091575685124),(728,563008234316374069),(740,1130524467044843668),(760,2150158270771006118244576347389983),(769,8120885333),(772,563017030610558984),(780,119687567256958766567342121),(790,6913015887),(791,16040706239),(797,563016477566214189),(838,138552894521440),(854,1139544861982810269),(865,843867),(869,126458199515222),(885,1787965337157812228),(887,1751958533056086060),(888,1823994134176776196),(900,3252503),(901,8187666463),(905,4611938249146934599721),(906,3318049),(907,3350817),(910,3252517),(914,3252519),(917,1769972931565568044),(919,1783483730447679532),(920,1010196854899879905402200621122),(921,1819512527466643500),(922,1842030525603495980),(927,74962403858596472123891729),(928,37480611392548597035008028),(934,483359),(936,247613398103503846055725809668),(939,14942340130748496445506),(941,14610298737421724516418),(943,13429788191944442880044),(973,3136216739298283003933),(1017,468427692124217361),(1021,604181237950323944080945053766),(1028,11327819770381442509541805058016730126481459658758),(1030,562982392772861988),(1050,4563738641),(1078,55531042127892),(1079,1117012568181407864),(1084,1116993323036344440),(1107,76473634987712128990503090),(1122,8389435484),(1123,1024062),(1124,8389058591),(1125,5839167510),(1134,8188125246),(1136,127005875388551),(1137,544969643463712790),(1141,8389361724),(1153,544965795038658580),(1154,495453140528062471),(1167,1139547059529613432),(1170,139104663568468),(1172,262470492037476332793191841836),(1180,3837174991453258162181),(1181,3837377661683833667589),(1193,9335052421375286984858),(1195,843838),(1200,83021986971678),(1204,999899734335545494),(1205,68725986730013),(1209,727939572774486836410090438662),(1212,8389509182),(1217,37480611392548597034950684),(1218,30240126918697),(1219,9002970490152766570589),(1220,270246767659229220),(1222,9335097462319832735908),(1223,279253966913970214),(1238,5839167558),(1242,32946955232168386186657838),(1249,57179973738535),(1251,794716),(1256,477437091677126660),(1258,1135033558257049705),(1261,680015),(1263,563005484463202345),(1266,544968543952085012),(1267,120956816334981),(1281,7674638263315883761806),(1287,31434395851961616512131080),(1289,963886876879233110),(1300,4464494902046164852741),(1317,57181517307945),(1318,1116980128896811128),(1340,824227459406553175),(1342,68725986549789),(1346,1024110),(1352,563007134804508708),(1358,688320656035441644330211852306),(1359,57179168186376),(1372,1134986279256465449),(1373,1116979577396068407),(1381,12282282143),(1386,901211),(1387,1026899886588960809),(1389,614084758006465189480156528760),(1394,1024103),(1396,136354542321748),(1402,6912925734),(1405,1026937271394050132),(1412,4612140914978859687977),(1419,57181114761224),(1425,262470492037476332793527459884),(1426,100612294107223),(1433,1116994974048518160),(1435,50583642480660),(1454,3209985700644520271879),(1456,1116979029250982008),(1461,252559716987521837668862312452),(1463,16912310332),(1465,1135032464650698812),(1469,15302434957),(1485,107),(1505,563007134804607024),(1510,483383),(1519,981886983952621719),(1522,563006585048571945),(1529,17181368479),(1531,486445940870610961),(1534,8389492796),(1537,53332488200209),(1543,6509797393),(1544,66527702081584),(1545,120956950651027),(1546,6509813777),(1550,68725986992208),(1555,999503),(1566,67),(1570,1139548160517644445),(1577,549493036112338997),(1580,47834259185671),(1581,4612230984222426505236),(1582,68725987041360),(1590,10067443733),(1602,60480119644208),(1619,53331011903505),(1622,454893802491289620),(1626,1067474069576982676),(1628,116010960257179),(1629,127005875388591),(1634,5838921747),(1638,124807321936022),(1661,118210252169382),(1662,68726724976693),(1668,60480119504941),(1670,262474118076930293647676858374),(1675,1810529),(1684,1008892638194090080),(1687,8191286718314182787217),(1689,57181517570103),(1692,57179973722149),(1700,843863),(1712,6107619350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x92c3de81f50469 0x1e7459981b9003e 0x22542ac8c150ac6 0x9f4007891f091a) (w 0x2c405a80830fb6 0x3c44a8d491166 0x1f442c8d17024e 0x16e02d804b117e)) (q (w 0x225445b8873019d 0x3a203ec05b001e 0x2c408a83b9053a 0x307445987bd110e) (w 0x15643718d4912d6 0x1acc246800f112a 0x49c02d807d10b2 0x9cc3a0404b8096))) (q (q (w 0x12340c6856280b7 0x279c089879c80fb 0x56205ac50f10e6 0x33e3ce807905b6) (w 0x279c05a822d0f39 0x293406440b58a1e 0x155456d886f0136 0x21cc1c68b2308b2)) (q (w 0x148c463819d116e 0xf6c1c1850f0a26 0x221c1c287bd022a 0x15641f287db076e) (w 0x15ea064c00f112a 0x674107803f0b92 0x434526812481d3 0xb2c09b4105822a)))) (q (q (q (w 0x5841b8804917be 0x21c0bb80f50126 0x4141f287da8093 0x1f43de811501d2) (w 0xedc443804b0a1e 0x3c44a8d491166 0x40455d40f5938e 0x22ca07ac0f5117e)) (q (w 0x216444a8d490482 0x16207ac00f01ea 0x2934264810f079a 0x151426880b5093a) (w 0x45445f8925198a 0x1f6c03e87bd021a 0x12c28780f507ca 0x3c44a83b7110e))) (q (q (w 0x198c1b081c680b3 0x2840678c451306 0x17411688ab0aea 0x2d43ce808900be) (w 0x4b409a810f02c2 0x4340ce8059024e 0x143c03e87bd022a 0x221c1aa804b116e)) (q (w 0x26141f287db076e 0x22546a488b301ea 0x1664e388bf001e 0x12c02c80c9138d) (w 0x1760a1808280b3 0x24c044802111c1 0x2c40b08cb50132 0x32ec0fb4021833a))))) (q (q (q (q (w 0x1dc26483af0cea 0x21e44f38099007e 0x1ef408a819d0042 0x3d4025850f00fa) (w 0x3524459805910b2 0x38c45f8925123e 0xfe4e3800f112a 0x6ec232811d0ac1)) (q (w 0x2cc5f9879d0fb6 0x1acc1be83830dc6 0x12c45b8873007e 0x216400788950ab2) (w 0x1dc1d7403f80b2 0x424030404b8126 0x50c0a6812480b3 0x151c056405f822a))) (q (q (w 0x1de27a88a080c3 0x14dc44a407d807e 0x1ef403e8887001e 0xeb40c980408107) (w 0x1060da81af009e 0x35402783ad04b5 0x2374459408980c6 0xe340278265030e)) (q (w 0x56c04481b50082 0x22ca020c11116c2 0x7b40c3820715ea 0x58c01a408984da) (w 0x5dc0ba819d0136 0x58452681df0112 0x15ac60980850082 0x3bc00788950ace)))) (q (q (q (w 0x228403f88bf0d46 0xa044554035807e 0x22fc03b8887006a 0x20c01f88a100fe) (w 0xfc0078077017a 0xfc57488a0806b 0x50c10c80508083 0xcb400487db0746)) (q (w 0x3c44a8041006a 0x1a8c23283de806b 0x22dc6a489df093e 0x127c62c807f117e) (w 0x225401f88a110b2 0x1f44438035001e 0x18c14e850a806b 0x25a40da809d075e))) (q (q (w 0xe8c5f983490ace 0x14dc3de80350286 0x228400788950082 0xcb4004400f807e) (w 0x15ac5f94009806a 0x1f6c01f88a1001e 0x2601a80410012 0x3e18980c7062d)) (q (w 0x271a004c01b0011 0xca00dc4e5031a 0x241ab82ef0572 0x144c61387568067) (w 0xdf446287330a46 0x6c05d40358d46 0xbbc18b81e7006a 0x240128c3d06ae)))))) (q (q (q (q (q (w 0xca201fc72f0e3a 0x283c131404182aa 0x150445a405185aa 0x1efc00187b080c7) (w 0x1f628989c680ef 0x1fe1398d390635 0x542041c4e3112d 0x133420a4089845e)) (q (w 0xb4013865712e6 0xbbc035800b0002 0xec392890306ae 0x2742000c00913ca) (w 0xec000893b013e 0x1a8c1ab89e50586 0xa4459140278012 0x195c2ce8a9d0942))) (q (q (w 0xec384800b04f6 0x30f44f28903014a 0x261417786a306de 0x6941ad828102d6) (w 0x24a2035c0091452 0x2a1431880bf166e 0x2fc5424099814a 0xdbc47588c70722)) (q (w 0x113432b409b8d46 0xc2409c800b0522 0x26404d837d0076 0x5ac351836f0e16) (w 0x266004835b0502 0x240c052808d0151 0xd6c4c282a118b6 0x3584155408d8012)))) (q (q (q (w 0x18540ff84a7025a 0x241ad8bfd1312 0xba04dc6a305de 0x30f400483850622) (w 0xbc0bc809a805f 0x2461e8465011a 0x36c0288258805f 0x241ad86a306de)) (q (w 0x226c018888e80a3 0xc443d408d8012 0x220204dc00910fa 0x94a04ec009001a) (w 0x222204fc5fd0c02 0x212a050c009001a 0x17fc54240a9801a 0x2d6070885a815b))) (q (q (w 0x244f282951205 0xce402980d08177 0xd5c177838f101a 0x18ec00440bd8012) (w 0x51c5918978817f 0x1b0c1f881cb027a 0x2792063c0090ba6 0xae004823d0056)) (q (w 0x32644c84511159 0x244c7805316d5 0xbc41bd8314819f 0x24a44da817e81ab) (w 0x20c44540db95aa 0x38e076887c81c3 0x1cc207ac10b1121 0xd1c00441018a46))))) (q (q (q (q (w 0x4263078506820b 0x179c584816d0069 0xd6351800906de 0x143c0ea860d046d) (w 0x42e239880d19fa 0xdba087c9db0b1d 0x55a088c7130c9e 0xaa089c50f071a)) (q (w 0x48c05586ef0e32 0x2ae2f280088057 0x874026c04d0011 0x37a090c4ef023b) (w 0xe40f6840302e6 0x19cc317808502c6 0x88c67d814f0162 0xe60e6814b0546))) (q (q (w 0x21b426284a102b9 0x4b607e80bb8176 0x2ee44e80f10175 0x1bc0438a9f0f29) (w 0x2ee05d8160825f 0x4ce00481450345 0x21f41ea812f0176 0x226401c884f09da)) (q (w 0x2ac08e81211136 0x136277804c8073 0x1acc37180ef01c9 0x1a205dc0090d2a) (w 0xf8c26080230c9a 0x7544c68599079a 0xd5c2bc80fd1206 0x33a011c67f0012)))) (q (q (q (w 0x81c09481c10552 0x1f441cb898f11c6 0x8c3d980ff011e 0x13b443e80bb1146) (w 0x15d40fd884f06ae 0x227444d81870d1e 0x2ac01c804d043a 0x12011cc3d0012)) (q (w 0x19a01cc02309ea 0x13600481cd1596 0x9c188848b0205 0x1bbc39186ff000e) (w 0x2a141be86330e56 0xd5c05f810917fa 0x38c307804d0972 0xe443f888315f6))) (q (q (w 0x8c30184cb187a 0x4c25c40278012 0xb43a840138012 0x18240698a9f00e2) (w 0x30f434a806f010e 0x179430186a30996 0x49c1b5404d8012 0x4078804d02c2)) (q (w 0x20439180070bca 0x38c351863b0586 0xe4441801306ae 0x132c0138579030e) (w 0x600480230c06 0x1400084f50a71 0x600480230996 0x1618980d10629))))))) (q (q (q (q (q (q (w 0x1dc3c9811500c1 0x49c12f40078012 0x21c0bb816103da 0x156428240138012) (w 0x3bc03340278012 0x156434a86e30012 0x167c00080090006 0x3bc27687ce8073)) (q (w 0x2434a86e31192 0xe42cf80010ab2 0x59c092404d8d66 0x1e4a030c7cf12c2) (w 0x1840cf8c150092 0x151c074819d0332 0x167c0008559112e 0x13b408a804d0072))) (q (q (w 0x184276807680c3 0x300a030c04d0012 0x12ac3c983cd130e 0x1bc0428087162e) (w 0x1e4a034c0090bca 0x7840098d0d03b2 0x223400d898903aa 0x9fc471820f071e)) (q (w 0x1a40b0812712c2 0x225c340889106ae 0x17942468033009a 0x167c00080610952) (w 0xfa009c0390012 0x3c418a807f01aa 0x179424680330026 0xe42cf80011122)))) (q (q (q (w 0x184177800906ae 0x2cc27f401389da 0x2b2c3e786e309ca 0x156434a884d039a) (w 0x4c004859f0002 0x6e27686b30072 0x1e4c0ce80490331 0x1dc0dd81150a8e)) (q (w 0x2b2c3e784a909ca 0x15644268897039a 0x4c004859f0002 0x4e276801b0072) (w 0x167c000855904dd 0x401880090026 0x4e00480130b3e 0x68421a80551195))) (q (q (w 0x12a43d8401b987a 0xe627a821c8067 0xd9201fca7d0439 0x4542a3816113ce) (w 0xc01380388093 0x34cc05a404d8012 0x4c02689d500c6 0x18a02ac0090006)) (q (w 0x15402680618476 0x1b2a026c0090026 0x36a02ac04d0026 0x30f401585710c5a) (w 0x18ac09182ef0426 0x303c00483570ba6 0x12340918d090262 0x174c17782130c56))))) (q (q (q (q (w 0x2244070800906ae 0x13402a8013111e 0x16403481608057 0x17c56587b103d6) (w 0x2d444b86810286 0x13402a80e10056 0x12401940598012 0x1f3c60a8793010e)) (q (w 0x13444b80e100b2 0x2402a802b016a 0x2d42e98d328057 0x9a019c00900c6) (w 0x220c06340278d66 0x425c86030c76 0xac61e8033004e 0x26b2013c0090026))) (q (q (w 0x22bc00088810036 0x9c196802b0026 0x453c80268003 0x4c01380610012) (w 0x1b8c5f940018012 0x2400084688037 0x13b401840018056 0x8a013c0090002)) (q (w 0x41cb84cb12ae 0x152406280dc8057 0x31b413b80e7010a 0x243d982b101e2) (w 0x227445180010026 0xb7460840318fa2 0xb426180750ebe 0x1c743bb873903ce)))) (q (q (q (w 0xa5439787350e56 0x3c3cd80fd025a 0x18ac48281230062 0x2274099809b0056) (w 0xab461e84ef09da 0xd5c265802305de 0x2ea015c0090002 0x1734000802b09de)) (q (w 0x426580230012 0x13bc4274023804e 0x8e0008023004e 0x13bc27683290119) (w 0x8c0a580130996 0x174c04640238002 0x132c009800909da 0x427780230002))) (q (q (w 0x1aac1bd81648003 0xce406b81290a66 0x30f417783970022 0x4e004800106b6) (w 0x228a011c09d1135 0x9e27684ef0142 0x8a015ca4b0001 0x8e01584ed09de)) (q (w 0x13b442780a90011 0x8e011802b89de 0x238c09488090009 0x44464874d0562) (w 0x26141778013072e 0x16004800106b6 0x5a008c2d90011 0x57c03286af016e)))))) (q (q (q (q (q (w 0x1e4401e86cd012a 0xd6c33f82990c3e 0x143400a80090002 0x14c06c4013820e) (w 0x32b402d838f06c6 0x41ad89850236 0x81c233402d8012 0x13c05c898f1406)) (q (w 0x8cc057838d074a 0xa6400987910aa6 0x1ebc016887f0aea 0x1f340a280230d1e) (w 0x942468883000a 0xd6c276800d1112 0x4e00880090002 0x1c5c395810108e5))) (q (q (w 0x12c427281bf0e22 0xd42468c2710fe 0x4c15086a312d6 0x344c28883000a) (w 0x24000835b187a 0x18c430c401389da 0x2f3436b86d90d52 0x238c08c8001187a)) (q (w 0x30f427787d1072e 0x2e6c27680e31452 0xc600480010026 0x5a019c0130d19) (w 0x2540af8d2900da 0x1b343ca803d0d5e 0xd6c33f82990c3e 0x5427780090002)))) (q (q (q (w 0x2543ca4017868a 0x22641ea81c3106a 0x13bc0008015002e 0x13c05c8268802f) (w 0xf669780af00e6 0x1cfc41a83d51131 0x197c257803d0f2a 0x5c1fe855309ce)) (q (w 0x41ad86950a1a 0x38c011868f0012 0x13bc018814509da 0x254a01ec0130066) (w 0x229c07581b10226 0x2426584ad0aa2 0x14a2026c145033e 0xf34260864d0942))) (q (q (w 0x30f4219861f0b36 0x32e40d7404f8cfe 0x34bc05784e7073e 0x13c062801507fa) (w 0xa640ea8795009a 0xdec48185750cfe 0x1e6c07e88990702 0x13bc01e87b3025a)) (q (w 0x2e6c01881450066 0x41ad80e3130a 0x13b4011868f0012 0x128459140318026) (w 0x1bc4005829118a6 0x3dc1c781850e5e 0xce277887c8017 0x5ac035800b118d))))) (q (q (q (q (w 0x261435181051452 0x167c2658c3d113a 0x4c01882a10066 0x41ad802309da) (w 0x2e01584ef0012 0x12a44e3801d0f5d 0x24276800d0f9a 0xcca006c00b065a)) (q (w 0x1702009c00b0296 0xff41e281d5008a 0x24c2358017054e 0x18843ca86ad05ce) (w 0x1a4c2ba867f0532 0x2c4004800106b6 0x8200bc00b0296 0x8e405380f10a1e))) (q (q (w 0x38c00080170192 0x5e451800b0296 0x542cd8425114d 0x24000835b07c6) (w 0x33418b40158cfe 0x3f404b82a703aa 0x76004800106b6 0x5420f82c70d99)) (q (w 0x1e54173801f003a 0x15d433f82990c42 0x1ecc07e82391132 0x38c00980b1002e) (w 0x52c34988a309da 0x41ad800d0016 0x172009c4ef0012 0x10404e80159a2e)))) (q (q (q (w 0x2c00984ed004e 0x29c1448794802f 0x226c02e850f0116 0x9c00b80e30082) (w 0xd6c00984ef09da 0x2c34980090002 0x21f457280988027 0x461e84ed0fa2)) (q (w 0x13bc00680131736 0x1acc34a801a801b 0x2c00684ef0012 0x2400085e70026) (w 0x1f3c00187dc8017 0xe1a006c00b0012 0xc2a38793021a 0x12009c00b0012))) (q (q (w 0x2400580f50966 0x240c0078808800b 0x2f346628141047a 0x3d41ad8c3d16ba) (w 0x261417780090016 0x2584095400f8002 0x4c03683a5023e 0x8a40b480070f26)) (q (w 0x4542a3836d0332 0x1a042ac8077005a 0x3c44b8025091a 0x3d4002800d0966) (w 0x24000835b0016 0x2400580b50022 0x1392002c00b0072 0x25ac3998715037e)))))))) (q (q (q (q (q (q (w 0xd6c05e80a4800f 0x1a007c0090002 0xd4246888d0962 0x30f44c2896b001e) (w 0x41ad82a10966 0x2c46488910012 0x13542158448800f 0x1bac49c83351ac2)) (q (w 0x3c662872f0122 0x26144b588c7015a 0xbbc5ae82a1187a 0x3e004800106b6) (w 0x1a008cc3d006d 0x1382003c4b3001e 0xe2007cc3d0dd6 0x1e002800b000e))) (q (q (w 0xfc41f582510eb5 0x271c28785230ff6 0x1a14246807d0027 0x41ad8c3d10a2) (w 0x45410e800910aa 0x2134002803f0f56 0xea00bc0070016 0x2f94584816d04a2)) (q (w 0x14000835b002e 0x1c004884d10aa 0xeec27240178016 0x1a8c4b58c27059e) (w 0x1cfc00dc07d187a 0xd6c34a88510d0a 0x87442a80050002 0x1c00b800b0012)))) (q (q (q (w 0x95432884ce802f 0x60c2c283d10d6e 0x2c243078a91027e 0x30f410e801703ba) (w 0x14003884d10aa 0x24000835b0016 0x9bc004400589ea 0x5e002800b000f)) (q (w 0x240058005008e 0x2a14315802e803b 0x74021888301da 0x4002826b002e) (w 0x12a002c00b0012 0x1e4c024819d0196 0x1a0400286950e7e 0x454004800106b6))) (q (q (w 0x5e00588970a8e 0x15ec0ce8b7b0b91 0x225c08a8547002e 0x17403140178016) (w 0x50c4e383290a1e 0x2444b84a9001a 0x5c3d880050016 0x2c43d800b043a)) (q (w 0x5ba006c00b0106 0x5e004800106b6 0x2c00684b3000d 0x2400684b3008e) (w 0x1b8c05940078016 0x1c359800d8d2a 0x9d200ec0050012 0x223415a80570216))))) (q (q (q (q (w 0x321412783cd0b4a 0x1e43f98ca71786 0x44400e879305b6 0x41ad8115091a) (w 0x2244002832d0012 0x2c10e87b1000e 0x2c003821d1426 0x23aa00ec00b0422)) (q (w 0xe1400580a30a4e 0x1e7a003c007003a 0x41ad86950e7e 0x1a1400480070006) (w 0xcb461e8012803b 0x41ad8c5d000a 0x1cfc00d8009000e 0x45434a848d003a))) (q (q (w 0x41ad82570d0a 0x3400240138012 0x240038003001b 0x4e005821d0026) (w 0x2ae43cf82af1159 0x7e004800106b6 0x1e430a8293049d 0x1e5c56b8bf7194e)) (q (w 0x1c04f8005065a 0x86004800106b6 0x7c01082271785 0x87424680090d2a) (w 0x3400440218016 0x1c00180130042 0xb3c2f8400d8012 0x1a8c463810f0036)))) (q (q (q (w 0x1f40888c3d07f2 0x24000835b000e 0x1ee403b8685002e 0x34005821d0012) (w 0x4c2d887b48027 0x87400680770f72 0x3627a80090016 0x270c16a80fb001d)) (q (w 0x123400884830c2a 0xc00e801e801f 0x2c2008c009000e 0x50c03180c104fa) (w 0x19c6a486e30746 0x2c00380090d2a 0x1c0018011000a 0x3cc00740118012))) (q (q (w 0x123c0148b6f01f2 0x87400883850a4e 0xc000835b0016 0x13d40068009000e) (w 0x45c00a80668007 0x222400280e3164a 0x24003807b0006 0x63c5b9400b8016)) (q (w 0x183406f8161199a 0x198418081d501e2 0x20340528cfd06fa 0x2243488051069a) (w 0x22040cf81430746 0x2c35980c300ce 0x1c03d80031106 0x41ad8005065a)))))) (w 0x400485e70012 0x32 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h36 h44 h47 h56 h58 h59 h63 h64 h76 h80 h92 h94 h96 h108 h120 h188
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,(R u1 Z3 1),(R u1 Z3 1)⟩,Z932,Z1810,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z175 76),Z4117,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1065 85),(R u56 (R u36 Z2017 36) 56),(R u121 Z2978 121)⟩,⟨(R Z480 u12 12),(R u121 Z1277 121),(R u37 Z2284 37),Z3415⟩,⟨Z674,Z1517,Z2560,Z3896⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R u101 Z1890 101),Z2797⟩,⟨⟨(R Z296 u69 69),Z4138,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1108 85),(R u57 Z2070 57),Z3105⟩,⟨Z504,(R (R Z1335 u92 92) u94 94),Z2342,Z3496⟩,⟨Z727,(R u96 Z1584 96),Z2606,Z3940⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1000,(R u37 Z1914 37),(R u56 Z2863 56)⟩,⟨(R Z375 u136 136),(R u85 Z1158 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3186⟩,⟨(R u76 Z543 76),Z1378,Z2369,Z3602⟩,⟨(R (R Z800 u12 12) u32 32),(R u37 (R u1 Z1677 1) 37),Z2646,Z3961⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4083,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1031,(R u37 Z1971 37),(R u121 Z2934 121)⟩,⟨(R u65 Z434 65),(R u96 Z1216 96),(R u108 Z2203 108),(R u96 Z3309 96)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u21 Z1449 21),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3670⟩,⟨Z901,Z1758,Z2662,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4006,(R u1 Z10 1),(R u1 Z10 1)⟩,Z941,(R Z1815 u100 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z190 u100 100),Z4122,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1073 85),(R u56 Z2025 56),(R u121 Z2982 121)⟩,⟨(R u76 Z489 76),Z1294,(R u101 Z2317 101),Z3425⟩,⟨Z684,(R Z1521 u32 32),(R (R Z2567 u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4028,(R u1 Z39 1),(R u1 Z39 1)⟩,Z979,(R u101 Z1895 101),Z2806⟩,⟨⟨Z332,Z4143,Z332,Z332⟩,Z1129,(R u121 Z2096 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z524,(R Z1339 u94 94),Z2346,Z3506⟩,⟨Z765,Z1596,(R (R Z2616 u59 59) u179 179),Z3944⟩⟩,⟨⟨⟨Z88,Z4052,Z88,Z88⟩,(R Z1011 u148 148),(R u101 Z1935 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z385,(R u85 Z1168 85),Z2168,(R Z3207 u94 94)⟩,⟨(R u76 Z547 76),(R Z1388 u92 92),Z2375,Z3610⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),(R u36 Z2650 36),Z3965⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1039 u92 92),(R u101 Z1986 101),(R u121 Z2938 121)⟩,⟨(R u65 Z443 65),(R u96 Z1225 96),(R u108 Z2250 108),Z3319⟩,⟨Z647,(R u21 Z1461 21),(R u108 Z2472 108),Z3756⟩,⟨Z908,Z1765,(R u56 (R u36 Z2666 36) 56),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,Z953,(R u36 Z1831 36),(R u56 Z2765 56)⟩,⟨⟨Z285,Z4127,Z285,Z285⟩,(R u21 Z1078 21),(R u56 (R u36 Z2030 36) 56),(R u121 Z3040 121)⟩,⟨(R u76 Z496 76),Z1305,Z2330,Z3470⟩,⟨Z690,(R u63 Z1569 63),Z2586,Z3907⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4034,(R Z61 u130 130),(R Z61 u130 130)⟩,Z983,(R u101 (R Z1904 u69 69) 101),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z343,Z4149,Z343,Z343⟩,(R u21 Z1140 21),Z2112,(R Z3155 u127 127)⟩,⟨Z530,Z1353,Z2351,Z3522⟩,⟨(R Z773 u80 80),(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2630,Z3951⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4057,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1015 u148 148),(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨(R Z403 u80 80),Z1180,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R u63 Z3226 63)⟩,⟨Z555,(R Z1392 u92 92),Z2421,Z3641⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1724 36),(R u56 Z2654 56),Z3972⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4094,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1045 21),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨Z459,(R u57 Z1242 57),(R u108 (R u76 Z2259 76) 108),Z3325⟩,⟨Z654,(R u85 Z1487 85),(R u57 Z2490 57),Z3773⟩,⟨Z923,(R u36 Z1773 36),Z2682,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,Z959,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u56 Z2769 56)⟩,⟨⟨Z290,Z4133,Z290,Z290⟩,(R u21 Z1085 21),(R (R Z2062 u100 100) u120 120),(R u108 Z3090 108)⟩,⟨(R u76 Z500 76),(R (R Z1313 u58 58) u154 154),Z2336,Z3488⟩,⟨(R (R Z720 u80 80) u94 94),(R u63 Z1573 63),Z2591,Z3911⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,(R u37 Z1908 37),Z2851⟩,⟨⟨(R Z349 u69 69),Z4157,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),Z2126,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z534 u12 12),(R (R Z1364 u59 59) u155 155),Z2361,Z3546⟩,⟨Z781,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z2642,Z3955⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4062,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1022,Z1958,(R u121 Z2930 121)⟩,⟨(R u1 Z408 1),(R u56 Z1198 56),(R u108 Z2198 108),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z564,Z1403,Z2435,Z3663⟩,⟨Z896,(R u36 Z1728 36),(R u56 Z2658 56),Z3976⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4100,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1060 85),(R u101 Z2000 101),(R u121 Z2973 121)⟩,⟨Z476,(R u121 Z1265 121),(R u108 (R u76 Z2268 76) 108),Z3355⟩,⟨(R Z669 u69 69),(R Z1496 u94 94),Z2541,Z3823⟩,⟨Z927,Z1785,(R (R Z2699 u100 100) u120 120),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4003,(R u1 Z5 1),(R u1 Z5 1)⟩,Z933,Z1811,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u76 Z178 76),Z4118,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1066 85),(R u56 Z2019 56),(R u121 Z2979 121)⟩,⟨(R Z481 u12 12),(R u121 Z1280 121),(R (R Z2299 u47 47) u173 173),Z3417⟩,⟨Z677,Z1518,(R (R Z2562 u58 58) u178 178),Z3897⟩⟩,⟨⟨⟨Z35,Z4025,Z35,Z35⟩,Z970,(R u101 Z1891 101),Z2799⟩,⟨⟨(R Z298 u69 69),Z4139,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),(R u57 Z2074 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z505,(R (R Z1336 u92 92) u94 94),Z2343,Z3500⟩,⟨Z730,(R u96 Z1585 96),Z2610,Z3941⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1001,(R u101 Z1932 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R Z376 u136 136),(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3198⟩,⟨(R u76 Z544 76),Z1381,Z2371,Z3604⟩,⟨Z830,(R u37 (R u1 Z1678 1) 37),Z2647,Z3962⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1034,(R u37 Z1974 37),(R u121 Z2935 121)⟩,⟨(R u65 Z437 65),(R u96 Z1219 96),(R u108 Z2205 108),(R (R Z3311 u120 120) u127 127)⟩,⟨Z619,(R u21 Z1452 21),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3742⟩,⟨Z902,(R Z1760 u100 100),(R u36 Z2663 36),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4007,(R u1 Z15 1),(R u1 Z15 1)⟩,Z943,(R u36 Z1819 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z247,Z4124,Z247,Z247⟩,(R u85 (R Z1075 u69 69) 85),(R u56 Z2027 56),(R u121 Z3027 121)⟩,⟨Z491,Z1296,(R u101 Z2320 101),Z3427⟩,⟨Z686,(R Z1524 u32 32),Z2574,Z3901⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4029,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,(R u101 Z1896 101),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z333,Z4145,Z333,Z333⟩,(R u21 Z1130 21),(R u121 Z2100 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z525,(R (R Z1340 u92 92) u94 94),Z2347,Z3517⟩,⟨Z766,(R Z1605 u127 127),(R (R Z2618 u59 59) u179 179),Z3945⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4054,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1012 u148 148),(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨Z391,(R u85 Z1169 85),Z2170,(R Z3208 u94 94)⟩,⟨(R u76 Z548 76),(R Z1389 u92 92),Z2376,Z3611⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2651,Z3968⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1040 u92 92),(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨(R u65 Z449 65),(R Z1231 u120 120),(R u108 Z2252 108),Z3321⟩,⟨Z648,(R u21 Z1462 21),(R u108 Z2473 108),Z3765⟩,⟨Z920,(R u36 Z1770 36),(R u36 Z2667 36),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u56 Z2766 56)⟩,⟨⟨Z287,Z4128,Z287,Z287⟩,(R u21 Z1080 21),(R u56 Z2031 56),(R u121 Z3041 121)⟩,⟨(R u76 Z497 76),(R (R Z1310 u58 58) u154 154),Z2332,Z3471⟩,⟨Z702,Z1570,Z2588,Z3908⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4036,(R u65 Z62 65),(R u65 Z62 65)⟩,Z985,Z1905,(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z344,Z4151,Z344,Z344⟩,(R u21 Z1141 21),Z2117,Z3158⟩,⟨Z531,Z1355,Z2353,Z3524⟩,⟨(R Z774 u80 80),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z2636,Z3952⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1016,(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨(R Z404 u80 80),Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z556,Z1393,Z2426,Z3645⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1725 36),(R u36 Z2655 36),Z3973⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4097,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1052 21),(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨Z465,(R u57 Z1245 57),(R u108 Z2261 108),Z3327⟩,⟨Z656,(R u85 Z1488 85),Z2511,Z3774⟩,⟨Z924,(R u36 Z1774 36),Z2688,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,Z962,(R u37 Z1885 37),Z2770⟩,⟨⟨Z291,Z4134,Z291,Z291⟩,(R u85 Z1103 85),(R (R Z2063 u100 100) u120 120),(R u108 Z3092 108)⟩,⟨(R u76 Z501 76),(R (R Z1314 u58 58) u154 154),Z2339,Z3489⟩,⟨(R (R Z721 u80 80) u94 94),(R Z1574 u32 32),Z2592,Z3913⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,(R u65 Z66 65),(R u65 Z66 65)⟩,Z991,(R u37 Z1910 37),(R (R Z2854 u120 120) u127 127)⟩,⟨⟨(R Z352 u69 69),Z4158,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1154 u151 151),Z2135,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z539 76),(R (R Z1365 u59 59) u155 155),Z2362,Z3582⟩,⟨Z786,Z1659,Z2643,Z3956⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4063,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1025,(R u37 Z1959 37),(R u121 Z2931 121)⟩,⟨(R u1 Z420 1),(R u56 Z1201 56),(R u108 Z2200 108),Z3302⟩,⟨(R u108 (R u76 Z595 76) 108),Z1409,Z2450,Z3665⟩,⟨Z897,Z1729,(R u56 (R u36 Z2659 36) 56),Z3978⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4114,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1061 85),Z2009,(R u121 Z2974 121)⟩,⟨Z477,(R u121 Z1268 121),(R u108 (R Z2270 u100 100) 108),Z3384⟩,⟨(R Z670 u69 69),Z1506,Z2547,Z3854⟩,⟨Z928,Z1791,Z2700,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4004,(R u1 Z6 1),(R u1 Z6 1)⟩,Z934,(R Z1813 u100 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z181 76),Z4119,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1068 85),(R u36 Z2022 36),(R u121 Z2980 121)⟩,⟨(R u76 Z486 76),Z1282,(R u101 Z2304 101),Z3422⟩,⟨Z678,Z1519,(R (R Z2563 u58 58) u178 178),Z3898⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4026,(R u1 Z37 1),(R u1 Z37 1)⟩,Z971,(R u101 Z1892 101),(R Z2802 u120 120)⟩,⟨⟨(R Z326 u5 5),Z4141,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1112 85),(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨Z510,(R (R Z1337 u92 92) u94 94),Z2344,Z3501⟩,⟨Z736,(R u96 Z1587 96),Z2613,Z3942⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4047,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1006,(R u101 Z1933 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R Z377 u136 136),(R u85 Z1166 85),(R u108 Z2147 108),Z3205⟩,⟨(R u76 Z545 76),Z1384,Z2372,Z3606⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),(R u56 Z2648 56),Z3963⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1036 u92 92),(R (R Z1983 u47 47) u167 167),(R u121 Z2936 121)⟩,⟨(R u65 Z440 65),Z1220,Z2214,Z3317⟩,⟨Z621,(R u21 Z1456 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩,⟨Z903,(R Z1761 u100 100),(R u56 (R u36 Z2664 36) 56),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,(R u36 Z1822 36),Z2753⟩,⟨⟨Z262,Z4125,Z262,Z262⟩,Z1076,(R u56 (R u36 Z2028 36) 56),(R u121 Z3029 121)⟩,⟨Z492,Z1300,Z2325,Z3430⟩,⟨Z687,Z1553,Z2580,Z3902⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4031,(R u1 Z44 1),(R u1 Z44 1)⟩,Z981,(R u101 Z1898 101),(R u56 Z2812 56)⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,(R u21 Z1131 21),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨Z528,Z1341,Z2348,Z3519⟩,⟨(R Z771 u80 80),(R u96 Z1641 96),(R (R Z2619 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4055,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1013 u148 148),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨(R Z400 u80 80),(R u85 Z1170 85),Z2185,(R Z3209 u94 94)⟩,⟨Z550,(R Z1390 u92 92),Z2377,Z3613⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,(R u56 Z2652 56),Z3970⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R Z1041 u92 92),(R u101 Z1988 101),(R u121 Z2940 121)⟩,⟨(R u65 Z450 65),Z1235,(R u108 (R u76 Z2253 76) 108),Z3322⟩,⟨Z650,(R Z1470 u157 157),(R u108 Z2478 108),Z3767⟩,⟨Z921,(R u36 Z1771 36),Z2675,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,Z956,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u56 Z2767 56)⟩,⟨⟨Z288,Z4130,Z288,Z288⟩,(R u21 Z1081 21),Z2046,Z3052⟩,⟨(R u76 Z498 76),(R (R Z1311 u58 58) u154 154),Z2333,Z3473⟩,⟨Z715,(R u63 Z1571 63),Z2589,Z3909⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,Z988,(R u37 Z1906 37),(R u63 Z2823 63)⟩,⟨⟨Z346,Z4152,Z346,Z346⟩,(R u21 Z1142 21),Z2122,Z3166⟩,⟨Z532,Z1358,Z2354,Z3525⟩,⟨(R Z775 u80 80),(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2639,Z3953⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4059,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1018,(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨(R Z405 u80 80),(R u56 Z1189 56),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z557,Z1396,(R Z2429 u127 127),Z3651⟩,⟨Z883,(R u36 Z1726 36),Z2656,Z3974⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4098,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1053 21),(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨Z466,(R u57 Z1248 57),(R u108 (R u76 Z2262 76) 108),Z3328⟩,⟨(R Z666 u69 69),(R u85 Z1490 85),(R u121 Z2516 121),Z3816⟩,⟨Z925,(R u36 Z1775 36),(R (R Z2694 u100 100) u120 120),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R u37 (R Z1888 u5 5) 37),Z2778⟩,⟨⟨Z293,Z4135,Z293,Z293⟩,(R u85 Z1105 85),Z2064,(R u108 Z3095 108)⟩,⟨Z502,Z1322,Z2340,Z3491⟩,⟨(R (R Z723 u80 80) u94 94),(R u96 Z1580 96),Z2593,Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,(R u37 Z1911 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z353,Z4159,Z353,Z353⟩,(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z541 76),(R (R Z1366 u59 59) u155 155),Z2365,Z3598⟩,⟨Z792,(R u37 (R u1 Z1666 1) 37),Z2644,Z3958⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,(R u37 Z1961 37),(R u121 Z2932 121)⟩,⟨(R u1 Z421 1),(R Z1203 u32 32),(R u108 Z2201 108),(R u96 Z3303 96)⟩,⟨(R u108 (R u76 Z600 76) 108),(R (R Z1417 u12 12) u32 32),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3666⟩,⟨Z898,Z1737,(R u56 Z2660 56),Z3979⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4115,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1062 85),Z2011,(R u121 Z2976 121)⟩,⟨Z478,(R u121 Z1271 121),Z2276,Z3385⟩,⟨Z671,Z1507,Z2548,Z3866⟩,⟨Z929,Z1808,(R u37 (R u21 Z2710 21) 37),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4005,(R u1 Z9 1),(R u1 Z9 1)⟩,Z936,(R Z1814 u100 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z184 76),Z4121,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1069 85),(R u56 (R u36 Z2023 36) 56),(R u121 Z2981 121)⟩,⟨(R u76 Z488 76),Z1288,(R u101 Z2311 101),Z3424⟩,⟨Z683,Z1520,(R (R Z2565 u58 58) u178 178),Z3899⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4027,(R u1 Z38 1),(R u1 Z38 1)⟩,Z972,(R u101 Z1894 101),(R Z2803 u120 120)⟩,⟨⟨Z331,Z4142,Z331,Z331⟩,(R Z1128 u94 94),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨Z512,(R Z1338 u92 92),Z2345,Z3505⟩,⟨Z762,Z1591,(R (R Z2615 u59 59) u179 179),Z3943⟩⟩,⟨⟨⟨Z87,Z4048,Z87,Z87⟩,Z1007,(R u101 Z1934 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R Z379 u136 136),(R u85 Z1167 85),(R u108 Z2154 108),(R Z3206 u94 94)⟩,⟨(R u76 Z546 76),Z1385,Z2374,Z3608⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2649,Z3964⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1037 u92 92),(R u101 Z1985 101),(R u121 Z2937 121)⟩,⟨(R u65 Z441 65),(R u96 Z1222 96),Z2222,Z3318⟩,⟨Z645,(R u21 Z1458 21),(R u108 Z2467 108),Z3749⟩,⟨Z906,(R Z1762 u100 100),(R u56 Z2665 56),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4011,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u36 Z1825 36),(R u56 Z2764 56)⟩,⟨⟨Z284,Z4126,Z284,Z284⟩,(R u21 Z1077 21),(R u36 Z2029 36),(R u121 Z3039 121)⟩,⟨Z495,Z1302,Z2329,Z3469⟩,⟨Z688,(R u63 Z1566 63),Z2583,Z3905⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,(R u101 Z1901 101),(R u56 Z2813 56)⟩,⟨⟨Z335,Z4148,Z335,Z335⟩,(R u21 Z1133 21),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨Z529,Z1347,Z2349,Z3521⟩,⟨(R Z772 u80 80),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z2629,Z3950⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4056,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1014 u148 148),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨(R Z401 u80 80),(R u85 Z1171 85),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R Z3210 u94 94)⟩,⟨Z554,(R Z1391 u92 92),Z2415,Z3632⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1723 36),(R u56 (R u36 Z2653 36) 56),Z3971⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R u21 Z1044 21),(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨Z455,(R u57 Z1239 57),(R u108 (R u76 Z2256 76) 108),Z3323⟩,⟨Z651,(R u85 Z1484 85),Z2488,Z3769⟩,⟨Z922,(R u36 Z1772 36),Z2677,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u56 Z2768 56)⟩,⟨⟨Z289,Z4131,Z289,Z289⟩,(R u21 Z1083 21),(R (R Z2058 u100 100) u120 120),(R u108 Z3084 108)⟩,⟨(R u76 Z499 76),(R (R Z1312 u58 58) u154 154),Z2335,Z3475⟩,⟨(R (R Z718 u80 80) u94 94),(R u63 Z1572 63),Z2590,Z3910⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R u37 Z1907 37),(R u63 Z2824 63)⟩,⟨⟨(R Z348 u69 69),Z4156,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1143 21),Z2124,Z3168⟩,⟨(R Z533 u12 12),(R (R Z1363 u59 59) u155 155),Z2358,Z3545⟩,⟨Z779,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2641,Z3954⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4060,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z406,(R u56 Z1195 56),(R u108 Z2197 108),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z558,Z1398,(R Z2432 u127 127),Z3661⟩,⟨Z894,(R u36 Z1727 36),(R u36 Z2657 36),Z3975⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4099,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1999 101),(R u121 Z2945 121)⟩,⟨Z469,(R u57 Z1251 57),(R u108 (R u76 Z2265 76) 108),Z3351⟩,⟨(R Z668 u69 69),(R u85 Z1493 85),Z2537,Z3817⟩,⟨Z926,Z1782,(R (R Z2698 u100 100) u120 120),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,(R u101 Z1889 101),Z2796⟩,⟨⟨(R Z295 u69 69),Z4136,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1106 85),(R u57 Z2067 57),(R Z3100 u92 92)⟩,⟨Z503,Z1334,Z2341,Z3495⟩,⟨Z724,(R u96 Z1582 96),Z2594,Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,(R u37 Z1913 37),(R u56 Z2862 56)⟩,⟨⟨Z370,Z4165,Z370,Z370⟩,(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z542 76),(R (R Z1367 u59 59) u155 155),Z2367,Z3601⟩,⟨(R (R Z798 u12 12) u32 32),(R u37 (R u1 Z1672 1) 37),Z2645,Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4082,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1028,(R u37 Z1970 37),(R u121 Z2933 121)⟩,⟨(R Z429 u137 137),(R u96 Z1213 96),(R u108 Z2202 108),(R u96 Z3306 96)⟩,⟨(R u108 (R u76 Z606 76) 108),Z1447,(R (R (R Z2457 u44 44) u47 47) u176 176),Z3668⟩,⟨Z899,Z1757,(R u36 Z2661 36),Z3981⟩⟩,⟨⟨⟨Z173,Z4116,Z173,Z173⟩,(R u85 Z1064 85),(R u36 Z2016 36),(R u121 Z2977 121)⟩,⟨Z479,(R u121 Z1274 121),(R u37 Z2281 37),Z3412⟩,⟨Z672,Z1510,Z2551,Z3868⟩,⟨Z930,Z1809,(R u37 (R u21 Z2716 21) 37),Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
