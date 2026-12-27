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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 56628003282983) (lf 1035941177349128326) (lf 8389501005)) (node (node (lf 11342520453) (lf 123159530176596) (lf 11342520453) (lf 11342520453)) (lf 1925295) (lf 123159329751184) (lf 16577781943)) (node (lf 10537312403) (lf 12550824083) (lf 68725987057693) (lf 3293467)) (node (lf 33537319477269) (lf 11658900734477227950108) (lf 9003074085041039229124) (lf 3187075))) (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 127004935774343) (lf 1925327) (lf 909359)) (node (node (lf 87420906365063) (lf 15033262176) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 1744981) (lf 1135045110511911098)) (node (lf 1237015) (lf 99517749035156) (lf 139103053717709) (lf 3326247)) (node (lf 87421577519247) (lf 12819226783) (lf 131407143297191) (lf 136349106503696))) (node (node (node (lf 13221666949) (lf 125356405981236) (lf 13221666949) (lf 13221666949)) (lf 3837174995301750325284) (lf 13758931085) (lf 811091)) (node (node (lf 114910844559497) (lf 138555109113976) (lf 114910844559497) (lf 114910844559497)) (lf 12819243183) (lf 47834259308566) (lf 1007727)) (node (lf 14429642887) (lf 855784546461073558) (lf 6107619359) (lf 3326269)) (node (lf 417827) (lf 1614019) (lf 66527500754985) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 14227767363) (lf 13355835527) (lf 13355835527)) (lf 1044931881915957384) (lf 1071971074416623758) (lf 1859795)) (node (lf 12013707411) (lf 11879686313) (lf 1007707) (lf 3318163)) (node (lf 10404369013426501148690) (lf 4501284810151336230938) (lf 1859683) (lf 3342667)) (node (lf 99517413531813) (lf 954875284410613892) (lf 136355080093924) (lf 138549069316126)))) (node (node (node (node (lf 286727) (lf 15436374118) (lf 286727) (lf 286727)) (lf 30239724199943) (lf 5436383241) (lf 68726792429613)) (node (node (lf 86321394720901) (lf 15772319828) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 6107603027) (lf 17249018101)) (node (lf 117108525670547) (lf 33538661834773) (lf 68725718491165) (lf 3293473)) (node (lf 51131384569877) (lf 34638576148511) (lf 9003074083391570215076) (lf 9663963152))) (node (node (node (lf 4630585349) (lf 125355600674856) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 1679437) (lf 131407344877742)) (node (node (lf 113810124972175) (lf 126459138850916) (lf 113810124972175) (lf 113810124972175)) (lf 1062946280693858444) (lf 50583239802948) (lf 68727664902236)) (node (lf 47830836371463) (lf 134152566636692) (lf 8265136760400524181660) (lf 3260715)) (node (lf 87421510402190) (lf 17248542897) (lf 9076843046387410583718) (lf 10940022812))) (node (node (node (lf 1543577607) (lf 136351522422836) (lf 1543577607) (lf 1543577607)) (lf 3837174995301750308872) (lf 1695823) (lf 2023669)) (node (lf 936845489248256136) (lf 11745419407) (lf 15101255893) (lf 8188182590)) (node (lf 118209782145171) (lf 1107989974220062870) (lf 712735) (lf 3178821)) (node (lf 1466531) (lf 1613893) (lf 7047258153) (lf 92369580261406))) (node (node (node (lf 7305658333200028598407) (lf 15033172035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483373) (lf 6510223439) (lf 16980582645)) (node (lf 14161240211) (lf 1466419) (lf 1810525) (lf 3178765)) (node (lf 102814874558611) (lf 12550824091) (lf 8634112179769926238370) (lf 3342685)) (node (lf 125906229469349) (lf 6912860231) (lf 893035) (lf 12080930868)))) (node (node (node (node (lf 1204357) (lf 1925283) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 57179973910536) (lf 139104127393965)) (node (node (lf 112711552868493) (lf 125358687682646) (lf 112711552868493) (lf 112711552868493)) (lf 7315267629) (lf 6107586579) (lf 2056315)) (node (lf 14295474325) (lf 33538661720085) (lf 139103322218715) (lf 3227941)) (node (lf 121506572181645) (lf 4228309039) (lf 56631493189671) (lf 100065222246416))) (node (node (node (lf 9463472261) (lf 136350717116456) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 6241755205) (lf 7449747505)) (node (node (lf 927828394321764486) (lf 138553766936676) (lf 927828394321764486) (lf 927828394321764486)) (lf 7449485359) (lf 14295916693) (lf 68726725247036)) (node (lf 10256777031044682629126) (lf 279253966913945638) (lf 794715) (lf 3211569)) (node (lf 53328528793629) (lf 17181425840) (lf 7047274597) (lf 13087506460))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 128104447402121) (lf 7449731143) (lf 2007219)) (node (lf 3422724115) (lf 16040452239) (lf 2040023) (lf 141304157634784)) (node (lf 118209782145159) (lf 66524279136297) (lf 6510321745) (lf 3227975)) (node (lf 55528357437477) (lf 6778691653) (lf 991337) (lf 116558836432926))) (node (node (node (lf 1140924421) (lf 1925187) (lf 1140924421) (lf 1140924421)) (lf 876603) (lf 5436448785) (lf 16980549845)) (node (lf 46731190509587) (lf 3959873587) (lf 68725718605909) (lf 3326229)) (node (lf 120409073901723) (lf 68723570860085) (lf 55531981545509) (lf 3195235)) (node (lf 125905692565637) (lf 56630687948871) (lf 1941739) (lf 1597475)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 1794253) (lf 909415)) (node (node (lf 918820095555379332) (lf 136353804124246) (lf 918820095555379332) (lf 918820095555379332)) (lf 7315234829) (lf 14295916691) (lf 1007707)) (node (lf 99516339626117) (lf 270245118056103956) (lf 139103322218709) (lf 3211559)) (node (lf 120956816359564) (lf 12819325111) (lf 495453140528185382) (lf 123154966773776))) (node (node (node (lf 10000375941) (lf 13087703092) (lf 10000375941) (lf 10000375941)) (lf 31339370061861) (lf 3984911095072614285324) (lf 59380607877168)) (node (node (lf 26940249612297) (lf 16643981419) (lf 26940249612297) (lf 26940249612297)) (lf 4228243471) (lf 1761367) (lf 1153060609606975708)) (node (lf 10671546503) (lf 279253416822489110) (lf 794703) (lf 3211577)) (node (lf 1297089471455674384) (lf 565315) (lf 8121032807) (lf 125354795368476))) (node (node (node (lf 11208302727) (lf 12214689846) (lf 11208302727) (lf 11208302727)) (lf 128104984289417) (lf 14027448463) (lf 2023603)) (node (lf 5570224147) (lf 3288670225) (lf 136354475983060) (lf 3227907)) (node (lf 1220745) (lf 4228358203) (lf 15101305041) (lf 3195211)) (node (lf 55528894341157) (lf 55531042021381) (lf 136904835916005) (lf 126454441230366))) (node (node (node (lf 9731907719) (lf 16644595832) (lf 9731907719) (lf 9731907719)) (lf 1532077) (lf 6510223377) (lf 16443416757)) (node (lf 46732801187861) (lf 12550840499) (lf 68725987057749) (lf 3277079)) (node (lf 1286173) (lf 68723570810909) (lf 468429893160960036) (lf 3309933)) (node (lf 8412526040113556504708) (lf 118211393151111) (lf 1941613) (lf 14228414548))))) (node (node (node (node (node (lf 155653) (lf 15301640227) (lf 155653) (lf 155653)) (lf 30239321546759) (lf 5436399685) (lf 8389500973)) (node (node (lf 11342585993) (lf 125358553464916) (lf 11342585993) (lf 11342585993)) (lf 1532067) (lf 123159329734800) (lf 16577650871)) (node (lf 12147925139) (lf 6863008549520194945170) (lf 68725718556749) (lf 3178785)) (node (lf 33537319477261) (lf 11658900734477227884572) (lf 9003074085041039229092) (lf 3219847))) (node (node (node (lf 1089541) (lf 116559507521576) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 1794243) (lf 7449927759)) (node (node (lf 96216999387271) (lf 15772418144) (lf 96216999387271) (lf 96216999387271)) (lf 11611185293) (lf 51132995625029) (lf 2072701)) (node (lf 30238650327059) (lf 134152566751396) (lf 139103053717661) (lf 3162411)) (node (lf 105014032031895) (lf 105015911309471) (lf 9076870068535266394310) (lf 138548129792016))) (node (node (node (lf 13221798021) (lf 126455917625396) (lf 13221798021) (lf 13221798021)) (lf 3837138962656239321096) (lf 15906611405) (lf 811059)) (node (lf 792713258540826760) (lf 11879702671) (lf 14430134471) (lf 8255299647)) (node (lf 14429905047) (lf 1107989974220161190) (lf 745503) (lf 3277119)) (node (lf 811043) (lf 1630403) (lf 7047274537) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 14228676692) (lf 11208417415) (lf 11208417415)) (lf 1044931881915941000) (lf 1712209) (lf 1859763)) (node (lf 14161191059) (lf 11879686289) (lf 14832853147) (lf 3326211)) (node (lf 87421711769747) (lf 12819325107) (lf 6913040483) (lf 3277139)) (node (lf 95119098552453) (lf 1026932878448541828) (lf 136355080093864) (lf 11274616867)))) (node (node (node (node (lf 286739) (lf 876579) (lf 286739) (lf 286739)) (lf 56628540203047) (lf 57179973926980) (lf 110016824868412175078228012)) (node (node (lf 95117487743109) (lf 136353669906516) (lf 95117487743109) (lf 95117487743109)) (lf 3288703013) (lf 5704933395) (lf 16712114409)) (node (lf 117110136283283) (lf 29140480991253) (lf 105180088500219139439820828) (lf 3326241)) (node (lf 2213753419977885646860) (lf 4228341815) (lf 9003074085041038983332) (lf 10939924496))) (node (node (node (lf 2483200005) (lf 126455112319016) (lf 2483200005) (lf 2483200005)) (lf 8486285992611741450374) (lf 5436448837) (lf 131407344681134)) (node (node (lf 96217938911367) (lf 15301697636) (lf 96217938911367) (lf 96217938911367)) (lf 1433647) (lf 50583239802900) (lf 68727664902204)) (node (lf 47832447049751) (lf 1499191) (lf 9298167940976811344028) (lf 3309867)) (node (lf 104464276209814) (lf 1556656) (lf 9076870068535266164902) (lf 92369446043676))) (node (node (node (lf 2617319431) (lf 138550545711156) (lf 2617319431) (lf 2617319431)) (lf 97318121824421) (lf 5436465223) (lf 2056437)) (node (lf 936845489248239752) (lf 16040452263) (lf 16711868629) (lf 17249050873)) (node (lf 100615985488007) (lf 9076653868811560468630) (lf 647199) (lf 3227973)) (node (lf 1859747) (lf 5704884293) (lf 8121032805) (lf 98966650126366))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 483375) (lf 6510223437) (lf 16712114405)) (node (lf 7748434236364146507923) (lf 3691421747) (lf 53332555817045) (lf 3178773)) (node (lf 120409073885339) (lf 16845856923) (lf 1876069) (lf 3211615)) (node (lf 125905424130181) (lf 6912925767) (lf 909419) (lf 12214255651)))) (node (node (node (node (lf 1335429) (lf 16643981347) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 1067481769849749676)) (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 4094009381) (lf 102157552558725185994768402) (lf 1024123)) (node (lf 12147925125) (lf 270246767524986916) (lf 123709890977949) (lf 3260709)) (node (lf 86321998758028) (lf 4228309023) (lf 495453140528414790) (lf 13087408144))) (node (node (node (lf 10000343173) (lf 138549740404776) (lf 10000343173) (lf 10000343173)) (lf 31338833174565) (lf 7315497029) (lf 60480388137040)) (node (node (lf 927837190414786694) (lf 15772467302) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243495) (lf 14832804037) (lf 141304224653533)) (node (lf 10671546515) (lf 279253966913945622) (lf 6510272591) (lf 3326257)) (node (lf 53328528793617) (lf 17181425840) (lf 66527500755045) (lf 116558702215196))) (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (lf 97318121808009) (lf 909391) (lf 2056439)) (node (lf 5570207763) (lf 1450033) (lf 1843413) (lf 3162371)) (node (lf 7896026205551422750854) (lf 66524279119913) (lf 6510321697) (lf 3293511)) (node (lf 29139809902597) (lf 5704818693) (lf 8121032745) (lf 117658348077086))) (node (node (node (lf 2751537157) (lf 1597547) (lf 2751537157) (lf 2751537157)) (lf 10994736881380318609442) (lf 794705) (lf 16980549813)) (node (lf 46732801122323) (lf 3691405331) (lf 51133398294557) (lf 3162391)) (node (lf 981871590655615122) (lf 68723570860061) (lf 59930162274341) (lf 3228003)) (node (lf 125906229436549) (lf 56630687883271) (lf 1958123) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 98967321215016) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 1925325) (lf 7449927759)) (node (node (lf 918828891648401540) (lf 138552827412566) (lf 918828891648401540) (lf 918828891648401540)) (lf 3984766962290204639244) (lf 14698602707) (lf 1007675)) (node (lf 117108525670533) (lf 270246767524872212) (lf 139103322218701) (lf 3227943)) (node (lf 1302559) (lf 12819325087) (lf 135805324288167) (lf 125353990062096))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (lf 26940786647049) (lf 14027432133) (lf 1007715)) (node (node (lf 2951623176328392572936) (lf 16644923512) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 7449600047) (lf 5839151127) (lf 1153060609606910172)) (node (lf 12282224791) (lf 100617327796375) (lf 6510207007) (lf 3178813)) (node (lf 1335331) (lf 581699) (lf 860263) (lf 126454307012636))) (node (node (node (lf 13355786375) (lf 15772074038) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 16040714439) (lf 2056419)) (node (lf 3025491222364862709779) (lf 11215841098488869093392) (lf 1794139) (lf 3252619)) (node (lf 10067542152) (lf 4094124083) (lf 17248821469) (lf 3244363)) (node (lf 55528894275589) (lf 97926681115943859833552900) (lf 128108608659625) (lf 10604077086))) (node (node (node (lf 92918464454791) (lf 16912449603) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 123709085573265) (lf 16712130791)) (node (lf 46732801122309) (lf 12148170899) (lf 53332555767837) (lf 3293463)) (node (lf 18143888236565) (lf 68723570745373) (lf 486445941139210276) (lf 3342701)) (node (lf 1368103) (lf 127007486173319) (lf 8389501029) (lf 14362001443))))) (node (node (node (node (node (lf 286725) (lf 15302156388) (lf 286725) (lf 286725)) (lf 56628540153895) (lf 4765294601) (lf 7315497005)) (node (node (lf 756683911430455428) (lf 126458065109076) (lf 756683911430455428) (lf 756683911430455428)) (lf 1925307) (lf 1728595) (lf 2039929)) (node (lf 14295408787) (lf 1482805) (lf 51132995575837) (lf 3211553)) (node (lf 51131384602653) (lf 11658900734476825231388) (lf 8707908163813707907236) (lf 85771570872336))) (node (node (node (lf 1409359877) (lf 117659019165736) (lf 1409359877) (lf 1409359877)) (lf 127005338427527) (lf 1925339) (lf 7449927727)) (node (node (lf 113809185431687) (lf 136354475212896) (lf 113809185431687) (lf 113809185431687)) (lf 15906218149) (lf 51132995624981) (lf 68727731888189)) (node (lf 47832446984211) (lf 134152566751380) (lf 139103053652125) (lf 3195179)) (node (lf 105014032031887) (lf 105015642808479) (lf 9076870068535266394278) (lf 86871887822876))) (node (node (node (lf 7231862348606289805445) (lf 12080472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3837174991453258285064) (lf 14832738445) (lf 679987)) (node (lf 936828446616682632) (lf 16040468655) (lf 14430036119) (lf 1007679)) (node (lf 100615985488019) (lf 1107989974220161174) (lf 712783) (lf 3309887)) (node (lf 1351843) (lf 1728707) (lf 8121032805) (lf 10603487262))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 6510223439) (lf 1728691)) (node (lf 10403111059) (lf 11879653521) (lf 14698569883) (lf 3350935)) (node (lf 102815008792731) (lf 12819325083) (lf 106993846205060452603936802) (lf 3178845)) (node (lf 125905692598437) (lf 1630279) (lf 136355080077480) (lf 11275624488)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925155) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003266567) (lf 57179302821896) (lf 139104127590605)) (node (node (lf 95118293082253) (lf 138552693194836) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 6107619411) (lf 17249018089)) (node (lf 10537312389) (lf 33538930286629) (lf 105181121531399715726917660) (lf 3178789)) (node (lf 3394471141484863324172) (lf 4228341791) (lf 1892455) (lf 92368640737296))) (node (node (node (lf 4630683653) (lf 11275165736) (lf 4630683653) (lf 4630683653)) (lf 8486322024707295297670) (lf 6241787981) (lf 7449976913)) (node (node (lf 113810124955783) (lf 15772450916) (lf 113810124955783) (lf 113810124955783)) (lf 3288719399) (lf 46734747664404) (lf 68727664771132)) (node (lf 47832446984199) (lf 30239992635415) (lf 9298167940976408625308) (lf 3326251)) (node (lf 104464276209806) (lf 17181425840) (lf 9076870067985174806694) (lf 98966515908636))) (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (lf 97318121824393) (lf 663631) (lf 2007267)) (node (lf 1204243) (lf 12819226767) (lf 1761493) (lf 17249050849)) (node (lf 118208171532423) (lf 31339772813353) (lf 12913153246644708950046) (lf 3342661)) (node (lf 1351717) (lf 6778626117) (lf 66527500738601) (lf 100066161770526))) (node (node (node (lf 1140924423) (lf 15302418532) (lf 1140924423) (lf 1140924423)) (lf 876591) (lf 663629) (lf 16712114357)) (node (lf 1220629) (lf 3959857203) (lf 68725987057755) (lf 3227925)) (node (lf 102815008776339) (lf 1126004372998078618) (lf 59930162520133) (lf 3318163)) (node (lf 99517413499013) (lf 5839052807) (lf 876643) (lf 12215148598)))) (node (node (node (node (lf 1597573) (lf 16644333688) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 1695949) (lf 1135037413930401964)) (node (node (lf 112710479093893) (lf 14362173526) (lf 112710479093893) (lf 112710479093893)) (lf 7315234853) (lf 14430150867) (lf 8389615707)) (node (lf 14295408773) (lf 270246767524986900) (lf 139103053766869) (lf 3309861)) (node (lf 120956816408724) (lf 4228243487) (lf 495453140528414758) (lf 116557896908816))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 7315628109) (lf 60480388137008)) (node (node (lf 927837191354310790) (lf 136354877866086) (lf 927837191354310790) (lf 927837191354310790)) (lf 3154436111) (lf 14832803989) (lf 9445872513900345131228)) (node (lf 12282159251) (lf 252231819058266134) (lf 794711) (lf 3277107)) (node (lf 53328528777233) (lf 2097328) (lf 7047274597) (lf 117658213859356))) (node (node (node (lf 4765048839) (lf 125356540198966) (lf 4765048839) (lf 4765048839)) (lf 128104984289445) (lf 14027448519) (lf 2023651)) (node (lf 1812127763) (lf 3288719401) (lf 2040021) (lf 3187075)) (node (lf 1237141) (lf 1405189058262908980) (lf 6510223393) (lf 3342663)) (node (lf 55528894308389) (lf 6778560517) (lf 860201) (lf 123155906297886))) (node (node (node (lf 2751602697) (lf 1925315) (lf 2751602697) (lf 2751602697)) (lf 1433773) (lf 6510223377) (lf 16443547861)) (node (lf 29139004465157) (lf 92484965266054652776169490) (lf 68725718605853) (lf 3211543)) (node (lf 981886983818403986) (lf 33538661785629) (lf 486445941139456068) (lf 3309923)) (node (lf 6641602578041397330052) (lf 98531217821735768159698950) (lf 1925347) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 1695939) (lf 7449927727)) (node (node (lf 918828892453732493) (lf 125359358771296) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686309) (lf 14430134419) (lf 16980599003)) (node (lf 117110136348821) (lf 99517816152213) (lf 123709890863261) (lf 3260711)) (node (lf 2214846487) (lf 12819292335) (lf 128108608413863) (lf 126453501706256))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (lf 31339370061833) (lf 14027432077) (lf 1007699)) (node (node (lf 97316511015049) (lf 16912449643) (lf 97316511015049) (lf 97316511015049)) (lf 4058562945784431820814) (lf 47834326425623) (lf 1139548161054703836)) (node (lf 14429708439) (lf 105015642742935) (lf 794655) (lf 3244349)) (node (lf 303139) (lf 680003) (lf 7047274537) (lf 10469859356))) (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (lf 1044931881915957412) (lf 13893165199) (lf 2056403)) (node (lf 10134659219) (lf 11879702697) (lf 761947) (lf 3260675)) (node (lf 1269787) (lf 8254890043) (lf 17248821457) (lf 3260747)) (node (lf 88255274378863047984037892) (lf 125907840311429) (lf 136904835915945) (lf 15771877406))) (node (node (node (lf 11342520455) (lf 16913031292) (lf 11342520455) (lf 11342520455)) (lf 1433763) (lf 123709085556881) (lf 16712130743)) (node (lf 10182836931262867980292) (lf 12550856883) (lf 68725987057741) (lf 3326231)) (node (lf 51129237069845) (lf 11658617006051033448476) (lf 130307766132901) (lf 3285391)) (node (lf 30239724216359) (lf 127008023044231) (lf 7315693645) (lf 14362632278))))) (node (node (node (node (node (lf 155655) (lf 15435874339) (lf 155655) (lf 155655)) (lf 56627600613383) (lf 5436399625) (lf 68726792429645)) (node (node (lf 9887797121270329483268) (lf 14227955796) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064430754) (lf 5839167571) (lf 17249018103)) (node (lf 99516339626131) (lf 33538661834789) (lf 68725718556701) (lf 3244321)) (node (lf 33537050976269) (lf 1564735) (lf 9003056068993060733092) (lf 86871082516496))) (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 127005875298439) (lf 1053962173398220994) (lf 131407143362735)) (node (node (lf 96217938927759) (lf 138553498501216) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 51132995510293) (lf 68726792364093)) (node (lf 30238650327047) (lf 1098977826827436180) (lf 9298167940976811344076) (lf 3244331)) (node (lf 855771350710796430) (lf 860289795624386718) (lf 8781695141208057757862) (lf 10469269532))) (node (node (node (lf 1105927) (lf 15772057652) (lf 1105927) (lf 1105927)) (lf 3837174995301750325256) (lf 15906480269) (lf 67076786634802)) (node (lf 936845489248256140) (lf 12819226791) (lf 1108003719927611542) (lf 909375)) (node (lf 118208171532435) (lf 1107986125593821334) (lf 5839118367) (lf 3350935)) (node (lf 1368227) (lf 1859779) (lf 860261) (lf 10940039198))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 368675) (lf 663631) (lf 9224480056518695862450)) (node (lf 12013756563) (lf 797232803100295312) (lf 1126020867820241050) (lf 3211529)) (node (lf 120407194837147) (lf 16845889723) (lf 15504023779) (lf 3277149)) (node (lf 99517145063557) (lf 5839118407) (lf 1925227) (lf 12080021539)))) (node (node (node (node (lf 1106053) (lf 1335403) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 57179973926920) (lf 139104127590573)) (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 3288702989) (lf 5839151123) (lf 1153058410315284712)) (node (lf 12147990677) (lf 33538930286613) (lf 105181121517887267174711324) (lf 3195173)) (node (lf 86322065875085) (lf 34638307647519) (lf 61029808365607) (lf 98965710602256))) (node (node (node (lf 4630814725) (lf 15771959336) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 7315529805) (lf 7449976881)) (node (node (lf 113811198828687) (lf 136354743648356) (lf 113811198828687) (lf 113811198828687)) (lf 4228259887) (lf 50583239688212) (lf 563017030879117372)) (node (lf 10256632915856606773254) (lf 34638307581975) (lf 6510305367) (lf 3178801)) (node (lf 104464276177038) (lf 2097342) (lf 1908841) (lf 100066027552796))) (node (node (node (lf 4764852231) (lf 116560447045686) (lf 4764852231) (lf 4764852231)) (lf 128104984289447) (lf 647239) (lf 2007251)) (node (lf 1543675923) (lf 16040583343) (lf 1843415) (lf 17249018081)) (node (lf 118209782210711) (lf 66524279136309) (lf 1843297) (lf 3211591)) (node (lf 29140078370853) (lf 5167947781) (lf 7047258153) (lf 13087522846))) (node (node (node (lf 2751537159) (lf 15436636262) (lf 2751537159) (lf 2751537159)) (lf 483363) (lf 6510223437) (lf 16980549861)) (node (lf 29139004465171) (lf 3557187603) (lf 53332555816989) (lf 3277077)) (node (lf 120407194820755) (lf 33539064504349) (lf 59930162520101) (lf 3162467)) (node (lf 125906229502117) (lf 6912794631) (lf 1007723) (lf 548899)))) (node (node (node (node (lf 1204359) (lf 16912449571) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 1679555) (lf 1957999)) (node (node (lf 112711552966797) (lf 15772336214) (lf 112711552966797) (lf 112711552966797)) (lf 7315365933) (lf 14698586323) (lf 8389615675)) (node (lf 14295670933) (lf 252230719546621972) (lf 139103053766813) (lf 3326245)) (node (lf 120956816408716) (lf 11732412989545260630046) (lf 468430992672604198) (lf 117657408552976))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 26940786663433) (lf 6241755149) (lf 60480119504944)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 9003002017000365523092) (lf 1153060609606975724)) (node (lf 14429642899) (lf 279253966913847318) (lf 6510272543) (lf 3309875)) (node (lf 1297054836638056464) (lf 1597507) (lf 57731273498665) (lf 123155772080156))) (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 128104447385737) (lf 16040730831) (lf 2023635)) (node (lf 3422740499) (lf 3288703017) (lf 2040033) (lf 3195139)) (node (lf 1237129) (lf 1531963) (lf 53332488618016) (lf 3162443)) (node (lf 55528088969221) (lf 55531042086981) (lf 8121032745) (lf 125354929586206))) (node (node (node (lf 9740061023700435124228) (lf 16643981379) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1417379) (lf 663569) (lf 16443547829)) (node (lf 46731190509573) (lf 12282405043) (lf 53332555767885) (lf 3227927)) (node (lf 981886983952621714) (lf 68723570810925) (lf 486445941139456036) (lf 3342691)) (node (lf 8412490009117514285188) (lf 127008023109831) (lf 2056427) (lf 14227767331)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 1794255) (lf 909391)) (node (node (lf 918828892453707908) (lf 126458870415456) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686285) (lf 8043744303020015894674) (lf 16980598971)) (node (lf 7822230220957683957892) (lf 134702322458773) (lf 139103322218653) (lf 3309863)) (node (lf 4228128799) (lf 12819292319) (lf 127008828350631) (lf 15771762704))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 57728186064937) (lf 15906480325) (lf 1007667)) (node (node (lf 97316510998665) (lf 16913358972) (lf 97316510998665) (lf 97316510998665)) (lf 11879702695) (lf 5839052823) (lf 1153060609204256988)) (node (lf 12282159239) (lf 135802505322663) (lf 745559) (lf 3277117)) (node (lf 319523) (lf 811075) (lf 8121032807) (lf 15771861020))) (node (node (node (lf 11208351879) (lf 138550679928886) (lf 11208351879) (lf 11208351879)) (lf 1044928033423917192) (lf 16040714383) (lf 2056371)) (node (lf 10403094675) (lf 11879702673) (lf 745555) (lf 3293443)) (node (lf 10404368998033204142098) (lf 8254906427) (lf 140752589652176) (lf 3293515)) (node (lf 88255274414894044026257412) (lf 125908377182341) (lf 136904835899561) (lf 136350046027806))) (node (node (node (lf 9731907717) (lf 117661971955796) (lf 9731907717) (lf 9731907717)) (lf 1532079) (lf 123159329751244) (lf 16577781975)) (node (lf 10182981046450943836164) (lf 12282388627) (lf 53332555702301) (lf 3277083)) (node (lf 51131384569883) (lf 11658900734477227950124) (lf 130307497435301) (lf 3252619)) (node (lf 25841275035655) (lf 963883583311200390) (lf 7315693613) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230e03c807f0041 0xd061a086590691 0xc8619086510651 0xc821a4c2f70689) (w 0x231e08c88c583ce 0x12a2464c2a30325 0x15ea465c6a90c7a 0x23362fd83d10b8e)) (q (w 0x1aee35f864b0d75 0x1afe2cb86430669 0x16162c2864d0b15 0x9cc1c881fd0661) (w 0x1b6c386872703ba 0x3436986d90daa 0x233e12683aa8b17 0x234632c86630b49))) (q (q (w 0xcca469c6190d91 0xbac19948d58c7e 0x12aa46cc12b11af 0x44c01048db890e) (w 0x1a4c35648dd8206 0x4cc09c802091bf 0x121c09584c091c3 0x2396324832491c7)) (q (w 0x239e17f82fd02e9 0x230238ec77d0e39 0x229a474c66d0ce6 0xa1a475c6cb0d9e) (w 0x164a476c39b0742 0x1e0c3ac48ef8ac6 0x208c269882691e3 0x23d62dc863691e7)))) (q (q (q (w 0xc5a47bc6410af1 0x1a0c1a248f9869e 0x7a4456828691f7 0xdb247ec1c503c2) (w 0x1bd409748ff8d3e 0x1eb408b87b29203 0x241637a81309207 0xcc2483c2e1050d)) (q (w 0x1af215ac2b9056a 0xbac47c42b9888e 0x24262fc86bc91f3 0x45c427490b89d2) (w 0x45c445490d906a 0x1b8437d490f9092 0x1cac3b6875e8dc3 0x212237dc2730826))) (q (q (w 0xc92488c6730cd2 0x42e085891385f6 0x1cb248ac1e10641 0xd02396c2730dca) (w 0x24661cf8917843a 0xd1248dc10102b5 0x190c2bc491d85fe 0x248634f8286923f)) (q (w 0x20ea37bc77f0ded 0x240e481810f0222 0x1bf2491c2f70649 0xa7414346fd8dca) (w 0x205443c8020924b 0x24a610b8340924f 0x97a495c60f050d 0xa1a496c1c5038e))))) (q (q (q (q (w 0x24be1d0839b0542 0x24c632b8665068d 0x12b2499c69d09cd 0x1cac13949358c8a) (w 0xb840f082628e57 0x1f1c3e78020926f 0x4f40a081371273 0x219c47087d29277)) (q (w 0xd1a49dc93b0ffa 0x7243f6893d8d06 0x19cc192493f838e 0x4d4010494185ee) (w 0x14043564943827e 0xb1c15f83aa928b 0x4340808020928f 0x252e0c780c29293))) (q (q (w 0xc524a6c43f0c29 0x374010494f8c8a 0x254e1e4840a92a3 0x1c9c4aac77f0db1) (w 0xa9430a4957801a 0x98a4acc5810b0e 0x256e30a82a1054a 0x12da4aec6a10ccd)) (q (w 0x25543ad495f89d2 0xc4a4aac413001a 0x145c273496185d6 0xbe4143496382ce) (w 0x259e306858292cb 0x15e24b4c2eb0661 0x1b94371496b83aa 0x161c150894c8dc7)))) (q (q (q (w 0x1b960f4858304c6 0x12a44a6c6410ae9 0x25be083891292db 0x17244b8c1d50481) (w 0x25d617e828692e7 0x199a4bbc6930d51 0x3e425549798d3a 0x73418b497b89f6)) (q (w 0x7542e7857892fb 0x26061cc83ae92ff 0x155a4c1c5fb10a9 0x23b41d7498588e6) (w 0xf44254498785c2 0x262e336868e9313 0x160c4c6c5f90d51 0x1b6c36c800c931f))) (q (q (w 0x1b6e335898e8db3 0x22424c7c66b0b01 0x1b6e0e681d50db6 0x264618b86450955) (w 0x21024c9c1650355 0xf4442a499587a2 0x266621986a8932f 0x71c11189750689)) (q (w 0x267617b83229337 0x824cfc3670ccd 0x86c14349a185f6 0x26961c386c89347) (w 0xb4c31789a78756 0x11cc2ea840e9353 0x26b60b281969357 0x9ca4d7c2e50755)))))) (q (q (q (q (q (w 0x7bc4ce495792ae 0x26ce1e884ae9363 0x9ca4dac4730815 0x190c19847278e4e) (w 0x12ac31e86a8936f 0x26ee31d85749373 0x26823adc75b0825 0x26f6194832503ce)) (q (w 0x102a4dfc63d0d59 0xc5a4e0c3d10b8e 0xfc1924935926a 0x39e07383029387) (w 0x160a4e2c0890331 0x13dc25449c78c1e 0x1b54369800c9393 0x1b5627d84aa8da7))) (q (q (w 0x251c11449cb8f86 0x273e12583aa939b 0x1eba4e8c3c90951 0xbac19a49d389f6) (w 0x275e29e87d093ab 0x6524ecc3df0b0d 0x23406349db82c6 0xc5431f86ac93bb)) (q (w 0x2786049819893bf 0x20924f1c39f035d 0x58c07549e58a6a 0x1f2a4f4c10913cf) (w 0x3a424f49eb835e 0x27be365868e93db 0x226a4f8c4fb11b5 0x1a3c36589f38a6a)))) (q (q (q (w 0x27d433489f293eb 0x27ce33d859d09a2 0xc524fac12102b5 0x27e61bc89f781f2) (w 0x278a4fdc5fb0d51 0x1f4c4f1c3ff08ba 0x27f603383c309a2 0x39c35089ed0ccd)) (q (w 0xf0c0d781a906ca 0x27b61ff841f08ba 0xf0c0e384d1112e 0x128418286a300ce) (w 0x14d44fe84d10fa6 0x27cc344859f0cf6 0x1f4426889e293fb 0x278e03383c309aa))) (q (q (w 0x22243e884d113d9 0x19c1e181c709aa 0x167c33d89e3060a 0x27f44f986890d46) (w 0xc0e181895c93c7 0x1aa24f6c53510fd 0xda433349fd89d2 0xd8c4cf436b86d6)) (q (w 0x127c181836b035a 0x14d43e9813b0266 0x13441ff841f08ba 0xf0c33d81c709aa) (w 0x27cc351859f00ce 0xc0e4f18689060a 0x10843ee813d07fd 0x19c1e189e30606))))) (q (q (q (q (w 0x180c1bb86aa8607 0xc0e29e830286c7 0x4841b5c06b02b5 0x104c478876a933f) (w 0x23c616480b28ed7 0xc0c4f1c5351079 0xbdc4e6430389a2 0x71c46e89bd064a)) (q (w 0xc0c33683c300ce 0x26f646688908607 0xe9a4e6c4f911bd 0xed41d78365130e) (w 0x278a4c3c949032a 0x14d43da49ff86f2 0x261c4f689cd13fe 0x108420a841f0a4e))) (q (q (w 0x262c26a84d107fe 0xf0c33d81c70452 0x1a8c2a7859d00ce 0x20924c3c30313e6) (w 0x14d441e89bd0db6 0x1b6e27c84d10d26 0x27b24e6c1d51199 0x19ac33684d10db6)) (q (w 0x19ec10f84d50d1e 0xc0c4f9859f0b3a 0x1b6e268887e8b3f 0x167c4c382bf0769) (w 0x17e431a43038606 0x261e2fc85828b3f 0xde44f6c5070d59 0xc5c321857693e7)))) (q (q (q (w 0x280628388da93ff 0x4ac19c4a0381f2 0xb2405a43398726 0x7dc14e83b4940b) (w 0x164a503c325007e 0xc8a504c4c10c82 0x1f32505c6b70afa 0xc8a506c8ed0a92)) (q (w 0xa8435b865f053a 0x281c0f788ec941f 0x103a508c323075e 0xfc4724a1388ee) (w 0x285632482f7133a 0x16a250bc5070955 0x286633d85d90ace 0x286e1cc839d050d))) (q (q (w 0x270e17b89c31339 0x28761e888f70959 0x165250fc3c90b11 0x1a4c4f64a218ac6) (w 0xbe40fb832293db 0x281c1914a2384f2 0x1940338346940f 0x289e0e68320944b)) (q (w 0x28a60f788cd115d 0x662515c45b0c55 0x186431a4a2d8546 0x1bea518c5fb145f) (w 0x165a519c6230c4a 0x159c2d24a358c82 0x28e61028598946f 0x18645104a3b8c32))))))) (q (q (q (q (q (q (w 0x28fe30c8594947b 0x158c520c3d112fd 0x17ec11985769487 0x12b2119c563147a) (w 0x24fa522c487132a 0x4fc115493f8286 0xd0c1a281c7057e 0x29262fd86aa948f)) (q (w 0x185c525c3e50b59 0x293e2fd857a949b 0x10242bd4a5187a2 0x226c2a487e094a7) (w 0x295e31585ac94ab 0x16b252cc10f0641 0x11dc2084a5b80ca 0xeca52fc07514bb))) (q (q (w 0xb8c4764a61857e 0xed2531c3af076a 0x28d42604a658542 0x299e1cc8286946b) (w 0x5941b64a6983de 0x28544a888e494d7 0x254617b83430682 0xce01980350641)) (q (w 0x65250ac0ed144d 0x111c2c04a6d82ca 0x3142f1809f0882 0x17c02c86550aba) (w 0xb9c17b822b148e 0x219c50087b094df 0x23740a1887d10c6 0x29bc34082270692)))) (q (q (q (w 0x43c089811703ee 0x2674192829d01da 0x1f7a537c22f05ee 0x29ce44c8a718a92) (w 0x217c4288a010f5d 0x6bc5398351109e 0x134c26780ed021e 0x18c02f805902b6)) (q (w 0xebc3668a6f0452 0x29be11789470756 0xf141e3842312b9 0xbdc02c822892bb) (w 0xaa253ac32502b6 0x5d42fc84190132 0x141c34981a90d52 0x15744608a730192))) (q (q (w 0x133c3e086cd0752 0x28044604a77921e 0x29dc1da82a10d6e 0x197c17c831d050e) (w 0x40c08980ed1176 0x43c3e08305121e 0x29c253bc4cf1132 0x22ec1da829d11da)) (q (w 0x29cc51488ec94f3 0x73453c86cd1182 0x243c45d8a770646 0x1642678899060a) (w 0x8bc53a88dd00be 0x8a253cc2c710f2 0xcf6163833d00c6 0x29ee3668a0110bd))))) (q (q (q (q (w 0x1ae435d869f1255 0x236c25684e9132e 0x280442f848710b6 0x133c3d7885114f6) (w 0x29d4076810f121a 0x8bc19e82c7060a 0x17c435b88be921b 0xed414e82870bee)) (q (w 0x133c24f492b933a 0x10942fa88750cce 0xa741438a7d8bee 0x26741da8103022e) (w 0x29f253fc2f714ea 0x221253ec1170206 0x1b2450b8a818c32 0x15243d24a838d26))) (q (q (w 0x224a541ca830f6a 0x28fc542c885090e 0x175c52a8a830c82 0x257446e8227099e) (w 0x3b4087811714fa 0xcfc53f86cd14ea 0x243417b839f0732 0xb1c19e8a7906a2)) (q (w 0x8bc0fd8a6f070e 0xcfe0aa8324867b 0x226a486c2f7068e 0xed444886cd0466) (w 0xa1c4ce829d03de 0x257644b8399073a 0x25741a0813f12a1 0x24343408a8512a3)))) (q (q (q (w 0x219c1a885d710a2 0x257626984cf1132 0x4ec53ac5490fa1 0xe7c53a4a798682) (w 0x222c1a8884f14f2 0x2576269895d090e 0x133c49586cd14a9 0x29e61ce8399073e)) (q (w 0x43c53eca170f49 0x15243e8832501da 0xe7c17b84d314f2 0x29fe1f584c094f3) (w 0xcfc1a04a838242 0xcf417b895d14f2 0x22ec1a8885a867f 0x2a16076832094f3))) (q (q (w 0x3b44cb81ef0651 0x1f344768a170952 0x134c42785070a92 0x109c05280c4950f) (w 0x14442ac809f05ce 0x44c0ac88dd0c1a 0xc9450386b70d72 0x283c14382f906ce)) (q (w 0x217c36683b50582 0x156642687af150e 0x2832503c2c11249 0xed42ad81990546) (w 0xc9419482f9140e 0x8bc1a88559021e 0x43c50b87c08ab3 0x18452b4a8781da)))))) (q (q (q (q (q (w 0x56446e8a77015a 0x19641d0887902aa 0x16c2d44a578cc6 0x842f2815b14ef) (w 0xca40f681ef11c2 0x196433182fb14ae 0x295e4768879045e 0x295c19181cd1451)) (q (w 0x23042a487df11da 0x28a6269888b0d9a 0xe9a508ca1114e1 0xbe41da82c114ae) (w 0x2846514822f1422 0xc9419482f9140d 0x15645084a29876a 0x7cc4704a1194f2))) (q (q (w 0xb0c46881af0bca 0xbe414e8287058a 0x1f7c1d583250652 0x295e43c822f0a92) (w 0x2302544c0ab035d 0x295c1d786cd150e 0x284453c84d31116 0x295e19e895d067e)) (q (w 0x3b40878a7b0f5d 0xca417c892494f7 0xca61d78a7b064a 0x16b4492c3e5081d) (w 0x2a2e19286590cc6 0x56446e892500d1 0x1d423b8a8b02aa 0xb7c16282c30f22)))) (q (q (q (w 0x134c427884d0652 0x295c1a883ab0bae 0x29e419e895d1422 0x1d45094925867e) (w 0xeac19482df0f22 0x1564427885707d6 0xca626983510bae 0x170e1f585c31475)) (q (w 0x249419488b510ba 0xcf44ae833f14f2 0x1a044a888928653 0xd442eb8851121a) (w 0x133c194889910ce 0x219c4a14329867a 0x1b34495433d8286 0xcfe1ce83990d46))) (q (q (w 0x2436243854914f9 0x178a492c4d70651 0xcc4d0492b8b5a 0x141c3e04951864a) (w 0x26860e688cc92bb 0x1aa2508c1550642 0x56a4aec10f12ba 0x141c2544a119422)) (q (w 0x230c07581630f82 0x1e844ae8a1102ae 0x1f7c2fd83d114be 0x19dc2438549115e) (w 0x222c44c864f0ca2 0x21e426984cf0652 0x230e2ea84d70d26 0x260c4cb8a270af5))))) (q (q (q (q (w 0x214433b8a7b10aa 0x134c2678329109e 0x230c1a885d309ae 0x1934331832292bb) (w 0x193433183269423 0x28ee33f85ac9427 0x3252bc447013d 0xa842c446e38dc6)) (q (w 0x29f603a841094f7 0x18e2545c387075d 0x260c3c88a8d88ee 0xebc1da8a0d05c6) (w 0xca442886770bae 0x25744618351099e 0x217a461c4d714f2 0x249433988e906a2))) (q (q (w 0x29841a148c39186 0x13c42544925873a 0x18e4233846d0826 0x22bc2e783d10bf6) (w 0x222c44c8677090e 0x1d6426984cf0652 0x21dc1aa87390f06 0xcac26b83051172)) (q (w 0x152444b495d9186 0x50c530c7dd141b 0xf4452f4a8f8276 0x1f3a548c8910f2e) (w 0x4ec4a1833d0a92 0x174c4868a90867b 0x250e53a887e8f9f 0xb8c076810f0f9e)))) (q (q (q (w 0xe6450382870642 0x2a461d783b5073e 0xe7c549c5490fb9 0x225c5478349152b) (w 0x192417b89251522 0x107c50249258cee 0xb9c1b680c502e6 0xeac1a18947050e)) (q (w 0x7b401d81991436 0xcf40b9c2f70642 0x4ec09f8157026a 0x11742d14a1b845e) (w 0x31c5028a9188be 0xc84042822b0546 0xea40198059050e 0x56c163839f0732))) (q (q (w 0x8bc50d83470692 0x107446e4a1b85ee 0x1f3c064805f140a 0xd1c1a4839f0752) (w 0x3b4087815502b2 0x90a3e7c2f71436 0x237419081cd14a6 0x168c2d28a2503f6)) (q (w 0x221431a86390c2e 0x218c44185fb0466 0xffa121c5d305ee 0x22cc1a385a3044e) (w 0x21d44568233151e 0x90c3e785f30842 0x156c2ae85d30bca 0x192c3268677124a)))))))) (q (q (q (q (q (q (q (w 0x134c26783290c92 0xbdc26b822f12ba 0xcfc1d742339186 0x90e46088e90d9a) (w 0x295219fc227068d 0x19cc1d787cf873e 0x230c11984cf0652 0x50c52a48e989ae)) (q (w 0x1f3c1a449258276 0x133c1948649124a 0x230c11988e90d9a 0xfac2cc423389ae) (w 0xdcc4f643298c32 0x19dc491810f0f82 0x9cc12188cd115e 0x204c44582d505ae))) (q (q (w 0x1c9426b84d31172 0xc141aa87390f06 0x90e19582330472 0x90c3428a6f0681) (w 0x1ce616c879486ab 0x4ec1178a8f02e5 0x192c3248135027e 0xc9419e815702aa)) (q (w 0x2d20b9c2f702aa 0x7dc15180c71522 0x8ac1908033010a 0x17941cf839d00b2) (w 0x193433b8349068e 0x56c19282f70c92 0x24344de40c785ee 0xd241cf833d9286)))) (q (q (q (w 0x43c07686490cee 0x222448688968f9f 0xc8c19e81ef050e 0xd541cf8399073a) (w 0x31c076810f0f9e 0xbdc11c822f02e6 0xed42ae855b0d0a 0xb4c12184d3099e)) (q (w 0xa8c14341738466 0xd1c1cc86490646 0x32402f80a30682 0x31c0ac88dd0196) (w 0x21f416c89250f46 0x1b342ae8173117e 0xbdc1218685076a 0x31e11982d3045e))) (q (q (w 0xc820b9c48714fd 0xcf6470824383e6 0xcf40ad807912a1 0x284064433d8cee) (w 0x22bc19e815911ba 0xb643ef87a1119a 0x1b342ae88c10a92 0x21e44458899076a)) (q (w 0xb4c26b84d3099e 0x15ea19ec2330472 0x217c42a89971306 0x121c2ac86730cee) (w 0x133c1d5884f10a2 0x1a141a88a7909a6 0x8e411f80c7067a 0xc9a063c23305a6))))) (q (q (q (q (w 0xd0a119c67703e6 0xb1c1a3423f8596 0x18da19ec2f70692 0xd221aac4770c32) (w 0xe1c1a045598d02 0xb240d747cf83f6 0x165a461c3a50682 0xc8a46ec3eb0ac6)) (q (w 0xa9435d48e183de 0x254616c87a291d3 0x30a4aec2d30755 0x199a4c1c05900be) (w 0x18642cc49bd81c6 0x24fe195893e93db 0x20643fc813b1219 0x19e4076810f068e))) (q (q (w 0x267419086490ce6 0x1ff40e381c9038a 0x135c40a490d927e 0x24343f68351140b) (w 0x134c41d40c7818e 0x286e2a487ca921b 0x133c41e4a538276 0x286e1cf8a1a94df)) (q (w 0x10441e485891329 0xa843c7807508ee 0xafc14382e3053a 0xd04328866305fa) (w 0x294c50d83ab068a 0x31c1a985d3108e 0x1e3e0638353121a 0x8ac02f854913d5)))) (q (q (q (w 0x286c1d58341057e 0x8bc3c7868114a6 0xd4c53780c706a6 0x4ec538478f818e) (w 0x285a4f5c78f121b 0x134c4454a1b81f2 0xebc1cf8a7094a7 0x2340424a6f8f1e)) (q (w 0x25240ad81990062 0xb240b2805f050e 0xe7c0d781ab0682 0x280c3e085490fbe) (w 0x2304269855b1116 0x8bc4f58a6f0d9a 0x31c42488791176 0xe7c1a048798f1e))) (q (q (w 0xd040fd85989293 0x21e4267889893d7 0x20d23c7c4d70f1e 0x217243cc84906a2) (w 0x21e643c8353069a 0x1e3e063878f09ae 0x2812537c6930d91 0x31c3c787e906a6)) (q (w 0x1e3e32d8588818f 0x28a432f85f10d6d 0x1ae2502c3af064a 0x22c2514ca0f1242) (w 0xa8c0fb4a9187a2 0x17c4784a978076 0x2a5e0e28a9691e3 0x18a2350c5f70d41)))))) (q (q (q (q (q (w 0xf0c20046298be6 0x15a61e385688803 0x127a1ffc3c307fd 0xf041f0449f878a) (w 0xf8e1e083e287c3 0x8b2114c1c70451 0x71c115422d838e 0x18ae2f9862a8457)) (q (w 0x1852309c5f10c25 0x7140fb46158be2 0x7d60e281f483ef 0xd220fcc1c503f1) (w 0xda40734a998cfa 0xda60e28a0681cf 0xc92503c5f31455 0x17a43054a2b821e))) (q (q (w 0x2a6e32c88e48c17 0x852108c1bf0421 0x6fc1094215837e 0xbd60e082f48427) (w 0xf6a249c3bd0925 0xeec1fa43db8772 0x15962f6856487eb 0x77a0eec1bd03b9)) (q (w 0x52c48c41df837a 0x259e33789669233 0x27624e3c66f138d 0x16d446e49d98cea) (w 0x266e340899a91bb 0x288a4adc5f112b5 0x16c451e4a238506 0x2a762dd8328947b)))) (q (q (q (w 0x1b92519c5eb1465 0x16ec1aa46e58cda 0x162e0de858a953f 0x3236fc6df0019) (w 0x1b7400646d78dae 0x1b763918272801b 0x9ca391c72504e5 0x1cd417a42738e52)) (q (w 0xbd639b82f48e4b 0x104a394c7570825 0x1d7420947358eb2 0x1d5e3af84128e6f) (w 0x124a209c7610825 0x1dcc2b244938ec6 0x1d763bb85648eb3 0x15923afc7710ac9))) (q (q (w 0x1dbc2b247618eea 0x1bce3c086f28acb 0x1ca236ec7810db9 0x1e042b247298f02) (w 0x1c3e3c1870e8acb 0x1c8a36bc7830dad 0x1e0c39a47238f06 0x1d7e3c1875e8e6b)) (q (w 0x1c42376c77f0dd9 0x1dfc38d47118efe 0x1d2e3bf874a8e37 0x1d623a8c77f0ea1) (w 0x1df438947598efe 0x363be800c8e27 0x1cda139c77d04e5 0x1db438047378efa))))) (q (q (q (q (w 0x1c263b687088e03 0x1b7a3a9c76d0ea5 0x1db43ab46df8eda 0x1c5e3a387168eaf) (w 0x1bc2390c7470e41 0x1d1c3a046f18e8e 0x1c2e3a3870a8e83 0x82399c7470e65)) (q (w 0x1074010474790ea 0xf161e28020883b 0x821e0c3c10041 0x21cc01047638fe2) (w 0xede1db80208edb 0x821e1c3c30041 0x105c01043c7878e 0x108e2118020882f))) (q (q (w 0x823b7c8210041 0x218c010477190da 0x1dd643e80208ee7 0x823bbc8670041) (w 0x21bc010477d909a 0x1e0643580208eff 0x823c1c8390041 0x1ec401047938f26)) (q (w 0x7e00f84268043 0x109a3d8c7f5084d 0x6c2134015802a 0x109e40887b08037) (w 0x15a23a3c8110e8d 0x72407345698396 0x1d8e0dd876281cf 0xeda3b6c80f0ed9)))) (q (q (q (w 0x72c1e343b78fe6 0x1ec633689c2878f 0x1d823aec1c30eb9 0x70c2b247618386) (w 0x1d7e0e1875e8acb 0x1dba3acc1c30eb1 0x20143b8476f8fca 0x1dce3fc87728ee3)) (q (w 0x1dda3bac8190ee9 0x1fb43be47778ffa 0x1dfe404877e8efb 0x1e0a3c0c8010f01) (w 0x1e2c3c947838fd2 0x863d480208f17 0xd023c9c673141d 0x175452f47f19336))) (q (q (w 0x1b962ef86e48feb 0x15ea410c1d513fd 0xbb44ab483983aa 0xc540e9884d85de) (w 0x7c49348638636 0x219e45d80150036 0x21ae09f81350781 0x21b610f86810b51)) (q (w 0x21be1c9834f11b1 0xd3c439c2eb0629 0x7a417d832690eb 0x266e1f5884290fb) (w 0x270e2a385410ead 0xc9a4ffc6191085 0x172c4414a0f83ce 0x4fc09a876e94bf))))))) (q (q (q (q (q (q (w 0x2a362e88a8c9543 0xc4a551c21f0b49 0xb8c5334aa583aa 0x2a9e1da83af05be) (w 0x2aa6524863f1549 0x1a0c0a88983068d 0xb0416680c29557 0x2abe01f8322955b)) (q (w 0xa1c511ca2305f2 0xed41d787930582 0x2a5c0cc4ab1940a 0x18ec3544ab38642) (w 0x12244aa4ab58aee 0x11cc20849558916 0x2ae60e68578956f 0x12a407686410642))) (q (q (w 0xa943094abb895e 0x1adc35c83230886 0x2482221c6530cb2 0x248635d86b90542) (w 0x7da558c6731561 0xc8c192803f054a 0x2af635d86b90cbe 0x288e17c8a230649)) (q (w 0x2afe17182df050d 0x1f42560c3870755 0x8142ca4ac38726 0x104a562c5630c32) (w 0x57a234c46908de 0x197c35e415f81aa 0x2b262fe8632958f 0x18e2565c2051441)))) (q (q (q (w 0x18d2566c5571216 0x902567c5e90bd6 0x258a568c1bf037a 0x3aa4b1c69d0936) (w 0x58c17d849d028e 0x2afc3d04147820e 0x182a569c8151176 0xcca3bcc7570ef2)) (q (w 0xe7c1a24ad585e6 0x1a0c17b814f15af 0x2b6e27584a895b3 0x92256ec6450665) (w 0x1a7c35c4adf80d6 0x2b8e14e81f695c3 0x32a572c2050b2d 0x18fc1984ae78112))) (q (q (w 0x2bae1e8841095d3 0x164a576c2030669 0x2bc62b18aef8c32 0xeaa579c08d0185) (w 0x11bc2ab4af5873e 0x17a42f5863295ef 0x70c2bb880295f3 0x18643194afb837a)) (q (w 0x17bc35588bc95fb 0x1a4c5244aff8bd2 0x2c0e44688831603 0x1b74582c73b06f9) (w 0x1b441da4b0786ba 0x2c2e3948b049613 0x1ac435485ef160d 0xec61c383b0960f))))) (q (q (q (q (w 0x2c36220803d07c5 0x1ab2587c5ef0d51 0xac43644b118d2e 0xee42544b13855e) (w 0x2ba45894b15877a 0x15da574c2af055a 0xabc1984b178bda 0x2c3e2f48b0e9633)) (q (w 0x2c6e0df81bd0489 0x25b258ec28d0d61 0x1aa258fc60707ae 0x14c2cb4b219376) (w 0x2c8e2b1857680a7 0x12ac25783d712a9 0x1440294b15962a 0x2c962b1857480a7))) (q (q (w 0x15ea593c6731339 0x103a594c431086a 0x17e435a4b2b87ea 0x1826304857a965b) (w 0x1aaa58bc5e9162d 0x10c1e049bb9376 0x2cbe2b186468783 0x1dc2598c02b0489)) (q (w 0x2cce00a801f0036 0xd2258ec2911639 0x7141e04b358d06 0x17a42f685748783) (w 0x2ce634d86c8966f 0x1d6a59dca23050d 0x1ab259ec3f50ea2 0x6c3bb4b3f8d2a)))) (q (q (q (w 0x2d0644b801f002a 0x219a5a1c1fb0489 0x1af25a2c5250a2e 0x8141224b478d3e) (w 0x2d2e29e87e09693 0x19b44ce87b103ed 0x14e42988756969b 0x14e4298875a969f)) (q (w 0x2b6e2448ada96a3 0x2d4e0e481c50645 0x217a5aac74f07e9 0x17ec4b64b5789f2) (w 0x298c3ca4b5989f2 0x2d6e3fc88890fa2 0x109a5aec42b0ae9 0xf1c1e181c912f2))) (q (q (w 0x168c165822896bf 0x17d42b44b618b52 0x2abe55783248ad3 0x6625b1c6190fb1) (w 0x2840614b65811e 0x2da636c8b5096cf 0x15d222bc4570c55 0xf8a5b5c3cd0c0e)) (q (w 0xf5c46543e3887e 0x83c19a46078c0e 0x2dbe1f2840a96db 0x14aa5b8c3ef0421) (w 0x160220cc52d0832 0x45c192452b8bc6 0x2dce09083408a5b 0x6ac0d482cd0165)))))) (q (q (q (q (q (w 0x11140c8809e96eb 0x314064829f0072 0xb043c982e68323 0x19cc5024b77876a) (w 0xb9a5bcc6cd140b 0xe7c1d74b7b8542 0xed45bd86ba96fb 0x133c2a4882496f7)) (q (w 0x2dfe3668b7d0f92 0x1e4052847b0321 0xebc3b78b770036 0x20bc5bc81030226) (w 0x146c28886cd0fca 0x2dde26b88308323 0x20740c8881b069e 0xb04514419196fe))) (q (q (w 0x206c33983af076a 0x64426b8831069e 0x2dfc40e87e5105e 0x1a0419f41918d9a) (w 0xf442fd89ba867f 0xc8408787aa96ff 0xc34354881b0a0e 0x15d42bd863b039a)) (q (w 0x20a42fd83d116fe 0x153c47981911066 0x2dfe2a788f2861b 0x18642cc87cf0d91) (w 0x2e061f587cf8d26 0xe7c5c1c5490f91 0x2e0441582270682 0x206c3b7834f103a)))) (q (q (q (w 0x1eac0878101021a 0x133c0aa88251402 0x2e060c8883301da 0x1dba5c2c13b1705) (w 0x1f2409981390486 0x20741a7881b0a92 0x56c2678825170a 0x2dfc26b88311702)) (q (w 0x17445bb430d861a 0x206a186c30d16ef 0xda440e8321069e 0xebc1da839b073e) (w 0x2f40424b7f905e 0x2e061d481af00ae 0x23b40f78a511051 0xc840e68b810756))) (q (q (w 0x2e163f2882f0066 0x6bc01880570edd 0xe7c0cc819502c6 0xd3c501881d0f56) (w 0x2dfc2ad8b851036 0x135c0ac81571062 0x2e0c0c88833061a 0xc361e8840c8323)) (q (w 0x6445bfc4cf1049 0x29de02c8a768323 0x16b20c8cb770321 0x6444794b7780b2) (w 0x171441441918a9e 0xb2c2d0822a9707 0x4340cc45a180ce 0x1ada5c3c093170b))))) (q (q (q (q (w 0x24be1da83af125e 0x164a5c4c4790c71 0x90a30dc61b07d2 0x196419242438226) (w 0x2e3623c85569717 0x3b446d4b8f836a 0xb24340822a9723 0x2e5630786bc9727)) (q (w 0xd140aa89c51541 0x1f944178abf05fa 0xa8435e4b978756 0x2e6e32f82e71733) (w 0x1f22517c5b9145d 0x56a5cec39f0a7a 0xb9c04480bf1542 0xd1205fc199053e))) (q (q (w 0x13643418b971736 0xeac05f81550222 0x12da05fc3af0d96 0xf426c8177092e) (w 0x50c09d8199032a 0xd040aa81351542 0x1b2c05f827f128e 0x50c26c40bf875e)) (q (w 0x19243288671068a 0x2e741d786cb017e 0x2cc0d740bf904e 0x20ac1fe83f7092f) (w 0x14f430c84c70f92 0x199417e8abf0c6e 0x50c1a08345128e 0x20c426c85d10d06)))) (q (q (q (w 0xebc1d586cb05a6 0x209c23987e5105e 0x209c5ce80bf0a46 0x13344f240bf8322) (w 0x2e5e17183aa9543 0xb2422e82870166 0x19c29e87c9035e 0xbf43f2882f098e)) (q (w 0x50c1a083450cca 0x2e7434284d90d06 0xd225cdc8271542 0x206a5cfc94102aa) (w 0x20942438b9f12f6 0x2e6c41884d10cfa 0x1eac5ce8aa11046 0x2fe0c88827017e))) (q (q (w 0x644550c6d1075d 0x6444138b9d017e 0x2e6e26889e4817f 0x2fe0c88827017e) (w 0x7bc0358aeb1051 0x2da2575c32102b6 0x12bc24583cb07a6 0x1dbc27d80470956)) (q (w 0x43c08181130f56 0x20b440f87e301da 0xebc5c083aa96d3 0x56c575803511da) (w 0x11cc2e88b690642 0x14f43e487e5105e 0x20c429e87c9027a 0x206c266882309a2))))))))) (q (q (q (q (q (q (q (q (w 0x27942688831069e 0x2fc40e8191104e 0x64633d868e817f 0x12dc021857f07c5) (w 0xc9432f86650d7a 0x2bae076836a93cb 0xc0e2d183030b49 0x2da6086807f02b5)) (q (w 0x263e2ec8567131d 0x8a405382bf0185 0x8fe167823e9703 0x28625cfc1070edd) (w 0x11cc31c4ba1844e 0x17642b383029747 0x17643474ba58cf6 0x2afc1da4ba78cf6))) (q (q (w 0x2eae388875a9753 0xeaa5d6c3d10af1 0x73455a4baf957e 0x26741cc83689763) (w 0x25364a684ac9767 0x2ed62b185b10aed 0x12aa5cfc119173d 0xcc25dbc4dd09be)) (q (w 0xda25dcc1bf0382 0x2eee1da83af06ca 0xf025dec6930c8d 0x12dc190832505f6) (w 0xeec2e889b4977f 0x7a41904bc18772 0x2f1612585a49787 0x134c5e0cbc110d1)))) (q (q (q (w 0x2f062678bc0978f 0x56c03585d10819 0xeec43284c10242 0x3b45e083b9077a) (w 0xee41de8861095a 0x2eec1904bc1978e 0x15fe2bf84b69777 0x2f1e33885230d79)) (q (w 0x21a25e4c6cb075d 0x20c0ad4bcb89ae 0x2f3e3368324979b 0x131a1d8c2d30761) (w 0xf842c34bd1829a 0x14d44324bd392ce 0x6ba5e5cbcb09a2 0x1f41304bd58272))) (q (q (w 0x2f661fc84c697af 0xc525edc8ed0755 0x2f0443b4bdd86f2 0x2f7e08b815a9783) (w 0x2f025f0c07d02b5 0xbac3234bc19796 0xbac1a78bdc9797 0x2f8e2b3858697bb)) (q (w 0x6525f2c6cd0d71 0x13e42544be7821e 0x2fae090833497d3 0x157a5f6c21f04bd) (w 0x3b40ad4bef88c6 0x2fce341834a97e3 0x2cb62ba84e91659 0xc9a5fac21f068d))))) (q (q (q (q (w 0x25025fbc1170cf2 0x19dc1934bf9822e 0x40c1934bfb85ee 0x2bba5fec67703d2) (w 0x852577c3bf0776 0x5b41b64bff8e36 0xdb60f48bfa82db 0x6c00a801f0ee5)) (q (w 0x44c3b94c019112 0x4343b94c038206 0xb143154c058202 0x7a417c8322858b) (w 0x241e16e8906980f 0x1302604c6810685 0x19fc1ff4c0b890e 0x104a606c5a50b4e))) (q (q (w 0x1bea607c43509ba 0x7d2608c38b0722 0x159c4364c138086 0x186e2dd861a982b) (w 0x1b8a5a3cb47050d 0x5d260bc0f301f6 0x1b8c607436586ca 0x1ab418a86ab0056)) (q (w 0x4ec0584c198626 0x2c6478834100ba 0x6a2426c84d0629 0x1b2c502436586ca) (w 0x1a4c1bc89449837 0x30761bb86ac928b 0x307e05983f7098d 0x77260ac5db1829)))) (q (q (q (w 0x1b7c388812d15da 0x1302610c72b0e4e 0x308e096833500aa 0x1fec3fb84870c8d) (w 0x70c0e084d109aa 0x1d8a612c8170d26 0x21f603e808110fa 0x16cc3f1836d1005)) (q (w 0x44c119436d8b82 0x4fc09a8763184f 0x4fc3b14c2985ee 0x19b417b832501ba) (w 0xd9c4de4c2b8f62 0x87c14387630ad2 0x20340dd81e1043a 0x15a633e866d05ee))) (q (q (w 0x2cec14e86cb0769 0x19f461583470ad2 0xe7419183250f62 0xbdc33681bb101a) (w 0x6ec1ce832314d2 0x15a633682f7101a 0x15a454c81551281 0x6fc1f585968ad3)) (q (w 0x15a461249bd8386 0x29a62fd8afa8ad3 0x23841434a999006 0x30a41a4833d0732) (w 0xbdc40681bb1532 0x191c24387fb0d06 0x7040e186930b5e 0x14b43fb48e18cee)))))) (q (q (q (q (q (w 0x238617b867711c2 0x1fda54cc6790a59 0x200c2bc8a9907a2 0xbdc0e181bd11c2) (w 0xbdc29648e18b5e 0x70c0de8bac9677 0x1fda616c5af1857 0x200c6168c2f97f2)) (q (w 0x238440b8b2703d2 0x30c629e87c4985b 0x13ec46d87fb15b2 0x250451580ed0f4e) (w 0x238440b867305ee 0x30be4708817185e 0x2a9c3c482d915a1 0x31c40681bb0d9a))) (q (q (w 0x205c2d78c2d0fc6 0x238661787ff11c2 0x30b609f81350ec5 0x1f41a08bb304c1) (w 0x40c0898763043a 0x238632488e1101a 0xdb434189bd0ff5 0x204c4708681100e)) (q (w 0x44c507436d8ad2 0xbdc324836d185a 0x30b408988c486db 0xc840f08a6691c3) (w 0xd2419e880d0376 0x1d8a19ec36d11c2 0xcf4507c1030226 0xdb44708347043a)))) (q (q (q (w 0x17ec55a433d85ee 0x205c2438bbc86db 0x70433c86730fee 0x134c3ff48e18386) (w 0x239617b88e494cf 0x263251bc223146d 0x89c507498d89d2 0x19dc6148923068e)) (q (w 0x173440388030d02 0x15a440982f70b82 0x1fea2b4c33d0fc6 0x4ec0a187c50a6e) (w 0xcf43f180c70ffe 0x1e9c4f887f69853 0x28ac3fd80ed022e 0xbdc324868311ca))) (q (q (w 0xcf43f180c70ffe 0xd241cf8c3091cb 0x31c3ff8c2911ca 0x28fa472c33d0fc6) (w 0x201c0df85690386 0xd1c507822713e3 0x914035815b05ee 0x15a40de81bf11ca)) (q (w 0x27c219ec33d0fc6 0x248a19ec33d0d02 0x50c50787fb11c2 0x1f8a19ec33d027e) (w 0x6fc51f45698bae 0x6fc19a48e18386 0x184c35b48e58382 0xd9c60389f18a36))))) (q (q (q (q (w 0x1e4c16e89071452 0x2b42514c3b5075e 0xd442eb8bb90762 0x1f8a1d8c33d0fd6) (w 0x20340dd83b11452 0x1b3426b88130ce6 0xebc3c988ec8763 0x28a640681bb076a)) (q (w 0x204a51fc4d10ff5 0xb4c1d64c298ba2 0x1ffc5148c30875b 0x7844b24a298762) (w 0x20340dd8321064a 0x30b6219840a92cb 0x2592617c6cb1451 0x259610d8221141e))) (q (q (w 0xff4618c5350ff5 0x23442d58325141e 0x30ce1d887ff0ce6 0x30ac3fb84cd1861) (w 0xec43ff85db1006 0x30cc33f8c30986b 0xd443f18965186a 0x1ffc339833d0fd6)) (q (w 0x1cdc2494c318762 0x30c43638bb89867 0x201c61788130c2e 0x30c619e87eb11c2) (w 0xb9431b84790f11 0xd44568478985a6 0x1e2616987890fc6 0x259461a81e104b9)))) (q (q (q (w 0x23b45dc83510fc6 0x1f1440681bb070e 0x204c61887890a7a 0x19cc4708807185e) (w 0xcf43f583b10ffe 0x204c61887890756 0x1ffc19e87eb185e 0x1b2c61443b18762)) (q (w 0xf821d8c3b11452 0x26f44034789887e 0xec461249658bb2 0x2b4627c88da9453) (w 0x30961e885cb1575 0x13e46128bc31005 0x133c3ff84cd0fee 0x28a440983b1102e))) (q (q (w 0x2c6a617c3fd141e 0x7040df8335133e 0x204c19e87eb06a2 0x1f8c2b48c319452) (w 0x204c1fe8a0f185e 0x90c40145699452 0x13343b187f71856 0x15a42638141026e)) (q (w 0x283c43e42438cfe 0x204c2e882428ad3 0x7a43f142439452 0x285c07683271862) (w 0x1e9c2838c251006 0x205c51488131456 0x12543fb85d10762 0x90c3278665090a))))))) (q (q (q (q (q (q (w 0x30a2121ca291026 0x171453444959452 0x204c1d888171006 0x28043d34c299452) (w 0x3b408b810f0fee 0x205c24a8c31185f 0x125612187fb0762 0x30be1d88c2f102d)) (q (w 0x21f461ac43f12b5 0x7a461785830b0e 0x159c24a87e30bb6 0x1fec1d88c290cee) (w 0x30d42c342438486 0x19dc60344958b06 0x8645078bc290fb 0x19dc03e8568941f))) (q (q (w 0x15a4507825a8ad3 0x6ec43e890703d2 0x131c3fd4a0f901a 0x19943fb87a71402) (w 0x3b408b810f0cb2 0x2f0c191806300ce 0x15a412d8a0f045a 0x241c0f48677067a)) (q (w 0x205c40681bb10fa 0x30c22b4c2430762 0x204c12188070b82 0x10142574a0f9452) (w 0x43c3fb87a70a0e 0x165c50780ed022e 0x205c0e181bf1636 0xcf43f583510762)))) (q (q (q (w 0x201c2b487e30b82 0xcf651488130486 0x205a2b4c4890c8d 0x200c2d983b114d2) (w 0x204c1218807067a 0xde43d342439452 0x70407681110632 0xcf612187e7037a)) (q (w 0x3fc37585330e51 0x10d426987ff0a02 0x1418c86ab0d5a 0x202c3f781bd0016) (w 0x1f9c323848d0fee 0x160e081c30486 0xec62d2845b07fd 0x1d8a3f7c13f17c1))) (q (q (w 0x56c1a3808105fe 0x1fbe340821f0fde 0x202e09d85370f89 0x1ffa4dec5bf1379) (w 0x1fbc3ffc4d31016 0x1fac3f189bd100e 0x1f9c0de88f906a6 0x204a405c33d0486)) (q (w 0xc3c4058a0f89aa 0x90c3f387f7000a 0x2ee41c38aa0800b 0xc3e35184d509a6) (w 0x1ac3f185d70489 0x6f40df815b0fde 0x26f440387ff0fdf 0x1418787eb141e))))) (q (q (q (q (w 0x21b2002c7f7067a 0x1a4c002430f8762 0xcf619a87ea800b 0x2ef23ffc22107fd) (w 0x1424381c30382 0xed44c08906800b 0x30aa405c80d0376 0x3e43d349818b96)) (q (w 0x1f9c274851f0956 0x19bc35c47a78486 0x205c34889811006 0x70432386cd000a) (w 0x205c24387a70386 0x202c3f547a7800a 0x1f9c1a9834f0fc6 0xa9c30949bd8486))) (q (q (w 0x12e426c4447888e 0x2bda514c4a1141f 0x1e9c5144a6989ee 0x1a4432347a79026) (w 0x1e9a0e1c1c30382 0x2bec4b2c5af12ca 0x70c35b85f90b5e 0x19a4243867d0d1e)) (q (w 0x70e00288170f4e 0x16bc61589651005 0xce449787c492cb 0x6fc4b2868f0ca6) (w 0x19a440681bb0382 0x1fac00288170f4e 0x205c3d386cb0386 0x197425b4005800a)))) (q (q (q (w 0x70e5458bb88377 0x143fb853514cd 0xce634c8646800b 0x29aa3d3c681146d) (w 0x1451f47c585fa 0x205e16983b4901b 0xe741a0492f8482 0x4840a1833c92cb)) (q (w 0x204c2dc88e0867b 0x6fc19e4a29901a 0xcf600287fb0382 0xc5a51bc04307c1) (w 0x1f9c0de81c101f2 0x26f44094a3f8486 0x70c3f549bd901a 0x174c49741c39016))) (q (q (w 0x203440981bd037e 0x6fc0e187e2837f 0xd43b141bf937a 0xd1c130825d05fe) (w 0x305410f83fd098a 0x70e00287fb0cfe 0x23945dc83930261 0x26002800b0012)) (q (w 0x201c00487ef0fd5 0xe0c39d8a290de6 0x1a8c19e826f04ce 0xc5c076880d1026) (w 0x6f40e08a3f0626 0x13343fb82430fce 0x1b42004c0050ff6 0x133c00481bf101a)))))) (q (q (q (q (q (w 0x70a004c0050ff6 0x176c1fb85a5058a 0x201c2b38c15043e 0x17444c088e11006) (w 0x1fac34183530fc6 0x2426687f7069e 0x90c3f3880d1026 0x1d82002c0050ff6)) (q (w 0xefc3ac4009877e 0x6f61df875c8017 0x1d7a0dfc3bf0ac9 0x45c60141c1877e) (w 0x90e33d83028387 0x303a133c67317c9 0x16f4562426f8bd2 0xcf62d88af08607))) (q (q (w 0x110a1dfc5030c0d 0x17a43bc44438c92 0x181e3398abc8acb 0x2a9a379c679177d) (w 0x19fc60f473b8d9a 0x120c20a84808eb3 0x169c32a85aa8903 0x169e17d8bfc8907)) (q (w 0x2c7a2d5c5b71595 0x75447c475d8a06 0x13ac27b84128ebf 0x16cc2b1896a8ec3) (w 0x1d8e22381988b67 0x14c4ab47798d76 0xc4c1578359019e 0x25a419a8241062e)))) (q (q (q (w 0x1f8e002820505d6 0x1f8c120828d0625 0xc5a3f1c20505d6 0x2f0417587e3004a) (w 0x16dc12285ab0bd6 0x191a2d5c563040a 0x76c18b47e3837a 0x1fae24389888fcf)) (q (w 0x1d823f7c67d0d1d 0x144c484ad182e 0xd641ad83308fef 0xabc4db85948ff7) (w 0xfac2c948038562 0x202e4568b32900f 0x186426080510b31 0x1d5c371800907da))) (q (q (w 0x1432085450826 0x204e32084aa901b 0x47e00b800f023d 0x19041e685fd0ae9) (w 0x494179833491c3 0x140c4cc84a891cb 0x1b4c37580fc925f 0xa2c0ef4957800a)) (q (w 0x114222809c92d7 0x6d42ab409d8966 0x26662808b8e9303 0x1f4a4dbc1171189) (w 0x24e24dec53d0a6a 0x1e2c4c288ed0366 0x1bcc04184e90756 0x19945a98bd704c2))))) (q (q (q (q (w 0x78433c832505f6 0xb7414081170642 0x54c1678a5a9453 0x17845ed815b0756) (w 0x251c514825702a7 0x13344db828105ba 0x248c5a98bc309aa 0xc9417d86630cb2)) (q (w 0x45c19081e10cf2 0x56c09c87dc9453 0x225c3a3807d0a6e 0x2d4c4db8a29050e) (w 0x78419282f905f6 0x133433c81170642 0x28fe2fd8a8c9453 0x1f410c815317ad))) (q (q (w 0x7843c08907050e 0x196433182fb05f2 0x2f0c19289230642 0x228c4db81170cf2) (w 0x135451484cd1002 0x4e4099878082a7 0x1e1c0da87a4936f 0x6c40d987849453)) (q (w 0x7c3c541b39452 0x28a63cf801b002a 0x296e092812d12ad 0x12ac25783d312a9) (w 0x299e00286a70c02 0x2a2e15682b70c6d 0x2ad441084a71071 0x7541a985cd0bf6)))) (q (q (q (w 0x18dc1488564956b 0x137c2494abd8c66 0xcc402881308927 0x17fc37d4ac58666) (w 0x142bc85770866 0x235646a86c89597 0x1429f85450df5 0x2bde2e5840a95e3)) (q (w 0x11f623e847b0029 0x218a519c0051465 0x143694863800a 0x36002800c8da7) (w 0x255236bc0050dad 0x143714955800a 0x1b6600286d88dc7 0x1caa36fc0050dbd))) (q (q (w 0x14396472b800a 0x1c9e00287268e5b 0x1c8a36ec0050db9 0x141394723800a) (w 0x2bee0028b1484e7 0x1bea583c005160d 0x1460846fb800a 0x2136002884c962b)) (q (w 0x305a58dc0051831 0x146104b1f800a 0x13542668898800b 0x2ee608089269667) (w 0x249a5dfc0830f39 0x84a5f2c101021a 0x1d9a5fec6df0e3e 0x1b7c3954c038e6e)))))))) (q (q (q (q (q (q (q (w 0x1a1459986da980f 0x303e46883468db7 0x159c10f85db0b49 0x305e041825a9823) (w 0x18da60cc4750f45 0x158c5d64c1f88e6 0x5400d87809843 0x104a614c8a3003e)) (q (w 0xe444b44c2b8dc6 0x75418b4c2f8416 0x30d615381989863 0x5d24d1c1c71345) (w 0xd12074c0e909ca 0x139633286570286 0x30de39487650a15 0x1fc55f808b0185))) (q (q (w 0x29bc15b89689873 0x140c2788b150df6 0x18ca61dc37706e2 0x15ea61ec61f089a) (w 0xf442e584ad0622 0x8343128598987f 0x1d6c58f800b07da 0x6f2106c6fb0826)) (q (w 0x31061f583ed163e 0xc4a480c6d71201 0xff42d44c4383b2 0x255a622c67f0442) (w 0x11944aa4c47819e 0xf2c1e985570956 0x14cc297875a88cb 0xd1410b89749893)))) (q (q (q (w 0x277a4bac67d0682 0x30aa4efc50701f2 0x1a045fa4c4b8796 0x292e0fd8a4a97eb) (w 0x22243df85070d51 0x17ec19084d5021e 0x108420d84251016 0x1adc45f8693174e)) (q (w 0xea42f885f70cda 0x132c4668888989b 0x3c11485ad07fe 0x17cc13d81cd03ee) (w 0x202c33d85f50502 0x3134210841b084a 0x2e9c2ee88bf169a 0x9ec336898b0d6e))) (q (q (w 0x19ec1d485f10bee 0x1adc4e688be9317 0x202c2ee868b105e 0x17cc2fb8ba50486) (w 0x17c421284210836 0x135c451468b8bea 0x1354444468b8d16 0x262c42383a90d16)) (q (w 0x1efc07c84ae8d17 0x87c2d6498b8a3e 0x313611485ac969b 0x17c42fb866f0d6d) (w 0x160451b8582989f 0x17d42f8841b146f 0x14c41b886fa98a3 0x21c42f3862111be))))) (q (q (q (q (w 0x13e4300860308a6 0x25cc0fd85a498a7 0x313c324880b0bca 0x18e462988bf0d6e) (w 0x17dc1698473183e 0x1094210841b0be6 0xd4c1d485f50be2 0x30a434588bb105e)) (q (w 0x3156212841b0842 0x11442fe89550fed 0x307c31c806d00e2 0x21c42f384111382) (w 0x22fa3fbc3d108ea 0x307c31c8c4f18a6 0x28a423a87f7115a 0xea41698c5505ca))) (q (q (w 0x109420d84211852 0x1fde34588bb0ba2 0x22fa62ac6811821 0x17c427484f90d76) (w 0x216c1a7896898af 0x19242d28c1103f6 0x17ec45685db18a2 0x17d42f984a10c72)) (q (w 0xf245b74c59870e 0x7ec2c0848316df 0x17ec45683310cea 0x17cc1a782eb151a) (w 0x316e23b85f50be2 0x316c42d86811545 0x202a551c5f50be6 0x222455185db147e)))) (q (q (q (w 0x17441c382d318b2 0x28a423b868b1176 0x106c212842105ca 0x1fdc1e8898a9547) (w 0x313c27488891016 0x262e35d86b70ce2 0x106c2fb8aa3117e 0xea42f884250842)) (q (w 0x106c2fb898a9547 0xea42f884250842 0x18b44fe855e9317 0x103c231869314de) (w 0x17d42f985ad07ca 0x27d419949fd870e 0xf8401b804105d6 0x1924340858910b6))) (q (q (w 0x91c0e681fb13fa 0x17d42f8841b0492 0x22ec2508353070e 0x56c07688f893fb) (w 0xccc4b48121046a 0x3166035835305d6 0x225c62c8a9510b5 0x2ad445689fd099e)) (q (w 0x17441c382d30fee 0x22ec551882f0752 0x1fde4c588bf0d16 0x225c4c5c5351851) (w 0x106c26684d313fb 0x922551c4250842 0x2a8c4444ab583aa 0x29e23fbc7f718b7)))))) (q (q (q (q (q (w 0x199a59dc6791676 0xbdc49186810962 0x12c633c85f50bee 0xba4124899f0665) (w 0xc84192882f039a 0x19e4169811702a6 0x12c442d838709a6 0x22ec2e887f7108e)) (q (w 0x54c417499f8d16 0x216c269899f06a2 0x211c34588bb0962 0x9545e244b18fee) (w 0x168a4cfc5f50be6 0x17d42f985a500ce 0x89c51285ac978b 0x1aaa512c5f50be6))) (q (q (w 0x74450b857306fa 0x1cf440588bf095a 0x1b6433b867301da 0x73401383230642) (w 0x18fc32282f105e6 0x29e41988241048e 0xb4c0fd824f105e 0x21c421284210836)) (q (w 0x1cf642d85af108e 0x19cc3df8a01117d 0x56c33380ed021e 0x16c0328897093e) (w 0x289439e85ad07fa 0x17dc00b8047178a 0xe1c2fa84250be6 0x102a39ec889108e)))) (q (q (q (w 0x13a427c88a317de 0x202c45f83d1184a 0x130c33386770ce6 0x108420d85f707fe) (w 0xf942d785f5084a 0x199c07187468987 0x17d42fb8aaf064a 0xb9451f8a2881c7)) (q (w 0x1094210841b05a6 0x169426185ac944b 0x1efa261c5f50be6 0x8a262eca01021e) (w 0xa0419584c3144a 0x202c33988bf1112 0x12c439e80e30cee 0x10943fb88470752))) (q (q (w 0x1a2c45d84210836 0x228c2678b4081c7 0x106c261c53d0a92 0x1a2e3ee84250842) (w 0x38e071885b073e 0x22fc39ec0ed18b9 0x19fc35b8325112e 0x17c42fb80e30c92)) (q (w 0x22243fb88470752 0x267c0fb40e38962 0x1cf41904a2584f6 0x1d6c005856b144a) (w 0x121c29f8647125e 0x3c2c688710bce 0x289634986c908a6 0x2d045e8c3fd17a1))))) (q (q (q (q (w 0xa1414083a7144a 0xe1c21284210836 0x199417484b11112 0x22fc3fb884705ee) (w 0xea42fb86510d6e 0x12c607186590be2 0x56c4cf84c51899 0xa042f981130642)) (q (w 0xbdc32c80330bea 0x38c17d84b10e8e 0x16b2512c7f7108e 0x267c1148c4d87fe) (w 0x1d1c51281130642 0x196417d82f70962 0x17cc3fb884701c6 0x38e2fa84210502))) (q (q (w 0x1354258c1731111 0x237610288dc8fef 0x20bc33c892310b6 0x10940f9880b03ce) (w 0x44c19084210836 0x192432c8aae944b 0x12c651284b098bb 0x2d0409e8143074d)) (q (w 0x44c0ad81210962 0x106c14282810066 0xd1a258c4250842 0x7a42954a258286) (w 0x309445686770b12 0xea462b85f50be2 0x1ada295c0e31176 0x317e2f885f70ce6)))) (q (q (q (w 0x222461483e10a55 0x106c26884cd099e 0x22cc25884250842 0x1cf4444452b81c6) (w 0xd444174c61822e 0x158c2c788fd0662 0xa0434986470d92 0xc842438387050a)) (q (w 0x248c42d832505d2 0x225c07188b318c2 0xea462f88bf0a56 0x3196102833098c7) (w 0x134c0a9882f14f2 0xba442d8c631112 0x22ec63083251246 0x22fc2958897070e))) (q (q (w 0xea407188b318be 0x318c26b898a98c7 0x225c21284210836 0x94c4fa4c638a56) (w 0x318419081f702e6 0x318c33c86771112 0x12c413d852b112e 0x317c45f80e31166)) (q (w 0xbac63244b18752 0x27d60ea880a8a57 0x1d1a46bc34f11ad 0xc5a631c135027e) (w 0x2832632c2eb069a 0xd4c45d4a0d8d06 0xba432883170d1e 0xe7c3ee8a0d068e))))))) (q (q (q (q (q (q (w 0x202c0ea8c6510b6 0xfc020822b0b0a 0x108420d8281001e 0x55407685f1084a) (w 0x160c4fa4c65905e 0x106c1748651062e 0x17d42f884250842 0x114c281895493eb)) (q (w 0x29bc44484ad095e 0x161445f86750792 0x74c4568c4f0b06 0x8ac120804703aa) (w 0x17c42f3828103f6 0x20bc1a988710bea 0xd1c50687dc989f 0x14ac42d8c4f073e))) (q (q (w 0x22cc1c3835313ea 0x26cc40549f5905e 0xf84614858518ae 0x22ec26a84d71112) (w 0x9ec63281f513ea 0x17c421284210836 0x27d60aa80ed108e 0x106c26b84d113f9)) (q (w 0x307a4fec4250842 0xd545144a0d8c32 0xb4c4fa835585ca 0xea421284210836) (w 0x27d625880e31166 0xf2c092812d1855 0xe7c206885b07a6 0x15240ad87dd00d6)))) (q (q (q (w 0x29fc2a281210a7e 0x21c42f3848707d6 0x30a2551caa31112 0x2a8c5a084cf141a) (w 0x1094210841b05a6 0x16e44fa80e31166 0x38c45989fd1176 0xe7c26187dc93eb)) (q (w 0x106c1a9852b10b6 0x22cc1c384250842 0x27f445d8355105e 0x12c442389f50b5e) (w 0x1094210841b05a6 0x234a071c0e31166 0x13ec2ab43558d26 0xd0c42d44b1836a))) (q (q (w 0x1662261c1fb040a 0x91c30c8637080e 0xb4c32486510986 0x130e41785bd01c6) (w 0x27d62c686850bc5 0x160c4fa868d1175 0x17d42f88241039a 0x178a4fac82f0b7a)) (q (w 0x10c6314aa38d1a 0x17d42f88aa30b06 0x81442d83410b1a 0x1602627c1fb105e) (w 0x17d42f88c4f1546 0xb4c26189f50b1a 0x3142261c8ad01c6 0x2d04346866b0996))))) (q (q (q (q (w 0x1094210841b0a6a 0x14a435e86d08997 0x19dc59d82f71456 0x22ec53c8353108e) (w 0x130c0638c290996 0x1094210841b0bee 0x130e456882f0be2 0x130c265c0e3075d)) (q (w 0x27d630186fa8987 0x30a2551c4d11681 0xe4c19b4b3b983e 0x1f7442d8a79040a) (w 0x313e090813d0286 0x315e1a88205048d 0x211c59a830310b5 0x133444483d112fe))) (q (q (w 0x20bc2b180e3189e 0x10945a084c30d0a 0xd024bfc41b0842 0x10945514c4f8286) (w 0x22ec551c41b0842 0x318445f497f92fe 0x319617b8b27064e 0x19246328c5d03ed)) (q (w 0x237442d82f7148e 0x15ac2c680e304f6 0x291e4bf882f0986 0x7ec1a0813b1525) (w 0x16dc07182d30482 0xd4c26181d512fe 0x2a4e5238847105e 0x28f23fbc1210fed)))) (q (q (q (w 0x22ec3fb834103f6 0x130c4bf80e31526 0x8141a682408fef 0x211c0ea87f710b6) (w 0x130c2db82d3148e 0xb4c54f44c3905e 0x109421082e51452 0xf82261c4c30836)) (q (w 0xc842c487f78082 0x17d42f8841b0cee 0x135c1218c2892ff 0x1604324899e947b) (w 0x267e2fa85f10b0a 0x22fc61485fb1745 0x106c16986cb0d9e 0x38c1d784250842))) (q (q (w 0x2a4e62f88be948f 0x22b462ec6490b05 0x7ec0e681d50b4a 0x17c42f982470492) (w 0x304c2c04c5f8bea 0x17c413d8c138b06 0x174445d4c658bea 0x130c4598a3d18cf)) (q (w 0x106c21084250bea 0x92c62e4c698be6 0x102c1f284830b46 0x17cc4cf83c908ee) (w 0x130c45985f50be2 0x109421082e51452 0x3b43f3499f8836 0xe2c39586df02b6)))))) (q (q (q (w 0x19fc44b88e5025a 0x48419888710bce 0x222262ec2eb066a 0xffc4e08c6b899a) (w 0xaec62e85a307ca 0x216c1a782eb0662 0x7ec10f824d0442 0x130c4598a3d1176)) (q (w 0x17fc31b85f30bea 0xb9451484770c72 0x31a44cf880b05a6 0x31b6210841b084a) (w 0x16c00781f904bd 0x9ec6368483181a 0x22cc2fa84210be6 0xc14634899f0986))) (q (w 0x50c6058896933f 0xf9411483450242 0x19d42d18bc51112 0x22b42c186490ca2) (w 0x7ec1208973039a 0x20bc1a985f10502 0x10942fa8a3d1176 0x2f162f9841b0842)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(4,222108194734179),(5,218259904036963),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,12147826821),(41,468430992672219143),(78,4482939936853616213817596201468037),(88,927845989125062799),(95,11274756136),(99,15099961385),(113,15772147889),(115,100067639189659),(116,116010960257179),(133,134154714259603),(143,954862087519248519),(163,968373436358566035),(169,123159597981865),(175,10404368998033204142103),(182,9224227823600260079763),(185,56630687997974),(200,1153058410180968679),(217,711654512695975969),(221,9261364524271848161428),(222,224307217989731),(223,213861857525859),(224,216060880781411),(225,99515802632276),(238,10773348923201055662084),(239,10773348927599370608644),(250,810742502202318980),(251,1026915284316102788),(252,1026919682631049348),(262,79328117737037440745130288590112979553569099470962709),(264,10846928735012546469894),(265,10847144907794660253702),(266,10847144912193109417990),(276,819750800968704134),(277,1035923583082487942),(278,1035927981531652230),(281,1031423832416747653),(287,1108016912255041711),(289,9187550532977523703905),(307,1139548159779504309),(311,1837528577592639554),(313,1806001728584532012),(346,252231819058339855),(348,9335178535359059959949),(354,16040706225),(378,14905230450026009223186),(385,56631627276329),(390,468429892288561160),(391,4990047236500344315675665480597638),(400,12148048020),(404,57181517570086),(412,53882177339442),(414,6913040454),(415,1040432131183132807),(416,104465886920854),(420,1107989974220185750),(426,8389451838),(433,68727664451629),(434,65893504541391559796605070),(436,1053947328648847525),(437,10067542025),(438,563007134804705316),(470,17181425713),(472,609136625549358436973200851078),(475,80273342496835),(479,68726255427661),(480,108312969494662),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(493,11953940565911115702276),(496,116561924366468),(497,130307430326404),(506,12027736550504854511622),(511,117661570228358),(512,126457663250566),(521,15053020595190753755202),(523,923326993851793540),(524,1135030266232471708),(526,932334193106534532),(529,986377388634980484),(531,119860593524899),(545,1153060609405518005),(547,15906668685),(555,16040730798),(562,2150175606163128537125401028362246),(564,15053020599039849799746),(574,8634089656273022886021),(576,15034097808),(577,1071984270166769830),(585,1801487135586017298),(586,623995532835148849700872159368),(587,62266690256615168531366022),(591,981902380739747986),(600,436895898468065297),(609,15772033127),(613,17181794481),(626,118211661512887),(661,3800308533151081603113),(662,134154714259634),(684,1040435979809628310),(690,307042076661112988414421516332),(692,549493036716564530),(703,604186376475677435718452682900),(706,1062977070777794724),(709,1182075619436198885535255141489211091575685124),(719,130299510718512),(720,131404995559591),(723,125906229469331),(725,31133566349611409837727780),(729,4464575992129231691817),(737,56630687752233),(771,9445872501804106162344),(772,4612154448318535409700),(773,13429788191944442740780),(777,130307430383788),(778,138554371571884),(781,6913015887),(788,16040902830),(789,16040706222),(837,1925278),(848,138555311210682),(861,140754468831452),(863,31435871654542306642804758),(873,1751936540138848260),(874,436895898602283028),(875,1769950938648330244),(876,1787965337157812228),(877,16710811732),(878,1751958533056086060),(879,1823994134176776196),(880,3318039),(881,1842008532686258180),(882,623997044066210344282984095880),(886,3252501),(888,3350805),(889,8117526774613701460102),(891,3252503),(893,262470492037476332793191841836),(894,3350807),(896,3318043),(900,3318049),(901,3350817),(903,3219749),(904,3252517),(905,3285285),(907,3350821),(909,3252519),(910,3285287),(912,3350823),(913,1769972931565568044),(914,14757656497436332810258),(915,1783483730447679532),(916,14352044320389790793794),(917,1819512527466643500),(918,1842030525603495980),(921,3350833),(922,14499618272979467206722),(923,14794766178158820032578),(924,954842291477291049),(925,9335106467317178187921),(926,8670784948098048909397),(928,3350845),(931,129202415255684),(933,3252549),(936,3252551),(937,3318087),(939,14942340130748496445506),(940,571993285661066193087746924678),(941,14610298737421724516418),(942,563007134804648013),(943,4464566959640202780692),(944,123314344747336099095494722),(945,1067478470777610388),(949,12950091770787864870978),(950,80273342496875),(951,756685010740740136),(952,1026900988382969956),(953,954843394345042004),(954,1134987379439861884),(955,963850593599782998),(956,9445872501804105965716),(958,819735405523927094),(959,1035908187637710950),(960,1008886589873487968),(961,810728206269186100),(964,130306356584580),(965,657604719426961424),(967,9261364533069014925476),(969,1153060604975915181),(979,8781695141208258961583),(984,136901480063109),(994,9224227823600595624093),(999,6752183939648258367558),(1009,15053092659383337893938),(1011,3726494533608875917317),(1013,55531511930965),(1015,1153058410180968631),(1016,8634116662475879710870),(1018,4563738641),(1019,116561924366485),(1021,274752016621166630),(1023,8523359645637123842215),(1025,31435871591491361701224486),(1027,495453140528414807),(1029,1026940575633997924),(1030,17614380562366847181616839335918845956),(1033,54432000286740),(1035,2097201),(1040,32644834507256671550906388),(1052,3984965149812410720297),(1062,17613609731753707957505723450309787652),(1073,17613609731753707957505723451719188486),(1075,1117012568181407864),(1077,887309742778802308),(1078,8560329705973257527465),(1079,544983387359059999),(1081,270246767659229204),(1082,544968543952085012),(1084,1116992775226073129),(1086,125906632220841),(1121,100617059295382),(1122,99517144924293),(1123,99517144998021),(1124,779213455781740692),(1125,563009333223923780),(1126,68726255427620),(1127,104464947404937),(1128,1071984270166614182),(1129,8188125246),(1130,495430047629762582),(1131,544969643463712790),(1132,3210012722792375951391),(1133,50583374045204),(1134,463926292795285545),(1135,8389361724),(1136,57181383319629),(1137,391859901523484703),(1138,391843957598109715),(1139,981885336094474395),(1140,1153060607593128101),(1141,141303955292256),(1142,1053947327709200543),(1143,495453140528439366),(1144,113260906021007),(1145,92365419872296),(1146,544996034964226096),(1147,468429892154327076),(1148,544965795038658580),(1149,968378385771675798),(1150,6863004042621361627236),(1151,1139515171880190106),(1152,19949268407121976427069444),(1153,81919253839900),(1154,14462634679850460397574),(1155,1053944579265732770),(1156,1139548161054572653),(1157,1139548161053663325),(1158,1116993323036246103),(1159,1116974629257904180),(1160,139104663568436),(1161,134152566505619),(1162,99517413531796),(1163,855784545856962695),(1164,100616656642183),(1165,86321730314376),(1166,1107989974219931795),(1167,468429891147554852),(1168,633901773675270397284876402850),(1169,134152700993684),(1170,138550747259004),(1171,1116972980930379896),(1172,855784546259771542),(1173,614092617205154558101236809894),(1174,127554691555464),(1175,563017029335531597),(1176,116010759012502),(1177,1139531666702352538),(1178,3136252768095167610900),(1179,1044934630963486856),(1180,711649014467035166),(1181,83021986971678),(1182,968374537145335958),(1183,14429905059),(1184,139100503318676),(1185,117661972545620),(1186,68725986730013),(1187,1433767),(1188,100616455315606),(1189,53198529038822694076924040),(1190,3984965149813551693844),(1191,373831758179115028),(1192,1134986279256465449),(1193,108308875313222),(1194,262468981064678267941168398340),(1195,19949194611137382822494212),(1196,623995532908949338447685451972),(1197,9298226493818341236872),(1198,1556529),(1199,9002970490152766570589),(1200,270246767659229220),(1201,1139531116677685405),(1202,100617059352726),(1203,9335097462319832735908),(1204,279253966913970214),(1205,10773348927599706152964),(1206,3984965149814021595204),(1207,134152566579347),(1208,31435797804513967284232230),(1209,3726494533608741871654),(1210,616564868735153834017265303702),(1211,8389492828),(1212,76473634987712128990462130),(1213,436895898602479645),(1214,743124728398888980),(1215,1058471820742008996),(1216,436899746758762513),(1217,792725353370058887),(1218,6510313504),(1219,9003056068993060470893),(1220,55531511914578),(1221,1008926177124515927),(1222,130306959974522),(1223,1121526065091354820),(1224,3394583746320766631956),(1225,855786744209186966),(1226,1026919676791791668),(1227,1026920776303419446),(1228,68725986533393),(1229,1035926876180766772),(1230,134152700993700),(1231,1058473467660542005),(1232,90718098726997),(1233,8634116660276118233255),(1234,12818792558),(1235,11812159598),(1236,8188174385),(1237,53331011903496),(1238,990894733030301836),(1239,12752068753),(1240,1099004215442186413),(1241,55531511914516),(1242,57181114777668),(1243,1008893737839919200),(1244,563009333223923732),(1245,4612172464368527114300),(1246,14362591329),(1247,68725651431484),(1248,55531042111558),(1249,14942340129099094704159),(1250,990878239617589381),(1251,9335097462319832473764),(1252,436895898602676292),(1253,76168082578372321199407124),(1254,563005484463202345),(1255,104464947404965),(1256,108308070047826),(1257,6715317457704702353462),(1258,252231819259592726),(1259,116558836539476),(1260,8560320698775009263749),(1261,990879339733221523),(1262,7674638263315883761806),(1263,4612068857384821760029),(1264,990887036314615941),(1265,117659824562228),(1266,76473561092642293719277716),(1267,63475173286816934754680979),(1268,64383048328718116948459667),(1269,57430728615626287719702598),(1270,57181517430822),(1271,1139547611433173224),(1272,633901773896676366566932848812),(1273,563017029335293981),(1274,2535571103424878000936832075251758),(1275,3136216739298148761629),(1276,4612068855185597153309),(1277,68727664844892),(1278,2040043),(1279,126455917699124),(1280,562997787881611284),(1281,562997787881807901),(1282,1153060604975792276),(1283,16040648878),(1284,4058752127208035762198),(1285,633901773896676369315980026034),(1286,57181517652016),(1287,136354475966551),(1288,15235195044),(1289,124806717800596),(1290,12147007509),(1291,562996688168656916),(1292,1121523316177813670),(1293,562996688168853533),(1294,468429892288282644),(1295,9003074083391569952837),(1296,495453140528439334),(1297,1099003665954807976),(1298,1108003718115508390),(1299,12147916837),(1300,981897982155816976),(1301,134152566751389),(1302,990887036851560596),(1303,66527702081584),(1304,563007134938996784),(1305,33551491928950896100589612),(1306,3837386685926659637270),(1307,73753182904656193365115084),(1308,4058752127206894788649),(1309,8781690634858913120422),(1310,616566079210716153310258774220),(1311,563016480653180945),(1312,454917444138868777),(1313,463926292661051433),(1314,8412525993378942713876),(1315,1121525511710638181),(1316,68727664844860),(1317,9076870067985173766183),(1318,9076838540034976899143),(1319,563007134804508708),(1320,563007134804647972),(1321,136354542321748),(1322,138552827691132),(1323,1067447680156934276),(1324,12148048029),(1325,215421516141055859897210675204),(1326,57179168186376),(1327,1026937271394050132),(1328,15772336286),(1329,1153050158340235409),(1330,17181810861),(1331,2535571103424693533490597085741062),(1332,53332018831392),(1333,9224227823600260079773),(1334,990894733030301844),(1335,8389509182),(1336,136350046027863),(1337,136353804435576),(1338,116558836457556),(1339,9076843046387410083975),(1340,1117021912418426921),(1341,73752924623199418436657316),(1342,468418346275381265),(1343,56630687973398),(1344,126458065182804),(1345,83020040822866),(1346,12148047893),(1347,74960079208566763698167890),(1348,855780147139362951),(1349,57179973738535),(1350,66527701630993),(1351,15772082327),(1352,1135032458745126981),(1353,140753260421244),(1354,129205435555927),(1355,125355601207437),(1356,14295670962),(1357,16577372308),(1358,6912925734),(1359,6912606225),(1360,138555109933246),(1361,16712032342),(1362,3726512549656854413353),(1363,1153050159749546129),(1364,4612140914978859687977),(1365,64986515114354796263473287),(1366,860283745827127432),(1367,134152566751365),(1368,77380587561805233492656290),(1369,8412706189046654935188),(1370,31435797804513967284232200),(1371,57181114761224),(1372,743151119899574340),(1373,6678189784575616131140),(1374,2515291169097210980392989583048770),(1375,1053944579265675409),(1376,1441855),(1377,954849988058800183),(1378,688320656035441644330211852306),(1379,1139544861982818483),(1380,495453140394049613),(1381,17614380564842425028692158333682303012),(1382,626473226744607869085566763040),(1383,7181500464),(1384,563003285574426644),(1385,1116994974048518160),(1386,279253966913716243),(1387,1107986125593763990),(1388,118209782390943),(1389,53332421550148),(1390,373832857690759190),(1391,5054876281347210813476),(1392,1153060609204125883),(1393,1026918033095172228),(1394,3837386691973973729321),(1395,7674638254518985359493),(1396,30790016966703),(1397,10066501641),(1398,2066283061725517496327),(1399,6980165699),(1400,32039744295566358048260140),(1401,6494033123002691993736),(1402,12282364063),(1403,544991085618315332),(1404,7181500496),(1405,262473817100029646078455365636),(1406,59380608065616),(1407,16912310332),(1408,8389435452),(1409,1135032464650698812),(1410,14314948152665208881180),(1411,37782916774036839080493084),(1412,138555109933232),(1413,17614096554156082120650568836170743836),(1414,15302434957),(1415,8389484636),(1416,68725651243067),(1417,8187682863),(1418,262470492037476332793527459884),(1419,58830852235300),(1420,2066283061726054572070),(1421,170161456337533508281444556195792355999750),(1422,68725651152941),(1423,15089819494550180372486),(1424,4612172464368527310916),(1425,486445941273698340),(1426,486445941273698372),(1427,139100503318692),(1428,468429892825489444),(1429,807168341448901064183173414918),(1430,5192923331761572236401782127566916),(1431,549495786166698034),(1432,31434137529985090864611333),(1433,14295171158),(1434,968378385771700374),(1435,58830852235332),(1436,7382483003),(1437,67707889606689051955232816),(1438,2150187984959095415146879673450502),(1439,68725651497020),(1440,981902380337037398),(1441,6161680925769314107400),(1442,9335169515514481582200),(1443,626471413061316077540284399778),(1444,31435871591491361164263432),(1445,138549069316193),(1446,74357719596934552016576681),(1447,1824016129711505474),(1448,1783483733065171010),(1449,16376045731),(1450,14462706768234515324934),(1451,9297978721614351212598),(1452,4612154448320481894468),(1453,1153038058476781584),(1454,3984965149814424215629),(1455,42041825443638678169279933591151755396),(1456,609136625549358428175966994566),(1457,126454441304094),(1458,990904628500660369),(1459,6493970066010503446663),(1460,86321730297989),(1461,563007134804754509),(1462,3800281511003225767943),(1463,109414628261968),(1464,88859848090739691953127463),(1465,104465886920727),(1466,7600774715381550022790),(1467,74357719596934552016199815),(1468,1139534412930891924),(1469,9445872497402972536976),(1470,17181368479),(1471,123706333118504),(1472,450660955346230907172350394502),(1473,1026913082138239016),(1474,120956816294021),(1475,120957890175109),(1476,486445940870610961),(1477,135806062076052),(1478,53332488224785),(1479,53332488200209),(1480,81919790997589),(1481,9113515823514512384134),(1482,9335178535359664062637),(1483,12752101521),(1484,9335178535359059730605),(1485,136900472741928),(1486,860288145416790056),(1487,6678478045741919027240),(1488,9187519006128649724039),(1489,59380608016432),(1490,1121527164602982497),(1491,1153058410180960485),(1492,1153050159950872721),(1493,10810269458237556883522),(1494,468429893161099300),(1495,1053946778892910737),(1496,6087988553658181394524),(1497,9003065055298708742321),(1498,59380540940324),(1499,6107602964),(1500,9150292207624044707960),(1501,1153050159615271060),(1502,68726054076466),(1503,1035920832222511120),(1504,67),(1505,125906229469332),(1506,4766940730858847568264555313668144),(1507,1139548160517644445),(1508,16980582590),(1509,549493036112338997),(1510,92918800089233),(1511,136901345820820),(1512,9076838533990616129671),(1513,626471412913719610253556088964),(1514,104464276111495),(1515,1044931881915957383),(1516,9076766473647597731975),(1517,1053939081371992223),(1518,4612230984222426505236),(1519,117110136291464),(1520,92918800089223),(1521,9003056070092773687460),(1522,1116979029250982008),(1523,120958427046042),(1524,563003285440184388),(1525,680074333749919782),(1526,8560329682331811217544),(1527,140752589652049),(1528,10067443733),(1529,7932955736241568268438),(1530,1040432131183288470),(1531,117110136520868),(1532,139102516601013),(1533,1031424932129833108),(1534,252559716987521837668862312452),(1535,14647174191377277050886),(1536,981901280825409620),(1537,12876304794493026664514),(1538,954849442665644116),(1539,262463237744553761983627837444),(1540,1040435979809603750),(1542,71939646596776409689276550),(1543,74357719601440899416244374),(1544,9076870067985376010409),(1545,604186074354943536044875022504),(1546,1040457421293019305),(1547,792726454291169425),(1548,1134986279256858705),(1549,1139547607070425236),(1550,563017029805056045),(1551,60480119644208),(1552,468430992874053668),(1553,3210102794784923336711),(1554,815218059786289237),(1555,125906229543045),(1556,1008926177124515936),(1557,262470492037476332790507159556),(1558,490949539357368390),(1559,463901551636160559),(1560,3726494533608876089364),(1561,2150158273189152981948456065581074),(1562,1067474069576982676),(1563,2150173130585465956269840052797468),(1564,70729023415463032382406789),(1565,20771337599839837449923812339676012597),(1566,7248609359),(1567,36573990994972750910038069),(1568,247617931981227830882779701269),(1569,3726512549656854413357),(1570,8560329705974398263431),(1571,19949194611138482535448580),(1572,14610298741270619193410),(1573,2150158272886700103058918511525892),(1574,609138438938087858917432672390),(1575,118210252169382),(1576,1099007517265797332),(1577,71029004088337379933986869),(1578,1071983720276615337),(1579,36573843430010865532084232),(1580,4464391319254735331337),(1581,1925204),(1582,336238029275836752467245381174332118892582),(1583,4766940730855674223818043084316680),(1584,1058445428234625111),(1585,129204898422916),(1586,9003069581441411481768),(1587,16644923497),(1588,129208186970217),(1589,15772344404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10840ad80651819 0x17cc2fa848300d6 0x216c405875f01da 0x1694324868118ca) (w 0x20bc1a98c5f178a 0x28f445d8c69133e 0x108420d85f305a6 0x22cc07185f5084a)) (q (w 0x191a4cfc3050986 0x6f436f8a3d891e 0xddc1b8872d0e56 0x2f1611a80730626) (w 0x1c9c06c800b0c8d 0x1bc1c8838b0b16 0xcd419881cf03a6 0x302e1758241048e))) (q (q (w 0x2d0436184cf1675 0xe2c2c588e51816 0xcc40e781d30092 0x9041238973066a) (w 0x179c21284210836 0xbac1a685af10e2 0x108420d898a8d87 0x1a4c5e2498b884a)) (q (w 0x15ac4c586cd117e 0xbac43885e70bca 0x225c10181fd0996 0x23e4076815b027a) (w 0xb4c26186c3046a 0x31641c987dd00d6 0x22ec4cf882f069a 0x262e0798c5a8997)))) (q (q (q (w 0x123c59dc6c50c8d 0x1f74005813d112e 0xccc1c583930e4e 0x6aa5e2c5e70242) (w 0x123c3ee80db02ba 0x26aa0aec549024a 0x16b46148c0b87ca 0x5745a0867f099e)) (q (w 0x108420d85f31316 0x22cc07185f5084a 0x9240ea81cf178a 0x267c36181fd0b5e) (w 0x130c1a682eb05a6 0x1d6c1e5840c82bb 0x12ec26f849307ea 0x1a6c199861f0c8e))) (q (q (w 0x243aa838b1672 0x1b7c371800d0b16 0x73c0e9815d0db2 0x80c265824903aa) (w 0x21c42f382d30d86 0xd3417585af0986 0x202a0aec99f105e 0x108420d85d9148e)) (q (w 0x16bc26188b3084a 0x5764cf815d0927 0x57442d8a8f0681 0x4340ad415d81c6) (w 0x27cc54787bf0997 0x262e34984d31112 0x24763a38c631239 0x22444483df0089))))) (q (q (q (q (w 0x18e43df8c53021a 0x30a42398c1f128a 0x106c16988bf1316 0x267c2d784250842) (w 0x104547815a9317 0x22b44c5866f0b12 0xb9c0e681d500d6 0x22ec1a98241048e)) (q (w 0x17d42f8828104f6 0xb4c0fd882f0b5e 0x5742cd8227123a 0x38c4cf84c31166) (w 0x166c361885a8b37 0x20bc0ae81fb0926 0x5764cf84c305a6 0x102c0768573062d))) (q (q (w 0x16b409083e502b6 0x17d42f98c5d066a 0x1b1c199459b85d6 0x3b40ad81210d87) (w 0x262e1a782eb11f2 0x19fc39a853f112d 0xf9410985ad0e32 0x15cc2088af700da)) (q (w 0x188430f859b1316 0x21c42fa85e70be6 0x17fc2fe84771166 0x964127822f069e) (w 0x18e431b85dd1176 0x16bc1728a2908ee 0x5742ed880b05a6 0x108420d8425133e)))) (q (q (q (w 0xffa12cc4c31166 0xd042d68143027e 0x93c12c885b0d02 0x10842f9899f02ba) (w 0x130c45980e30bea 0x1a04547834882bb 0x211c26188b301c6 0x44c3a3425982ba)) (q (w 0x1840d7459b8206 0x2fa4c5c0651017 0x40c0ba499f818e 0x2cc05e815b021e) (w 0xa1414081ab035e 0x4f407184250842 0x211a059c42107fe 0x2ce53080b302ba))) (q (q (w 0x40c0ad40bd899e 0x16240f983c3026e 0xf241e888ad0cee 0x11cc207840b00d6) (w 0x17c440880bd1146 0x57442383e50bea 0x12e455188bb0ba2 0x2ce0598c6b0166)) (q (w 0x216c471898b0fb9 0x225c1f280e304b2 0x130c45980b307fa 0x5745ef8846817b) (w 0x2224059806500b6 0x1640ad40b3817a 0x168c127822900c6 0x17d414085f30b5a)))))) (q (q (q (q (q (w 0x96405984c31166 0x2e2c0ae8847022e 0x5744238679022e 0x13a435e88be817b) (w 0xc9407684ab1402 0x28ac44b87bf090e 0x17dc32486590cfe 0x14a435e40e38be2)) (q (w 0x22fc54986cd0ce6 0x17c4212841b0bee 0x262e1e888ac9023 0x204428384af12fe) (w 0x124c53c8241039a 0x20bc16985af04b2 0x16b40fd85a3049e 0x22cc05e888901c6))) (q (q (w 0x2cc2fa85f30986 0x211c08787bf01da 0x18c02c815b02ba 0x16b42d1824f0452) (w 0x57412c884701c6 0x22cc2fa82810be6 0x2f444480b30986 0x17dc33886b480c7)) (q (w 0x1a045a640b38be2 0xd0205ec5f50be6 0xa5c2bb415d8276 0x4f40ad424f8526) (w 0x124e0a7834084b3 0x1d52261c5b11461 0x4b451a46b58dc6 0x4043a349f387e6)))) (q (q (q (w 0x28c638887269453 0x28d634a84f10d51 0x291e32486590645 0x8aa530c38716e5) (w 0x1002126c059049a 0xfac44b4aa380ce 0x1a4c3554b4d899e 0x124e1cf849296e7)) (q (w 0x2e2e2ff85fd0df5 0x30925e2c0610801 0xbb41894bdf89f2 0x1b8c3a683da981b) (w 0xbfc0a289e88e9b 0xf642bc41458932 0x10c42ab49e983ae 0x91a629c46b0822))) (q (q (w 0x80c36c4c5b8566 0x19bc35e4c5d8e4e 0x1a5426e86a898bf 0x1a5c1b886aa98c7) (w 0x2ca634c6fb18cb 0x188439340b38a32 0x12ac27486ba98db 0x31c614686fa98df)) (q (w 0x2f41a0806507fd 0x18ca639c421043e 0x1bea63ac6370522 0x2f44594c7789ee) (w 0x31e63918718817b 0x18ca63dc42d0c71 0x31f630086a9085a 0x2a4a63ccc790425))))) (q (q (q (q (w 0x24ba549c8bf0d9a 0x2a541d5492f890e 0x133c44b4c7f80c6 0x2b0263fcc7f1903) (w 0x38c2d64c8380c6 0x8a426983ff1112 0x17d421082810be6 0x56c02d8b76990b)) (q (w 0x134c444873d01c6 0x168a39ec5f50be6 0x32141ff85ad04a2 0x10842f9873d01c6) (w 0x22240ad84b90bea 0x1b8a071cc6109a6 0x4b4092825187a6 0x22cc1f58a7f081a))) (q (q (w 0x121c497841301c6 0x56c269806b1112 0x318442d88710bce 0x179c5138aca81c7) (w 0xadc11988ad10e2 0x1d1c174864305e2 0x4cc09c8333066e 0x14fc63080e30242)) (q (w 0x1f7464186c908a6 0x31fc42d86930a92 0x1aea119cc811526 0x31ba39ec6cd0a3e) (w 0x3e464085f1090e 0x2cc444873d0f7e 0x8cc42385f10d9a 0x289e03183aa8167)))) (q (q (q (w 0x3cc2a28c231855 0x134c444848709e2 0xac17588710bce 0x21d43558313086a) (w 0x22fc17586930d5a 0x211c4fe88bb0166 0x2b2e63f885b0466 0x236c4c4853f0419)) (q (w 0x24bc32385451876 0x179c2698889090e 0xddc175869310e2 0x2b2c119884706e2) (w 0x31fc42d80b3117e 0x1d1a059c8a31902 0x38c0998139118a 0x1f7436484530a7e))) (q (q (w 0x318463f85491906 0x267c6408a930d26 0xf945a680bc81c7 0x186454789ea817b) (w 0x2f454a8c731166 0xd3c42d899f0972 0x27f445d80e3108e 0x2ce45180b31902)) (q (w 0x2cc05ec9fd18cd 0x38e31d85948167 0xd1448e8b6911cd 0x2c402f822b0d02) (w 0x4ec0d781ab0682 0x10942108281073e 0x222631d88068467 0x132a451c5350165))))))) (q (q (q (q (q (q (w 0x4b436c48c58102 0x247660585ac91cf 0x16524f5c20f13e5 0x1be2547c2b30576) (w 0xf82549cac5001a 0x106c0ad84cd006e 0x22cc33f891c952b 0x17d42f981fb040a)) (q (w 0x17ce45188970166 0x23f2459c4f90d59 0x1efc12d84fb1366 0xa04076810f02b2) (w 0xa060598063050a 0x11d42d3898b0821 0x20c03e879f0e8e 0x23f6059806b0102))) (q (q (w 0x22fa48ec2e912f9 0x1efc294837918be 0x17c4212841b0bee 0x18e22fbc0b30a9e) (w 0xf4455d48bf852e 0x2b2e29e87dc92fb 0x228c44b80b3028e 0x23de1e888f6969b)) (q (w 0x131a5bbc5f30489 0x4345144c0b8cca 0x317e02d84c69453 0x2d3432c86650e8e) (w 0xcc0fb8677064a 0x9ec087815b0642 0x2b2a5a6c8a3112e 0x228c44b80b315b2)))) (q (q (q (w 0x166c489874698c3 0x1b5c0d889049227 0x122c1e984650666 0x179c25584af0c8a) (w 0x2cc27d88a310e2 0x56c0358b76920b 0x244c023890501da 0x19dc4bf81cd03e6)) (q (w 0x12844088bdf115a 0x216c53c8a27070e 0x22ec05987bf18c2 0x20464178b4d13fa) (w 0x8ce05982331595 0xe1c4b48c590be5 0x289c4fe88bb06a6 0x216c4088847105e))) (q (q (w 0x228c44b8c6b0466 0x17ce47e815a8467 0x2b2a408c233021e 0x25a2417c0b31232) (w 0x96c1c388fd83f6 0xd3c47c81cd0756 0x28a403e882f10b6 0x27f445d806301da)) (q (w 0x314412b8588920b 0xf4426388ad0c92 0x1274207841107ca 0x1f43cf874708ea) (w 0x56c03580810106 0x20444238905152a 0x228c44b85f50be2 0x95e11980b30942))))) (q (q (q (q (w 0x17c4c181a90365 0x21c42f3828108ca 0x3b4257823300c6 0x11c05987bf09f6) (w 0x106c089809f0b36 0xa14081817504f6 0x8cc2f98257084a 0x131c10f840080c7)) (q (w 0x1f74242839f02ba 0x1084341853d12f6 0x8cc05988a3112e 0x18c42382570f7e) (w 0x12bc2fb898a84f7 0x22ec1a782eb062a 0x2cc27d84a113fa 0x1efc031884701f2))) (q (q (w 0x20bc13d406384ae 0x31ac119806310b6 0x1a2a031c8a3112e 0x228c44b8063027a) (w 0x2ce07d86d880c7 0x18a119c34f13a9 0x113431b4063817a 0x113c26040bd88a6)) (q (w 0x1cdc3b3850c84af 0xa062788b3e84f7 0x852142c3d70951 0x106e1228249055a) (w 0x912210c44f0e51 0x1b34303442580aa 0x2acc274836c88cb 0xdb62b58321039a)))) (q (q (q (w 0x166e0ef826905e9 0x77c12382650429 0x1f52132c41b12d6 0x179e57a83b50d9a) (w 0x17c642f89490fc1 0x1b7c38c871504c9 0x25ac12345f38dae 0x2c7458345f5848a)) (q (w 0x69a2fbc63905aa 0x9cc39f460782ca 0x1b7c17a468b8706 0x1a4c497841285eb) (w 0x106a3a3c53f0a8a 0x1c8c22987190b26 0x91412482ad0df6 0x1e7e2328a908ecf))) (q (q (w 0x1edc3dfc10f1565 0x20461e884ac8fbb 0x43c4a0482f890e 0x1c343908264908f) (w 0x30aa42dc1bf037a 0xed2438c3d307ce 0x1a7c1b448978d9a 0x1b3444b8323075e)) (q (w 0x80437d426784ce 0x2ffc39343f187e2 0x22b61ae86469147 0x22ee22584510c65) (w 0x16a2482c4050489 0x1efc3dc4913844e 0x12843428a0e92d7 0xe740e3828692ff)))))) (q (q (q (q (q (w 0x18c1a283470732 0x13cc2828c2a9317 0x9459849fd81ee 0x940158248944f) (w 0x28403c80689453 0x17bc2f6864694f3 0x2b2e33b8922952b 0x2812583c3cb0825)) (q (w 0x19cc42986cd16a6 0x225c26c4b1d9282 0x2cfe1b582489663 0x17ca5a6c3eb0835) (w 0x2d322f9c02d07a2 0x73c2c54b4d880a 0x1a1426c4b7785d6 0x2dda628c4a117ff))) (q (q (w 0x1c6c20d4b7783aa 0xfc6122872707e2 0x31663b087410705 0x1ca2630c54f09b1) (w 0x10c4286876507ce 0x31ae3ab800898cf 0x191c637c3e707d6 0x10c463386a518e7)) (q (w 0x3206004864698ff 0x320e16b82d50e4d 0x1d6a642c4350c15 0x3032643c50309e2) (w 0x2cbc10a4c0d86e2 0x17ca10ac26b06ba 0x23e21aec3eb080a 0x12a22f9c0fb03a6)))) (q (q (q (w 0xd7c3234b2f960e 0x18fc354435f8662 0xe161c283609913 0x1ef2645c05f0455) (w 0x21c2646c8a10a3e 0x2c7a647c3cb07da 0x323c20984c10252 0x150407984870796)) (q (w 0x1342124c918a8e 0x2c7c09484c1084b 0x121c2a385410826 0x14402482448253) (w 0x18e2212c4250982 0x10d463d4c938866 0x31ee05e84dd04f6 0x324e2348c930825))) (q (q (w 0x323c64ac06f081d 0x2c32382ef0dc6 0xf4c55e86c10c32 0x1f5464bc55f08c6) (w 0x14fc3ad8413090e 0x2df429a85490a8a 0x2fbc3194c999782 0x2fbe2f485eb1142)) (q (w 0x1d6c64c8c9710a5 0x2f042438bef0826 0x325e2a2853f0a6a 0x32660e783750635) (w 0xd14563c60f158d 0xb2411586810fe2 0x4ec1a081af00be 0x22743ea866f073e))))) (q (q (q (q (w 0x10c464b86cd10a6 0x121c25584ad09d2 0x325e03185490a6a 0x191c16a869b15e1) (w 0x1440e7830b048e 0x2c7c260842500de 0x121c4068413191e 0x3cc07d85450a7e)) (q (w 0x2fbe3668bee9937 0x1362646c8a1191a 0xf2c64d4c9d8d9a 0x31ec1698b309937) (w 0x3e46468c9b0952 0x12e42508685192e 0x14d41a98bc1090e 0x162415083aa9663))) (q (q (w 0x91a646c4ad0792 0x56c035807f12a2 0x1dd40f88c8d01da 0x1fc41a2865105fe) (w 0xb2411585670d02 0xd040d781fb00be 0x217c52a8925073e 0x121c25c8b311162)) (q (w 0x1b8a492c06306a6 0xc5c1ec826f05de 0x75425584ad1042 0x151c48084c09043) (w 0xf64177844f1663 0x121c25683171042 0x1432410c1d51782 0x12a459484dd1892)))) (q (q (q (w 0x2c7c36c876907a2 0x208407c80fb01e6 0x24940ea8b17084a 0x24961a98bc1090e) (w 0x1d9426081250da5 0x319e218850d18ce 0x5fc5bb812501b5 0x308c54a85f306de)) (q (w 0x121c25582eb062a 0x319a06dc35311f2 0x12b45db80db0a6a 0x308c54a85f30956) (w 0x36e1a9848705d6 0x81429586c70b31 0x14fc2a28b0682ff 0x2c7c24382eb152a))) (q (q (w 0x1b143f1452b9782 0x1f8e19a8333040a 0x10b43f184bf0815 0x14ac25484dd0a1a) (w 0x36c58f876901f2 0xd4c24382eb1846 0x6da295cbc1124a 0x10cc534863905b2)) (q (w 0x31243b084a90856 0x1c0c29585370a66 0x3cc58f86d30db2 0x17cc5e080db01f2) (w 0x121c1758c23152a 0x143206dc92506a6 0x121c4c48b2909ba 0x2c7c3b480f903aa)))))))) (q (q (q (q (q (q (q (w 0x1d84142450d9782 0x1b6428685331892 0x75447c80f3163e 0x17cc54a8c2301b6) (w 0x2f04243892505d6 0xe5c53740db86a6 0xa1613685eb0a92 0xa144388b310825)) (q (w 0xbb400686e30e86 0x14365e0848705de 0x2c1008a330b31 0x103a295c75b0df6) (w 0x1da60de8599046a 0x31fc32385450a55 0xc540e783710d4a 0x286c2868a95062e))) (q (q (w 0x2edc255850309f2 0x121c5e08353095a 0x7fc16a82468a1b 0x2bfa0ffc6fb00de) (w 0x12420748718d46 0x2bfe22684c1124b 0x21c40ff8b31889e 0x73c5e082ed060e)) (q (w 0x7fa183c353084a 0xc541b88c7f15fe 0x10940e78307152a 0x140c27c8a1b0a1a) (w 0xd4c2568bb70956 0x29ba0ffc4871782 0x14362f583079582 0xab428683f10ecd)))) (q (q (q (w 0x190c176837705a6 0xc5c18d82450492 0x7fc00081d30052 0x12ac2568bb70a06) (w 0x7fe24383531782 0x4a44808b4d0981 0x129c35785e90866 0x1b5c38c83090c7e)) (q (w 0x3ec243830b084a 0x95a1f8cbc101e6 0x1b640948c871202 0x3cc07d8487084a) (w 0xa14094c5031782 0x343a183f10952 0x2f04176830b084a 0x3cc07d848706a6))) (q (q (w 0x310419c428583fe 0x324448084c1191e 0x2a5407980fb1782 0xfc60ff8285090e) (w 0xfc4212831111bd 0x36c0ff8487094e 0x1bc4d543f186a6 0x1abe09784c08a1b)) (q (w 0x104c37c844f0a8e 0x2f042438b1f001a 0x10323a1c0f301f6 0x27b23b3c3ed00de) (w 0x191c005820707e6 0x2a545e08c870d26 0x140c3a18545090e 0x2a541f884a909ba))))) (q (q (q (q (w 0x121c06d81ff050a 0x2084094898883ff 0x7fc0ea8b17084a 0x4a606d8353090e) (w 0x113422986e30ed1 0x191c260852b024a 0x73c1b886a518fe 0x2edc18a84f90a06)) (q (w 0x286c25584ad11f2 0xbac6118a950be6 0x102a0ffc353090e 0x1d1a142c44f089a) (w 0x36c5e081ff163e 0x121c1758c23152a 0x25a20ffc12906a6 0x1cac0fe8971055e))) (q (q (w 0x3cc1b883770dbe 0x7fc0ea88f90626 0xbac2f98a951846 0x121c1a980db0252) (w 0x101413240db9782 0x35c094c4c114fe 0x1c5438f83d30dc6 0x2edc5e087570826)) (q (w 0x121c25584ad0862 0xa438e841a83ff 0x4bc48086f9005e 0x151c260859301ae) (w 0x2f040ff844f08a6 0x4be24384ad0c86 0x32520ffc7150b35 0x1d5c1f8c44f089a)))) (q (q (q (w 0x1c000842503fe 0x12b45db8431025e 0x4be5e084870956 0x229c4298b27107d) (w 0x28405680b083ff 0x4fc3ea839f035e 0x250408187810a92 0x14d44538853107e)) (q (w 0x20fc61380c701b6 0x2c606380db113a 0xba406d812f0a6a 0x13ec5f788a0825f) (w 0x1ef424384ab09d2 0x211445e8859108e 0x3202097c12f01b6 0x13021f9c6c10c32))) (q (q (w 0x14ae03785f500a2 0x2cc43ab871507da 0x21c0c5459b8002 0x1b241cb826906b2) (w 0x6e410080d50c76 0x9942fa84c10b26 0x2af4204840308ee 0x1c7c38a86e307e6)) (q (w 0x1ba438287570e8a 0x9ec39a85490e52 0x2a54218859b0826 0x12b45db84ab1782) (w 0x121c25683d3090e 0x35602f8b92810f 0x4ec0d785f10692 0x62e42f87e1073e)))))) (q (q (q (q (q (w 0x151406d812f010d 0x214c17b883e810f 0x36c04380c70162 0x2b2c42f40878a6a) (w 0x30aa058c84b1162 0x4be2a085470b36 0x33c38a871f0251 0x4bc4e1859b0253)) (q (w 0x1302097c541005a 0x2f04243890106ba 0x1d5c09481b9805a 0x121c01683cb0b36) (w 0x73421241299782 0x22ac06882f517f6 0x3b45e08271152a 0x9c607889fc84cb))) (q (q (w 0x3b458e88450251 0x30422c88f085eb 0x157c1a081af0766 0xe7c09d86cd02b6) (w 0x2c7441f88350f96 0x121c17a84a909d2 0x151429f854901da 0x20fa058c0ed0162)) (q (w 0x31c45388531282 0x21c07680db0162 0x31bc59d40878a6a 0x49417984c10666) (w 0xf4c2a284130dc6 0x2f0442280b18b36 0x12ac2568431176e 0x2b52060c351090e)))) (q (q (q (w 0xbcc59d82f5824a 0x121c00482510693 0xbc014824484a3 0x9421aec8e50dc6) (w 0x104c128c35d040a 0x2f04243859b0eae 0xba413343978a8a 0x19cc1cb8a951142)) (q (w 0x10c42748bb70182 0xd4424384ab095a 0x22f405840c180c6 0x12b45db84310182) (w 0xd445e084870956 0x30601284108163 0x23b2133c063050d 0x18c3f8428780c6))) (q (q (w 0xece03186e4872f 0xda22a0c06312b1 0x18c531436980c6 0x5603180148a8f) (w 0x2a9a2f8c0631561 0x18c49046e580c6 0x1c760318abe8dd3 0x7a00dc0630035)) (q (w 0x18c5d7401f80c6 0x1da60318bba8e8b 0x2eca39dc0630e75 0x18c5d447f180c6) (w 0x21c603189069043 0x11f2476c063168d 0x18c5ed447d80c6 0x241e031897491e3))))) (q (q (q (q (w 0x268a490c0631871 0x2de4450406380c6 0x320c2cf4941901e 0x1b1c1c5800b0e7a) (w 0x3c417a83490f5a 0x121c41f8845191e 0x181431a459f8a7e 0x2c3938c830eae)) (q (w 0x7f4363838b0012 0x323c47282f50692 0x2f04243859f1282 0x2c42a2853f01da) (w 0x10b4060459f86a2 0x27f413d8a5b0183 0x33c3518bc1108a 0xe143964959825a))) (q (q (w 0x1c040de815f0e82 0xb5c36083f30c8e 0x7f4197832d0c66 0x940158a29048a) (w 0x9ec52d8435085a 0x4b44ac894113fa 0x15245e084c1019e 0x14fc06d80b101da)) (q (w 0x21c1a884a90a8a 0x57e243822f0d46 0x255a196c2f10c8d 0x1d9c138827b0182) (w 0x151429f80c19782 0x3b44a084870952 0x36c35180870162 0x8d414d4385845e)))) (q (q (q (w 0x1cb41c08411046e 0x10dc21a842d0e82 0x9ec3f181fd0716 0x3c406888e505ea) (w 0x3b45e08941070a 0x151429f80db0162 0x1a8c04383510952 0x8bc0af84bf090e)) (q (w 0x239411b8c7a82bf 0x1d9c060841104e2 0x2114366855f08c6 0x12a4274815f107e) (w 0x2c41a88bc1090e 0x14fc35180db010e 0x320a0afc22f0a8a 0x18cc31c83f305e2))) (q (q (w 0x3b44a08b068537 0xb406786e30703 0x10cc14d43859782 0xa6e42284130856) (w 0x1b8c36c86df070a 0x167c26080cf025a 0x2f04243815f005a 0x1a8c06d80870162)) (q (w 0x57e11785450a7e 0xd742a2853f0701 0x57c1028bc113e6 0x21c1a880db0162) (w 0x1b7c14d822f0d46 0x121c016835d0db2 0x14fc06d80b11782 0x8144f988e50a8a))))))) (q (q (q (q (q (q (w 0x1a8c043835102be 0x2504422429b845e 0x12a4513895704e2 0x81447289f30536) (w 0x2c4076854502be 0xd445e080db090e 0x57e11786a3010e 0x3f214dc2f106bd)) (q (w 0x57a1aec8e5144e 0xbc4456415f8a6a 0x77e14a81de86bf 0x25fa1c0c4a109b1) (w 0x19dc19243858a9e 0x2274565883e886f 0x1c06063859f90a6 0x6fc323835b0e49))) (q (q (w 0xa040ef870d0e26 0x2c3c09484e118c6 0x1c01684a7010e 0x8bc06d8b31084a) (w 0x101442d41bf890e 0x33c06884c10c8e 0x8bc06d84870372 0x36c09484e1005a)) (q (w 0x24020dcc1bf045e 0x2162202cbc1019e 0x95a132c84504ca 0x9940df81b9080a) (w 0x121c11780db005a 0x6e41e5812e8373 0x2f04243802d04ca 0x36c07683850e02)))) (q (q (q (w 0x113c295412f845e 0x1bac37787290e26 0x1c00080fd04ca 0x31bc5de41b99782) (w 0x10144ab84c101a2 0x113c35741bf9782 0x1c6438f87350dc2 0xc012802b0836)) (q (w 0xe0dc8bc1037e 0x21144558acb10b1 0x152407687010006 0x12a428384dd0a06) (w 0x36c2438087025e 0x1302001c385045e 0x121c097c12d07da 0x6fe37187468373))) (q (q (w 0xc0788bc10372 0xa5c58a4257805a 0xbd429f88df12ee 0x130422781b912ae) (w 0x36c243825714b6 0xc1a8822f1782 0x129c587802d094e 0x1b8c00583488373)) (q (w 0x15142cd84130eb6 0x121c0dc88bd0a7e 0x57c1178bc101b6 0xf2c016800306a2) (w 0x22ac17484368373 0x2bc212bc845152a 0x255c1788a2905ae 0x80c0fe83490c8e))))) (q (q (q (q (w 0x321c378835d0016 0x1d1c34985070a06 0xd445e080db090e 0x3c40604265845e) (w 0x13745e080db04f6 0xd2611784870952 0xa8c04d871d11e1 0x66419081650076)) (q (w 0x212c33b8b5317ce 0xd2421485050f86 0x36c13288b10fc2 0xe14076815f045e) (w 0xc0dc84a909d2 0xcb2001c545090e 0x152400142658d2e 0x141c51587bc8007))) (q (q (w 0x22ac45e82e90cee 0x12a40018845152a 0x8bc06d84870372 0xfac286400382be) (w 0x1ac20dcc4130dc6 0x10ac21985570302 0x14cc5e080f10372 0x2fa401684f90a5e)) (q (w 0x33c07e41b9890e 0x2f0420986f114fe 0x10cc2fb42a3805a 0x95c0dc82a30856) (w 0x21c0dcc4f917d2 0x3b406d848706a2 0x8bc29785330006 0x36c24381b88547)))) (q (q (q (w 0x14bc299800301da 0x1b8c59741b9845e 0x27cc513895713fa 0x21c45e820511ca) (w 0x14cc29782a30372 0x8bc5e080db090e 0x167a0afc00302be 0x8bc06d80c706a2)) (q (w 0x4a20afc15f01da 0x12a42a4853f0a8a 0x8bc06d84870a0e 0x2f543be41b982be) (w 0x7cc38e82e70586 0xeac17c82fb03de 0x1f343d78a2b0642 0x2d4c1aa83871246))) (q (q (w 0x1032151c96b0cee 0x4ec0ad806b1336 0x13a415188350f96 0x14fc2a281290952) (w 0x36c24381b90a92 0xc2c680ed045e 0x289c0df412982be 0x81447289f31782)) (q (w 0x4a60af81290006 0x121c095c12b14fd 0x121c12b812882bf 0x4a6076822f01b6) (w 0x17d40358a8302b5 0x289c4f986d30e1a 0x21c1a8820511ca 0x121c07680030252)))))) (q (q (q (q (q (w 0xe1178bc101b6 0x6ba094c0150f05 0xe7c1a0834501aa 0x1e9406ac2f70276) (w 0x2c64341b98f5e 0x248c174864710b2 0x6e40878a2b0546 0x13a4349896b0cee)) (q (w 0x52e0a583408373 0x6e65e0822f0371 0x1e0c1d5829f1709 0x5940b1805f04ce) (w 0x6ac0d781c70592 0x1f2c09d839f0682 0x13a40dc88350f5a 0x1d5c2cd82508373))) (q (q (w 0x2f0406d84870e8e 0x140c11785450a7e 0x19dc51541bf86a2 0x1ef4174884504a3) (w 0x6e40df8a951156 0x121c46d8a01095a 0x15142a4800301b6 0x2c404341b9845e)) (q (w 0x36c00185350372 0x121c4c48003845e 0x2c63ee883e810f 0x6e612384070c71) (w 0x8ec0dfc6310821 0xd6410a86c90372 0x1a9c2bd81d106fa 0x33c06884c11602)))) (q (q (q (w 0x106a068c693000e 0x9401589e90ac6 0x1d0406880fd0002 0x121c3a387210de2) (w 0x141c058899f1782 0xc2b584e909f2 0x21c253822f01b6 0x6e636e8b0481a3)) (q (w 0xc24380d11021 0xc840e68b1681a3 0x141c5874215821e 0x34442282150f7a) (w 0x346001822f01b6 0xf4458a81d10c11 0x49417a84c1089e 0x1d741a88bc1090e))) (q (q (w 0x95e26e800301a2 0x293c151c3d10005 0x108437542c38006 0xac52d80fd0982) (w 0x95c15184ad0586 0x36c243808709ba 0x3443ae822f1782 0x141c4c440d18006)) (q (w 0xc24380d104af 0x1ef45428a1681a3 0x211458b81cd042a 0x8bc06d848701a2) (w 0x2d4c2f840d18006 0x2bc2151c673042b 0xbc419b81d10722 0x4b46118203084a))))) (q (q (q (q (w 0x179c01f8ae283a3 0x2c74232885303fe 0x1b345be418b8316 0x212c41a87cb0587) (w 0x14d42a4818b107e 0xc2b5822f01b6 0x62e04384e901a2 0x1e7c25681d104e1)) (q (w 0x229c3df87c30a0a 0x3442b58bc1090e 0x62c1a8808709d2 0x8bc29a85450006) (w 0xba40e6832283a3 0x2042196cc23084a 0x121c058832d04e2 0x13a42b58bc101b6))) (q (q (w 0xc0c58351010e 0x19cc11785450a6a 0x15ac0e8846503a2 0x8bc04384e90006) (w 0x9ec11a8b2883a3 0x2914060827111ca 0x118c4ca87670822 0x20fc42586cd0abe)) (q (w 0x15ac5e080db03a2 0x21c26e84e901a2 0x14d4001818b06a2 0x1df2043c22f0a8a) (w 0x2cda060c015003e 0xe001808707a2 0x21e175834f1845 0x6c09440d1963e)))) (q (q (q (w 0x1b420740db803e 0x12e42a783808253 0x74643883aa8317 0x7c3b7432d850e) (w 0x7941314349802a 0x21f434f89f086bb 0xb743c988710dd2 0x21c21bec673112e)) (q (w 0xe061da83af0732 0x4e40568365035d 0x34624380d086cb 0x6f2022c0890089) (w 0x176c5f1441b8e5a 0x10962c882128843 0x15e221bc2e90c8d 0x23c30944658ac6))) (q (q (w 0x13860cc86bd011a 0x14ae33b81e90841 0x12b420583ed04e1 0x4fc48b4271890e) (w 0x40408687808a5f 0x157e0b282668a67 0x166e0cc8195011a 0x20cc3f089190ee9)) (q (w 0x109621286468b3f 0x17de33b81e91339 0xe8e1d283a304cd 0x13820e8c16503a1) (w 0xc94190865f03d2 0x3ec20243a58ce6 0x13863288a6a880b 0x20403e81630f05))))))))) (q (q (q (q (q (q (q (q (w 0x1f5a304c15b032a 0x6c1a446319312 0x30600d80c08693 0x99a357c39904cd) (w 0xacc10946b194da 0x1bc647282f50dc3 0xdb41288c6f086d 0x3dc27487ab0f7e)) (q (w 0x1bc464786e30952 0x14fc07684c114fe 0x1f2406a881d025e 0x1a4c49784870a92) (w 0x2fc40f87470e42 0xf4c206436d8006 0x33c0ad86e300d6 0x1d1c1b68121097e))) (q (q (w 0x207409780ed103e 0xc2a487c901aa 0x209c5bc8833090e 0xc3f280ed070a) (w 0x49453f86f086db 0x1c7c40e812f0dc6 0x1f243ab841301aa 0x2fc40f85490a7e)) (q (w 0x12b4255843107a6 0x121c40d854506da 0x197c15c40d58006 0xc941d281e10136) (w 0x231c33983210332 0xdb610f8c088573 0x1760d6805d0355 0x172196c1650659)))) (q (q (q (w 0x65202ec32d050e 0xeac1708385865a 0x1114172809a874b 0xa1c1c281930756) (w 0x1b341be432d865a 0x21c406f88fe86fb 0xbdc2f381e70f02 0x229c0ff8919073e)) (q (w 0x37e40087d510a6 0x7fe3f6837d10bd 0x10de0e28b271031 0xcd436283910849) (w 0x1b341c044258666 0x1dc451f878a888b 0x94c0ad81330272 0x2f0c47882d305ca))) (q (q (w 0x94e19081e703c2 0x7341298a510fad 0x94e2a483211786 0x94e12981c50641) (w 0x1e8c23b82711575 0x23c419682e50f86 0xdf452a8a911162 0x7140f081e709b2)) (q (w 0x12e425083211786 0x94c2a28bc10d0a 0x13022f3c0ed04e3 0x1b8c09282f318e6) (w 0x1ebc380c3d307a2 0x1d1c0238919095a 0x44c28180210f4a 0x94c46d810f0206))))) (q (q (q (q (w 0x2f0424386931402 0x94e2f3853f0a92 0x7fc21b837d0b3d 0x100c55e40df81be) (w 0x49417984c107e6 0x12b41e983d10dc6 0x236c28287570826 0xdf43e18775008e)) (q (w 0x151429f8bc1090e 0x40c08782530bce 0x7fe4bf82710226 0x2064201c67316a5) (w 0x40c08980df03fe 0xc06a825304e2 0x56a06fc5490a6a 0x9320ffc07d0272))) (q (q (w 0xeac0ad8217043e 0x5761cf813b02ba 0x141c3d689e10709 0x191c637898909d2) (w 0x1e0c01186e305e6 0x2f0409081330982 0x20d409781ff0fd2 0x1eb2126c48702ba)) (q (w 0x12a407b84e90c12 0x33436c83d3095a 0x9340ad80810f06 0x121c0ae8835025e) (w 0x24bc3ad81ff1782 0x14fc5e086930e8e 0x3542a487cb0a8a 0xb84143424d81be)))) (q (q (q (w 0x1b34129c3af076a 0x2464380883484e3 0x4340808783008e 0x1d1c49787ad095a) (w 0x1a4c12680ed1402 0x20fc3e582711096 0x152429f80df0fd2 0x2f0406a84870a6a)) (q (w 0x37e1ce86ae81ab 0x9363398b5306f9 0x86610c807d04b5 0xf4c25680250819) (w 0x167e1e98c4a886f 0x1b222f3c7210425 0x12420646098c42 0x97a357c3ed0982))) (q (q (w 0x31ca380c2210bb6 0xeec243869309e2 0x1c4e1088a208777 0x1a0460a8a071821) (w 0x96c1698c7a8e4b 0x30543eb8b29039a 0x56c09d87d9043e 0x29fc20883e500d6)) (q (w 0x10143a3842d0982 0x3b407c8b1f0e86 0x35424386af095a 0x2f0429f85490a6a) (w 0x22dc4048444880b 0x140c138885e8ebb 0x121c35784ad0e86 0x214c3f6853f01aa)))))) (q (q (q (q (q (w 0x152420287cd0a6a 0x1042202c4870952 0x1d0c216876786d6 0x12b425480ed0d5e) (w 0x101440e87c90276 0x152406a8003090e 0x264c13344058a7e 0x1eea3a1c3a30d5f)) (q (w 0x71c10f81d10652 0xe7c4a481ab03f6 0x1d720e8c13b0a0e 0xca61f283eb182a) (w 0x14410882b30d91 0x186440385990c76 0xca426087250eba 0x2a4440284448423))) (q (q (w 0x121c1e881d10422 0x10c439a87190006 0x10141dc85450a7e 0x1f620e8c13b1186) (w 0x130453f83e5182a 0x191c1748bf48423 0x12fc3e780090fb2 0xf443eb82110242)) (q (w 0x1d5c3498549090e 0xee42a2853f0862 0x84609082108653 0xca43f087c70889) (w 0x74620281d10a92 0x2efa106c56d0419 0x11dc029879b0e4a 0x1ac260840f101a)))) (q (q (q (w 0x2fc458f8bcd191e 0x121c46d80ed01e6 0x4ec46183b901aa 0x104c1e883cb07a6) (w 0x10140e883b90796 0x1e1a194c53f0a8a 0x1ac041840f08ee 0x236c0798bf1191e)) (q (w 0x18c410883b901aa 0x152424381d10652 0x7464bf84050a7e 0xee464782ef0775) (w 0x2043be421187a2 0xca60ff815b13b6 0x18d42cc82ad15e1 0xfcc00483710d4e))) (q (q (w 0x167c17786470632 0x434080877d008e 0x4841b181dd0652 0xf4c1e882110982) (w 0x1d5c2a487cd0006 0x14fc2a28693125e 0x1ebc1dc87470e2e 0x74424380d51436)) (q (w 0x2620284a709d2 0xc241b8820d0c8d 0x237c46d8977183a 0x1a4c4978009041b) (w 0x151429f80d5090e 0x9c2004c4050772 0x214c004885f0fda 0x152429a81d10f9a))))) (q (q (q (q (w 0x74631086348013 0x58c3b78b8704cd 0x6bc0d5805f02ca 0x13a4461839f0682) (w 0x83440e813b0fca 0x1a4c4978a1b0f56 0x151429f80d5090e 0x15243e484050772)) (q (w 0x2072106c0030012 0x1f2410688330586 0x14d42a48009104e 0x1b6464340098006) (w 0x12b425480f301f6 0x3cc07d8c06841b 0xb0e14981dc8423 0x191c0de8c3f1885))) (q (q (w 0x1b141c5872304de 0xccc38c87210566 0x12fc1f58425066a 0x2f04175834f090e) (w 0x10b420543298a8a 0x1b8c2cf84130777 0xca42608437024a 0x2f0424380870006)) (q (w 0x151429f80d50012 0x10cc1f986328007 0x151420983d70856 0x34425482eb0a7e) (w 0x2f0404380fb0dbe 0x121c00184ab01e6 0x2b3a001c0d50012 0x17bc364838712ba)))) (q (q (q (w 0x16a2001c0030bd6 0x1692004c5dd0762 0xb3c50340d1940e 0xca6218827a81ab) (w 0x21b21d8c5610b51 0xd042ee88d101aa 0x35633e83470cc6 0xe021ebc4f90955)) (q (w 0x1a4c4fd44058d96 0x642216c507084b 0x7944e341918bba 0x4cc09c8926886f) (w 0x231c48a832c888b 0x205425fc10f065b 0x15b600185490fbe 0x15b43e0850713f5))) (q (q (w 0x1f7a2b6c0030d26 0xdf445246318a6e 0x179c3b0437d902a 0x2304630837c8bcf) (w 0x12e400184a10ada 0x56c040892686fb 0x10bc205456d83fe 0x141c5c88bc28d8b)) (q (w 0x15243ef84bf0f82 0xc1be88af102a 0x21f443888968e8f 0xc46088af102a) (w 0x1e7e29a88a48ebb 0x99a3aec0030eba 0x1d1c3ae47cf938e 0x28443e7437d86fa))))))) (q (q (q (q (q (q (w 0x97c13182bf10fa 0x1d76099877c8e8f 0xdf23e7c287075d 0x13e44c447dd89ae) (w 0x20364d08a58900f 0x1faa12bc2570f6d 0x2034243825709f2 0x1f43ba42578fba)) (q (w 0x21c4130880d8102 0x28ac17c82fb00c6 0x78461088b70bba 0x20643368a59039a) (w 0x1f0c27d898890b7 0x1f7412b88a710b6 0xeca12bc37d090e 0x7fc50987810102))) (q (q (w 0x22743ea81e90b4e 0x135c2a48535021e 0x22721d9c25706fa 0x216e26b87dd8a6a) (w 0x1e242c148ab9786 0x121c50b87b6915b 0x22ac07684d707ae 0xdf412b83b3090e)) (q (w 0x135c36a88a68767 0x29643e18bc301da 0x95c1d988b103d2 0xed212bc37d090e) (w 0x2d4c19182f910e2 0x306a1d9c66d0d96 0xdf412b83b3038a 0xecc076882e8767)))) (q (q (q (w 0x1d1a1d9c37d10b6 0x2f4a1ebc1e9125a 0xf5c040807d078e 0xecc2ef81e90b4e) (w 0x95c1be866d0942 0xdf629a885284af 0x1e221d9cb1303a1 0xf5e2c385830082)) (q (w 0x187630e820b0b29 0x7a3a3c60113e9 0x20fa3c4c5130a3a 0x212426b882f8a6a) (w 0x168a12bc00304ae 0x241ff821b0c56 0x1b2c0c8421b8cf6 0x22ae59684a890b7))) (q (q (w 0x2ff2463c2b70d91 0xf842a048d19516 0x1ffe3ff85a491b7 0x23fe5e18a1107ad) (w 0xa1a480c1e9148d 0x245635b83af0c1e 0x191c256830b0af1 0x35610f80d48617)) (q (w 0x15b62b6855b13b5 0x15b248bc3ed1855 0x87c004492f81da 0x241e1d189068013) (w 0x256a3aec1390eb9 0x8b221fc43f0102 0x2ee42b642bf857e 0x1c924a0c8c51232))))) (q (q (q (q (w 0x29c24abc21f12ca 0x243450187c11282 0x24360018257114a 0x1b3c4a0c5490fa9) (w 0xb841d549598276 0x20041cf890712b7 0x24344ac86cf1282 0xe940d18194920f)) (q (w 0x1f04086855b0347 0x111440a82571406 0x229400185490fbe 0x167c25643a58006) (w 0x5cc2a2853f024a 0xb8402e490d890e 0x176c40888ae80bb 0x22d4110805d17ae))) (q (q (w 0x4044938047121a 0x1f04462892f0ada 0x15243ef83a51406 0x121c40a88a510ba) (w 0x241c5e0800304ae 0x12a427481a2874b 0x12520d1c48707a2 0x68c44e81eb0ace)) (q (w 0x227c29986890d1a 0x48450181730f6e 0x4cc3c080811002 0x1b3c2a487d50272) (w 0x8320d1c257074a 0x14fc092812d0b3e 0x2f0424381730a8a 0x150420a821a82e7)))) (q (q (q (w 0xf241e8889d0ace 0x7fc035879914ba 0x1f5425c815b179a 0x95c0b9889f0a92) (w 0x88402e82608437 0x1a3410d853302b2 0x15243ea88010d12 0x5cc44f8a030f6e)) (q (w 0xe940d186cf10a6 0x2fb202ec257120e 0x13c437d41a38bb6 0x23ac460421b8a06) (w 0x17629a800300ba 0x15241d2c2530fbd 0x1256001805d102a 0x1fba004c67d0011))) (q (q (w 0x1a3a2b6c5df0cd6 0x227a344c5df0cd6 0x94c3ea47ef89ae 0x17426b88010a92) (w 0x201e2438807092a 0x15b4483c4d71139 0xdf40b9889e8adb 0x241c335819109ae)) (q (w 0x17424a88070ada 0x229a02ec53504ae 0x125426b81738a6a 0x1b34452405d80ba) (w 0xdf60c5800300ba 0x12aa24aca3103b9 0x29c2194c4ad0652 0x1de2403c81504e2)))))) (q (q (q (q (q (w 0x3b407c87c10a3e 0x17440388a4921b 0x94c318492f8006 0xdf40018815125e) (w 0x18c6149868a86fb 0xdf2497ca071749 0x1fba02ec05d0d96 0x11b413d41918322)) (q (w 0x2566334819084f7 0x158c18586911155 0x161a185c48707a2 0x135c42948ab839a) (w 0x19a4185856d12cb 0x95c02e853512b2 0xc2e29b87d884af 0x200412988e30fa9))) (q (q (w 0x14d41f5805d09ae 0x135c400425784ae 0x17412b81908a6f 0x30c20c8c5350cd2) (w 0x2dda12bc34d05d6 0x135c413456d83a6 0x5fe1a6817e91c7 0x238a4acc2c10dd1)) (q (w 0x6441f5853502fe 0x227c5d3889c82ff 0x121c40884d711c7 0x13a4254496b8cd2) (w 0x1edc2b583d10ef2 0x19a424384d711c6 0x25ae4b580f901da 0x25aa4bac2d30491)))) (q (q (q (w 0x29f20bfc17f0a6a 0x2df43ea496b88ea 0x14d44b284d70a92 0x25a20bfc17f12ff) (w 0x26aa4cdc205069a 0x299430949a180ea 0x270e3f588409347 0x225c1d78793050d)) (q (w 0x270c27486e8938f 0x19a410a86690fd2 0x8561da83af0582 0x99c34f82f91415) (w 0x8544178b530f26 0x1a3c1d783b50582 0x270a10ac4d70cd2 0x170c41a44438886))) (q (q (w 0x238a347c81b1086 0x170c413430b8616 0x2454185853510a6 0x15ac3478b5309ae) (w 0x19a435c84e90886 0x85433e867b0ca6 0x5fe365817f0322 0x167a0c8c72d0fc5)) (q (w 0x135c45042158772 0x27ba0bfc17f0a6a 0xc2e0bf85af0cd2 0x5fc29a85bb0fdd) (w 0x99a0bfc30b0cf6 0x5fc0c5430b8156 0x212448688108887 0x15ac22188a50be2))))) (q (q (q (q (w 0xc1be8815090e 0x13a44e8444382fe 0x183c14e86e90b12 0xebc1da87cf0582) (w 0x15243ef866f102a 0x159c00188af090e 0x22d42218003115e 0x128464e817f0006)) (q (w 0x20c2221c17f0972 0x62c45285d5100e 0x171c457418b82fe 0x62e0c584428b3f) (w 0x17c641385cd1139 0x2e0a347c353017d 0xbf460446b98ba6 0x24b443882608dd3))) (q (q (w 0x201e2e9881a8fdf 0x62e22185d10315 0x22e4221c5d10005 0xeba0c5c17f0316) (w 0xa417c1ef01be 0xd3443948e38b72 0x236442e490d81f2 0x205414380df0fbe)) (q (w 0x161445748d9870e 0x13a425487eb0792 0x236414e82a10d76 0x178c29a88a5133e) (w 0x163424383af076a 0x16ec1be47eb845e 0x22e40c587eb1062 0x4ac3ef437d82fe)))) (q (q (q (w 0x1e4c3f8828710ba 0x14d44528897075e 0x24444248815090e 0x4ae0bf818b06fa) (w 0x5fc09586cd0f3d 0x16a2095c18b11c6 0x184c35e40d181a2 0x62e0f488fe82ff)) (q (w 0x99a1bec681181d 0x16dc59146138f8a 0x1a7428b86bc8b6f 0x185c0fd84828f8b) (w 0x1fc615381928fd7 0x184a46cc3a3072d 0xe8e35e860f0746 0x2712309c1cf0625))) (q (q (w 0x2f940cc48ff821a 0x245603782469223 0x3132496c079124d 0xb4605780ab05a2) (w 0x1d724e1c1111809 0x171c470475d8276 0x25561de895491c3 0x311a4e2c5c118ad)) (q (w 0x4c49049d19782 0xd9600b83649243 0x2e2a3a3c5e90e8d 0x19dc0c549e18bd2) (w 0xb4616482d08317 0x200a04ec4b50139 0x1c37844b58416 0x16ae0ea85aa800f)))))))) (q (q (q (q (q (q (w 0x324a1d1c66f0745 0xd342b643b98772 0x1bc6339896e8adb 0xc84339852313c9) (w 0xde44ef411d823a 0xd9620f83649007 0xee24b7c10113b5 0x17a453343b9959e)) (q (w 0x27961a78c3a93bf 0x1aea4f4c10f1535 0x1cc61549ed8afa 0xe1c4cd49ef88da) (w 0x268e4d186b693e3 0x10324f9c2970c69 0x27be2ea840b13de 0x288a4fac1670355))) (q (q (w 0x8544f749fd8ce6 0x284e07c87ae9417 0x1ee2511c0f90f75 0x174c4134a3181f2) (w 0x19543318344947f 0x5c60b884e6948b 0x29463398ae104cd 0x210a392c2cf0e49)) (q (w 0x71c1a34a558b72 0x1a0446c8a5b8392 0x22408d819891b3 0x68423e80c48237) (w 0x2a40d741a182ce 0xa54145863888fb 0xebc4ac83b494c7 0x24032886c92b3)))) (q (q (q (w 0x11542d640098bba 0x1a04187445588ae 0x11b4319430f843e 0x146428f87b294cb) (w 0x1c963928c5494cf 0x10e20d0c0890341 0x10e62fe83cd08da 0x14fc20985fd14c9)) (q (w 0xdbc1ba872a94cb 0x1f9c1ea891e94d7 0x1884532491f83b6 0x29b6176831494cb) (w 0x18ca084c10913b5 0x11b431b49db8ba2 0x103c1e6891694e3 0x1941a043cd8822))) (q (q (w 0x7540e78004922f 0x4a2541cbc105d6 0x1bac07f412988ee 0x31b2542cbc10da6) (w 0x11b431c86370c0a 0xc4a302c75b1906 0x25a2553ca850056 0x1a2558c39103fa)) (q (w 0x2afe1fd85ad08be 0xd04567c39f1281 0x41408a878095ab 0xbfc567834495c3) (w 0xb643cc4acf8d02 0x56c035807f048e 0x209c0fd8acf0f02 0x2b541138ae1043e))))) (q (q (q (q (w 0x28fe56a821f147e 0x28fc567c13b1281 0x20fa51fc4d3114a 0x87c56a4aff89a6) (w 0x134c452868f159e 0x31251fcaff147e 0x1b7c5354b018142 0x1b8c5328bfc960b)) (q (w 0x23cc380889d0fce 0x16344b482f50ada 0x11c17588a11782 0x29c458a4701839a) (w 0xb4c3f3c53f0d8e 0x151438083870756 0x22845e081590ba2 0x23e443a836f0526))) (q (q (w 0xacc396470181da 0x49447282f50fc6 0xbac3af856d091e 0x1f8e47c88750526) (w 0x44457087010f6d 0x4b60968aec8e03 0x12da3f1c2eb0fc6 0x10443c083c90932)) (q (w 0x1e64035808108ee 0xfca532cbcd02b6 0x80c25d8a718dbe 0x1fec59c833305ea) (w 0x1d7c0e987e30716 0x18123f1c2eb11f2 0x3d407786d90a7e 0x2bc0d74aed86de)))) (q (q (q (w 0x24c61482870d62 0x6543c08167012a 0x2bb43db81990212 0x20044508bc10fc6) (w 0x15142e8886f0faa 0xfca057c2eb025a 0xe2c59c83330976 0xbac096856d0dbe)) (q (w 0x2c1e11887e68d63 0x73c35888e505ea 0x2a9443a83130056 0x299441380af11cb) (w 0xbac45086711782 0x23c2057c5450ba2 0x26431c82d30552 0x20423b8a5d0ae6))) (q (q (w 0x1acc3cc889d00d6 0x94c5e6842102b6 0x23e43f181cd11e6 0x20044508bc110ea) (w 0x4ac2e8886f0faa 0x13c15a8b048133 0x1ac23b80bb081e 0x2f045e6815b0f32)) (q (w 0x2bb2027c2eb1142 0x61c0278827025a 0xbac4508bc10302 0xce2027c0ef01ea) (w 0x29742b883cd091a 0x1e6444e806b08ee 0x2f045e6842102b6 0x1ac205dc1cd1142)))))) (q (q (q (q (w 0xc4c05d8827154a 0x26407a80ef009e 0x148c29084b30f6e 0x22843388bc1015e) (w 0x15142e8870105d6 0x2424546404f8256 0xb9443887990d3e 0x27ca04cc2d31002)) (q (w 0xe1c4ae87e70d8e 0x26604c825a815f 0x27205dc1cf160d 0xb8404c82e50a46) (w 0x73405d88f304b6 0x1e040fd80af0626 0x4cc0ab8333066a 0x17442a2804f0242))) (q (q (w 0x22843388bc10256 0x13e43787d505d6 0x2f042e88545015d 0x26617583331142) (w 0x4ac04c81251509 0xf9453c87988133 0x289c2068a5d03f6 0x2bb404c802d004a)) (q (w 0x11c4508bc10fc6 0x174443787d50272 0x17442a288e50a8a 0x209c17588a11782) (w 0x1f54380804f03fe 0x20fc452885310de 0x13e51f812b09a6 0x134c452834f10a5)))) (q (q (q (w 0x13e51f804f15fe 0x1b7a04cc0df072d 0x13a04ec0ef01ea 0xdc2c440af89aa) (w 0x1b345be8a748177 0x27453541338256 0x1aec61a87ce813b 0x3b404e8a670f66)) (q (w 0x208c3f18ab1025a 0xd3c43787d104a6 0x2f04099884f05d6 0x1b3441d87f9110e) (w 0x21bc42741338256 0x1fe413883810fa2 0x9220c3c6cd0256 0x17e450f433980ea))) (q (q (w 0x19bc2b38a8d0fea 0xce40e681d51106 0x1fe439d87950e72 0x6421e6c5d31102) (w 0x123c09282f50716 0xc4c01581cf0d62 0xbac5588875154a 0x2f0409983cd109e)) (w 0x61c3478823110e 0x222c095883b1102 0x220426b812b015e 0x99c12b015e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,9683563503006389360226722564636575695824484450308),(3,88859811269310238687559699),(4,75264155684703895750516887),(5,218259904036963),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(25,12147826821),(34,59243416400319521383055493),(39,76473708716134479229091927),(41,468430992672219143),(46,9482387620504831451221),(49,1040433780048076967),(67,4464503924088960884743),(76,1040432130780577942),(78,262463237855265752723526688774),(87,9335092949921024442455),(88,68917036850263168278495260),(89,119989023840511190087385094),(93,73753182891143741054197893),(94,6979969072),(95,11274756136),(96,981897982156128310),(99,15099961385),(104,9076843046387410387110),(106,1121523313090568342),(109,981897982156111924),(111,105015642783906),(113,554003234286264358),(115,100067639189659),(116,116010960257179),(132,990909026681462931),(133,134154714259603),(141,990909026547146885),(142,139102516584605),(143,954862087519248519),(148,57179302404103),(149,16979255381),(150,3209985700644520271879),(151,47834259185671),(153,1139537711398125655),(162,959367336615452819),(163,968373436358566035),(165,855784545655709831),(169,123159597981865),(174,100616656642196),(175,463918596079673375),(182,9224227823600260079763),(184,9224362949183414952095),(185,138553498501207),(191,76473782561665818245562540),(197,1044961021859897513),(208,557121078272726585324201902213),(209,8523427186985137373320),(217,711654512695975969),(220,32038784983802034472189980),(221,9261364524271848161428),(222,224307217989731),(223,499956737806573576),(224,216060880781411),(225,99515802632276),(232,59380607615023),(238,10773348923201055662084),(239,10773389486384832880644),(250,810742502202318980),(251,1026915284316102788),(252,1026919682631049348),(255,92919404068999),(262,2535563669437486587768802113921030),(264,2150145887743171664255145149112326),(265,10847144907794660253702),(266,32039855016569794759639046),(268,792729753027379335),(269,2535563671855448907461402672087084),(276,819750800968704134),(277,1035923583082487942),(278,1035927981531652230),(281,544965795038674966),(287,1108016912255041711),(289,9187550532977523703905),(294,139103321890985),(295,468429893160902701),(296,125906229543069),(297,140748831080607),(299,454893802491289620),(300,118208171507848),(306,563003834994483255),(307,102266259734690),(311,1837528577592639554),(312,1139534412125585567),(313,1806001728584532012),(317,2515281263158786803705049862651932),(320,68725584339004),(322,6979969092),(323,105014904504479),(333,3615931166055868063782),(337,1153060608130064552),(346,252231819058339855),(348,9335043392732199624852),(351,1035927981732978822),(353,10773348932546904498180),(354,16040706225),(360,74357461319992923332534415),(378,391847256200241171),(385,56631627276329),(387,11812184174),(389,6862963503626974257287),(390,468429892288561160),(391,70126220951341721758015622),(400,12148048020),(404,20605184107795874617124120365495451668),(406,6678482552090996744340),(412,3837174995301750308881),(414,6913040454),(415,1040432131183132807),(416,104465886920854),(420,981897982156013608),(426,8389451838),(430,8560320671284534255752),(431,441397847553171511),(433,68727664451629),(434,113810125062279),(436,105015844151461),(437,10067542025),(438,1040435979809603753),(446,8781695141205171814550),(448,140749770662050),(450,66497266519963368833654932),(459,1040435979809554582),(465,5132068668962635871980456785469597),(466,9445849951366483476510),(470,17181425713),(472,9076843046385531273315),(473,67077457903663),(475,80273342496835),(476,123314270960358154520010800),(477,468425493705179204),(479,68726255427661),(480,108312969494662),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(491,73753035317191154599231637),(493,11953940565911115702276),(496,116561924366468),(497,130307430326404),(504,57179906580487),(505,1819515279064580146),(506,12027736550504854511622),(511,117661570228358),(512,126457663250566),(513,16980025507),(514,1139547607204700322),(521,15053020595190753755202),(523,923326993851793540),(524,1135030266232471708),(525,32040297805993102333558828),(526,932334193106534532),(528,9003051565391419875492),(529,986377388634980484),(530,8389435484),(531,119860593524899),(534,68726255427613),(539,9335097462319832473769),(540,55531511848972),(543,9298226493817871474821),(545,8120885333),(546,1116980128896811128),(547,15906668685),(554,74357461319990176701071526),(555,16040730798),(562,468430992873914404),(564,15053020599039849799746),(574,932349587141869713),(576,15034097808),(577,1071984270166769830),(585,118209782268063),(586,262473513614020486333089488900),(587,62266690256615168531366022),(591,981902380739747986),(600,436895898468065297),(602,3837386668883222863919),(607,815244452159545501),(609,68726389776432),(613,86321730224261),(624,9224475523229636878493),(626,118211661512887),(646,53331011903495),(661,1040457421158785193),(662,134154714259634),(663,104465886945415),(665,1008892638194090080),(667,16711442528),(672,76171329691790631067287748),(675,140748361293969),(684,1040435979809628310),(687,6420241645857945133211),(690,307042076661112988414421516332),(692,549493036716564530),(694,2150098843603716500108249126813702),(703,604186376475677435718452682900),(706,1062977070777794724),(709,1182075619436198885535255141489211091575685124),(717,66497340275412816878534801),(719,136354743648361),(720,131404995559591),(723,125906229469331),(725,3800484173536549052457),(729,4464575992129231691817),(731,486445391383175204),(737,56630687752233),(755,144296673199048180279921125094338419023878),(760,8412724196295184293984),(761,4464494902046164852741),(762,5922721126019670882801484392628228),(763,125906363785385),(770,980480551485569099576669323305),(771,7010605008561659625614),(772,8187789359),(773,13429788191944442740780),(777,2213861519564692889641),(778,138554371571884),(781,6913015887),(782,468430992672481327),(788,16040902830),(789,16040706222),(792,37480611392548597034950684),(836,1153058410315161769),(837,37480611392548597035008028),(839,92367097372725),(848,138555311210682),(855,57430396673340743743676566),(856,144296340689158280486753983385259990990852),(858,1472713363241877508),(860,125355600846953),(861,140754468831452),(863,31435871654542306642804758),(865,499930348655099926),(866,490949539155984452),(873,1751936540138848260),(874,436895898602283028),(875,1769950938648330244),(876,1787965337157812228),(877,16710811732),(878,1751958533056086060),(879,1823994134176776196),(880,10847144917140509089798),(881,1842008532686258180),(882,140749770604689),(884,1040435980078080166),(886,3252501),(888,139100368904339),(889,8117526774613701460102),(891,3252503),(893,262470492037476332793191841836),(894,3350807),(900,3318049),(901,3350817),(903,3219749),(904,3252517),(905,5963300801718105682453764661116934),(907,3350821),(909,3252519),(910,102266460979345),(912,3350823),(913,1769972931565568044),(914,1040457420823257257),(915,1783483730447679532),(916,14352044320389790793794),(917,1819512527466643500),(918,1842030525603495980),(921,3350833),(922,14499618272979467206722),(923,14794766178158820032578),(924,954842291477291049),(925,1139534413065109649),(926,139104060448925),(928,3350845),(929,55314776489015142687940758),(930,104466088214673),(931,37782953658532082238308398),(933,3252549),(934,247613398103503846055725809668),(936,3252551),(937,3318087),(939,14942340130748496445506),(940,571993285661066193087746924678),(941,14610298737421724516418),(942,87421308928054),(943,4464566959640202780692),(944,123314344747336099095494722),(945,1067478470777610388),(947,675621314946007108),(948,140749636329620),(949,12950091770787864870978),(950,80273342496875),(951,756685010740740136),(952,1026900988382969956),(953,954843394345042004),(954,1134987379439861884),(955,963850593599782998),(956,9445872501804105965716),(958,819735405523927094),(959,1035908187637710950),(960,1008886589873487968),(961,810728206269186100),(964,1013431426018943123),(965,657604719426961424),(967,9261364533069014925476),(969,1153060604975915181),(975,136354475212887),(979,8781695141208258961583),(984,136901480063109),(991,1026941673467609245),(994,1139544861982810269),(999,140749032407199),(1006,125359358771287),(1013,1044962120431427623),(1015,1044937379474096264),(1016,1067448229979963540),(1018,4563738641),(1019,116561924366485),(1021,274752016621166630),(1023,4990062092083231716643599101255849),(1025,562996686424023069),(1027,810740300024455220),(1029,896320790122905735),(1030,1135000024628928636),(1032,55531042127892),(1033,54432000286740),(1035,2097201),(1040,140749971931281),(1047,9445764390671420268706),(1052,3984965149812410720297),(1059,139100503318685),(1062,17613609731753707957505723450309787652),(1069,1139547611298848937),(1073,17613609731753707957505723451719188486),(1075,1117012568181407864),(1077,887309742778802308),(1078,8560329705973257527465),(1080,102266461036706),(1081,270246767659229204),(1082,544968543952085012),(1084,1116992775226073129),(1086,125906632220841),(1092,554003234286264407),(1099,16980385968),(1105,262474118076966323544475885574),(1109,9003056068993060732965),(1110,604184865318429938479120285828),(1113,563017030140862524),(1117,59380607868999),(1119,468418345805676589),(1121,100617059295382),(1122,92919269867653),(1123,67074370428967),(1124,779213455781740692),(1125,563009333223923780),(1126,68726255427620),(1127,104464947404937),(1128,2109623162728739484342333489594372),(1129,8188125246),(1130,495430047629762582),(1131,544969643463712790),(1132,1040432130780553366),(1133,623995532835148849703758168196),(1134,463926292795285545),(1135,8389361724),(1136,6778675277),(1137,66527366406229),(1139,119989097627488584571437060),(1140,1153060607593128101),(1141,141303955292256),(1142,76473561164703735578198178),(1143,495453140528439366),(1144,96768567296159),(1146,544996034964226096),(1147,468429892288667684),(1148,544965795038658580),(1149,968378385771675798),(1150,752135226389880885),(1151,120956816334981),(1152,135805055443113),(1153,81919253839900),(1154,31434691058417988664606756),(1155,136904499298400),(1157,1139548161053663325),(1158,3136216738748392874013),(1159,1116974629257904180),(1160,9150575938799018229880),(1161,74357498236005667501957255),(1162,3837174995301750325255),(1163,896320791733649543),(1164,100616656642183),(1165,86321730314376),(1166,806235046767140884),(1167,3837377661683833667589),(1168,837764648178663557),(1169,134152700993684),(1170,468418346409451527),(1171,1116972980930379896),(1172,855784546259771542),(1173,614092617205154558101236809894),(1174,9150242665829321703544),(1175,9187519006128716759137),(1176,116010759012502),(1177,1139531666702352538),(1178,3136252768095167610900),(1179,1044934630963486856),(1180,711649014467035166),(1181,83021986971678),(1182,968374537145335958),(1183,14429905059),(1184,123155906297943),(1185,117661972545620),(1186,68725986730013),(1187,1433767),(1188,100616455315606),(1189,53198529038822694076924040),(1190,3984965149813551693844),(1191,373831758179115028),(1192,1134986279256465449),(1193,108308875313222),(1194,32039670540121858879045636),(1195,1040457420286271638),(1196,1153060609204125858),(1197,12752101545),(1198,1556529),(1199,9002970490152766570589),(1200,270246767659229220),(1201,1139531116677685405),(1202,136901412257846),(1203,9335097462319832735908),(1204,279253966913970214),(1205,468427692124217361),(1206,3984965149814021595204),(1207,120956950651027),(1208,31435797804513967284232230),(1209,3726494533608741871654),(1210,6530615807243505139720),(1211,8389492828),(1212,76473634987712128990462130),(1213,436895898602479645),(1214,815208713937453141),(1215,140754199175222),(1216,436899746758762513),(1217,792725353370058887),(1218,6510313504),(1219,9003056068993060470893),(1220,55531511914578),(1221,1107986125593870486),(1222,130306959974522),(1223,1121526065091354820),(1224,3394583746320766631956),(1225,855786744209186966),(1226,1026919676791791668),(1227,1026920776303419446),(1228,68725986533393),(1229,463904850171043881),(1230,134152700993700),(1231,15100870713),(1232,53331011903505),(1233,9445872513900345065676),(1234,12818792558),(1235,11812159598),(1236,8188174385),(1237,53331011903496),(1238,990894733030301836),(1239,12752068753),(1240,1099004215442186413),(1241,55531511914516),(1242,57181114777668),(1243,1008893737839919200),(1244,563009333223923732),(1245,4612172464368527114300),(1246,14362591329),(1247,68725651431484),(1248,55531042111558),(1249,86321663098964),(1250,4464575966839121977352),(1251,9445872500152221319327),(1252,436895898602676292),(1253,76168082578372321199407124),(1254,563005484463202345),(1255,104464947404965),(1256,1918587497101152796676),(1257,6715317457704702353462),(1258,252231819259592726),(1259,116558836539476),(1260,8560320698775009263749),(1261,66527836340304),(1262,7674638263315883761806),(1263,309517956186227376959327993862),(1264,32946955232168386186657838),(1265,117659824562228),(1266,20771641868172751356347750930748727349),(1267,63475173286816934754680979),(1268,16577372317),(1269,468430991934283783),(1270,9445872504553489531045),(1271,2150158270770784766324540019195910),(1272,860244157368016937),(1273,495453137709432877),(1274,986392782670373014),(1275,3136216739298148761629),(1276,4612068855185597153309),(1277,68727664844892),(1278,1139536062601142440),(1279,126455917699124),(1280,562997787881611284),(1281,562997787881807901),(1282,1153060604975792276),(1283,16040648878),(1284,4058752127208035762198),(1285,2150158272886700107562519682498566),(1286,57181517652016),(1287,136354475966551),(1288,15235195044),(1289,6715317451105015078933),(1290,12147007509),(1291,562996688168656916),(1292,1121523316177813670),(1293,562996688168853533),(1294,468429892288282644),(1296,495453140528439334),(1297,8486204891529061244949),(1298,1108003718115508390),(1299,3837174991453258162181),(1300,3837174995301750185989),(1301,134152566751389),(1302,990887036851560596),(1303,66527702081584),(1304,8412417914134711410709),(1305,33551491928950896100589612),(1306,68726725238869),(1307,73753182904656193365115084),(1308,4058752127206894788649),(1309,8781690634858913120422),(1310,549493036447842323),(1312,454917444138868777),(1313,463926292661051433),(1314,124807321936022),(1315,16577372324),(1316,68727664844860),(1317,9076870067985173766183),(1318,9076838540034976899143),(1319,563007134804508708),(1320,77380587498728999716487330),(1321,136354542321748),(1322,1035926878462746676),(1323,1067447680156934276),(1324,12148048029),(1325,135252212474006),(1326,57179168186376),(1327,1026937271394050132),(1328,100616454529047),(1329,57179973722149),(1332,53332018831392),(1333,14905446626656480772125),(1334,270248416993779732),(1335,8389509182),(1336,274852914892408079909744852996),(1337,136353804435576),(1338,116558836457556),(1339,9076843046387410083975),(1341,73752924623199418436657316),(1342,468418346275381265),(1343,56630687973398),(1344,126458065182804),(1345,144294180105450492389471091393669242175492),(1346,3099179116718851145732),(1347,74960079208566763698167890),(1348,855780147139362951),(1349,57179973738535),(1350,66527701630993),(1351,468430992672546863),(1352,1135032458745126981),(1353,14290539747243178506192709895837499396),(1354,7181320242),(1355,125355601207437),(1356,14295670962),(1357,16577372308),(1358,6912925734),(1359,6912606225),(1360,138555109933246),(1361,126457663250599),(1362,3726512549656854413353),(1363,1703870976438371615916554602037254),(1364,4612140914978859687977),(1365,64986515114354796263473287),(1366,860283745827127432),(1367,134152566751365),(1368,252231819259666473),(1369,8412706189046654935188),(1370,31435797804513967284232200),(1371,57181114761224),(1372,743151119899574340),(1373,6678189784575616131140),(1374,2515291169097210980392989583048770),(1375,609136323133350497794323972231),(1376,1441855),(1377,954849988058800183),(1378,688320656035441644330211852306),(1379,9335151505514958315693),(1380,495453140394049613),(1381,125906363785364),(1382,626473226744607869085566763040),(1383,1008906931979157591),(1384,563003285574426644),(1385,1116994974048518160),(1386,8264965595023220146263),(1387,1107986125593763990),(1388,118209782390943),(1389,53332421550148),(1390,373832857690759190),(1391,5054876281347210813476),(1392,1008923424519667808),(1393,1026918033095172228),(1394,3837386691973973729321),(1395,7674638254518985359493),(1396,30790016966703),(1397,10066501641),(1399,6980165699),(1400,32039744295566358048260140),(1401,6494033123002691993736),(1402,12282364063),(1403,544991085618315332),(1404,7181500496),(1405,262473817100029646078455365636),(1406,59380608065616),(1407,117110068740148),(1408,7674561686727914750087),(1409,1135032464650698812),(1412,138555109933232),(1413,17614096554156082120650568836170743836),(1414,15302434957),(1416,68725651243067),(1417,8187682863),(1418,262470492037476332793527459884),(1420,2066283061726054572070),(1421,170161456337533508281444556195792355999750),(1423,15089819494550180372486),(1424,4612172464368527310916),(1426,486445941273698372),(1427,139100503318692),(1428,468429892825489444),(1429,807168341448901064183173414918),(1433,14295171158),(1434,968378385771700374),(1436,7382483003),(1438,2150187984959095415146879673450502),(1439,45340178940199562872430628),(1440,981902380337037398),(1441,6161680925769314107400),(1442,9335169515514481582200),(1444,31435871591491361164263432),(1445,138549069316193),(1447,1824016129711505474),(1448,1783483733065171010),(1449,16376045731),(1450,14462706768234515324934),(1451,9297978721614351212598),(1452,4612154448320481894468),(1453,1153038058476781584),(1454,3984965149814424215629),(1455,42041825443638678169279933591151755396),(1456,609136625549358428175966994566),(1457,126454441304094),(1458,990904628500660369),(1459,6493970066010503446663),(1460,86321730297989),(1461,563007134804754509),(1462,3800281511003225767943),(1463,109414628261968),(1464,88859848090739691953127463),(1465,8389492796),(1466,7600774715381550022790),(1468,1139534412930891924),(1469,9445872497402972536976),(1470,17181368479),(1471,123706333118504),(1472,450660955346230907172350394502),(1476,486445940870610961),(1478,53332488224785),(1479,53332488200209),(1482,9335178535359664062637),(1483,12752101521),(1484,9335178535359059730605),(1485,136900472741928),(1486,860288145416790056),(1487,6678478045741919027240),(1488,9187519006128649724039),(1489,59380608016432),(1490,1121527164602982497),(1491,1153058410180960485),(1493,10810269458237556883522),(1494,468429893161099300),(1496,6087988553658181394524),(1498,59380540940324),(1499,6107602964),(1502,68726054076466),(1504,67),(1505,125906229469332),(1506,126457663250575),(1507,1139548160517644445),(1508,16980582590),(1509,549493036112338997),(1511,136901345820820),(1512,9076838533990616129671),(1516,9076766473647597731975),(1518,4612230984222426505236),(1519,6678284371163511267413),(1520,92918800089223),(1522,1116979029250982008),(1523,120958427046042),(1525,680074333749919782),(1528,10067443733),(1529,7932955736241568268438),(1530,1040432131183288470),(1531,117110136520868),(1532,139102516601013),(1534,252559716987521837668862312452),(1535,123159665344633),(1536,981901280825409620),(1537,12876304794493026664514),(1540,1040435979809603750),(1541,1108003719122149526),(1542,562982392772861988),(1545,604186074354943536044875022504),(1546,1040457421293019305),(1547,792726454291169425),(1548,1134986279256858705),(1549,1139547607070425236),(1551,60480119644208),(1554,815218059786289237),(1556,1008926177124515936),(1557,262470492037476332790507159556),(1558,490949539357368390),(1559,463901551636160559),(1560,3726494533608876089364),(1561,2150158273189152981948456065581074),(1562,1067474069576982676),(1563,2150173130585465956269840052797468),(1566,7248609359),(1570,8560329705974398263431),(1575,118210252169382),(1576,123159664599125),(1577,468427692728123400),(1578,1071983720276615337),(1580,168797668231353642107220548741203415629852),(1581,31434395851961616512131080),(1582,17613609726801645310645872814238875652),(1583,9076766473643772420231),(1584,136353804877921),(1585,8389492827),(1586,68726724976693),(1588,20771378196846996932004104412875571244),(1589,262474119626695511910847709250),(1592,2150158270771006118243477641109550),(1594,60480119504941),(1595,17614238568165740802326436309092384812),(1596,262474118076930293647676858374),(1598,563017031013433421),(1602,13429788191944442880044),(1603,119688268305299409180672066),(1604,68726725247027),(1605,1035923583082487951),(1612,2066274051777483743252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ba0c3c2eb1549 0x7841914191814e 0x12ce1a680be879b 0x30a21f1c00f07c5) (w 0x16b2290c5150a42 0xfee313822507f6 0x1caa380c0750f31 0x13fc2ab47e38716)) (q (w 0x4ec4a447e788d6 0x23961138c0890df 0x12da479cb530fd1 0x6645e3865d161a) (w 0x148c33881110ec6 0x287e601850e9213 0xe7c1a282fd0e89 0xb4c4b94a3f8d02))) (q (q (w 0x4ec1a083ab03f6 0x299603c815a92e7 0x299e03983d5156d 0x1d8e2918763178d) (w 0x16242c285670bc5 0xf242fc81cd14f3 0x1d453e86390492 0x4ec51f4a7d85b2)) (q (w 0x2a9657481d0947f 0x1e2a553caa710e9 0x640e281c7182e 0x239a576c01d0026) (w 0xa41ed4125824a 0x2a9a014c40f0816 0xf942cc48e785d6 0x1fbc1cc86e8954f)))) (q (q (q (w 0x1ba6269889e8733 0x29fa238c4710c65 0xcbc2cc4add95ba 0x1f52197c6191412) (w 0x152409081fb1292 0xfac30c8a090b32 0x22243644b058a6a 0x2c14429832f0c32)) (q (w 0x134c29a832f87d6 0x14d437448898ba2 0xc1402746e99112 0x2c1629a86e90d0a) (w 0x1af437983e3096d 0x45c296865f0cca 0x14d43388b05107e 0xa1c22e81ac87c7))) (q (q (w 0x1bce00781ed16c2 0x1f5437983650f01 0x200434285e50a92 0x2a6c33182fb02ea) (w 0x2fe429689fd0642 0x1484582883f022e 0x19c448483e30a2a 0x13a1f1c5350dd2)) (q (w 0x14d4374868502a6 0x2942027c4d307c6 0x33c54243e391d2 0x14d405786e88a2b) (w 0x19942bf86bc815f 0x19c429683210cbe 0x99c1fd87808aff 0xbec17c81ef03e6))))) (q (q (q (q (w 0x159c2968a9b0642 0x19c42bf85211002 0x14d4057804f0dd2 0x13e26980af022e) (w 0x2be02784d50f3d 0x2ba290c6dd0e5d 0x8dc20840af89a6 0x171c1e88b588a5b)) (q (w 0x1ba62398af88aff 0xd0410f882d0bae 0x11740d746f38286 0x1f6c3798aa30e5f) (w 0x131c26788a10a7a 0x1a0c1a286650682 0x17ac2f789a50286 0x17042ca45ef90b2))) (q (q (w 0x22e22f6c5ed0bd6 0x17be44a84d10bde 0x12aa379c485098d 0x7f462e479f929e) (w 0x21662ea8c1e8fb7 0x18d21a5c1430695 0x293a474c5fb0b92 0x192c270490987aa)) (q (w 0x168c033822889c3 0x253442042298b4a 0x4ac41e494f932a 0x135c44c49a59076) (w 0x1ff409587f894a3 0x20be4178b26960b 0x1b22583c3d11649 0x185c4954b0d81c6)))) (q (q (q (w 0xe404d492b87ca 0x182201cc197032a 0x174c44c4b0f872a 0xeba58bc4d7104a) (w 0xe0439d8b7b073a 0x24fc5824b1d8d9a 0x2c762698b1d160b 0xf44448866f14f9)) (q (w 0x1e5c23b807514ba 0x135c0958825162e 0x2c141c0899f0e76 0x2c5e3668b1d0a32) (w 0x2c141c0882f0545 0xa8e3668b1d0a32 0x1e540998a9f1109 0x20be09588230e72))) (q (q (w 0xa8c4178b1710fd 0x2c1436683810e76 0x133c2a78b1d0a32 0xe061cf88fa8547) (w 0x9fe13c827f05cd 0x104a28cc3770c25 0x4ac427461389da 0x11dc53e473b90a2)) (q (w 0x188430f89e0905f 0x1cb43bd860a91f7 0x11be2378ac8960b 0x135c564c5351101) (w 0x17642c34b178db6 0x2c8e29a86da963b 0x88c1cb82cf06f9 0x11dc3cc4b2584ea)))))) (q (q (q (q (q (w 0x4ac0278880964f 0xbdc1e680de965b 0x21f42f04b2f966a 0x2cc612d825f10e2) (w 0x2cde41e804f1349 0x28ea59dc12b0ff9 0x286251dc1cb038e 0x24be13e81c7125e)) (q (w 0x15321ddc4310775 0x7245fb454d8ed6 0x126c213476b838a 0x3cc07d8a929433) (w 0x113c37d4b4785d6 0x2ce07980b2969b 0x3cc07d83ef0db1 0x2d3c1e584af0816))) (q (q (w 0x1c9c395872d0ec2 0x1d9a5acc80f0fe6 0xfbc2cc476788ea 0x3b43b34b77841e) (w 0x122c2554b7b895e 0x2dec10a8b8381e6 0x203c363853116ee 0x21d4149831696f7)) (q (w 0x2dec274819901da 0x26c2df847516b2 0x5d41c583910f16 0x107c0d781ab0152) (w 0x64009801d04ee 0x26e1c382eb0506 0x12bc1ba83cb0df5 0x8407c84fb10ea)))) (q (q (q (w 0x6ac1c5839102ce 0x7404d842709b6 0x203c3f980190026 0x2a3c37d4021870e) (w 0x203c3f986410912 0x12ac27c8c588137 0xd64149809b12f6 0x203c3f98875062e)) (q (w 0x2d943c5409b85d6 0x7427484a70ece 0x5d607680190026 0x9de13e8019092d) (w 0x83c1f789250669 0x6dc2aa87050dae 0x5d413b80b7130a 0x10541c382eb0fe6))) (q (q (w 0x3e43d480fb01e6 0x8421485bf0136 0x863e380131276 0x8404dc4d11029) (w 0x743bb84cf1002 0x103a010c0130032 0xb4c50641758b7e 0x249c400825b0b7e)) (q (w 0x71426884cf02b2 0x4c00e8777038e 0xd7c36e42778032 0xf440ee89550e1a) (w 0x1d9c14983d30796 0x5d42c88875062e 0x249c40085bf08ea 0x56c26884cf00d6))))) (q (q (q (q (w 0xbac407878b04ee 0x1ddc3f2820b041e 0x7400c80131276 0x2dc1728aec82eb) (w 0x1f941078b4702ea 0x1fcc010899b12d2 0x841a7809a8043 0x4c00c801d0eee)) (q (w 0x8426687728043 0x64009801d0eee 0x26e26988008043 0x5d644484d51029) (w 0x9de26b85351001 0x820bac1750041 0x1fe4471881504ee 0x1dda010c02102ea))) (q (q (w 0x4c00e815f09a2 0x1dca0afc0210032 0x4c00e815f09aa 0x15243fe415f8032) (w 0x740098773099a 0x155a0bac0210032 0x14f4400419f833e 0x238c3bb8021099e)) (q (w 0x4c0af892702ea 0x2822010c019003a 0x57e30c835514c2 0xe7c0bac5491271) (w 0x9de00c8013003a 0x9dc1a0875d02e9 0x843be893f0ffa 0x71c00c8013003a)))) (q (q (q (w 0x201433b88f28043 0x1fe4267880117be 0x7240e287e917ee 0x26fc25541759032) (w 0x238c0ba877684ef 0x843f48bf70ff2 0x7400981c9038a 0x19cc47941758032)) (q (w 0x19b45a9427d8fd2 0x1fa413e8175102a 0x5d629c80218042 0x1dda141c5350ff9) (w 0x20042a2835f899e 0x64009801d02ea 0xa1437d40218042 0xfdc50c8b5e82eb))) (q (q (w 0x64009801d0b5a 0xd2a213c1cb038e 0xa0c0e381c90d06 0xd2e29e89388507) (w 0x743be8283073e 0x1dfa141c0190026 0x125e49784758042 0x1d7600c8013003a)) (q (w 0x16223b3c57f0ff1 0x1e2e30683e512a6 0x1dda290c52105b5 0x4c00e8535099a) (w 0x7423a47c78032 0x2ce2402c0190026 0x1f1c3b348898716 0x20642688b3a8ecf))))))) (q (q (q (q (q (q (w 0x4c00e87710ece 0x1d9e3e387f90032 0x122c47080251855 0x203c3f989891366) (w 0x2704026828515b6 0x1dc41e885c70822 0x1fe400c8013003a 0xfd2471c4730f8e)) (q (w 0x13dc3ad87510042 0xa14208804d11c6 0x249c0018adb1382 0x1dc42e383d10ece) (w 0x1fcc00c8013003a 0x1f1c3fc8473101e 0x16b43c584268ecf 0x1864404867f084f))) (q (q (w 0x249c2e88abd0c2e 0x19bc3bb853909a2 0x13dc27c88190256 0x64009801d09ba) (w 0x1fcc0e581c7038a 0x15ac3e387f908e6 0x714213478b8ece 0x11d433781cb038e)) (q (w 0x11cc3f98abd0c2e 0x4c3bb87670ad6 0x109e40c8019003a 0x9436b802116a9) (w 0x12a4257804d0916 0x1fcc21383cb0816 0x1744239878b0006 0x14c429c87c70ff2)))) (q (q (q (w 0x8433f84748043 0x7400980030eee 0x1f1c3fc85d10032 0x109e1c887468043) (w 0x14c429c89770716 0x7433f877f06aa 0x238e3f980190026 0x122c03782150815)) (q (w 0x16b4132876f07ca 0x185c3a385a50bb6 0x1b2430488090016 0x18043ad8b1506aa) (w 0x744bb86930c06 0x72c0e380190026 0x17442b5880f0fe6 0x94446b8782838f))) (q (q (w 0x67c0d8819d0f52 0x6400981c9003a 0x180446541c98aae 0x24ec26347a98796) (w 0x14e429881c69013 0xc3bb802111c6 0x4c00e89270ba2 0x1fe414184730032)) (q (w 0x125c3c587670f8e 0x1d9c00c8013003a 0x1d7422189268043 0x1fe400c8013003a) (w 0x20220e3c7670f8e 0x25dc2fc85890c9e 0x71427c88e30392 0x71c3bb87670396))))) (q (q (q (q (w 0x103c1f284110792 0x8414187c70ff2 0x7400989270ba2 0x11d20e4c4730032) (w 0x14c455e86171476 0xf2c1f2844f0392 0x249c2e88411081e 0x1f1c3fc84730fe6)) (q (w 0x1ddc01087670ad6 0x6400e8013038e 0x740e3877709a2 0x2aa2010c0190026) (w 0x8429b41c78d1e 0x72e1c9899a8393 0x1fe204dc0210135 0x724493809b0886))) (q (q (w 0xd7c00e80130032 0x200400c801d0026 0x16b43bf40138042 0xcdc30b861903f6) (w 0x4840a7877d11aa 0xf141e183c7098e 0x19fc3bf401d8026 0x26e30086a88043)) (q (w 0x30a20e4c5030f51 0x131c49d84cf0a7a 0x105c20e83c30846 0x1df2141c4b9078a) (w 0x12e40a1893b0726 0x12bc575841086bf 0x14e45a787610796 0x18cc148872b0e5a)))) (q (q (q (w 0xe2c1c88619183e 0x17443be877f08e6 0x19fc61489270ee6 0x133c26884cd0d06) (w 0xedc3b6835f098e 0x108c20e83c50786 0x18aa1afc013082e 0xb2e2d485a30596)) (q (w 0x11d61d783690769 0xd543bf867f0505 0x125e1af80130eea 0x24e43bf867f0039) (w 0xd7c364853d0c32 0x107420b84cf1852 0x2ed229bc0130846 0x291c3b881cd13c2))) (q (q (w 0x82c102876f1202 0x1df433f83310efe 0x14f449c8ad9003a 0xd7c2988539076e) (w 0x30a429b869b0c7e 0x108c20e8417099e 0xf340bf401d8026 0x240432986590a52)) (q (w 0x1dbc14184cd097e 0x24e456c877d06a2 0x1344493801d0a7a 0x133c61484970ce6) (w 0x4c2118417083a 0x16e4165877e803b 0x10741e183c70b5e 0x249c2dc80210026)))))) (q (q (q (q (q (w 0xa4c63b402189a2 0x2d1c47c88750956 0x12e41db876d0a7a 0x187434c863d1672) (w 0x743c18969041e 0x1b2431d8593089e 0x8430c86830efa 0x249c1af867f0efe)) (q (w 0x86266877309a2 0x107401084cf1851 0x8600984170846 0xf0c0bfc143098d) (w 0x131a1dbc013078a 0x1df417583330242 0xf0c00e8783076e 0x841af8013078a))) (q (q (w 0x1df4341817e8043 0x8400e8783069e 0xf141e184d1124e 0x14d45a0401d8026) (w 0x108c20b841d003a 0x135c61440218026 0x107420b84230042 0x28b42c4417f8026)) (q (w 0xc444dd435f986a 0xede1e888110af6 0x1bea1e3c29d14f5 0x13d41b9837b0766) (w 0x87c2f243738a12 0x30a224bc5ad0b46 0xc3b9802109a6 0x107400e8b410ba2)))) (q (q (q (w 0x249c0098423082e 0xdec355401d82fe 0x2622010c72d0e8e 0xdcc524417f8c7a) (w 0x17ec3498977187a 0x5fe0bf86a886e7 0x2adc45d804d1679 0x13dc27584731382)) (q (w 0x44c3bb437b87a2 0x4fc3bb441d8206 0x43c0ad4135826a 0x12fe2838c248847) (w 0x14de03f80790eed 0x1d5a2c9c8f70951 0x13f42ab463b87ce 0x8144ea468f88d6))) (q (q (w 0x32c22c80c28ebb 0x262c17e82668ecf 0x1fbc17e836c8edb 0x138c0bb436d843e) (w 0x1dc61b887da89c7 0xf6a3bfc2871541 0x119c13d442b8856 0x19ac2b38b1c84f7)) (q (w 0xa34145831a8f07 0xfc07083c28f17 0x38640b84c2807f 0x212c26a84d11349) (w 0x130e268883c8787 0x13145928a0706f9 0x1f1e5348b508f53 0x270455b806f07e9))))) (q (q (q (q (w 0x2d423f7c4730baa 0x57a3f9c5f50e22 0x2ed20afc59903f6 0xa2e2ff8a2f0516) (w 0x161a404c13d098d 0x10fe0f58583087e 0x135c41f85350985 0x20ea407c8490987)) (q (w 0xbc43ed48cb8afe 0x175416b863891c7 0x23de4fd884091e7 0x3aa480c66b174d) (w 0x1a0c26343018602 0xc41d4925829e 0x24be26784d3107a 0xcd249cc4cf166d))) (q (q (w 0x1f6e322848b0fb6 0x2db24a9c3cb095d 0xcec263405380a6 0x2e5c1cb49a58cca) (w 0x26fe1e589c89377 0xfd24e4c0791601 0x27562058411009a 0x3112504c4cd1075)) (q (w 0x255250cc5670bb6 0x2eb4516c0270a72 0x204455b84350c82 0x1744422894f1366) (w 0x28ee4ca8841101e 0x20fc524c5d1125d 0x29ee2e8880e94c3 0x137e26f80d31865)))) (q (q (q (w 0x187423788890df5 0xa2e30c85630516 0x1a0c17f8149068d 0x87c397840088df) (w 0x18764a4839f1232 0xd5429c828b1579 0x211441b89ff08e6 0x1c72145c5311086)) (q (w 0x1b44129472f935a 0x2526167862a9233 0x10de2b385db086d 0x110601e844107c1) (w 0x25361e885fb1299 0x26b6246848f13dd 0x181e38e839b0c0d 0x244e34083fd1225))) (q (q (w 0x18aa4bcc49b12f1 0x37a350c6a1083e 0xcfa4d8c6771362 0x26c4472413f827e) (w 0x156219fc01305ee 0x722acc0131362 0xcfc2ac80dd155e 0x37633b82f71596)) (q (w 0x41e08381190039 0x209208cc4410b11 0x1ed219fc8230256 0x21fc41e889b13f2) (w 0x17442ea88308ab3 0x23044fc87c091cb 0x21224fcc88b1092 0xc41e492f925e)))))))) (q (q (q (q (q (q (q (w 0x2262550c83b1092 0x25b2565c88b0256 0xbf41b44aed87a2 0x271e36689c686d3) (w 0x72532c13914c9 0x19dc0f9832505f6 0x19140974b018642 0xccc3708334963b)) (q (w 0x25dc1e786c48dc3 0x28cc39583bb0dbe 0x163c19843cf8c4a 0xf3c25d82f104ca) (w 0x17ac17a8add0a7e 0x1b1c4f583eb1782 0x25dc2178c2c879f 0x5940d6442f8776))) (q (q (w 0x12ee334885a835b 0x42a09ac1430269 0x71401f410b8cf2 0x163e1ce8928807f) (w 0x2482201c4031835 0x7141f145eb84f2 0xe060a7838087c7 0x2ac233cc4d7125d)) (q (w 0x172c18646c5869a 0x216e2f48b04861b 0x28e2490c5cf14cd 0x8bc0e349298b82) (w 0x164e1e88592838f 0xdca24bc681092d 0xd3454143738b8a 0x18162ea8604925f)))) (q (q (q (w 0x1f6a4f5cbc1168d 0x8bc41747db877a 0x299e2ea8a7c905f 0x1caa53ec5d31065) (w 0x72541c7570c12 0x31ac3234015802a 0x7a44564a95952a 0x14ae2b386770a56)) (q (w 0x175c40e80dd1035 0x2dcc14a8960915b 0x142c4bb4ab186ee 0x104c34987470042) (w 0x220a010c7290eca 0x2c64120450b8256 0xd6c1ac833295bb 0x2c660898320960b))) (q (q (w 0x2cee143808d032d 0x6bc23082cf0c51 0x26a1fcc14d07f2 0xd3c558409b8862) (w 0xa5c3008b0a88c3 0x18a635686a9160a 0x2ac615982bb0b31 0x226a585c4e90331)) (q (w 0x134c267888d0886 0x2ad62e78ab4967b 0xb2a5a3ca910821 0x21c412e4b5387fe) (w 0x164a12ec1e910fa 0x110c4604b5589f6 0x1c941b64b5989ae 0x44c081877486db))))) (q (q (q (q (w 0xffc03281ae96bf 0x281c22d82d1059e 0x105400788da88b7 0x2d862b382cb16c2) (w 0x272a5accb5902e5 0x5ca4e5c0ed021e 0x13544604173967a 0x5ce5ac888d02e6)) (q (w 0x2db63d18c191301 0xd3c4b0809d11f1 0x1fc03c877496f7 0x50409b8774970b) (w 0x2e2e26988a6970f 0x5ce26681731135 0x203460c85a7168d 0x22342e8806b0106))) (q (q (w 0x226c5c3815b02e6 0x79c0b9888d16b2 0x2cf445345a78642 0x134446045a78b4e) (w 0x2d6444d85a7101b 0x8522d3c173111a 0x14e459ec4890916 0x229c27d89cb095e)) (q (w 0x1f0c3ba8047099e 0x3b408781130206 0x2d6444d88bd0b4e 0x12aa2d3c173111a) (w 0xa1a4e5c4af167a 0x6bc59ec32103de 0x1e8c4b58a911696 0x3b40ad8b8500ae)))) (q (q (q (w 0x206445e85391396 0x5c2d38a7d1066 0x2d6444d8141008e 0x229a40cc173111a) (w 0x226c40c8a91899e 0x20660b9888d16b2 0x133c3e184fb114d 0x2d6444d815b021e)) (q (w 0x307a5a3c173111a 0x24f24a8c45112a2 0x8142fa493d85ee 0x1d6c38b875107ea) (w 0xf441e989510ec2 0x13dc60c896b081e 0x2d6443d88bd09d6 0x217c54883510f46))) (q (q (w 0x1ac5c28059127a 0x20cc1828819168e 0x11c00b85a714fa 0x22345ac889b0282) (w 0xd43ba471782e6 0x2d2c09e814702b6 0x1f0c19084cf114e 0x5cc4468b591136)) (q (w 0x22c20a3c71716be 0xc940e686770b26 0x2db45c282fb0642 0x2d2c27d813d02b6) (w 0x1c5c5af8b591136 0x5cc44685a714fa 0x2d6444d8a91028e 0x131a0a3c173111a)))))) (q (q (q (q (q (w 0x51c40645a787ca 0x5cc4468b591136 0x204421a8954828f 0x272a0b9c3d1095e) (w 0x1bf456247178a0e 0x12242458413162a 0x87c1cc46fd8c8a 0x210c1f284968733)) (q (w 0x15dc2db840f0ac2 0x18e430b8239047a 0x17242b584730c66 0x8bc4cf883f10f2) (w 0x5ca11cc5fb0986 0x18e442c80ed0c3e 0x1ac037823d02b6 0x11cc1e88921156e))) (q (q (w 0x2cdc26681431076 0x212443c82391096 0x21144cf883f0986 0x5ca11cc5c9045e) (w 0x3b44a7823d8a72 0x1ac037814302b6 0x20ec1e88921156e 0x2114151883f099a)) (q (w 0x212459b85c90ad6 0x212a2bbc84b0786 0x16de1e188491272 0xec211ec8450479) (w 0x8d442185790cfe 0xcd21d8c1fb040a 0x164c32184fb13a2 0x1fba2bcc3d10af2)))) (q (q (q (w 0x25543a8829b1466 0x15bc42c84510eb6 0x17fc11e85790476 0x12e441b88450bfa) (w 0xec4037892115b6 0x2adc2398af707ca 0xf4411c85b7107e 0x212459b8577106a)) (q (w 0xf0c2b5884b0bca 0xdea11cc5c9045e 0x20fc11c896d160e 0x12e441b88450b6e) (w 0x212c2e483d1166e 0x2cdc50483c31092 0x8e61e188491096 0x232a11ec679107d))) (q (q (w 0x172433c429b899a 0xdec14d883e86f7 0x1a142e484a11542 0x278a11cc239101e) (w 0x8e441d829b899a 0x8e611c883b15fe 0x1a4c47b437b9082 0x105420f85268763)) (q (w 0xdb453b830e8787 0xc3e34085670bb6 0xdb62618a611091 0x1d622b7c66f1729) (w 0xd040d78227147e 0x14f43e5839f09ca 0x1fa40a1809904ea 0xcac1bd88ad1542))))) (q (q (q (q (w 0x130c424836d045e 0x13344f1836c86f7 0x31541d8436d86f6 0x13e41c386c90c2e) (w 0x13340a1883b0682 0x87c3498535107a 0x27021bdc36d1036 0x1c9423988410b4e)) (q (w 0x50c41d83411262 0xdec4258b37099a 0x87c26188490d02 0x174411e836d1036) (w 0x1af21b6c4c31092 0x257460f437b8ca2 0x14f43e5839f13fe 0x210c26188490b7e))) (q (q (w 0x187411543b186da 0xd0446184c700be 0xe7c0d7868309ca 0xec411e4577829e) (w 0x130c424836d14aa 0x16240f585e2847b 0x1c0c0db436d8b02 0x122c56243b18e52)) (q (w 0x2bac55b45798c8a 0x1bc3f945a7895e 0x272c1e583d30406 0x20d441b8845095e) (w 0x16de11e84c310f2 0x1b64101806f0be9 0x21e441a88370e22 0xd822e4c23d0986)))) (q (q (q (w 0xbc634d838b05e2 0x3dc0bd85c90c0a 0x14c42db818101e2 0x20dc42284fb0a72) (w 0x3c611e8239106a 0x1d6c0db83cb12d5 0x1cc07e417b8e0e 0x26fc1e5848b156e)) (q (w 0xf4c0ef824881fb 0x25ac03a82d91712 0x3f43948703036e 0x14e40bd86ed0e22) (w 0x20dc422853d0a62 0x130c11e88790472 0x154c2db40f181e2 0x8e441d80f10a72))) (q (q (w 0x130c424881b100e 0xfd44f740f1907e 0xbcc2e4800107a6 0x1b1c3608579152a) (w 0x1bdc3a88abd0c32 0x1f1c29e853909f2 0x3c42988a690aae 0x20d441b884508e6)) (q (w 0x201c41d80030472 0x8f440d8879107e 0x23ca078c4c31092 0xa6c41f40fd8c06) (w 0x2dbc2c040f181e2 0x27fc33f85670b46 0x18f44df417b8c2e 0x19bc0bd8abd0d92))))))) (q (q (q (q (q (q (w 0x133441d88370ad6 0x606239884b0a62 0x1cc455b80b905b5 0x278442d87230796) (w 0x1b1c60f89db0522 0x14e423985570a62 0x8e6298874683bf 0x29ec29c81df12ee)) (q (w 0x20dc422838b0722 0x20ec41f80f1045e 0x212411e8835099a 0x1a8c48c41df8986) (w 0xa1c4e785a48537 0x19bc21b86170842 0x176c14d884b157a 0x2654145867f0ace))) (q (q (w 0x169c1e483cb07a2 0x11cc29e87cb027a 0x20ec07888370fd2 0x133429c81df0a62) (w 0x130c424823d106a 0x130c42485d1107e 0x20fc5f88a3a83bf 0x13429e87cb027a)) (q (w 0x26544e08ab700d6 0x20ec53d829b9082 0xd8641f8473099a 0x276c1c8829110b5) (w 0x27fc14588f51112 0x15ac2ed88430517 0x13e453d84f706c2 0x20d407881df1076)))) (q (q (q (w 0x130c42484cd047a 0xa2a1b0c83f08e6 0x212411e88350b1a 0x307a145c4730986) (w 0x17e442d817b0522 0x212c337856b08e6 0x8f441a83910716 0x18341fb80da8af3)) (q (w 0x276c30b817b0b46 0xe4c3e589630af2 0x19fc425866f08e6 0x15ac14588430ace) (w 0x130c424823d106a 0x108401f819482f7 0x36c1e4897902d6 0xf941fb80630816))) (q (q (w 0x183430b85a30b4a 0x5ec29c8181157a 0x19fc50c8567086e 0x15ac337828b1086) (w 0x212c27584f7106e 0x13e427d87ad14f6 0x3c40ef84e91076 0xd8441f8473099a)) (q (w 0x20ec53d84730536 0x20fc4f1883f099a 0x20441f286f2807f 0xa9c52b40db9382) (w 0x130c524884881e3 0xa44290403f807e 0x2f120b5c6330c6e 0xd9423f417b88ba))))) (q (q (q (q (w 0x1e406480c3087a 0x40c5e741818142 0x43c0c041df85f6 0x77c29b877702b6) (w 0x24ec3fe85470752 0x2840d741df8336 0x223c29e87d31276 0xbe45e7423d801e)) (q (w 0x8f420e87fd0e8a 0x32421e809e847b 0xa2e13a82df155a 0x223c08981df1379) (w 0x1b3c11e41df89ae 0x1c5a0efc1df075e 0x11c43f88950c3e 0x225405e8716847b))) (q (q (w 0x44c3bb804701da 0x45c43f82d30206 0x269a14dc10f0f6a 0x3b414d8693047a) (w 0x45c08181130eee 0x97211ec10f0f6a 0x209444988910442 0x16bc2e985b90b8a)) (q (w 0x44c3bb823d0ffa 0x14dc062423d8206 0x27c173847b014a 0x146c28882c11682) (w 0x256412683af0f26 0x51c33986cd112e 0x1ddc08787fd047a 0x2b7204fc1030226)))) (q (q (q (w 0x21f401f40c583fa 0x144428d8b40847b 0xa9e6298b508537 0x223216fcb1d0259) (w 0x13c28542e789f6 0x1b242298a8286c3 0x10de29c89ca8843 0x1c7417182870359)) (q (w 0x102c5268636835b 0x117617988e2887b 0x11ee19281030039 0x130e44d8b591119) (w 0xaf2116c2c70459 0xad4312820b096a 0x2ba415e42c78722 0xad4312820b096b))) (q (q (w 0xdc4588420b8722 0x14461778a3c8a17 0x1eca28dc37916e5 0x2212290c7b50886) (w 0x9da2bcc8930886 0xe5437d427786f2 0x7b458c45a7871a 0x13e428087b283db)) (q (w 0x1726596888e8b6f 0x27721b0c3611121 0x9d422b862b08be 0x23243f8858288af) (w 0x160c0f98c1288bf 0x10542a0861507c2 0x168c13a822507fe 0x8962b382290b4a)))))) (q (q (q (q (q (w 0x13e42fac4d5109d 0x19e629a89648c3b 0x19e4376c4d110a1 0x89c48b8ba08cf3) (w 0x35600480d48e07 0x35230ac6151825 0x159c10f8c150f52 0x16843d440d58bb2)) (q (w 0x1c0e38183fe8b43 0x134424f801111b5 0x185413c86a10cce 0x8fc3158415083e) (w 0x35426a80dd0cf6 0x240436585670486 0x2d4a008c66b0bb2 0xa940fa8415001e))) (q (q (w 0x19ec4c787830a82 0x8fe2ec85670cd6 0x281c2d4833b02b5 0x10401b861504ea) (w 0x374335867b07ba 0x1b2c2ec85670486 0x18aa01bc0d51202 0x236c4358415164a)) (q (w 0x4c06e823f006e 0x159c12180d509aa 0x19ac2ec89010d96 0x26942d440378022) (w 0x35400880370b42 0x17642b3867b0486 0x149c0cc40118cf2 0x110420a841f0fee)))) (q (q (q (w 0x252438182ca806f 0x17642b3867b006e 0xde48086cf0d96 0x14cc1ff83c30331) (w 0xdc2d285a3044e 0x223c2208a030f6e 0x13542688b17047e 0xfc2ec85670cf6)) (q (w 0x23ac36786cb01ba 0x135c45340379202 0x90e095888e847f 0x35400880370cf1) (w 0x131400440118cf2 0xd0c1a0866310da 0x262ee821f0cf6 0x2fd401bc1570731))) (q (q (w 0xb3c503886d0cc6 0xda004c0090bba 0x87c004837d0bba 0x17ec0bf40098bba) (w 0x4442a85f5006f 0x24429885f0c3a 0x2d62004c4d70976 0x4442a812b0afe)) (q (w 0x3562fa86ed12ca 0x55e3d9812b0f69 0x2c5a0bfcb29186d 0x12b2057c12b015e) (w 0x2c5a19dca410c82 0x1354261437d89aa 0xdf2057c0af09a2 0x2562057c0af0afe))))) (q (q (q (q (w 0x19a4365859309d2 0x1b6c0ea89cd1136 0x13442ea8013015e 0x2bc29a8890815f) (w 0xcfa057c4d10022 0x15fc411439989aa 0x20a41cc883309aa 0x13440048011015e)) (q (w 0x4fc3d8847a815f 0xfc1ccc2f70cda 0x209a057c0d5015e 0xe6401f889d139a) (w 0x4ac268888e8733 0x22021ccc399114e 0x3541cc83c389aa 0x2bc26b80110012))) (q (q (w 0x4627181928013 0x3002057c3d10675 0xb2a06ac5170a4a 0x10fc46d841508b6) (w 0x4ac5688b588677 0xf762fd8b208733 0x19ac2b3833b1749 0x31a219dc5dd0cf6)) (q (w 0x15fc448449f86c6 0x130c29e87d30676 0xdf429a84a10976 0x149e26b888e8677) (w 0x171c3ea805d04a5 0x4c48388a10a92 0x1ffa2a0c4d706fa 0x10543ea82cb08b6)))) (q (q (q (w 0x159c21f88db0a92 0x19ec26b85410cd6 0x149c1be84a10976 0x25f2165c5dd0676) (w 0x1444f5433b8b8e 0xdf617583330662 0xf744a684a5076d 0xb2a1dbc5c70bf6)) (q (w 0x141c05842cb89a2 0x15ac4e6803709d2 0x1f5201bc2cb104e 0x8945b0854908b6) (w 0x227433585670bb2 0x24195867b006e 0x223c25086a30596 0x272a01bc4d709a2))) (q (q (w 0x6f40058b1f190e 0xf0a112cbc11796 0x220201bc03709ae 0x135426b84d10486) (w 0xde01b823f0487 0x2f04199845d066d 0x30341018210847f 0x1b144b48c310a32)) (q (w 0x8460ea82eb1782 0xf0e5e083770ee1 0xce21eecb23006d 0xfc3cb84b303aa) (w 0x197c34f8a2b1042 0xb4c4ac85251346 0xce644887fd076a 0xcea22ec0f9015d))))))))) (q (q (q (q (q (q (q (q (w 0x55c22e803f09f6 0x240444885d50672 0x19a4365812b067e 0x241ee84a10986) (w 0x55e26880370596 0x2d8429e845b0fa5 0xce62b385d9174a 0x19ec336857f1122)) (q (w 0xb2c35180090656 0xdc26a84d110fe 0x19ec3358338867f 0x135426886a30656) (w 0x2600482cb006e 0xfc00489cd1121 0xb2c412887f067e 0x55c29a84d509a2))) (q (q (w 0x3ec1e14009806e 0x2f3c01f403781e6 0xb2e1e8882282af 0x144c00ac01b0029) (w 0x5200dc51d0f12 0x158455c4015803e 0x7e1108c4504be 0xf444a68a15149d)) (q (w 0x116c2d243398b8e 0x18045a7433f8b52 0x8fc3018c8887bb 0x149400a423f8666) (w 0x23844aa445b8a2e 0x10fe21f88da88bb 0x2d6225dc4890df5 0x5c2289c12b1402)))) (q (q (q (w 0x2e6c41341718936 0x4f43e4451d89ae 0x14e42988abc8a4f 0x13ec4c2454188e6) (w 0x67c0ce88d68b43 0x2abc01f419d8aae 0x17762218b7e8bb3 0x133c41345f59046)) (q (w 0x14742ee88308c2b 0x6ee32581ba8bbb 0x8230eca05007d 0x222463e85450722) (w 0x19a6349853f14de 0x2092335c4cd1049 0x20c233cc8230006 0x20c233dc82b0012))) (q (q (w 0x43c01f46a18a3a 0xbee17d803e821f 0x18da376c64b0f1d 0x221a381c6211626) (w 0x4ca383c8bd009e 0x4ce25c85c9138e 0x4ca1d6c3ad10b1 0x13c2a487d10ff2)) (q (w 0x13c25c868518c2 0xa5451741338006 0x2ca426e8c36852b 0x17ec1b98977187a) (w 0x7340f7888314be 0x2cea38bc88710c2 0xa1c17189dd034a 0x1c962ed818a834b))))) (q (q (q (q (w 0x1bec010847301f9 0x26c23684108043 0x2a5406b84c081fb 0x102436c8ab1135a) (w 0x181463e88e9080e 0x188458986090e06 0x151434985d704da 0x35e5e0807300de)) (q (w 0x221c37484d31141 0x6f4288426d8bae 0x23cc0dc872d1072 0x31f423685090c32) (w 0x181401086d90136 0x1d1c5b9897704da 0x151434985d701ae 0x14fc5e0807300de))) (q (q (w 0x26e15a82bc8043 0xfa06bc1e1007d 0xc8c01f41b99456 0x9b6193803e83c3) (w 0xfa15ec325007d 0xc8401f4117822e 0x40e081803e8643 0xfa089c113007d)) (q (w 0x19cc01f43238cda 0xc9e33b803e864b 0xfa18fc31f007d 0xbdc01f41e783ce) (w 0xc7618e803e85ef 0xfa17cc2f9007d 0x7bc01f41e983d2 0x7ce0f9803e83df)))) (q (q (q (w 0x7e20fac30503e9 0x24dc01f41f9860a 0x14264ce803e880f 0xfa073c30501cd) (w 0x1e4c01f40338066 0x19b6543803e8a23 0xfa339ca11007d 0x2cd401f46779576)) (q (w 0x1dd6491803e8ee3 0xfa3c1cad9007d 0x2e7c01f47899566 0x1e4e5e1803e8f1f) (w 0xfa3b4c769007d 0x100c01f47a997f2 0x70e0e1803e8807 0xfa3d6cbe7007d))) (q (q (w 0x309401f415382a6 0x47e182811e8f63 0xfa3e3ca47007d 0x211c01f47cb97be) (w 0x1efe3df803e8fd3 0xfa128c251007d 0x93401f45f78bee 0x1fbe5bc803e849b)) (q (w 0xfa15cc2b9007d 0xcb401f47f19536 0x1fce52c803e865b 0xfa08ec11d007d) (w 0x27a401f418b8316 0x1bc6378803e8fef 0xfa3ffc9fd007d 0xf3401f48079532)))))) (q (q (q (q (q (w 0xf8e1f1803e879b 0xfa406cb31007d 0x1dac01f480f965e 0x108e211803e8ed7) (w 0x27e2085c10b007d 0x26c401f4819860a 0x20864e3803e9037 0x1562295c52b007d)) (q (w 0x41c01f4305860a 0x1566580803e820f 0xfa06ec0dd007d 0x97401f4835927a) (w 0x51e0a3803e84bb 0xfa41bcb19007d 0x27c01f44bf897e 0x107620e803e813f))) (q (q (w 0xfa0efc1df007d 0x7b401f483b967a 0x11ee23d803e83db 0xfa19dc33b007d) (w 0x1c5c01f43398672 0xfe392803e8e2f 0x2212392c13502b5 0x27da41ec88b0012)) (q (w 0x74c1e1483f85d6 0x25a443a88f90246 0x8540df484191ae 0x48c211806b0492) (w 0x1efa0dfc5d30242 0x18a417484e904a2 0x922314c1790666 0x21162e9884385b2)))) (q (q (q (w 0x211e07680f90c39 0x9364cf834f0499 0x272c30e80470839 0x1b343fe8895108e) (w 0x147c29084e910fe 0x2452423c29b0892 0x8240ee85d105aa 0xf2c3ab86fb0e2a)) (q (w 0x219444a89cb07a2 0x12ac24484af005e 0x264441f829306de 0x1484224884701f2) (w 0x934274851f0536 0x826151887f0e76 0x936366832512b1 0x3b407c87790a41))) (q (q (w 0xf442ba86411022 0x93443f83610b96 0x1b3435d85f90ffa 0x19bc4ac424d8412) (w 0x82436687fd049a 0x93621288908413 0x21fc2fb83391121 0x267c14dc2090986)) (q (w 0x28d41d9849e8a3f 0xece34985fb187a 0x219444a83bf877e 0x171410484c310fe) (w 0x40446787248bef 0x16543208a1b0a42 0x14bc1a0877703f6 0x224c30c8355070e))))) (q (q (q (q (w 0x824261813512ae 0x17dc44885d1133e 0x9da297c87f0a3e 0x148407682778a0e) (w 0x267c04088c502b6 0x152c2a185a68d77 0x1aec09d87d30b4f 0x7ac0d1889306aa)) (q (w 0xd8c0e4852f0102 0x1a4c4cf8865112a 0x17dc44882090986 0x22420d1c87f0a3e) (w 0x147e04f83390f26 0x267c0d18851069e 0x68e10484c310fe 0x21fc104851f0985))) (q (q (w 0x1ca42e882848a3f 0x77427885030e1a 0x258435680fb094e 0x8bc432889510ea) (w 0xa1642884610d26 0x1a9c226861f13b5 0x14be432889513ca 0xe1235dc39311ad)) (q (w 0x24ec170810d0ab6 0xe4c1d783ab0fa6 0x1ff409088d7070e 0xeac4c98870870b) (w 0x1c965db84208e2b 0x1f4c38a838706fa 0x11843498865112a 0xc143fe83850986)))) (q (q (q (w 0x21fc28f820905d6 0x10821c2c8510346 0x18041c283930a86 0xa141b8852f12ee) (w 0x147c230869310ca 0x82426181a310a2 0xefa142c89510fe 0x225414283858b8a)) (q (w 0x147c43f84c310ca 0x114c2a642858412 0x15621dfc6930d92 0x27c21187bf0272) (w 0x1aac149824900d6 0x174c05e8b150e8e 0x219444a83ab05a6 0x1a4c14288250346))) (q (q (w 0xe1c28184f109d2 0xe4c3e9838b0722 0x130c283852110a2 0x2f2a211c87f0412) (w 0x1a9c0de8875094a 0xecc30f8c3d1252 0x86c396844f0ba6 0xe441c5842308c2)) (q (w 0x20944288865112a 0x130c2818693050a 0x2a52211c87f0412 0xbac1088841094a) (w 0x152c28184f10d26 0x147e17482508423 0xc8409381cd037d 0xd541088629013e))))))) (q (q (q (q (q (q (w 0x1484142882510a2 0x152c34986c90a0e 0x153c0d18423077e 0x21fc27888650a06) (w 0x6fe44a82090986 0x2cfa108c7690f59 0x156416981cd0272 0x174c04f83ab0642)) (q (w 0x10944488285104a 0x6fc1c987d3070e 0x21440d182090986 0x2cc0248334877f) (w 0x15b2024c2eb006e 0x12ac47c848b00de 0x12634986ad0092 0x1bf4226844f081d))) (q (q (w 0x912211c3110956 0x12421188f9006e 0xe441c58727077e 0x214443288950726) (w 0x174c34986ad052e 0x25dc3008285104a 0x130c0d1887f037e 0xdc39240498412)) (q (w 0xa5c349896906e2 0x3b417482bc806f 0x6f42448bb70c8e 0x219444a872d0842) (w 0x224419382970d26 0x33c4aa8a70877f 0x80c4ef861f1452 0xefc582835b0ff6)))) (q (q (q (w 0xd54317861f006e 0x180402486c90c12 0x1ab44bb85d3084a 0x219444a8693037e) (w 0x21fc42882090986 0xde14288250346 0x4c41c4838f0e55 0x12600686df0df2)) (q (w 0x16120dfcbb70a99 0x103c32681fb1256 0xf240e685f90c6e 0x2a3423b882f048e) (w 0xb6403a8a5d108a 0xa1611785d10d0a 0xd6e1238a4b081d 0x1dda022c10d0089))) (q (q (w 0x4fc02281351236 0x1162b385890ca2 0x255402283c90419 0x159c1ad806b00de) (w 0x185c30c862d1126 0x7342fc8865112a 0x2554106404583a6 0x2b9a106c06f0812)) (q (w 0xbf409a85370e3a 0x7ec1a1834105fe 0xe1c231820d048e 0x74c0228a6f0c6e) (w 0x72443287fd112a 0x228a022c5d1017a 0x83438186370c32 0x904124804b00e6))))) (q (q (q (q (w 0x127a09ac693181a 0x4d40228a3503a2 0x1a4c1b1832b017a 0xecc44882850f2e) (w 0x225443281c90ba2 0x28d461e849e808b 0x18bc183420d8d26 0x22541698b13041a)) (q (w 0x7242e8820d90ca 0x261c51743078d26 0x1a040e688930bc6 0x11409a86490caa) (w 0x14844488307017a 0x1a1440183b306c6 0xdc1958865112a 0x21fc0d181c90ba2))) (q (q (w 0x824261822f0d26 0xbdc04f82bc808b 0xce44488327006e 0x824261887f008a) (w 0x11414d8824808b 0x1a4c106409f806e 0x11dc4d78796817b 0x18641aa8637070e)) (q (w 0x22441878893017a 0x114412809f0bee 0x130c43f85d10392 0x31c201bc0370412) (w 0x18d463183591626 0x31f45378b73187a 0x134c01b40458d26 0x223c528888f013f)))) (q (q (q (w 0x1f4209ac54f017b 0x2ec20d1c04f0256 0x17ec3c4832109d2 0xa6e29a8668841b) (w 0xc1e198864315c9 0xc3e10285c107d6 0x21fc09985d11079 0x68a1a1c83d110a)) (q (w 0x1cea0d1cb2d04e2 0x12e4596804f0546 0x9c45c5888c84e3 0x229c264889a84e3) (w 0x1324428435b911a 0x22021c4c2a3109e 0xe2444783b3899a 0x2d62138c27106b6))) (q (q (w 0x133c261435b8256 0x8221c4c4a1114e 0xefe2508209899e 0x1e643a282790ed9) (w 0x20042eb824700ea 0x1a0c0a7877106a6 0x223c3ea8853104e 0x1db21dfc35b077e)) (q (w 0x214c341814f12b6 0x824400888f0faa 0xe241ad84a1077e 0xe4415782b304e2) (w 0x8261c382ab072a 0xc1a138c9490b59 0x14843e042af840a 0xc1e3df87c08567)))))) (q (q (q (q (q (w 0x56a1c4c4e90a0e 0x14f4452439597ca 0x173c2c943bf899e 0x1e845698af28813) (w 0xefc44c427984f2 0x49c19a43bf8a92 0x40420b44238406 0x1a144174417821a)) (q (w 0xdc447444d8bae 0x54a231c4a109f2 0xd4442244c989a6 0xc840e684f180ea) (w 0x26f44474503822e 0x1e5c53284d30a0f 0x1ddc4288b330a06 0xc84085877503e6))) (q (q (w 0x132441281170cea 0x1326269888e8217 0x14e411cc7030471 0x174446f837112ee) (w 0x1b6a281c69308e6 0x148634488910afe 0x574283ca510a0d 0x2244170835c82bb)) (q (w 0x1a342bf858f0eda 0x148436d815902aa 0x1ff40ae84051136 0x57644c8a51111e) (w 0x14c429c8b1506a9 0x2bf4301860106bb 0x219444a84730b76 0x5744288a51111e)))) (q (q (q (w 0x57644c80091126 0x26f2202c1cd1759 0x57444d86cb04a6 0x2264528888f0ffa) (w 0x1b2c129850682bb 0xd72283c8990ffa 0x10fc21486330c06 0x16ec23985df09aa)) (q (w 0x219444a80e11122 0x19f442886550c92 0x294444785071136 0x57400488930c32) (w 0x22640ae86871132 0x223c27c86da81c3 0x14da0aec89914a2 0x99a1aec2bd05f6))) (q (q (w 0xed428882c104fe 0x100c3658bc903be 0x9fe44c80e10ffa 0x9fc44d815d1719) (w 0x223c0ef8797036a 0x2a220aec89914a2 0x14f43e9893b1076 0x15640f981ef04ce)) (q (w 0x223c3fe857f1122 0xbe419081df94a2 0x226c44c815d02ae 0x1b6c44c415d84fe) (w 0x21620aec15d0807 0x1b2c1d6443f85a6 0x224c30c84a1060a 0x294444781790012))))) (q (q (q (q (w 0x20940ae84b305d6 0x27c444c840301c2 0x224c070882502ba 0x26f2182c8990012) (w 0x2f2444c43ad873e 0x141c4a2889a8a0f 0x5741828851075a 0x223a0aeca51111e)) (q (w 0x20942de8a51141a 0x38444c80091126 0x25da182c3b505a6 0x13e428c872b07ba) (w 0x266c617838b0806 0x12cc18286cb1136 0x223c432889505d6 0x224c070882514a2))) (q (q (w 0x6ba182c8990012 0x4ec1a088c31916 0x244de83ad873e 0x2944447889901c2) (w 0x6e417c81de81c3 0xc8420188990646 0x226c0ae87b5021e 0x384428830504fe)) (q (w 0xadc15d896881c3 0x54c26c415d869e 0xb540ae863683bf 0xdc628427f8ba6) (w 0x38408582bb90fe 0xc1602686e28217 0xc8e2698535104d 0x1bea1eec6d10dc9)))) (q (q (q (w 0xc8c3354403987a 0x46e291811a8647 0x6ba259c8e51369 0x1bec4df864517d6) (w 0xe84164881d0ff6 0x207c41682ab0f4e 0x25dc34988b3052e 0xc8c41180bf09f2)) (q (w 0x140c06e450783f6 0x2441884f9103e 0x8a206ec3231046 0x3742b385a50a0e) (w 0x29bc44484268453 0x37440e82290c2e 0x14c429c89770f92 0x207c41984f90a7a))) (q (q (w 0x37619188230cfe 0x2af42fc8429146d 0x14e4472847313b6 0x20c42b5881f0a62) (w 0x8a633786a30646 0x159414885d1183d 0x160c02183e10852 0x109e2b585f90b02)) (q (w 0x8a2283c47313b5 0x37400485670c2e 0x16041e484b28453 0x159c2d183e50cde) (w 0x2433f80dd0452 0x1e9c198881c8967 0x141c17482670d8e 0xd244bc869d02e2)))))))) (q (q (q (q (q (q (w 0x12cc2fc860f0c1a 0xfdc0fd853d0f92 0x19bc11485a30b4a 0x159c05f87e501ba) (w 0x185400488310cfe 0x1e40a0815a81bb 0x167427284c682e3 0x19fc4138b9d0682)) (q (w 0x3740a184cf0453 0x7ec26285ac8967 0xe4c46a83370c2e 0x207405f867f0ace) (w 0xcde29381210966 0x1eac50b80ed0579 0x208c17486450a3e 0x1cd2262c3270646))) (q (q (w 0x84c38c81c10ad2 0x706198833300a2 0x114c0e082eb0989 0x7243498a6f0c12) (w 0x16342b5881f105a 0x20741918823017e 0x1b344f644c58966 0x14c4076882704da)) (q (w 0x19bc1918823176e 0x144633782bc84db 0x1eac26784fb104d 0x12b410a8047020e) (w 0x9b428880ed0956 0x191417986c908a6 0x37441682e90c7e 0x12cc40e83231046)))) (q (q (q (w 0x272a083c4c51066 0x11cc29c8a8b0bce 0x1444076861504db 0x20cc2c6881f105a) (w 0xcc41998051098a 0x16bc259881d020e 0xc8c41180bf01ba 0xff441b876e820f)) (q (w 0xbec35e84c70afa 0x19fc083865f0cca 0x20cc337833701ba 0xdf41364107898a) (w 0x14430a89690a7a 0x20b408388d712d2 0x16bc2c684b9103e 0xc8c41180bf01ba))) (q (q (w 0x12cc40e80091062 0x9b60f98836820f 0x1c8c1e5874f13a9 0x307c3a38291157a) (w 0x11cc29885390a0e 0xe441c584cf104e 0x12cc40e81070d8e 0x163441880dd0b5e)) (q (w 0x208c40f882d0012 0x37625c856b0646 0x9405c83ef00ed 0x1b9c2578ab70816) (w 0x1c8c27b83cb14d2 0x307c3a38291157a 0x14e428e88310a0e 0x207c41684730a62))))) (q (q (q (q (w 0x18642dd83231046 0x3742b586151056 0x20ac30c8b3880ef 0x20742bb87c8820f) (w 0x41e083838b071a 0xa463818a8b01c5 0x20ac30c85bb08e6 0xa4630c8290866f)) (q (w 0x41c03b83370c29 0x11ac205407781ba 0x257431b40dd8796 0x150c2a58412820f) (w 0x2c4c15680e2866f 0x16041e08582855b 0x1dc2218824871b 0x1de35083231046))) (q (q (w 0x208a1e0ca0306b5 0x17d2259c3230bba 0x11c4e544c58646 0x20b4076878f0a23) (w 0x131a28fc3231046 0x526341849d0292 0x77424483cb1755 0x14446b4521805e)) (q (w 0x207c281405192d2 0x1474418807709d2 0x1f22281c4b3104e 0xc8429e81ef0efe) (w 0x10643f28503021e 0x1a8c28e832300ee 0x202220cc4b3104e 0x37432a866107ca)))) (q (q (q (w 0x18644ed8541084e 0x209440f882b0bc6 0x14c4419866f06b6 0x15ac20c853d0f92) (w 0x209c41888e508e6 0x109e19188230966 0x122c02680fb0d69 0x3742578ab713aa)) (q (w 0x37623983cb137e 0x25a440e814f0451 0x1b1c2d185ad03f6 0x19fc06e85410c2e) (w 0x109c2c6856707ee 0x14f43e4851d11ca 0x13a42b5881f017e 0xd6c41284b3104e))) (q (q (w 0xd2422483231046 0x20cc03b85170a4a 0x2cc4e542298832 0x12bc29c8520884f) (w 0x26443cf829312f6 0x20b411487ab01f2 0x13a42b5881f017e 0x208c259882700ee)) (q (w 0x83c0e042298646 0x207413583590ff6 0x2fc416878306fe 0x208c1ad8825103e) (w 0x23945d141c18646 0x704146829704d7 0x1f2411484190ad6 0x18f432289cb0a7a)))))) (q (q (q (q (q (w 0x12bc1e587370e7e 0x14e441686d50912 0x12cc413807709d2 0x70640f83231046) (w 0x63414c828f04d5 0x20720b0c26902c2 0x7040b086fd0f06 0x12241e587370dfe)) (q (w 0x20b436a84af0916 0x10641ad8825103e 0x14f43e485390452 0x12cc413807709d2) (w 0x5861918823017e 0xbe40da87450f19 0x1f9441d82bd0b42 0x12cc413853d0f92))) (q (q (w 0x1064419866f0452 0x58407683231046 0xfec2f141618f56 0x15641f0858104ce) (w 0x7cc0f7866305f2 0xc8412887f70d66 0x147c33787e50c3a 0x12cc41385390452)) (q (w 0x14941a484e90646 0x20cc03b81610a2e 0x19ea03bc51d0832 0x1dc41486b90b62) (w 0x636239827a82c3 0x102a0e0c0770f7d 0x11cc55b8761060a 0x70407984cf104e)))) (q (q (q (w 0x13a461e88110056 0x15d4576857b0c82 0x208c165881f105a 0x1dc41485c70646) (w 0x2d4405981728383 0x207c41680270a72 0x20a42fe83231046 0x14e43ad422980ee)) (q (w 0x20b411489350166 0x13456d85fd103e 0xb2c239840b156e 0x1dc41485c7017e) (w 0x1efa05fc3231046 0x1dc414859309d2 0x1fca114c3231046 0x209c05f8229039a))) (q (q (w 0x17e42fd88330e7a 0x1dc41485c70382 0x7060e68464817f 0x8a6208844b0619) (w 0x147441886b90cf1 0x2fe1918077017e 0x12e40b086790d41 0x131441342698646)) (q (w 0x9ae28e883108e6 0x26cc25480f708b9 0x133c41384fb0a72 0x9ac2058411009a) (w 0x9a441283231046 0x20b403b882902c2 0xc8c16580bf0f56 0xda03bc0771052))))) (q (q (q (q (w 0x4ac52884a10256 0x15602a8128817f 0xdc2a785490345 0x3de26780bf0ff2) (w 0x1dc18786c71251 0xdc1a183eb01ee 0xd3c26984cf017e 0x133c1218aca81ef)) (q (w 0x3de269854f01ee 0x20843f781171285 0x3dc26780bf04fa 0x16bc0c58a5e817f) (w 0xc8207bc5d700ee 0xa8c42e412b83ce 0x62e223819682c3 0x68e1c888c712d1))) (q (q (w 0x65c06180a102ed 0x299c324828482ef 0x2c1a0cbc22f0d0a 0x9418241e78b6a) (w 0x12121c4110816 0x258407a817d05e2 0x237c23081a310e6 0x161bc82eb0d26)) (q (w 0x176c11e806304b9 0xe4423087e280c7 0x176c203806282fb 0x9765ab884e80c7) (w 0x9a62db82e70f85 0x2142135c9d3109d 0x14a213dc84f0886 0x2142147c415083e)))) (w 0x38214cc0bf0546 0xb2e08588910b8a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,170161290184088510875770913858792777293842),(3,88859811269310238687559699),(4,2040039),(5,218259904036963),(6,1805979735667294212),(8,66800014434158744576344204),(9,163),(10,14631420108),(13,123709890871453),(14,9798992004),(15,4706091021331335800389771000062020),(16,37783396366882350383308809),(20,97926828761958442332684358),(25,9195003956),(27,1013427578130604118),(28,8117486221324723634320),(31,1040457422232428596),(34,4612181473767140950082),(36,17614015394803177156301048845757890564),(39,139102516093015),(40,4464391319804625461255),(41,31435871780643096209276935),(42,57177222029319),(46,9482387620504831451221),(49,8523427179288085987380),(59,1376296),(67,4464503924088960884743),(76,1040432130780577942),(77,272365549059270748956002738214),(78,262463237855265752723526688774),(79,123709420413014),(87,454910295165706260),(88,68917036850263168278495260),(89,14647097636781151133702),(93,73753182891143741054197893),(94,14362083414),(95,16980385847),(96,981897982156128310),(98,31434137593042084462665764),(99,15099961385),(104,9076843046387410387110),(106,9335047913376740253780),(107,95119098552372),(109,74356870681846864499310612),(110,17282032991171654906570473737214771253),(111,105015642783906),(112,14362280022),(113,554003234286264358),(115,100067571884085),(116,116010960257179),(120,130302598029444),(123,954829648503144500),(126,563017030610558984),(129,10000425012),(131,104460987465808),(132,990909026681462931),(133,125908443381812),(135,10537312308),(137,10000310324),(139,14295408692),(140,73753182891143744275644557),(141,1139527814250373253),(142,139102516387892),(143,954848892909838389),(146,14647106643980540108804),(148,57179302404103),(149,92918665748532),(150,3209985700644520271879),(151,47834259185671),(153,1139537707438768215),(154,15101247574),(159,127005875388551),(162,959367336615452819),(163,16912449588),(164,118210789040275),(165,855784545655709831),(169,123159597883444),(171,136901144248372),(174,544996581498593327),(175,55312968428840852659036230),(176,1139547060267057206),(181,272378849014286535341637959696),(182,9224227823600260079763),(184,118207433285767),(185,269902968825057839341090422788),(186,2150192936718883576745010374492204),(187,36558191909945675712166865019035779207),(189,15436669071),(190,122106120012089807289638965),(191,144297005587184194982026187192956491169820),(192,8264934065977940910215),(195,3726512549656988655657),(197,1067478470777610394),(198,37480611536681379645898780),(200,855780147139362961),(203,8449153765298110013457),(206,36573585126067982062493727),(207,436899746759041055),(208,557121078272726585324201902213),(209,549469944556199983),(210,66498594784615867723522193),(214,6530877072654526980238),(217,711654512695975969),(220,134152365252660),(221,1130524467044843668),(222,224307217989731),(223,2150173128469661277480803954311188),(224,743151120033816644),(225,81922609545268),(227,4612231009511663902761),(228,8389304397),(229,463901001746030623),(232,59380607615023),(238,10773348923201055662084),(239,1117015867252875316),(240,134152365310004),(243,59380540940373),(244,125905424130100),(246,11610923060),(247,125905692565556),(249,125905155432500),(250,774711505958502453),(251,1026915284316102788),(252,1026915284114505781),(255,92919404068999),(260,558512880690389039),(261,463901551636135983),(262,564551438591501460395445231668),(264,1153042461423206452),(265,10847144907794660253702),(266,32039855016569794759639046),(268,792729753027379335),(269,2535563671855448907461402672087084),(274,170161456337592939680122175484355519356934),(276,36573843421020161032355848),(277,1035923583082487942),(278,1035932929870848134),(281,544965795038674966),(284,2535603290773110379939607949623354),(286,125906632122420),(287,2535563671552368803245114481885188),(289,123616502338688522714783762),(294,1026938371174006870),(295,468429893160902701),(296,125906028044340),(297,140748831080607),(299,454893802491289620),(300,118208171507848),(302,9298113876332685008950),(306,563003834994483255),(307,102266259734690),(308,1135023664799686749),(309,7822239228153448603702),(310,15369019444),(311,1837528577592639554),(312,74357461319988526829789350),(313,1806001728584532012),(315,562996686222499860),(316,74959784096699728287170576),(317,963886880704634934),(318,16979877940),(319,4464472384048028049449),(320,68725584339004),(321,9076766447255224893572),(322,9076829475103979151377),(323,105014904504479),(325,57732664949665607428669572),(327,1008927826794635420),(328,57181517512751),(330,544992182982254629),(332,139103322161238),(333,309518259192562636849150443575),(337,16980385975),(339,119687567320019606710779912),(342,495453140528013359),(343,31435871654545605244936233),(345,1117010369560412188),(346,252231819058339855),(348,9335043386134324478004),(349,117661972242518),(350,134152365178932),(351,1035927981732978822),(353,10773348932546904498180),(354,16040706225),(355,3837386668883222872111),(357,117654791307316),(360,74357461319992923332534415),(367,391843957598134279),(378,391847256200241171),(379,12282388532),(380,12550823988),(381,12013690932),(384,7748474768760792842387),(385,56631627276329),(387,74961813522288905439051804),(389,6862963503626974257287),(398,98417364869172),(399,134701248585780),(400,11007066164),(402,16980549684),(403,16443547700),(404,20605184107795874617124120365495451668),(406,6235729167475174178868),(407,1008863498048634967),(411,1837526927184248863),(412,68726255427636),(413,55531511914548),(414,6913040454),(415,74357498236005668575559839),(416,104465886920854),(421,711649014467035233),(426,8389451838),(429,8322211925),(430,73752370869568395983634484),(431,604183958513357732669514031252),(432,1139536064412590180),(433,68727664451629),(434,113810125062279),(436,860288146155643045),(437,10067542025),(438,614092012668444265344075858053),(441,4612231012263194542109),(445,1139548160517701811),(446,212951378718400715111855800341),(448,118209782366367),(450,37783396452460090964328501),(452,614087174455935674909694009396),(454,73753182904656193364574342),(458,9150292208173934755960),(459,1040435979809554582),(460,53332153114644),(465,5132068668962635871980456785469597),(466,9445849951366483476510),(470,126456119492767),(472,2150158270771006118228082599100432),(473,123159731503188),(475,563005484463325237),(476,123314270960358154520010800),(477,57180846399558),(479,16643981343),(480,47834460495901),(481,2535563662182935433296210846433284),(482,950348591616016516),(483,9003042556542897758381),(486,1098976177224491060),(487,309518561350226060610099404844),(491,73753035317191154599231637),(493,11953940565911115702276),(494,9298276029014786457745),(496,116561924366468),(497,9445872497402972512308),(504,57179906580487),(505,1819515279064580146),(506,12027736550504854511622),(508,69521167664655405270810759),(511,117661570228358),(512,126457663250566),(513,2190762711918100972628067471441964),(514,743151119899574357),(515,1044930232648269876),(516,454914145603887140),(521,15053020595190753755202),(523,923326994590113926),(525,32040297805993102333558828),(526,963852242866847796),(528,302089409440608817875960414252),(529,2066283061725517570055),(530,8389435484),(531,982956431121395484359301439494),(533,11953940565911451246596),(534,68726255427613),(535,68726456688710),(539,3911146643373519175686),(540,55531511848972),(542,609136323133165816120043143216),(543,97314161827881),(544,14228693133),(545,8120885333),(546,1116980128896811128),(550,9003042498809140944913),(554,74357461319990176701071526),(555,1076457079575912593),(557,139103053660317),(559,604184865318429917035959107732),(560,563016477566214189),(561,7895769480027804713045),(564,15053020599039849799746),(567,118209782268051),(568,495455339618607121),(570,17181393061),(573,1098976174606942260),(574,932349587141869713),(576,15034097808),(577,1071984270166769830),(585,118209782268063),(586,262473513614020486333089488900),(587,74962182506742967994728631),(591,20771662155538044358540889757403488302),(600,436895898468065297),(602,33247747687899261145759758),(605,2150145892881844370974055009206316),(607,4612231009513341616157),(609,138552828133500),(612,117662039146582),(613,86321730224261),(623,262469283333049178844201238549),(624,1103486374861070493),(625,995397782834733202),(626,118211661512887),(632,544965794233352209),(643,66527836340321),(644,134152700854324),(645,68725651234869),(646,53331011903495),(648,4981098332045319979028),(649,47834460299284),(650,3099179117818564100100),(652,4611938249146934599721),(653,68726724927517),(661,70126220964851420188672052),(662,3837283092688460390439),(665,1008892638194090080),(675,140748361293969),(684,125904014590004),(687,6420241645857945133211),(690,307042076661112988414421516332),(695,1139548160047939757),(700,1035945576267456614),(703,68726255525973),(709,1182075619436198885535255141489211091575685124),(713,468429892758446116),(717,66497340275412816878534801),(719,136354743648361),(723,3911052053486217035807),(725,3800484173536549052457),(729,4464575992129231691817),(731,954848891298914397),(737,56630687752233),(740,1139533865389334624),(748,134152365056052),(757,95117487751301),(758,544994385696464934),(759,7181353014),(760,8412724196295184293984),(761,4464494902046164852741),(770,119687567256958766567342121),(771,53500944979185885357678734),(772,8187789359),(773,13429788191944442740780),(777,1010196854899879905402200621122),(781,6913015887),(789,16040706222),(792,37480611392548597034950684),(797,122407650351096630683951170),(822,74958898508856904102068276),(825,15235055668),(827,3837377681477190844468),(837,37480611392548597035008028),(839,68725986926624),(855,57430396673340743743676566),(856,144296340689158280486753983385259990990852),(861,544965795038617622),(863,31435871654542306642804758),(865,499930348655099926),(866,30240126918697),(873,1751936540138848260),(875,1769950938648330244),(876,1787965337157812228),(878,1751958533056086060),(879,1823994134176776196),(880,727939572774486836410090438662),(881,1842008532686258180),(882,140749770604689),(884,7181500513),(886,1130533264211607716),(888,139098758209588),(889,1108003719121911891),(891,3252503),(893,262470492037476332793191841836),(894,144294014499642934287875593490955531288606),(896,1008885487810977801),(897,67077189271599),(899,558512881428783188),(900,3318049),(901,3350817),(903,3219749),(904,3252517),(905,5963300801718105682453764661116934),(907,524938868786688130073504677940),(909,3252519),(910,102266460979345),(912,3350823),(913,1769972931565568044),(915,1783483730447679532),(916,14352044320389790793794),(917,1819512527466643500),(918,1842030525603495980),(919,66497450955877259135819916),(921,3350833),(924,954842291477291049),(925,1139528367697477686),(928,3350845),(929,55314776489015142687940758),(930,104466088214673),(931,37782953658532082238308398),(933,3252549),(934,247613398103503846055725809668),(936,3252551),(937,3318087),(939,14942340130748496445506),(940,571993285661066193087746924678),(942,3800281511003427250198),(943,4464566959640202780692),(944,123314344747336099095494722),(945,9335178526562496782484),(947,932341889620869256),(949,14295523380),(950,9076622338665963864214),(952,968378385771446324),(953,954843394345042004),(958,819735405523927094),(960,1008886589873487968),(961,118209782210612),(964,8412706181899091083316),(965,252230719479586836),(975,3394583748519991353364),(980,139102516600884),(982,120956816408628),(984,544991086423744564),(991,1026941672595103796),(994,1139544861982810269),(995,16577232948),(997,4612231009514147192884),(999,140749032407199),(1005,17613995154482023720002075248344350724),(1006,125359358771287),(1011,53331481591837),(1012,139100503121972),(1013,1044962120431427623),(1015,1139534411655708724),(1016,16577101876),(1017,11007139892),(1018,4563738641),(1019,16577175604),(1021,274752016621166630),(1023,1139536062601035828),(1026,1884323),(1027,14295646260),(1029,896320790122905735),(1030,614087778955923642150309396532),(1031,73752407920695726178484276),(1032,55531042127892),(1033,54432000286740),(1035,2097201),(1036,623996741022769880327166271538),(1037,1031429330310545460),(1047,74962403858596472123891729),(1050,968374536339898420),(1051,11006943284),(1052,3984965149812410720297),(1053,8449469062358915776564),(1054,116556286443604),(1055,3136216739298283003933),(1057,3837174991453123911688),(1062,17613609731753707957505723450309787652),(1068,60479649480745),(1069,37480722248663321169739820),(1073,17613609731753707957505723451719188486),(1075,1117012568181407864),(1079,12282282143),(1080,102266461036706),(1082,544968543952085012),(1092,7382458423),(1109,9003056068993060732965),(1113,563017030140862524),(1117,59380607868999),(1119,468418345805676589),(1121,100617059295382),(1126,68726255427620),(1128,2109623162728739484342333489594372),(1129,8188125246),(1131,544969643463712790),(1132,1040432130780553366),(1134,463926292795285545),(1135,8389361724),(1136,6778675277),(1138,16644374633),(1139,2454379554104405642466611991560198),(1140,563010433339228201),(1142,76473561164703735578198178),(1143,495453140528439366),(1144,96768567296159),(1145,59378996977705),(1148,544965795038658580),(1149,4095668132254281383994),(1150,752135226389880885),(1151,120956816334981),(1153,81919253839900),(1154,31434691058417988664606756),(1156,563007134804246533),(1157,1139548161053663325),(1158,3136216738748392874013),(1159,1116974629257904180),(1160,9150575938799018229880),(1161,8560329705974398378119),(1166,806235046767140884),(1167,3837377661683833667589),(1170,968389381894627487),(1171,1116972980930379896),(1174,9150242665829321703544),(1175,17614035657403322253988199937570127876),(1176,116010759012502),(1177,1139531666702352538),(1178,3136252768095167610900),(1181,83021986971678),(1183,14429905059),(1184,123155906297943),(1186,68725986730013),(1187,1433767),(1188,16040706239),(1189,53198529038822694076924040),(1193,50583239761940),(1194,32039670540121858879045636),(1196,1153060609204125858),(1199,9002970490152766570589),(1200,270246767659229220),(1201,1139531116677685405),(1203,9335097462319832735908),(1204,279253966913970214),(1205,468427692124217361),(1207,120956950651027),(1208,31435797804513967284232230),(1209,57430728656153733342076969),(1210,6530615807243505139720),(1211,8389492828),(1212,76473634987712128990503090),(1213,436895898602479645),(1215,140754199175222),(1216,436899746758762513),(1217,792725353370058887),(1218,6510313504),(1220,55531511914578),(1221,1107986125593870486),(1222,130306959974522),(1224,3394583746320766631956),(1227,1026920776303419446),(1228,68725986533393),(1229,463904850171043881),(1231,15100870713),(1232,53331011903505),(1234,9076766467048917590183),(1236,8188174385),(1237,53331011903496),(1241,55531511914516),(1242,57181114777668),(1243,1008893737839919200),(1244,563009333223923732),(1245,1040435979809374353),(1246,14362591329),(1248,55531042111558),(1249,86321663098964),(1250,4464575966839121977352),(1252,936836143399403655),(1253,3911124121526621863942),(1254,563005484463202345),(1258,98531291680774055686422596),(1259,116558836539476),(1260,8560320698775009263749),(1262,7674638263315883761806),(1264,32946955232168386186657838),(1267,63475173286816934754680979),(1271,2150158270770784766324540019195910),(1273,495453137709432877),(1274,986392782670373014),(1277,68727664844892),(1285,2150158272886700107562519682498566),(1287,136354475966551),(1289,6715317451105015078933),(1291,562996688168656916),(1294,468429892288282644),(1295,2515281262251981731506388558430236),(1296,495453140528439334),(1297,8486204891529061244949),(1298,1108003718115508390),(1299,3837174991453258162181),(1302,262472607915946606119721443334),(1303,66527702081584),(1304,8412417914134711410709),(1305,33551491928950896100589612),(1308,4058752127206894788649),(1311,1040432130109464721),(1313,463926292661051433),(1314,124807321936022),(1319,563007134804508708),(1321,136354542321748),(1325,135252212474006),(1326,57179168186376),(1327,1026937271394050132),(1329,57179973722149),(1330,87421107708039),(1331,614092012409910543210219118609),(1332,53332018831392),(1333,14905446626656480772125),(1334,270248416993779732),(1335,8389509182),(1337,136353804435576),(1338,116558836457556),(1340,74962403890190398388502692),(1343,56630687973398),(1344,126458065182804),(1346,3099179116718851145732),(1348,855780147139362951),(1349,57179973738535),(1350,66527701630993),(1351,468430992672546863),(1352,138552894521440),(1353,14290539747243178506192709895837499396),(1354,2474706541639984282934696663859250),(1355,125355601207437),(1358,6912925734),(1359,6912606225),(1361,126457663250599),(1362,486445938119204911),(1363,896276805966422054),(1364,4612140914978859687977),(1365,64986515114354796263473287),(1366,860283745827127432),(1370,3726494533608741871624),(1371,57181114761224),(1374,2515291169097210980392989583048770),(1375,609136323133350497794323972231),(1376,1441855),(1377,954849988058800183),(1378,688320656035441644330211852306),(1379,9335151505514958315693),(1380,123159530102868),(1382,626473226744607869085566763040),(1383,1008906931979157591),(1386,8264965595023220146263),(1387,1107986125593763990),(1389,53332421550148),(1391,5054876281347210813476),(1392,1008923424519667808),(1393,1026918033095172228),(1396,30790016966703),(1399,6980165699),(1400,32039744295566358048260140),(1402,12282364063),(1404,7181500496),(1405,262473817100029646078455365636),(1406,59380608065616),(1409,1135032464650698812),(1410,274752016621166614),(1412,138555109933232),(1413,86321596039261),(1414,495453140528119846),(1415,8187666463),(1418,262470492037476332793527459884),(1419,16711843924),(1421,170161456337533508281444556195792355999750),(1423,15089819494550180372486),(1427,123154966773841),(1428,468429892825489444),(1429,807168341448901064183173414918),(1433,14295171158),(1436,7382483003),(1441,6161680925769314107400),(1442,9335169515514481582200),(1444,31435871591491361164263432),(1445,138549069316193),(1446,262470491963666838500216782892),(1447,1824016129711505474),(1448,1783483733065171010),(1450,3837377684225969651741),(1453,1153038058476781584),(1454,3984965149814424215629),(1457,126454441304094),(1458,990904628500660369),(1459,6493970066010503446663),(1460,86321730297989),(1461,563007134804754509),(1464,88859848090739691953127463),(1465,8389492796),(1466,7600774715381550022790),(1467,495453140528062471),(1469,2454434025279486026121456887504902),(1470,17181368479),(1472,450660955346230907172350394502),(1473,50583239565331),(1479,53332488200209),(1484,9335178535359059730605),(1489,59380608016432),(1499,6107602964),(1502,68726054076466),(1504,67),(1509,549493036112338997),(1512,9076838533990616129671),(1516,9076766473647597731975),(1518,4612230984222426505236),(1520,92918800089223),(1522,1116979029250982008),(1528,10067443733),(1529,7932955736241568268438),(1534,252559716987521837668862312452),(1535,123159665344633),(1541,1108003719122149526),(1542,562982392772861988),(1551,60480119644208),(1559,463901551636160559),(1562,1067474069576982676),(1566,7248609359),(1575,118210252169382),(1577,468427692728123400),(1581,31434395851961616512131080),(1583,9076766473643772420231),(1585,8389492827),(1586,68726724976693),(1594,60480119504941),(1596,262474118076930293647676858374),(1598,563017031013433421),(1602,13429788191944442880044),(1603,119688268305299409180672066),(1612,2066274051777483743252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224407084630849 0x42c12642e78216 0x14043df87b4849b 0x21fc0a9810b09d2) (w 0x936126854f05ce 0x2e04181833f1125 0xd7442886630bca 0x1fc45328077152e)) (q (w 0x45c0a987a9100e 0x226c192854f0d0a 0x3840858891049a 0x2d5443f42e7937a) (w 0x42c44882cb05ce 0x13c442842e7839a 0x21fc0a987a900ee 0x11e40da855709f6))) (q (q (w 0x153c0e682e70f2e 0xb9e070824d1136 0x13ec57d83d90ced 0x45c20e887f008e) (w 0x2254173832101da 0x14e408588910596 0x1efc274833a8597 0x474087832d10fe)) (q (w 0x226c4de82cb0f6a 0x42c44887fd049a 0x936266810b817a 0x2272131c26300ed) (w 0xce444e42cb850a 0xbc60f9832085cf 0xf4433b890b0af5 0x7340f9889d0be2)))) (q (q (q (w 0xaf4190812b0cbe 0x2c2181c113064a 0x22743d884bf09d2 0x44c190812b03e6) (w 0x13444528303028e 0x133c126810b1102 0xc9415e40b18216 0xaf419382e68607)) (q (w 0xbec18181471102 0x2c426787810206 0xaba058c10b049a 0x2272157c5bf06a2) (w 0x172c44f8077007e 0x2272173c5bf0bae 0x198c15e4305897e 0x7344ba430d8c9a))) (q (q (w 0x175c1a883210756 0x56c035807d00ee 0xb142d6430f914a 0xff433f82c5957e) (w 0xc140a343238ce6 0x1c02182c325064e 0x7ec17c82470e3a 0xb4c00c832303c2)) (q (w 0x7ec162432380ee 0x73457182410ace 0x3c03b83510646 0x229416983fd0cfe) (w 0x78412a801e8647 0x21c444e82f907a2 0x5641828323007e 0x229400c82e70756))))) (q (q (q (q (w 0x214c187810f0f6e 0x50444084d10ee2 0xbe418281e0803f 0x1e643f9871d0f6e) (w 0x27141208075039a 0x16fc1698351040a 0x17f42798a328483 0x1edc19d86370bfe)) (q (w 0x43c44e8477151a 0x56c1ab823d0f32 0x1dc03e887105ca 0x16fc1d582d30482) (w 0x1dc4429801f113e 0x22940a080191782 0x70200fc88109a2 0xbe444e81e107a2))) (q (q (w 0x19c26341c1847a 0xf343e3880d0cca 0xc140e0826701ae 0x1f40ad810f0f6e) (w 0x134445281410032 0x241425641c18b1a 0xaf40f080ed039a 0x101444e4241860a)) (q (w 0x9043db82510fe6 0xcc417486430c8a 0x1dc1a88205055e 0x134445283870382) (w 0x1e6403588428383 0x5c40ad81cd0483 0xc3e0a0810f0fe6 0x5040b8824102b5)))) (q (q (q (w 0x1a405282708483 0x7ec16c879900f2 0x19fc0a08249048a 0x287444e856707fa) (w 0x2960e6824101da 0x15f41d489830b51 0x51c35e83e301e2 0x12142558a1709d2)) (q (w 0xd9c03a86670f32 0x159c0f78267014a 0xc7c18e8a1d113a 0x640e6824101da) (w 0x1edc1fe867f001e 0x2afc4a440a5861e 0xcc40fd81590b5a 0x50419381e105d2))) (q (q (w 0x19cc1fe867f070e 0x255411a822881e3 0x19140eb85050662 0xf444088a1d0cee) (w 0xc8407680f1113a 0xd4418787b7014a 0x227c1c388a1008e 0x134445282e70382)) (q (w 0x96a052c881003e 0x3c61108673058a 0x3c40ebc1cd1439 0xfc0ad889d01da) (w 0xff4052807700fa 0x5040e0889f0cfe 0x134445282e7003e 0x564186403f9102)))))) (q (q (q (q (q (w 0x19fc1fe85ad00d2 0xd445a440a58282 0x3c6035807d00ee 0xabc44e81e900ed) (w 0x1a407683e5143a 0x3c60e680f102b6 0xc1419882e903c1 0x1dc3db8351040a)) (q (w 0x3c41908219021e 0xb3416080a5113e 0x50401f8947059e 0x2294173801f070e) (w 0x142201fc88109a2 0x43c3db81d7060a 0x16444e815b01da 0xfc42988351036))) (q (q (w 0x22940a0801905ce 0x2c400f888109a2 0x42c267810b049a 0x1a142a78b088033) (w 0x302a00fc2d30d46 0xc8201fc2510cb2 0x62052c1cd02b2 0x294124401f803e)) (q (w 0x1dc1a8806b003e 0x1eba00fc0770ba6 0x1fc3f987911332 0x156442a4035806a) (w 0x1df442781030afe 0x21201ac035099a 0xd449f803307ba 0xd635186850a9e)))) (q (q (q (w 0x1eba052c7b110a9 0x1e440528999007e 0x16c41a825d109e 0x504266807900b2) (w 0x42c00f86a3006a 0x11c21b401f8032 0x45c2db80ed0bde 0xd2a01ac019021e)) (q (w 0x40c089877d0f06 0xd600c810b006a 0x1be40988b050fb5 0xf4c4e5800d0a76) (w 0x12bc2f48bc1008e 0x7414b84ab0916 0x26e4255863d0d5a 0x3b401a801906a2))) (q (q (w 0x45c2db81030226 0x6ba006c019021e 0x2840c080358752 0x1663e88b5b007f) (w 0x153c23985570362 0x43c2db89990f2a 0x50408b81c31206 0x64085800d0386)) (q (w 0x1e0c4eb400d80ee 0x2c626680a5909e 0x8c239819f047d 0x4dc0a087d10ee6) (w 0x221c0ad8121027a 0x3943b940f186a2 0x1efc0ad81f30282 0x13a413487ad0fe6))))) (q (q (q (q (w 0x1dc05884cd01e2 0x14f43eb40b18d46 0x743e582f101cb 0x56c09e81370282) (w 0x50c0ad40b18162 0x7c00680b081e3 0x1e12006c0190216 0xf4433b896b09f6)) (q (w 0x1ee4258879a803f 0x6403b8473003e 0xcc62f8084803f 0x64c271813d04b2) (w 0x1fdc3df8665152e 0x43c37881b90fe6 0xc9408587ff003e 0x56a00fc00d028e))) (q (q (w 0x7cc00e814118be 0x1fcc3fb86650163 0xc9408786f10372 0x199417d80b08263) (w 0x2c618183210fe2 0x1eba09bc0df0ee1 0x10da0cfc78509e2 0x2be40cf81c189f6)) (q (w 0x11cc0e681ef026e 0x178c1fe84c6826f 0x1f1c0f083d70cca 0x11c0a081370ce6) (w 0x3b40898103003a 0x128413e832500ee 0x340a3801f0262 0x2c400c86850216)))) (q (q (q (w 0x42c0068147003e 0x1adc2fc8ba2803f 0xed4169871d06ce 0x2c613e8325075e) (w 0x1bf419883cb0a59 0x141c31c88f30d8e 0x19141a8853d0a72 0x159c10a843c8263)) (q (w 0x1f640fd82030cfe 0x216436386190662 0x18f424581311352 0x14f429c85310c8a) (w 0x5c42ac413186a2 0x1f3409884ab01da 0x2f042398af90a7a 0x42c00c801f00ee))) (q (q (w 0x40c17d83028263 0x7409e803e8207 0x1e9209bc10304da 0x4c40cfc4fb0a7a) (w 0x642a780b1026e 0x7c085800d028e 0x2c440d87708163 0x42c136801d0282)) (q (w 0x340a3827d0206 0x2a5c555847a8163 0x4c617b85090bb2 0x6041d380a30515) (w 0x99a051c00f00f2 0x20dc01d8137955a 0x28c00e803303da 0x1ffc38e83ab0262))))))) (q (q (q (q (q (q (w 0x642a7810b0162 0x9f400f8103064a 0xeaa058c00d028e 0xcc0f6803b026e) (w 0x5c417c801d0e3a 0x2c408781b90fe6 0x9f4192810b003e 0x7e00681470206)) (q (w 0xec3df82590021 0x43c3b985590066 0x56c39c8ade8023 0xd44008814102e2) (w 0x1fcc42782f9039a 0x4743f4810f0372 0x46081832500ee 0x1d4429c89c51655))) (q (q (w 0x1d40528473054e 0x11c3ca8739036a 0x14f402c40a5910e 0x2dc26681410a9e) (w 0x2f0426687b3014a 0x51c00f801100ee 0x460858019001a 0xcc266825913ad)) (q (w 0x42c00881c3003a 0x340a381030032 0x42c26680f7003e 0x342e9801e801b) (w 0x43c108400d80ee 0x13a42a786d104d2 0x7e08782b88023 0x4ac00e814117c1)))) (q (q (q (w 0x67c4eb40338206 0x20445168ab680b3 0x23c2052c3d1143a 0x7a443881e1158e) (w 0x292058c325047a 0x2963d987b909ee 0x101c12d82210bc1 0x1f400988f101ae)) (q (w 0x18e41ab88fa816f 0x2dc1698871183e 0x13ec277888308e6 0x2c42e886e9014a) (w 0x44c00e804700b2 0x2f0400f803301da 0x4408184e90026 0x166342854f02a6))) (q (q (w 0x29608781b31309 0x734072859313ad 0x8f417c85d103c2 0x29417283ab0146) (w 0x43c2a78153064a 0x28e0818113003a 0x183c33981190551 0x4c47880b701ae)) (q (w 0x2a0460f40a5864a 0x18424184370163 0x2be41b281af0c56 0x17440f0824b04aa) (w 0xea443882dd05f2 0x94c23980a505a6 0x11c0a0880f0146 0x3b4089810f003a))))) (q (q (q (q (w 0x54c19281030066 0x16434280130a9e 0x2c43d880e48067 0x92c12a80d080c3) (w 0x6cc08787f3061a 0xb9402c867f0aae 0xcc368825305ba 0x18400986850a9e)) (q (w 0x8f423982530ba2 0x16400982d310e2 0x54c01986850da2 0x153c36883b50a9e) (w 0x42c00680330d0a 0x14f41d2400d8032 0x153c35184d10da2 0x42c00c800d0026))) (q (q (w 0x16629e87de8067 0x9b4438801d014a 0x54c0818013047a 0xcec45740618a9e) (w 0x51c268888b00c2 0x342a781530066 0x1f02019c10b0032 0x134444584fb003e)) (q (w 0x7e274854f02a6 0xcc00f84d10021 0x153c0a9800d0216 0xfc2a340118032) (w 0x7c4c087a0803f 0x20542a787c109f6 0x3408584730282 0x15c0d7401f8032)))) (q (q (q (w 0x7c087883b04b2 0x40c493814100b2 0x22bc13688150032 0x3408584cd1116) (w 0x12bc1e48a78803f 0x20ec14380ed03de 0x14f435487df0bf2 0x13e41938815075e)) (q (w 0x1b4434984cd1116 0x42c00f81470a9e 0x3445780110032 0x13a427d8306803f) (w 0x173c1e886768067 0x15ac266888b0066 0x3400c810b003e 0x42c268801100ee))) (q (q (w 0x2294008c535001b 0x16c2d6889e8033 0x56c46e861703f6 0xd4409c8a6f0662) (w 0x14d4429889d0f02 0x1fc417482fb0032 0x7b457a800d061a 0x1dc1d5838703de)) (q (w 0xc840e288f101ae 0x283c403804f028e 0x7e190800d15c6 0xce00684b903bd) (w 0xebc368804f09b1 0x12e400f883b007f 0xcc19081c5001a 0x7b4143803e803f)))))) (q (q (q (q (q (w 0x71400684b9003e 0xaf200cc0190642 0x250200fc64b0cbe 0x29d2008c00d0022) (w 0xce25c8a730886 0x4426984d7001a 0x21c417d816c8023 0x7fc14388f1003a)) (q (w 0x71400f80d70256 0x22ba00fc0110642 0x1c5a01fc88b085a 0x1e24159803f0886) (w 0x2b8c0fb83b50ab6 0xc0c0a388070972 0x55c00c854f001a 0xc8415e83270022))) (q (q (w 0xdcc441405b803e 0xfc030c443110e 0x1f3c2ad87890566 0x64193805b03da) (w 0x55c40382bd028e 0x3425c8bc10606 0x7c0088321038a 0x121c1c48988807f)) (q (w 0x16e006888b115e 0x184441820d0565 0x12e45e0805b0886 0x340e287ef028e) (w 0x11d4367801f11ca 0x7e190803f05f2 0x7413381391511 0x71413681ef1076)))) (q (q (q (w 0xc8401f82f905f6 0x7e269801f0022 0x9b402dc8cd0fb9 0x11d43658147039a) (w 0xfc26a8ac905f2 0xc8400f80110032 0x20ec0d74061801a 0x4e40ad805700b6)) (q (w 0x13545648061003a 0x7c00c86cb028e 0xfc17c82fb08ea 0x7340e2800d0022) (w 0x1dac3fc40118642 0x7e2e980028033 0xfe00485c3113d 0x15e30c83eb02bd))) (q (q (w 0xa8c0a3805b8ba2 0x1d1c0224061801a 0xd5444485450722 0x110c4438bc10a7e) (w 0x51c30c85b9022e 0x110c030884f017e 0x1860088117001a 0x19b2051c4d7121d)) (q (w 0x121c1ad806109ae 0x1840518011001a 0x3456480618022 0x1eda051c011022e) (w 0x43c07683990a26 0x44030800d0146 0x28e03e807680c3 0x16bc2cf852b11c9))))) (q (q (q (q (w 0x45c08985d1116a 0x144a052c0610022 0x4408787c101da 0x29600680a50006) (w 0x2842ae80350191 0x1e400c81390a8e 0x283c01980110386 0x340088117014a)) (q (w 0x1dc4cf8a668067 0x1f4031403588ee 0xdcc4418327006a 0x51c50780330f2a) (w 0x240c5e085d10266 0x3441e88870032 0x2940e18061110a 0x1eea00cc011022e))) (q (q (w 0x6400488850a26 0x3b4087811700c2 0x1f52006c00d0022 0x16ec02e8549075a) (w 0x1b3c4508009113e 0x25fc367853510a6 0x94c2dd805c8023 0x1f544508009113e)) (q (w 0x2440284d70a92 0x14d401f40198a6a 0x135c008801900ee 0x32c22c80b48023) (w 0x1fc13a82e30bd6 0x4426880e08033 0x3e43e140118d0a 0x13540088b168067)))) (q (q (q (w 0xd612f80768023 0x119c21584bd13dd 0xf0c13f87490466 0x74c0ea892f0da6) (w 0x123c1a782eb025a 0x103201fc371091a 0x1cc01680fd0c76 0x23e40628a850e56)) (q (w 0x12344738371007e 0x175c5e0863d091e 0xd3c1758519025a 0x191c34a8756807f) (w 0x293c0de83e708da 0xb4102840d0822 0x5fa02ec073144e 0x6f42fd89fb18c6))) (q (q (w 0x29fc22786930c8e 0x1cb402e81250982 0x31460687270e56 0xbac28c85d711f2) (w 0x2c5de405d869e 0x1860ea82eb0e4e 0x93a031c3591671 0x18c434583170c86)) (q (w 0x296104860880fb 0x145205ac60115f9 0x110c3ca40b78056 0x1cea062c7970f42) (w 0xa1a064c851009e 0x181c0d780c3011a 0x23fc3be80790142 0x30e09e896f0fda)))))))) (q (q (q (q (q (q (q (w 0x2172065c6ed0d79 0x30c39d80c909aa 0x149428b80c08187 0xdf402889ca8183) (w 0x35629180d481af 0x1c1a070c17303cd 0x19644d240e586b6 0x40e1a6818681ef)) (q (w 0x62085ca5b0ed9 0x2424b400f801e 0x661de84de8013 0xf3a087c2b10559) (w 0x2b41fc41138b7e 0x1265e08048822f 0x1da08cc2e100ed 0xb7403b411d83c6))) (q (q (w 0x4c617280768257 0x1da099c5db00ed 0x20403b40838106 0x1ee03d80768103) (w 0x1da09bc21700ed 0x87c03b41398442 0x51e0f280768283 0x1da0a9c1eb00ed)) (q (w 0x96c03b4157843a 0x1de130807682bf 0x7d20b6c22f0455 0x8bc2f24173845e) (w 0x61e11785e282ff 0x5da042c22f0109 0xc14d4017802e 0x67e2f4842082ef)))) (q (q (q (w 0x5ca0d9c34d0d61 0x6e62c38581054a 0x70e34081410b51 0x182a0e2c6750b11) (w 0x114431b88bb05ae 0x12e405f85c883af 0x7861dc8ab683bf 0x78e040846f0039)) (q (w 0x3820f2c6831449 0x14e43b040e187d2 0x1bea0f4c55703cf 0x14e42a881eb8e06) (w 0x10220f6c69309fa 0x2ad20f7c1d51616 0x7ce03a834d05b2 0x37c1ff8065072d))) (q (q (w 0xec0b940658386 0x5ce1a7800c8077 0x146c46f84f50e8d 0x26f426987d48387) (w 0x15242e880030fa2 0xde40e141f58972 0xae01581dc8387 0xdc41768c0d062a)) (q (w 0xd020fbc70f0e46 0x214a0a8c15702a2 0x7fe09081430d76 0x27620b4c1690601) (w 0x836099856702a6 0x78a0ffc1ff0fa9 0xafc01a41e38282 0xda403b421184c6))))) (q (q (q (q (w 0x7210ac341068e 0x6bc0b181650616 0x16e419742178356 0x2b5210cc011114a) (w 0x86444f8141159e 0x914570836a843b 0x4ec56a81fb044e 0xd4c10c889f0faa)) (q (w 0xc440800d03aa 0x44452821d0b9a 0x66c0fa421f8a92 0x12da110c011114a) (w 0x2b841ef81c5131a 0x7c42eb80031102 0x194433282ff0f02 0x12e42e488a70d26))) (q (q (w 0x236410f889d0ace 0x1f5409d8ad5044e 0x44452821d0442 0x4ec56b8219113e) (w 0x227c34082210faa 0xbd458d41c58432 0xbac349838b06e2 0x6f401f864683e3)) (q (w 0x15140f8872d0386 0x864450886905be 0x5cc0d182eb08c2 0x229c34981c510a6) (w 0x12e400888a50b92 0x99c16881a68387 0x3ac22f8659050e 0x1e0424c816302d2)))) (q (q (q (w 0x1edc088815b0146 0x26dc38c8007000a 0x70c099820d03ee 0x200443484610346) (w 0x15243ea86931142 0x229c0e2885302e6 0x4445284b90b92 0x86444f85670ad6)) (q (w 0x1600688810cea 0x21c5e581f10835 0x151400684610346 0x21a42b58005090e) (w 0x5cc10c86931142 0x172445381c510a6 0x1600888a50972 0x1b7c0ed83d50af5))) (q (q (w 0x21a4002889d000e 0x1c9c38d872b0432 0x228434981730346 0x229c0e2885308c2) (w 0x12e400888a50b92 0x7545948af0810f 0x68c2e586a9010e 0x21a423088a10d26)) (q (w 0x229c0b98005113a 0x71442984b90b92 0x99a043c011114a 0x24c1d581698256) (w 0x6643c0838702ca 0x4b40888109032a 0x21c3db804700a2 0x13a410d83791102)))))) (q (q (q (q (q (w 0x20042fd86a916e6 0x1444e87d51142 0x1a4c0d182eb08c2 0x229c0b9854910d2) (w 0x12e400888a50b92 0x162a281c510a6 0x151417a80511635 0xbac002838b06e2)) (q (w 0x5cc34988a110d2 0x172445381c510a6 0x3400888a50972 0x23a415b8970800b) (w 0x22c007408785aa 0xbc01688f8801f 0x17601f805c805b 0x2d9a045c37114d9))) (q (q (w 0x85401a407b80f6 0x23bc5478b4c8213 0x1a4c2b18a330d92 0x5ce002888e825b) (w 0xd4c07c84fb1321 0xd3c4b041a783aa 0x2fc151884e8387 0x76e0a3815e838b)) (q (w 0x160a0f8c1fb0465 0x856337860f028e 0x20605180810039 0x28e15082a504c5) (w 0x214210cc08d0ecd 0x90a10ec84f0006 0x22fa10fc0f3094e 0x6342084221851a)))) (q (q (q (w 0x12bc25680270912 0x2f0407d802d11f2 0x1f3406080c281f7 0x132a060c7af0f22) (w 0x6360a1801d0102 0x1afa114c0f904ed 0x83e1f78127041e 0x29720b4c11902d1)) (q (w 0x9447c407180e2 0x8ae0168ab7004e 0x842117c48b1795 0x125201ac03500ce) (w 0x21d447c808b06ee 0x78c0844067869e 0x159c48981410286 0x11cc46841e38266))) (q (q (w 0xeda108cbc10456 0xfb4094423d87a2 0x8fe1f7850c8253 0x266c11f822b0091) (w 0x9061a985d30eba 0x166a121c2c902d9 0x2132124c45b0a66 0x1a5c459424b8166)) (q (w 0x6f4132424d86e2 0x92c58f84a50e4e 0x8bc36c424b90ea 0xdc435287270016) (w 0xe3c04d422f8496 0xd4c0fe815d05aa 0x142c393409b85d6 0x7f65e08b830db2))))) (q (q (q (q (w 0x1d7c0ea84a7149d 0x108c04d81fd045e 0x174c28c85f31782 0x2ba04dc2eb06a6) (w 0x2340f7c1ef01da 0x9160378244845f 0x191a125c27502d9 0x2232127c2f30916)) (q (w 0x17c12141c5838a 0x6e054801a8487 0x94617980cf0669 0x2f62129c2eb0a31) (w 0x45400e414d829a 0x87c06d8abc822b 0x29a430c86830286 0x1f443ec87cd0ec2))) (q (q (w 0x136c4b1853d0a72 0x27d212ac4730aae 0x217c5a58143073e 0x1bea12ac6e904aa) (w 0x1864148888918ea 0x14e43e887d914d2 0x1b2212dc4730a7a 0x139c1c386190d22)) (q (w 0x258c0b389f5116e 0x155c274825b027a 0x95424d84db08e6 0x205c05842558dd2) (w 0x1b44239855709f2 0x9762a786850d46 0x2f2c3e6425584aa 0x1f5c00586c103c6)))) (q (q (q (w 0x275425183d1157a 0x1f4427b8b510ea2 0x11cc33f858d0972 0x2dd212fc53d0a72) (w 0x59c5e889f5034a 0x13a4374825f027a 0x136c20f84730aae 0x954009867f0936)) (q (w 0x2f444e18194834b 0x13a427c87d102ce 0x126c23985570a7a 0x59e12a81a50cfe) (w 0xcf403883ef01c1 0x31d455e82db07a2 0x87c30c8291183e 0x13ec3b087bb0e66))) (q (q (w 0x2dc2070c47314d2 0x1c8419e8a211112 0x13fc13785650df6 0x1ecc087850718ea) (w 0x38405888851502 0x1ba423985570a72 0x2c42db85568163 0xf5a070c4db08e6)) (q (w 0x4cc2b3866f02a6 0x13ec4e087b904b2 0x124a087c26908e6 0x188428341a58282) (w 0x23e443a857314d6 0x96407681a5109e 0x1d2c08787b30052 0x26d41dd8b51169e))))))) (q (q (q (q (q (q (w 0x131c040828307ca 0x97c09e8bd102de 0x9a42db89330dd2 0x136c239855709d2) (w 0x4c070867f0936 0x153c20f847f02ce 0xf940a440299782 0x3860358081081e)) (q (w 0x2af4341814301b5 0x1f6412d86190f9a 0x13dc27c853d09ba 0x11cc2ab8761043e) (w 0x181c4a581a8821f 0x7408b80ad0902 0x25bc0408259021a 0x11242a7810f027a))) (q (q (w 0x11cc2ab86e909d2 0x97450f41498026 0x5245408507086a 0x2f042ab84dd0dd2) (w 0x52623981790892 0x50c0a08931098d 0x21520b3c3f70cfe 0x1b045e585a30266)) (q (w 0x2c24286610c2e 0x4f406d84c7157a 0x13dc12f821f16a2 0x163423984f903d2) (w 0x25a20b7c4dd0cfe 0x188436387210426 0x275402685070eaa 0x10c41dd8c53086a)))) (q (q (q (w 0x127a026c34f08e6 0x1a4c54a87030bf6 0x131c242804d143e 0x1f44427813d05d6) (w 0x1374374853d02de 0x19fc1fb81670aae 0x2f0425c81490b1a 0x52623981790892)) (q (w 0x21d440883d30585 0x155c10f89d511f2 0x29ac5748acc83d3 0x20412c80ed10ea) (w 0x1d5c32e864f093a 0xd3c02687b3098e 0x97c135816f027a 0x137422484b902ce))) (q (q (w 0x11cc2ab85b704d2 0x2c41fb867f0b1a 0x11cc2ab84dd0b6e 0x540a486e91782) (w 0x97c08740298052 0x155c27c85310a72 0x1c4c55e404d88e6 0x542087c6190522)) (q (w 0x11cc0878857073e 0x20440ee410f808e 0x21d447c89550442 0x105c023810f0456) (w 0x204239842904b2 0x105a087c01312de 0xbbc0ad86e3008e 0xf4c2518abd07e6))))) (q (q (q (q (w 0x163433f89d501b6 0x4f44b78081021e 0x2d3c27484b9009a 0x2d443a8871b0e22) (w 0x11cc2ab821f09f2 0x14e421485310826 0xa437480131782 0x3b443a884e809b)) (q (w 0xdc412e815b034a 0x1a4c1b181ed0102 0x1f44287813d12de 0x1ba43948765009a) (w 0x14e4298853d09d2 0xa421484730aae 0x1eba026cbc102f2 0x128c3d281e9034a))) (q (q (w 0x14f42ab8bc109f6 0x12e4239858d13aa 0x15cc55240db8a72 0xd3c43a88f914d6) (w 0xc4c0ec8b14821f 0x43c0778189158a 0xd3c175822b07b6 0x1f443d981a504d6)) (q (w 0x2c42c689d501b6 0x1bdc388874b0ea2 0x14c429e85b70826 0x155c29c8b51169e) (w 0x1ba45e084b908e6 0xa602680290852 0x13647c863110e9 0x23c404b86110551)))) (q (q (q (w 0x30c3c840978026 0xbfc0c640b190be 0x30e3418151068a 0x4344e580470039) (w 0x202023c0ed0202 0x36e12c819502c6 0x21d447c82930705 0xa2080c741043e)) (q (w 0x384078410f8aa6 0x3ac32c84c68293 0x103c24e816307ca 0x96409e806b0102) (w 0x155429e81490f9a 0x14e425c85ef008e 0x2e41e58ab6808f 0x31d431b816b162a))) (q (q (w 0x1b1c05cc38b0722 0x1554298853d01ae 0x14e41a78bc10972 0xa408786e9008e) (w 0xe1c3638106808f 0x12bc01686d681af 0x144562837d0dea 0x2e0c175834f1782)) (q (w 0x30c1cf89d681d7 0x15c44ea41078286 0x191c18b8753037a 0x364067871f0e42) (w 0x222430c82110426 0x2a2c175834f0d36 0x33c28a804c819f 0x14446b89691516)))))) (q (q (q (q (q (w 0x221c0bc822b01ae 0x68c3a340cf869e 0x33c34989770a16 0xd3c43085550a62) (w 0x41c42785530a72 0x11e02380290972 0xc642b381331155 0x1c0c30c8a6b10ae)) (q (w 0x265c5a7866f157a 0x191431e83c90796 0x25ec25789b310be 0x2f043d78a130452) (w 0x2d8a067c5310a72 0xf2c3eb8abd03c6 0x3e411484af1366 0x3663418bc10f4a))) (q (q (w 0xe7c3ce847d0801 0x1b40258597034a 0x121449283e5081e 0x47c40984ab1396) (w 0x3640a7814901da 0x33c29e85310a72 0x17bc01485530aaa 0xeaa025c0470972)) (q (w 0xf2c37e406d8232 0x15545e080b8819f 0x1ba436385310a72 0x12c087853d01d6) (w 0x57a025c4b90052 0x23e40e680d711fa 0x11cc57a884f069e 0x4c4041825901da)))) (q (q (q (w 0x6c40da87d10f2a 0xa4023804b0f66 0x4ac35740298ba2 0x159c10a88f1050e) (w 0x87c25640478026 0x1cc4aa84130952 0x102c208842907d2 0x12e1e483e115b6)) (q (w 0xea4046898302d9 0x29144c58347073a 0x10c02540738cc6 0x1592021c5830b02) (w 0x8dc20883cb0a62 0x10c2b0861b0b2a 0x21642838c750bf2 0x15ac5e0823f0c32))) (q (q (w 0x3b449a404388e6 0x14944b38b65039a 0x19bc0dc83c907c2 0x1b945b480730097) (w 0x215c00986830286 0x1a1441780430f3a 0x12e42f7802906a6 0x1a1401481870cde)) (q (w 0x2e637287a280e7 0x217c3688683050a 0xa41a9854f00e6 0x8e2039c0130d0a) (w 0x14e406bc69308e6 0x36627c824d12ee 0x16ca039cbc100e6 0x41e42b8855132e))))) (q (q (q (q (w 0xeac29e839f0fad 0x18e031868a821f 0x290c42c82d3021d 0x50c1b5410f8c32) (w 0xf440578ab701da 0x1cc083810f1152 0x19bc02140738052 0xcc4e540438d46)) (q (w 0x10c134853901b2 0x7aa019cbc1047e 0x18f4244836f0796 0x25ec3cf84af0a72) (w 0x1eec51184fb1932 0xd4c5e084730066 0x17bc0398685030e 0x702019c0290972))) (q (q (w 0x8fc52187b91462 0x1eec0d388a88087 0xa403980330086 0xec2019c4b90bde) (w 0x10e2ab80dd0a62 0x304058844909d2 0x17bc5e0853d0f9a 0x5e4019858d0972)) (q (w 0x10a039c6a308e6 0x10e239858d0a72 0x3c263859d0095 0x197c1c083470f0e) (w 0x13a404c856f0cba 0x2f040a1853d0086 0x5e433f84b90bde 0xd4c239819700e6)))) (q (q (q (w 0x4c01985670052 0x11cc0cb80b88087 0x36442f801306a6 0x153c34280430da2) (w 0x79a021c0291782 0x7540578409043e 0x8bc3eb407390aa 0xa7c0f740b18f0e)) (q (w 0xe7c51f83ab0f36 0x91a058c0130162 0x1d442c83e50fd6 0x2c203ac2d91342) (w 0x4c0a180990a7a 0x197c3288b988163 0x2641c080b98756 0x1ca060c013073e))) (q (q (w 0x12e42f784730162 0x10c0bf80751782 0xa41a980330d0a 0x3741b781ea8087) (w 0x14e43cf863d0912 0x13ec07c8c9912f6 0x28fc3d2407388e6 0x163403980130a7a)) (q (w 0xa14058c7850972 0x163403987af0cfe 0x12e42f780330086 0x36601483531782) (w 0x3640bf80750161 0x2f0434280730f5e 0x12e42f7802906a6 0xce02180330b1a))))))))) (q (q (q (q (q (q (q (q (w 0x32a021c06b1685 0x196c220835f0076 0xee33786bd0332 0x1592039c1d50b25) (w 0x26ac42c863908a2 0x8843fd82350462 0x9fc43a88f9009a 0x2a5203ac35308e6)) (q (w 0x14e44cd805112aa 0xbac026869b0716 0x13dc27584f90be6 0x1d82058c3530d8a) (w 0x26d4080877b03ae 0x32e27b84f908e6 0x166c053813d035d 0x129c1c580ca81b3))) (q (q (w 0x14f425c80b106fa 0x2c52065c35302f2 0x20e41be85ff0a72 0x14f406583d10ebe) (w 0xd4c5e084b90dd2 0x13dc27580330052 0x1b8c10182448197 0x13ac58a8761039e)) (q (w 0xf2c03a410189ee 0x1d603984af176e 0x31d455e824101b9 0x2e0c03a837d0d8e) (w 0x14c40ce853900e6 0x35a03ac35308e6 0x14e403a89770a16 0x35e00980d880eb)))) (q (q (q (w 0x4f406b847d08b5 0x12e4374807481af 0xa40658bc102f2 0x1d7c05840cb8066) (w 0xdf429c81008163 0x1ef4058853d01e6 0xd4c5e084b909f6 0x32c01480330be6)) (q (w 0x25ec06784ae8163 0x14e41a980f91932 0x2c4374853d00ea 0xa40198bc10972) (w 0x1d632f837a8067 0xf6a058c287042d 0x62c35e402f805e 0x5a434f816509c2))) (q (q (w 0x32e009839f15ea 0x2492067c67f17a1 0x2fc0b040d99016 0x4062a586fa81bb) (w 0x12e4083cb331115 0x4cc09e8046821f 0x13ec3e08059008f 0xea410b4149821e)) (q (w 0x45c00a80970232 0x5460098963027a 0x25c08c812b11d9 0x25e009866f0c1a) (w 0x6a40d6818f00f5 0x219c0a884590902 0x4f43378959012e 0x4c5f2810d12c6))))) (q (q (q (q (w 0x1ec0a380b080f7 0x1f0409e80db021a 0x2294274810f09f6 0xefc3ef40978026) (w 0x23040a4809702a3 0xa740fc4097914a 0x534551803500ee 0x19743298035898e)) (q (w 0x193c01a40778d7a 0x15d42fc80770c92 0x36c0868be502b2 0x13ec3e0813d0196) (w 0x43c1e8859f114a 0x22d42b185e109d2 0x25c4608151115e 0x16b433080ce806b))) (q (q (w 0x1a405680ab0c56 0x2f940ac813907fa 0x19fc274813d01b6 0x43c27d87c102a2) (w 0xeaa01ac8a5006a 0x18644cd8387087e 0x197c4a383a280d3 0x21741cf8381189e)) (q (w 0x43c27d87c100d2 0x229427488c1006a 0xf1c10b40698026 0x1e8203bc0130cde) (w 0xf8421d89c90fea 0xeac03b83c90882 0x2f940868567027a 0x15bc32e80ce80ef)))) (q (q (q (w 0x13a45f28077050e 0x183c05840778026 0x9640cc803b0062 0x1dc009813d09d2) (w 0x1f042508069116a 0x229401a810f09f6 0x166a018c1511182 0x1e8407680d70742)) (q (w 0xbac1a681f3062e 0x75427d87c109d2 0x30442e40698026 0x22d4274813d00d2) (w 0x22bc46081511486 0x229401a810f0062 0x12e427c81068063 0x4426788a50062))) (q (q (w 0xad454584b48063 0x157c01c40358722 0xddc39340398026 0x51c154406986e2) (w 0x19941218bf280ef 0x1d6204bc17b124a 0xa1a055c1af01b2 0x4c38e40b18026)) (q (w 0x32e00983c48183 0x23b2067c0130e89 0x4c47840d98026 0x37e00980de820f) (w 0x166a0a4c0130e85 0x4c04c414d8026 0x5860098a3e8133 0x181a0b4c0130e5d)))))) (q (q (q (q (q (w 0x4c0d6416f8026 0x626009841682ff 0x1920c5c013042d 0x4c12440658026) (w 0xdd41b784948027 0x3e441f83170346 0x4cc116418d85d6 0x41c0a3815f04c6)) (q (w 0x20c09881810756 0x6d40d887a10fbe 0x22943e08031130a 0x464095810a8303) (w 0x50c1df87df15ea 0x22ba0c0c1810d06 0x43c07c81811366 0x21620c0c7c10062))) (q (q (w 0x254c37d419d8c32 0x14e41b7837501f2 0xc4362890d0a62 0x2aa0d2c8771172) (w 0xe7c0d3c2231376 0x25e04b81ae835b 0xe7c2728c4f035a 0x21741df81430fbe)) (q (w 0x604452810f034a 0x72c3ef410f8f82 0x6060a1813d10ba 0x2a4a087c4cf021d) (w 0x3be17580ef01ea 0x58c263817b0351 0x1d9a07ac13d093a 0x12040d4816f031e)))) (q (q (q (w 0x2b65f28117015a 0x43c07a808104b2 0x4ac0834117827a 0x1ec306814701b2) (w 0x258c5a2886701b6 0x20203dc66f021e 0x195c09e825913ce 0x56405640d98cb2)) (q (w 0x4f4087811701b2 0x41e07689b2815b 0x2d1403d80db115e 0x13344458031015a) (w 0x2c41d7407b821e 0x1b44056c3b50232 0x14f43ef807b022f 0xb640ce407b914a))) (q (q (w 0x51c06787a0828f 0x266c1c381ab02ca 0x22940c0810f10ba 0x5941cf809682cb) (w 0x54445a807b0302 0x3b42888be480f7 0x48c36c40979172 0x133c03d4127824e)) (q (w 0x2f9409c8abe80f7 0x198424e808104b2 0x43c43383f7098e 0x36a09cc07b0cfe) (w 0x22bc09c8525020e 0x1ec0188963008e 0x45c266888b021e 0x16206dc8a500b2))))) (q (q (q (q (w 0x16645280db027a 0x25a036c06d0315 0xfdc43340978a72 0x12142c484c70c1a) (w 0x12bc25581cd0792 0x222c33f8031062e 0x1ec2b382eb099a 0x222c1a6837d0cde)) (q (w 0x22ba06dc4b9099a 0x175401880db00e6 0x216206dc4cd1116 0x35c3d082d90d8e) (w 0x13344458031012e 0x43c4b180db070e 0x72437d40978336 0x1b1429c85310a16))) (q (q (w 0x2304175834d0a32 0x22e443b8031012e 0x2aa018c4cd1116 0x139417e8275019e) (w 0x21741cf838111b2 0x4f4452807b0062 0x164452853d0fbe 0x2d2018c011099e)) (q (w 0x1662988b4f08d2 0x1ee4c5824b068d 0x169413a862700c9 0x4cc340814101a2) (w 0x14d444c40658ace 0x2040ad40978062 0x2d60c8814c8157 0x1e603c807f0195)))) (q (q (q (w 0x1a041cf80b90689 0x88434540b98132 0x33e058818a8197 0x83401e81bb0ec5) (w 0x4ec05c403d8332 0x21403a813e8173 0x56c61a8093011a 0x45203ac1990132)) (q (w 0x5140554085820a 0x24b2049c1110276 0x148c0a640d780fe 0x41626988a481b7) (w 0xf0444c4107812e 0x1f04083888b0062 0xea40c78076821f 0x1de0d781a90162))) (q (q (w 0x1b405883a903b5 0x234c45a406d80be 0xe1c05880a30266 0x55403681af00ee) (w 0x22d2036c10d17ca 0x57c09981fb153a 0x46401c407784c6 0x4c40958199012a)) (q (w 0x56c222815300ee 0x156c4b7808100da 0x1a4c05680311132 0x25c45280dd1182) (w 0xe411e88ae8073 0x37446081051116 0x29cc0878097114a 0x294c45240398062))))))) (q (q (q (q (q (q (w 0x2a7c112406d812e 0x4bc4e6869305b2 0x25ba03bc545090e 0x35c0b181a90036) (w 0x229445c80770f42 0xe42a487df012e 0x6e018889910ba 0x43406780a104f1)) (q (w 0xbac40c815b072a 0x41c44580770f42 0x37446085490fbe 0x25c45280c710ba) (w 0x22e401888990072 0x41c44588190036 0xe406380dd1182 0x21741758097114a))) (q (q (w 0x2240d081928037 0x20643d0810d00fe 0x1114083888b00ee 0x226445c85490fbe) (w 0xbac0188039018e 0x229406e88c110ba 0x244200dc01b012e 0x5241d5805f053e)) (q (w 0xe7c1a088c3035e 0xf043e0801b0276 0xc6018889900da 0x2294018855b16f9) (w 0x6c1df87df012e 0xc4c04e83168037 0x46008801a8063 0x6e2b282d503a1)))) (q (q (q (w 0x2d3a01cc7e7169d 0xe40c281830872 0xbac0ae803480bf 0x29aa01ac011069e) (w 0x1d5a02fcbc100be 0x1cac27e84ed187a 0x1b61b884250bf6 0x27ca03bc42f169d)) (q (w 0x17c03e407f851a 0xbac18b81dd00da 0x441158bc1069e 0x275203ec7270e22) (w 0x2a9c07b40898866 0xe040a7834103f6 0x182204ac619073e 0xba04bc2d518b6))) (q (q (w 0x127c4ea8c0d0bf6 0x13e43a587510e56 0x2d445a785310a6a 0x1a4c239868f0aae) (w 0x1f0c02787b4805f 0x884531831a813b 0x17bc05f88bc8147 0x6e00d86fa817f)) (q (w 0x443c582950635 0x33e14c889a818f 0x166203fc07f018d 0x218a063c3ef040e) (w 0x186403f40d780c6 0x376113814a80ff 0x191c37084bd0819 0x2c000802d004e))))) (q (q (q (q (w 0x23e41a782eb00ce 0x4443a80690e36 0x247c09286c28003 0x21d40d180690002) (w 0x1a4c175834f02ee 0x18f419440f78022 0x12241f88b14820b 0x93c323858b158a)) (q (w 0x22c03486f70016 0xd8c5e0887511f2 0x72436282eb0d26 0x17cc04d8353047a) (w 0x1cb419b409b8022 0xbb454a41078116 0x169c349819f0a96 0x237c5b98281094a))) (q (q (w 0x191a086c69306c6 0x2cc00583f10976 0x4341b880690612 0x1a4c1b18b0f020e) (w 0x441a9823d0392 0x22c01f806080d3 0x1b141298bdd11f2 0x2a5201fc01106a6)) (q (w 0x74c0d9848f0a7e 0xd4c5b989610c02 0x18634982eb0022 0x441bc831100b9) (w 0x71c030405d9782 0x2f042a2803f00ba 0x25c578403f8022 0x1a4c1b1802101fa)))) (q (q (q (w 0x224a010c01106a6 0x176008889f0052 0x44440802910fd 0x44019888480c3) (w 0x44019888c812f 0x436019884e8167 0x217a087c4910259 0xa4c47c40c98192)) (q (w 0x2d3a08ac01110ea 0x9c08bc41108d6 0x442df8bc1005a 0x191c08786de824b) (w 0x19c2b1805316d6 0x23e4045872b024a 0x1a4c61782eb1782 0x14e00885bf069e))) (q (q (w 0x2f040168025022d 0x1da012c0110b7e 0x94406986470b22 0x16fc1a782eb0d26) (w 0x9407f40678022 0x9cc39586ef00ce 0xd3c4a28c2f1782 0x14405b40258022)) (q (w 0xbac1c58c0d0666 0x94033c011069e 0x1184008402580a6 0x44c58a8a6e80a7) (w 0xfac2178545069e 0x1de00885bf0a7e 0x440e1802b10e9 0x227415188b08057)))))) (q (q (q (q (q (w 0x25a40288bfc816f 0xdbc18a40d38022 0x2784238410f85da 0x6432341138df6) (w 0x223a00cc1130d32 0x7144404113819e 0x17f45ae8632822f 0x3960728894824b)) (q (w 0x2c3205fc0bf1141 0x170431282010412 0x186403f80d68257 0x442dc805881af) (w 0x4be27e8612825b 0x146a09cc3850021 0x2bbc2d3413f8bf6 0x16e41aa8c7d06c6))) (q (q (w 0x51634980110c32 0x174c554808700d9 0x1b6349801106c6 0x21e274838701d5) (w 0x18c36e870d0055 0x1744008402b9112 0x27e04f801080c7 0x52626780eb82e6)) (q (w 0x22845e081390765 0xff408e801c8297 0x20408c800902be 0x11bc04c86631292) (w 0x50c0b381e5189e 0x2940ba40098282 0x204431e88e10912 0x2f0407c8115021e)))) (q (q (q (w 0x1bca08ec3d10022 0x3b4299881107fa 0x29743cc414d8cfe 0x56a0a7c06b0106) (w 0x4f40ff414d829a 0x5343db41518022 0x53c0a8834f023a 0x214c266888107a2)) (q (w 0x227c44e814b0012 0x4407581491142 0x133c04f400980c6 0xcdc0288b1e813f) (w 0x2b43ea8393020e 0x14c0e486d10346 0x2f0434286a30d26 0x3ae008834f1142))) (q (q (w 0x12b4011863d0319 0x259c2c383c907c2 0x15ac07c88f9039a 0x8e3378011069e) (w 0x48c06882ab01a5 0xe4c4b488d703f6 0x1edc07d80470faa 0x220407588a70046)) (q (w 0x78c429834f099a 0x227c099867f0ace 0x2404f81731142 0x265e0801100c6) (w 0x8e00484d30009 0x440a0886f03e9 0xc4448480fe808f 0x1c64375800701ee))))) (q (q (q (q (w 0xdc431087230dba 0x14c09f8b73008a 0x17ec023827b069e 0x220c4438a5f022e) (w 0x110c25c8bc10046 0x9ea022c0110012 0x1d32023c01100ca 0x31452e8129005a)) (q (w 0x1a14035808301fa 0x110c34984b91782 0x235a031c0110ba2 0x18c0ad81210d8e) (w 0x1744000817701da 0x68c0fb8719000e 0xd3c08b869308c2 0x15ac0118887008e))) (q (q (w 0x110c25c8bc1008a 0x15e2000c0110012 0x12e4002800109a6 0x36a000c0110012) (w 0x4404e87970222 0x57c09081f0800b 0x44041813102b6 0x4405681f4800f)) (q (w 0x13c2a786850da2 0x8e2c680010022 0x14f405684cd0fa5 0x153c00886850da2) (w 0x1a8c011858d0002 0x24ec0b180aa808b 0xf40ca853d0fa6 0x1634000889b0a46)))) (q (q (q (w 0x133408880450046 0xf4266809c807b 0x2e3a01ec0450022 0x12643cb83c912be) (w 0x1ac0408083156e 0x1e5a023c0110ba2 0x7640038c7900aa 0x224402f8961039a)) (q (w 0x8cc46b820d0716 0x11c0ad81211276 0x226c3388895069e 0x17442398035008a) (w 0x1634000803d0a7a 0x1f2003c0230022 0x3b418a80a3021e 0x17442398035000e))) (q (q (w 0x8c2c68001112a 0xf41758011069e 0x21bc4de4007899a 0x163400088510282) (w 0x1e2668023000e 0x1634000854f17fd 0x40148011000e 0x1e00880070b1a)) (q (w 0x14d4011c4d302e5 0x12844a28024806b 0xd44498053112a 0x9601a84c9000e) (w 0x25143da80931379 0xd40128851017a 0x49430d8018804b 0x2f04015804d0ac6)))))))) (q (q (q (q (q (w 0x186444482eb0416 0x66008834f0b7e 0x5ac00c81b50071 0x11cc4448c750e56) (w 0xbac1058bc10c32 0x44c008834f0b7e 0x1c44988950942 0x56a00cc035004a)) (q (w 0x1ed40ab8085008e 0x19c409d809310de 0x44c00c80c91136 0x26f40088035004a) (w 0x6601280350226 0x130c064853503bd 0x221c03b40258022 0x413d844308c2))) (q (q (w 0x645e080250a6a 0x14d400040258022 0x402d80248003 0x14d408b40018022) (w 0x64000835b004b 0xae3688b7c8003 0x6400880010575 0x426680288003)) (q (w 0x133c3db40198022 0x1c9c2368c74806b 0x222437186d9066e 0xb1c5e0861901f6) (w 0x133426780611142 0x48c25c8009041e 0xd3c17583930666 0x1d5a01cc0110002)))) (q (q (q (w 0x103427985050896 0xb401384af0822 0x20fc07c8a6b0dbe 0xccc09180390062) (w 0xb1c5e08393041e 0x441a7800905d6 0x133426780611142 0x202013c0010972)) (q (w 0x3b45f880d901ea 0x1c00887b7009a 0xe63ea88a10002 0x1c464282db145d) (w 0x1cc40ee802d095e 0x1cb439187110ef6 0x3e408e82930e4e 0x222401c8031107e))) (q (q (w 0x184013861916ee 0x133c26688a102a2 0x2417582c71782 0x44000834f0972) (w 0x13340758880804f 0x16e40008027099e 0x425c80090022 0x133c42940098032)) (q (w 0x2600080090032 0x3b453781050d91 0x5e406180f1070e 0x18419585ef1782) (w 0x50c2a1854b0c32 0x12e402e80950faa 0x13340148009000e 0x6600084cf0022))))) (q (q (q (w 0x74307804106d9 0x194433180df0bc2 0x794627810908de 0x50c34180070d0a) (w 0x1edc11488a70012 0xa426784b900c2 0x4266811f0022 0x46456040198032)) (q (w 0x4dc071810b0d92 0x1a0c078801903f6 0x17430c80090286 0x133426784b9000e) (w 0x2c9c07040198002 0x133401480190106 0x40048011099e 0x13342df805c8013))) (q (q (w 0x425c80070022 0x600084cf0012 0x227c42981cb0fa9 0x2b0c4cd40078002) (w 0x400880970066 0x6604b889e8013 0x133426780b3114d 0x113c3118a38804f)) (q (w 0x1cb40f040298002 0x45408782350462 0x14429880ef16f6 0x1b145e0853912d2) (w 0xb6008800106a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,434216),(1,66527433515093),(2,42041176329768196813401965545256091664),(3,8486511180289086849077),(4,569517405656210325946826678325),(5,218259904036963),(6,52),(7,95118360191109),(8,983093),(9,5132004289127572360871524950917216),(10,14631420108),(11,4462669910882040492207319173628039),(12,69521499737576674522087477),(13,168797668373347842004489556589714283528233),(14,9798992004),(15,66526292647977),(16,2535563675180068725399525505015849),(17,14363041888),(18,116556554756180),(19,1135025311919702069),(20,468430991397412917),(21,1135043460573094047),(22,2150192938834872668924440207409181),(23,1393940871913771415421913791075515115397021728),(25,64987584768766307017072693),(26,118207969755164),(27,1013427578130604118),(29,5132034006641536011927802014507049),(31,2535563674575937870506231975026729),(33,6161829570946303074340),(36,2150148362716445149295238034014212),(37,2821360087704362187146036858084417602643730473),(39,139102516093015),(40,4464391319804625461255),(43,824227458265702487),(44,1010281480408269742691031195714),(51,37782031181704163055861781),(52,2535563675180622132225336083292191),(54,309517050082244044738737381417),(57,3837377681477190721577),(58,626467483461876801419537973289),(60,116008275812489),(61,74357424232830199049273385),(63,3837386668883088613396),(67,547227228036524102187106082846),(68,807169852680034619657187606605),(69,562982392772861972),(74,968374535869759591),(75,69521167682613175105888309),(76,127005875339414),(77,20771337627079656544169010834985787412),(78,7896165816038547464220),(82,558513432124194863),(87,454910295165706260),(88,12819202207),(90,66497930557711276720685201),(91,1026921328676733024),(92,1139537714083192991),(93,73753182891143741054197893),(95,68176902357078),(96,12483698833),(99,495453140527947783),(100,963870384137904182),(101,307041170114277184688886235164),(103,123709420437590),(106,1139532215585316948),(107,1382790499314526309501817576247768866688761862),(110,1040435979809448071),(114,117656066662507),(115,100067571884085),(116,116010960257179),(128,262470491963644316103228096543),(129,454896551404675113),(134,532378296676312929119186108469),(135,265743167897444372),(139,116556554829908),(141,1139527814250373253),(142,20605184127606240197536013319238230045),(147,14647012062339440762884),(149,4575337522466172297257),(150,1010281480408269742140872474677),(151,123315045764145496264917058),(154,15101247574),(156,4612163455518931173429),(162,563008234450231327),(163,56631358726161),(176,127005875232913),(180,8117364616987958976652),(182,1035923583015108649),(184,118207433285767),(185,15034138720),(187,309521583886149546214362202167),(190,122106120012089807289638965),(191,797224555756265614),(195,136355080093737),(196,112710479159430),(203,8449153765298110013457),(211,571993285661138268825270345878),(223,2150173128469661277480803954311188),(226,123709286219860),(228,8389304397),(247,5792908198623672967209),(250,10604191831),(254,2535563671553217339956758638018564),(268,7637744775168464658568),(269,2535563671855448907461402672087084),(270,7896161326732369788982),(277,4464580493528963391493),(287,56631358726151),(297,4611938250246647554089),(299,454893802491289620),(322,9076829475103979151377),(327,1008927826794635420),(357,609134203638867993064917770257),(432,1139536064412590180),(446,212951378718400715111855800341),(454,73753182904656193364574342),(496,116561924366468),(504,57179906580487),(506,12027736550504854511622),(513,2190762711918100972628067471441964),(529,2066283061725517570055),(531,982956431121395484359301439494),(550,9003042498809140944913),(554,74357461319990176701071526),(555,1076457079575912593),(557,139103053660317),(574,932349587141869713),(626,118211661512887),(643,66527836340321),(645,68725651234869),(650,3099179117818564100100),(665,1008892638194090080),(725,3800484173536549052457),(758,544994385696464934),(759,7181353014),(761,4464494902046164852741),(770,119687567256958766567342121),(866,30240126918697),(879,1823994134176776196),(881,1842008532686258180),(900,3318049),(901,3350817),(913,1769972931565568044),(915,1783483730447679532),(917,1819512527466643500),(918,1842030525603495980),(936,3252551),(942,3800281511003427250198),(947,932341889620869256),(994,1139544861982810269),(1018,4563738641),(1047,74962403858596472123891729),(1055,3136216739298283003933),(1068,60479649480745),(1069,37480722248663321169739820),(1079,12282282143),(1121,100617059295382),(1131,544969643463712790),(1148,544965795038658580),(1166,806235046767140884),(1177,1139531666702352538),(1181,83021986971678),(1186,68725986730013),(1201,1139531116677685405),(1204,279253966913970214),(1209,57430728656153733342076969),(1212,76473634987712128990503090),(1224,3394583746320766631956),(1229,463904850171043881),(1253,3911124121526621863942),(1259,116558836539476),(1262,7674638263315883761806),(1264,32946955232168386186657838),(1285,2150158272886700107562519682498566),(1308,4058752127206894788649),(1313,463926292661051433),(1314,124807321936022),(1335,8389509182),(1352,138552894521440),(1371,57181114761224),(1409,1135032464650698812),(1410,274752016621166614),(1418,262470492037476332793527459884),(1460,86321730297989),(1469,2454434025279486026121456887504902),(1470,17181368479),(1504,67),(1509,549493036112338997),(1535,123159665344633),(1542,562982392772861988),(1586,68726724976693),(1594,60480119504941),(1603,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x13342678009000d 0x284066838c800f 0x19bc0d785f90ac2 0x165463a87950092) (w 0x11cc11588830a0e 0xcc30c8147047e 0x16ac3ae813d0972 0x266c1c382050bda)) (q (w 0x26000801106a6 0x3e42558505037d 0x29c0508013006a 0xfa4320879908fa) (w 0x28e42ca882f035e 0x45c44e86190cde 0x16ac2f683870012 0x2f0434282051336))) (q (q (w 0x4400083530972 0x4f40cd84cd099e 0x133c00c4009804e 0x2f0402c4013899a) (w 0x17b4129872d02fa 0xe2c0088353040a 0x6600086c51336 0x86c30c80c7084d)) (q (w 0xa439380191102 0x242f6838b04a6 0x1c00982051336 0x2f0436284cf099a) (w 0x1a14000818706a6 0x43400840078022 0x2626784cd10a6 0x5a400b4007800e)))) (q (q (q (w 0x23c0ac81890d3e 0x18343ca803b0d7a 0x41a9866f050a 0x3544b180150022) (w 0x2c1402885148027 0x40c12b80cb0716 0x4400083530d8a 0x27740fd84548033)) (q (w 0xe84058817f12d2 0x1e5423e80a9070e 0x220c2b382850026 0x1c33f87b30032) (w 0x221c29e87d1027a 0xcc446822b08e6 0x440008353099a 0x2784044885a8027))) (q (q (w 0x18142838c750ea2 0xe2c29c85310d8e 0x2f042398013005a 0x1b14003858d0972) (w 0xcc443853d0002 0x142a009c011099a 0x1c143858723025e 0x220c0cb802f036e)) (q (w 0x251403684730a72 0x221c29e801304a6 0xd4c5e080330d8a 0x1c2c680110002) (w 0xfd45054013899a 0x1b8c3aa854b0a86 0xe4c21188d70246 0x16345e084cf0faa))))) (q (q (q (q (w 0x45c2f982eb000e 0xd4c00980bf099a 0xa600884b90002 0x5a018c0131521) (w 0x23c0ac85330182 0x1af43cc803b0d3e 0xd4c33782850c1a 0x5426780110002)) (q (w 0x23c3cc401788b6 0x22741e881ef0fea 0x133c0008015002e 0x2c40bf8218802f) (w 0xd623e80a900f2 0x20bc3fa83d11139 0x193c24e80350f32 0x258c00b83f7098e))) (q (q (w 0x4400083530d0a 0x133408b80070cfe 0xc42678029027a 0x21c49940358026) (w 0x126c4bc80e70356 0x4f40cd80110972 0x12b424484028073 0x183442d85890792)) (q (w 0xee3378bc10852 0x131c1cd80e90351 0x541fb847d0152 0x7343cc80390076) (w 0x23e42b3866f050a 0x3e444e837506de 0xd43db811d107e 0xa409e8031099e)))) (q (q (q (w 0x12e408b86c5017e 0x19fc008800106a6 0xa600984cd000e 0x7f42a58127190d) (w 0x17cc1c9842311ae 0x220445087d50d8a 0xd4c12982eb1782 0xa426780110002)) (q (w 0x2c52018c4cd0026 0x2c1f88bcb0912 0xe2c0be87270dbe 0x114c0df400b81e6) (w 0xd4c5e08a6f06fa 0x220201ac0110002 0x2c01a4039899e 0x4e42f981c90136))) (q (q (w 0x2f0445086c50d26 0xe40cd858d0972 0x4c01482530062 0x41a98007099a) (w 0x1e00484cf0022 0x44266803313ad 0x198c0b8807a8013 0x2da406b804b01da)) (q (w 0x50c3418bc102f2 0x12e4003832b0bde 0x1a14000818706a6 0x141400d400b8022) (w 0x3e403f810f1396 0xa143cc800b0f6e 0x152c2a180c7113a 0x227c09586191486)))))) (q (q (q (q (q (w 0xcac2f786831782 0x45c0008353000e 0x2e25c8011114e 0x1d9c0e680430b59) (w 0x115c00b82a907ee 0x1e643e282e3011a 0x159c33782850c1e 0x4400083530d06)) (q (w 0x4e00381430132 0x1cc07684e900e9 0x400980b7015e 0x229c0038143022e) (w 0x162448e89788027 0x41a983e1002a 0x40200ac66f0022 0x264431f84f3014a))) (q (q (w 0x24415481cd062e 0x43c1448bc10852 0x44000835301f2 0x1af432e84c6802f) (w 0x5c00a83f7051e 0x183c3cc82e3001e 0x22742b3866f050a 0x4c3db80f9015e)) (q (w 0x133408b800b0132 0x50c34188a70faa 0x24003832b0bde 0x4400083530972) (w 0x69c04b400b899e 0x1394266886f012a 0x1c005839f0286 0x1cc1658798801f)))) (q (q (q (w 0x227c05c84e902c2 0x9c0078117012a 0xd4c00584cf099a 0x1c34180110002) (w 0x22040a280688017 0x45e084cd0faa 0x12e4003832b0bde 0x2626780090016)) (q (w 0x4435186850055 0x2c0038009099e 0x1e00880010ba6 0x443e9804f0fc1) (w 0x24ec05a4009800e 0x143cb83a10236 0x4442918361089a 0x11cc338809d0032))) (q (q (w 0x128429a889b0456 0x1c072853d0012 0x16008800106a6 0x2adc037823b16f5) (w 0x31d44f0801b0866 0x14c436388590a0e 0x14016838b0a72 0x2f04362853508e6)) (q (w 0x4400380e50002 0x4400380c90a7a 0xba002c0070046 0x1cb4384812d036e) (w 0x41a98bc10e56 0x22a005c9450022 0x44000835300ce 0x22440cb800a801f))))) (q (q (q (q (w 0x3c036853908e6 0x12845e086c5128a 0x44000835304a6 0x14d4003853d112a) (w 0x1600280070046 0x1c0b9853510a1 0x42002c4d3000a 0x14003800b97fe)) (q (w 0x1c0028037001f 0x186401f40138022 0x7c44381c502ee 0x874007854f0026) (w 0x440008bc1000a 0x5840b64005800e 0x446181af0142 0x24437813b073e))) (q (q (w 0x1a14417853d0f2e 0x41a9889b0ce2 0x3e00280070022 0x14f4004839f12e5) (w 0x41a9800f06c2 0x5cc44d80050022 0x33c003887f000e 0x12840054009800e)) (q (w 0x128401b80070012 0x2600380110012 0x1b4429e8b7d0fa5 0x14008868502e6) (w 0x4d400380090d46 0x5cc29a8009800e 0x94003c4d3000e 0x2e00880090006)))) (q (q (w 0x56c52280bb1605 0x73407685f9003a 0x31941b8865105fe 0x841a28c0d0116) (w 0x4ec1cf80dd0d02 0x1a8c02b81f5110a 0xc00388870016 0xd4c5e080050012)) (q (w 0x442e980110002 0xd0002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u111 := (R u47 Z2382 47)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,(R Z1814 u100 100),(R u56 Z2767 56)⟩,⟨⟨(R u76 Z181 76),Z4115,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1068 85),(R (R Z2062 u100 100) u120 120),(R u121 Z3040 121)⟩,⟨(R u76 Z486 76),(R u121 Z1280 121),Z2345,Z3447⟩,⟨Z683,(R Z1523 u32 32),Z2588,Z3866⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z972,(R u101 Z1896 101),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z331,Z4135,Z331,Z331⟩,(R u85 Z1106 85),Z2117,(R Z3155 u127 127)⟩,⟨Z512,(R (R Z1335 u92 92) u94 94),Z2372,Z3506⟩,⟨Z761,(R u96 Z1587 96),Z2639,Z3915⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1011 u148 148),(R u101 Z1938 101),(R u57 Z2926 57)⟩,⟨⟨Z398,Z4165,Z398,Z398⟩,(R u85 Z1157 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u63 (R u47 Z3225 47) 63)⟩,⟨(R u76 Z547 76),(R Z1388 u92 92),(R u47 Z2395 47),Z3604⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),Z2656,Z3958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4081,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1040 u92 92),(R Z2009 u111 111),(R u121 Z2942 121)⟩,⟨(R u65 Z440 65),(R u96 Z1219 96),(R u47 (R u37 Z2290 37) 47),Z3326⟩,⟨(R Z644 u5 5),(R Z1470 u157 157),Z2488,Z3670⟩,⟨Z920,(R Z1760 u100 100),(R (R Z2694 u100 100) u120 120),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4004,(R u1 Z10 1),(R u1 Z10 1)⟩,Z953,(R u36 Z1831 36),Z2771⟩,⟨⟨Z284,Z4119,Z284,Z284⟩,Z1076,(R u57 Z2070 57),(R u108 Z3090 108)⟩,⟨Z492,Z1294,Z2349,Z3473⟩,⟨Z690,Z1565,Z2592,Z3898⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4026,(R u1 Z39 1),(R u1 Z39 1)⟩,Z983,Z1905,(R (R Z2854 u120 120) u127 127)⟩,⟨⟨Z335,Z4141,Z335,Z335⟩,(R Z1128 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z530,(R (R Z1340 u92 92) u94 94),Z2377,Z3522⟩,⟨(R (R Z772 u80 80) u111 111),(R u96 Z1641 96),Z2644,Z3942⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4047,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1015 u148 148),Z1958,(R u121 Z2930 121)⟩,⟨(R Z404 u80 80),(R u85 Z1167 85),(R u108 Z2250 108),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z554,(R Z1392 u92 92),(R u63 (R u47 Z2401 47) 63),Z3632⟩,⟨(R u85 (R u65 Z873 65) 85),Z1712,(R u56 Z2660 56),Z3963⟩⟩,⟨⟨⟨Z139,Z4085,Z139,Z139⟩,(R u21 Z1046 21),(R u56 Z2019 56),(R u121 Z2973 121)⟩,⟨(R u65 Z450 65),Z1235,Z2329,Z3372⟩,⟨Z650,(R u85 Z1490 85),Z2537,Z3749⟩,⟨Z924,(R u36 Z1771 36),(R u37 (R u21 Z2710 21) 37),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,Z957,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2799⟩,⟨⟨Z289,Z4125,Z289,Z289⟩,(R u21 Z1080 21),(R u57 Z2083 57),Z3105⟩,⟨(R u76 Z498 76),Z1305,Z2358,Z3491⟩,⟨Z715,(R u63 Z1571 63),Z2610,Z3902⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4031,(R u65 Z62 65),(R u65 Z62 65)⟩,Z990,(R u37 Z1910 37),(R u56 Z2869 56)⟩,⟨⟨(R Z348 u69 69),Z4146,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1133 21),(R u108 Z2147 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z534 u12 12),(R (R Z1363 u59 59) u155 155),(R u63 (R u47 Z2385 47) 63),Z3546⟩,⟨Z781,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u56 Z2648 56),Z3948⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R u37 Z1970 37),(R u121 Z2934 121)⟩,⟨(R u1 Z414 1),(R u85 Z1171 85),(R u108 (R u76 Z2259 76) 108),(R (R Z3311 u120 120) u127 127)⟩,⟨Z558,Z1403,(R u47 Z2437 47),Z3645⟩,⟨Z896,(R u36 Z1726 36),(R u56 (R u36 Z2664 36) 56),Z3970⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4092,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1057 21),(R u56 Z2027 56),(R u121 Z2978 121)⟩,⟨Z466,(R u57 Z1248 57),Z2335,Z3420⟩,⟨Z660,Z1507,Z2551,Z3767⟩,⟨Z928,Z1782,(R u101 (R u85 Z2736 85) 101),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,Z968,(R u101 Z1891 101),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R Z295 u69 69),Z4130,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1086 21),(R u121 Z2100 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z502,(R (R Z1313 u58 58) u154 154),Z2367,Z3500⟩,⟨(R (R Z723 u80 80) u94 94),(R u96 Z1580 96),(R (R Z2619 u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4037,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1000,(R Z1931 u166 166),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z370,Z4156,Z370,Z370⟩,(R u21 Z1143 21),Z2170,(R Z3207 u94 94)⟩,⟨(R u76 Z543 76),(R (R Z1367 u59 59) u155 155),(R u63 (R u47 Z2390 47) 63),Z3582⟩,⟨(R (R Z802 u12 12) u32 32),(R u37 (R u1 Z1666 1) 37),(R u56 Z2652 56),Z3953⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1034,(R u101 Z1988 101),(R u121 Z2938 121)⟩,⟨(R u1 Z421 1),(R u56 Z1201 56),(R u108 (R Z2270 u100 100) 108),Z3321⟩,⟨(R u108 (R u76 Z606 76) 108),(R u21 Z1449 21),(R u108 Z2472 108),Z3663⟩,⟨Z901,Z1732,Z2675,Z3974⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4098,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1062 85),(R u56 Z2031 56),(R u121 Z2982 121)⟩,⟨Z478,(R u121 Z1268 121),Z2341,Z3427⟩,⟨Z671,Z1519,(R (R Z2565 u58 58) u178 178),Z3816⟩,⟨Z934,Z1809,Z2753,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4001,(R u1 Z5 1),(R u1 Z5 1)⟩,Z944,(R u36 Z1819 36),(R u56 Z2768 56)⟩,⟨⟨(R u76 Z184 76),Z4116,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1069 85),(R (R Z2063 u100 100) u120 120),(R u121 Z3041 121)⟩,⟨(R u76 Z488 76),Z1282,Z2346,Z3469⟩,⟨Z685,(R Z1524 u32 32),Z2589,Z3868⟩⟩,⟨⟨⟨Z35,Z4023,Z35,Z35⟩,Z980,(R u101 Z1898 101),(R u63 Z2823 63)⟩,⟨⟨Z332,Z4136,Z332,Z332⟩,(R u85 Z1108 85),Z2122,Z3158⟩,⟨Z524,(R (R Z1336 u92 92) u94 94),Z2374,Z3517⟩,⟨Z762,Z1591,Z2641,Z3916⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1012 u148 148),(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨(R Z400 u80 80),(R u85 Z1158 85),(R u108 Z2198 108),(R u63 Z3226 63)⟩,⟨(R u76 Z548 76),(R Z1389 u92 92),(R u63 (R u47 Z2398 47) 63),Z3610⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R u36 Z2657 36),Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4082,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1041 u92 92),Z2011,(R u121 Z2943 121)⟩,⟨(R u65 Z441 65),(R u96 Z1222 96),(R u101 Z2311 101),Z3327⟩,⟨Z645,(R u85 Z1484 85),(R u57 Z2490 57),Z3703⟩,⟨Z921,(R Z1761 u100 100),(R (R Z2698 u100 100) u120 120),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,Z954,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2778⟩,⟨⟨Z285,Z4121,Z285,Z285⟩,(R u21 Z1077 21),(R u57 Z2074 57),(R u108 Z3092 108)⟩,⟨Z495,Z1296,Z2351,Z3475⟩,⟨(R Z692 u142 142),(R u63 Z1566 63),Z2593,Z3899⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4027,(R u1 Z43 1),(R u1 Z43 1)⟩,Z985,(R u37 Z1906 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z343,Z4142,Z343,Z343⟩,Z1129,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z531,Z1341,Z2378,Z3524⟩,⟨(R (R Z773 u80 80) u111 111),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z2645,Z3943⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1016,(R u37 Z1959 37),(R u121 Z2931 121)⟩,⟨(R Z405 u80 80),(R u85 Z1168 85),(R u108 Z2252 108),(R u96 Z3303 96)⟩,⟨Z555,Z1393,(R u63 (R u47 Z2402 47) 63),Z3635⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1723 36),(R u36 Z2661 36),Z3964⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,(R u21 Z1050 21),(R u36 Z2022 36),(R u121 Z2974 121)⟩,⟨Z455,(R u57 Z1239 57),Z2330,Z3412⟩,⟨Z654,(R u85 Z1493 85),Z2541,Z3752⟩,⟨Z925,(R u36 Z1773 36),(R u37 (R u21 Z2716 21) 37),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,Z959,(R u37 (R Z1888 u5 5) 37),(R Z2802 u120 120)⟩,⟨⟨Z290,Z4126,Z290,Z290⟩,(R u21 Z1081 21),Z2086,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u76 Z499 76),(R (R Z1310 u58 58) u154 154),Z2359,Z3493⟩,⟨(R (R Z718 u80 80) u94 94),(R u63 Z1572 63),(R (R Z2615 u59 59) u179 179),Z3905⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,Z991,(R u37 Z1911 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R Z349 u69 69),Z4149,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1140 21),(R u108 Z2154 108),Z3198⟩,⟨(R u76 Z539 76),(R (R Z1364 u59 59) u155 155),(R u47 Z2387 47),Z3551⟩,⟨Z786,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2649,Z3950⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u47 (R u37 Z1972 37) 47),(R u121 Z2935 121)⟩,⟨(R u1 Z415 1),Z1182,(R u108 (R u76 Z2262 76) 108),Z3317⟩,⟨Z564,Z1409,(R u47 Z2439 47),Z3649⟩,⟨Z897,(R u36 Z1727 36),(R u56 Z2665 56),Z3971⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4093,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 (R u36 Z2028 36) 56),(R u121 Z2979 121)⟩,⟨Z469,(R u57 Z1251 57),Z2336,Z3422⟩,⟨(R Z666 u69 69),Z1510,Z2560,Z3769⟩,⟨Z929,Z1785,(R u101 (R u85 Z2742 85) 101),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4017,(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,(R u101 Z1892 101),(R u56 Z2812 56)⟩,⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1102 u150 150),(R u121 Z2102 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z503,(R (R Z1314 u58 58) u154 154),Z2369,Z3501⟩,⟨Z724,(R u96 Z1582 96),Z2629,Z3910⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1001,(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨⟨(R Z375 u136 136),Z4157,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1144 21),(R u47 Z2183 47),(R Z3208 u94 94)⟩,⟨(R u76 Z544 76),Z1381,(R u47 Z2391 47),Z3598⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),(R u56 (R u36 Z2653 36) 56),Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1036 u92 92),(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨(R Z429 u137 137),(R Z1203 u32 32),Z2276,Z3322⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u21 Z1452 21),(R u108 Z2473 108),Z3665⟩,⟨Z903,Z1737,Z2677,Z3975⟩⟩,⟨⟨⟨Z173,Z4099,Z173,Z173⟩,(R u85 Z1064 85),Z2046,(R u121 Z3027 121)⟩,⟨Z479,(R u121 Z1271 121),Z2342,Z3428⟩,⟨Z672,Z1520,(R (R Z2567 u58 58) u178 178),Z3817⟩,⟨Z936,Z1810,(R u56 Z2764 56),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R u1 Z6 1),(R u1 Z6 1)⟩,Z945,(R u36 Z1822 36),(R u56 Z2769 56)⟩,⟨⟨(R Z190 u100 100),Z4117,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1073 85),Z2064,Z3052⟩,⟨(R u76 Z489 76),Z1288,Z2347,Z3470⟩,⟨Z687,(R Z1526 u32 32),Z2590,Z3896⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,Z981,(R u101 Z1901 101),(R u63 Z2824 63)⟩,⟨⟨Z333,Z4138,Z333,Z333⟩,(R u85 Z1109 85),Z2124,Z3168⟩,⟨Z528,(R (R Z1337 u92 92) u94 94),Z2375,Z3519⟩,⟨Z764,Z1596,Z2642,Z3940⟩⟩,⟨⟨⟨Z87,Z4044,Z87,Z87⟩,(R Z1013 u148 148),(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨(R Z401 u80 80),(R u85 Z1159 85),(R u108 Z2205 108),(R u63 (R u47 Z3227 47) 63)⟩,⟨Z550,(R Z1390 u92 92),(R u63 (R u47 Z2399 47) 63),Z3611⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),(R u56 Z2658 56),Z3961⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),(R u36 Z2016 36),(R u121 Z2944 121)⟩,⟨(R u65 Z443 65),(R u96 Z1225 96),(R u101 Z2320 101),Z3328⟩,⟨Z647,(R u85 Z1487 85),Z2511,Z3742⟩,⟨Z922,Z1765,(R (R Z2699 u100 100) u120 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z955,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2796⟩,⟨⟨Z287,Z4122,Z287,Z287⟩,(R u21 Z1078 21),(R u57 Z2076 57),(R u108 Z3095 108)⟩,⟨(R u76 Z496 76),Z1299,Z2353,Z3488⟩,⟨(R Z696 u142 142),(R u63 Z1569 63),Z2594,Z3900⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4028,(R u1 Z44 1),(R u1 Z44 1)⟩,Z988,(R u37 Z1907 37),(R u56 Z2862 56)⟩,⟨⟨Z344,Z4143,Z344,Z344⟩,(R u21 Z1130 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z532,Z1355,Z2381,Z3525⟩,⟨(R (R Z774 u80 80) u111 111),(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2646,Z3944⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1021,(R u47 (R u37 Z1960 37) 47),(R u121 Z2932 121)⟩,⟨Z406,(R u85 Z1169 85),(R u108 (R u76 Z2253 76) 108),(R u96 Z3306 96)⟩,⟨Z556,Z1396,(R u47 Z2404 47),Z3641⟩,⟨Z883,(R u36 Z1724 36),Z2662,Z3965⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4088,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1052 21),(R u56 (R u36 Z2023 36) 56),(R u121 Z2976 121)⟩,⟨Z459,(R u57 Z1242 57),Z2332,Z3415⟩,⟨Z656,(R Z1496 u94 94),Z2547,Z3756⟩,⟨Z926,(R u36 Z1774 36),(R u37 (R u21 Z2719 21) 37),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,Z962,(R u101 Z1889 101),(R Z2803 u120 120)⟩,⟨⟨Z291,Z4127,Z291,Z291⟩,(R u21 Z1083 21),(R u121 Z2093 121),(R u57 Z3111 57)⟩,⟨(R u76 Z500 76),(R (R Z1311 u58 58) u154 154),Z2361,Z3495⟩,⟨(R (R Z720 u80 80) u94 94),(R u63 Z1573 63),(R (R Z2616 u59 59) u179 179),Z3907⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,Z992,(R u37 Z1913 37),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R Z352 u69 69),Z4151,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1141 21),(R u108 Z2156 108),Z3205⟩,⟨(R u76 Z541 76),(R (R Z1365 u59 59) u155 155),(R u63 (R u47 Z2388 47) 63),Z3559⟩,⟨Z792,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u36 Z2650 36),Z3951⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4057,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1028,(R u101 Z1985 101),(R u121 Z2936 121)⟩,⟨(R u1 Z417 1),(R u56 Z1189 56),(R u108 (R u76 Z2265 76) 108),Z3318⟩,⟨(R u108 (R u76 Z595 76) 108),(R (R Z1417 u12 12) u32 32),(R u47 Z2444 47),Z3651⟩,⟨Z898,(R u36 Z1728 36),(R u56 (R u36 Z2666 36) 56),Z3972⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4094,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1060 85),(R u36 Z2029 36),(R u121 Z2980 121)⟩,⟨Z476,Z1256,Z2339,Z3424⟩,⟨(R Z669 u69 69),Z1517,(R (R Z2562 u58 58) u178 178),Z3773⟩,⟨Z930,Z1791,(R u101 (R u85 Z2745 85) 101),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u101 Z1894 101),(R u56 Z2813 56)⟩,⟨⟨(R Z297 u69 69),Z4133,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1103 85),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨Z504,Z1322,Z2370,Z3503⟩,⟨(R u47 Z731 47),(R u96 Z1584 96),Z2630,Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1006,(R u101 Z1935 101),(R u57 Z2924 57)⟩,⟨⟨Z385,Z4158,Z385,Z385⟩,(R Z1154 u151 151),Z2185,(R Z3209 u94 94)⟩,⟨(R u76 Z545 76),Z1384,(R u63 (R u47 Z2392 47) 63),Z3601⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),(R u56 Z2654 56),Z3955⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1037 u92 92),(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨(R u65 Z434 65),(R u96 Z1213 96),(R u47 (R u37 Z2278 37) 47),Z3323⟩,⟨Z618,(R u21 Z1456 21),(R u108 Z2478 108),Z3666⟩,⟨Z906,Z1757,Z2682,Z3976⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4100,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1065 85),Z2052,(R u121 Z3029 121)⟩,⟨(R Z480 u12 12),(R u121 Z1274 121),Z2343,Z3430⟩,⟨Z678,(R Z1521 u32 32),Z2580,Z3823⟩,⟨Z941,Z1811,(R u56 Z2765 56),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4003,(R u1 Z9 1),(R u1 Z9 1)⟩,Z946,(R u36 Z1825 36),Z2770⟩,⟨⟨(R Z270 u5 5),Z4118,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2067 57),(R u108 Z3084 108)⟩,⟨Z491,Z1293,Z2348,Z3471⟩,⟨Z688,Z1553,Z2591,Z3897⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4025,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,(R u101 (R Z1904 u69 69) 101),Z2851⟩,⟨⟨Z334,Z4139,Z334,Z334⟩,(R u85 Z1112 85),Z2135,Z3178⟩,⟨Z529,(R Z1338 u92 92),Z2376,Z3521⟩,⟨(R Z771 u80 80),(R Z1605 u127 127),Z2643,Z3941⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,(R Z1014 u148 148),(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z403 u80 80),(R u85 Z1166 85),(R Z2222 u111 111),(R u63 (R u47 Z3231 47) 63)⟩,⟨Z551,(R Z1391 u92 92),(R u47 Z2400 47),Z3613⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),(R u56 (R u36 Z2659 36) 56),Z3962⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1045 21),(R u56 (R u36 Z2017 36) 56),(R u121 Z2945 121)⟩,⟨(R u65 Z449 65),(R Z1231 u120 120),(R Z2325 u111 111),Z3352⟩,⟨Z648,(R u85 Z1488 85),(R u121 Z2516 121),Z3746⟩,⟨Z923,(R u36 Z1770 36),Z2700,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2797⟩,⟨⟨Z288,Z4124,Z288,Z288⟩,(R u21 Z1079 21),(R u57 Z2080 57),(R Z3100 u92 92)⟩,⟨(R u76 Z497 76),Z1300,Z2354,Z3489⟩,⟨Z702,Z1570,Z2607,Z3901⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4029,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,(R u37 Z1908 37),(R u56 Z2863 56)⟩,⟨⟨Z346,Z4145,Z346,Z346⟩,(R u21 Z1131 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z533 u12 12),Z1358,(R u47 Z2383 47),Z3545⟩,⟨(R (R Z775 u80 80) u111 111),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z2647,Z3945⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4054,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1022,(R u47 (R u37 Z1969 37) 47),(R u121 Z2933 121)⟩,⟨(R u1 Z408 1),(R u85 Z1170 85),(R u108 (R u76 Z2256 76) 108),(R u96 Z3309 96)⟩,⟨Z557,Z1398,Z2435,Z3644⟩,⟨Z894,(R u36 Z1725 36),(R u36 Z2663 36),Z3968⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4090,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1053 21),(R u56 Z2025 56),(R u121 Z2977 121)⟩,⟨Z465,(R u57 Z1245 57),Z2333,Z3417⟩,⟨Z657,Z1506,Z2548,Z3765⟩,⟨Z927,(R u36 Z1775 36),(R u37 (R u21 Z2720 21) 37),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u101 Z1890 101),Z2806⟩,⟨⟨Z293,Z4128,Z293,Z293⟩,(R u21 Z1085 21),(R u121 Z2096 121),(R u57 Z3112 57)⟩,⟨(R u76 Z501 76),(R (R Z1312 u58 58) u154 154),Z2365,Z3496⟩,⟨(R (R Z721 u80 80) u94 94),(R Z1574 u32 32),(R (R Z2618 u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,Z995,(R u37 Z1914 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,(R u21 Z1142 21),Z2168,(R Z3206 u94 94)⟩,⟨(R u76 Z542 76),(R (R Z1366 u59 59) u155 155),(R u47 Z2389 47),Z3560⟩,⟨(R (R Z798 u12 12) u32 32),Z1659,Z2651,Z3952⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4058,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1031,(R u101 Z1987 101),(R u121 Z2937 121)⟩,⟨(R u1 Z420 1),(R u56 Z1195 56),(R u108 (R u76 Z2268 76) 108),Z3319⟩,⟨(R u108 (R u76 Z600 76) 108),Z1447,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3661⟩,⟨Z899,Z1729,(R u36 Z2667 36),Z3973⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4097,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1061 85),(R u56 (R u36 Z2030 36) 56),(R u121 Z2981 121)⟩,⟨Z477,(R u121 Z1265 121),Z2340,Z3425⟩,⟨(R Z670 u69 69),Z1518,(R (R Z2563 u58 58) u178 178),Z3774⟩,⟨Z932,Z1808,(R u101 (R u85 Z2746 85) 101),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,Z971,(R u101 Z1895 101),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨(R Z298 u69 69),Z4134,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1105 85),Z2112,(R u121 Z3138 121)⟩,⟨Z510,Z1334,Z2371,Z3505⟩,⟨(R u47 Z734 47),(R u96 Z1585 96),Z2636,Z3913⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1007,(R u101 Z1937 101),(R u57 Z2925 57)⟩,⟨⟨Z391,Z4159,Z391,Z391⟩,(R u85 Z1156 85),(R u47 Z2188 47),(R Z3210 u94 94)⟩,⟨(R u76 Z546 76),Z1385,(R u63 (R u47 Z2394 47) 63),Z3602⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),(R u36 Z2655 36),Z3956⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u92 92),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨(R u65 Z437 65),(R u96 Z1216 96),(R u47 (R u37 Z2287 37) 47),Z3325⟩,⟨(R Z640 u5 5),(R u21 Z1462 21),(R (R Z2485 u80 80) u111 111),Z3668⟩,⟨Z908,Z1758,Z2688,Z3978⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4114,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1066 85),(R (R Z2058 u100 100) u120 120),(R u121 Z3039 121)⟩,⟨(R Z481 u12 12),(R u121 Z1277 121),Z2344,Z3446⟩,⟨Z681,(R Z1522 u32 32),Z2586,Z3854⟩,⟨Z942,(R Z1813 u100 100),(R u56 Z2766 56),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
