import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s2533235 : Store4 := (node (node (node (node (node (lf 57349) (lf 11658900736126696767532) (lf 508967238280806448) (lf 17046683732)) (node (lf 7674638256168252850312) (lf 1695939) (lf 3244321) (lf 7674638256168252850312)) (node (lf 10805780625) (lf 14899929286) (lf 3318163) (lf 10805780625)) (node (lf 4228259887) (lf 53332488618016) (lf 11274813480) (lf 4228259887))) (node (node (lf 2483101701) (lf 35738356260897) (lf 68727732019293) (lf 15435915366)) (node (lf 10268876947) (lf 1695823) (lf 3244331) (lf 10268876947)) (node (lf 10773096719422698307588) (lf 1810525) (lf 3187075) (lf 10773096719422698307588)) (node (lf 62125695688745) (lf 495453140528414758) (lf 688180) (lf 62125695688745))) (node (node (lf 11208351879) (lf 1679557) (lf 140754603065534) (lf 1015928)) (node (lf 828750302635262088) (lf 62128917192781) (lf 3309887) (lf 828750302635262088)) (node (lf 26940786647049) (lf 69825498701915) (lf 10939990040) (lf 26940786647049)) (node (lf 3557187603) (lf 15638257833) (lf 876608) (lf 3557187603))) (node (node (lf 92919001325701) (lf 1044953874766020804) (lf 3350935) (lf 92919001325701)) (node (lf 14966841505) (lf 5839151123) (lf 3195211) (lf 14966841505)) (node (lf 1417261) (lf 17114603743) (lf 426019) (lf 1417261)) (node (lf 12416516248) (lf 1957999) (lf 917571) (lf 12416516248)))) (node (node (node (lf 548871) (lf 69823350956079) (lf 1007699) (lf 15772336214)) (node (lf 3422740499) (lf 1925339) (lf 3195173) (lf 3422740499)) (node (lf 15100813465) (lf 15101272217) (lf 3309923) (lf 15100813465)) (node (lf 4228243471) (lf 9445746397716005191840) (lf 117659019165736) (lf 4228243471))) (node (node (lf 2483200005) (lf 35738289143840) (lf 68727664902204) (lf 139653412798566)) (node (lf 1252013892092182534) (lf 6375989319) (lf 3211569) (lf 1252013892092182534)) (node (lf 1368103) (lf 53332555767885) (lf 83572547584016) (lf 1368103)) (node (lf 26941055115281) (lf 131407143297191) (lf 876596) (lf 26941055115281))) (node (node (lf 22541129293831) (lf 56630687948871) (lf 2105598) (lf 22541129293831)) (node (lf 972878685320454280) (lf 15101206735) (lf 3195205) (lf 972878685320454280)) (node (lf 468400752277356552) (lf 69825364451415) (lf 10201096216) (lf 468400752277356552)) (node (lf 29140480991253) (lf 909419) (lf 1015872) (lf 29140480991253))) (node (node (lf 11342585993) (lf 1044953874766020744) (lf 3293449) (lf 11342585993)) (node (lf 999903581619568782) (lf 46734747664404) (lf 3342667) (lf 999903581619568782)) (node (lf 4094009381) (lf 14967038159) (lf 548899) (lf 4094009381)) (node (lf 4228341811) (lf 69826438291535) (lf 1015875) (lf 4228341811)))) (node (node (node (lf 1597573) (lf 1432213954964701230) (lf 679987) (lf 139652339056726)) (node (lf 29138736029715) (lf 7315529805) (lf 3326245) (lf 29138736029715)) (node (lf 417827) (lf 6241869907) (lf 3244397) (lf 417827)) (node (lf 12819226791) (lf 13060772241828601151522) (lf 15771959336) (lf 12819226791))) (node (node (lf 7231862348606289805445) (lf 565315) (lf 2089087) (lf 1925240)) (node (lf 13745439023113) (lf 14027448519) (lf 3178813) (lf 13745439023113)) (node (lf 10847144904496058220550) (lf 12839366271999406669900) (lf 9664225296) (lf 10847144904496058220550)) (node (lf 62126769446953) (lf 130857387475110) (lf 1015860) (lf 62126769446953))) (node (node (lf 9739988966106397196292) (lf 14430101703) (lf 3195139) (lf 9739988966106397196292)) (node (lf 1269907) (lf 14027432081) (lf 3342661) (lf 1269907)) (node (lf 8560118009301034123400) (lf 123710025195735) (lf 123155503644696) (lf 8560118009301034123400)) (node (lf 29140413874196) (lf 1958123) (lf 14362001475) (lf 29140413874196))) (node (node (lf 13758505101) (lf 745549) (lf 3293461) (lf 13758505101)) (node (lf 53328528744465) (lf 51682885648454) (lf 3244381) (lf 53328528744465)) (node (lf 12685025453) (lf 53332690051153) (lf 15033720928) (lf 12685025453)) (node (lf 1548349) (lf 140203773452463) (lf 14362001492) (lf 1548349)))) (node (node (node (lf 1597587) (lf 1564847) (lf 8389615675) (lf 15033303136)) (node (lf 46730922074117) (lf 14832771277) (lf 3309863) (lf 46730922074117)) (node (lf 1351717) (lf 4501428942933745877018) (lf 3244399) (lf 1351717)) (node (lf 16040452239) (lf 61029808365639) (lf 139649252048936) (lf 16040452239))) (node (node (lf 4764803079) (lf 1630403) (lf 69827176546366) (lf 17047576702)) (node (lf 17593863946248) (lf 16040714383) (lf 3162431) (lf 17593863946248)) (node (lf 15503581351) (lf 15101305037) (lf 9664593936) (lf 15503581351)) (node (lf 97318524493969) (lf 66527500754985) (lf 688192) (lf 97318524493969))) (node (node (lf 92919001325703) (lf 15503777927) (lf 3260675) (lf 92919001325703)) (node (lf 846764701211852940) (lf 5839167571) (lf 3260743) (lf 846764701211852940)) (node (lf 876591) (lf 140202833862871) (lf 10201530392) (lf 876591)) (node (lf 1556664) (lf 13429734148749316948012) (lf 15435874371) (lf 1556664))) (node (node (lf 13892722831) (lf 745539) (lf 3293463) (lf 13892722831)) (node (lf 1297089473536073744) (lf 122060287959238) (lf 3211615) (lf 1297089473536073744)) (node (lf 15906349229) (lf 53332622934096) (lf 1015843) (lf 15906349229)) (node (lf 35738221977645) (lf 62129856946257) (lf 1925204) (lf 35738221977645))))) (node (node (node (node (lf 155653) (lf 12685099180) (lf 508967238012370992) (lf 123159664394326)) (node (lf 7674638256168252833928) (lf 1794255) (lf 3293473) (lf 7674638256168252833928)) (node (lf 15100813465) (lf 15101272279) (lf 3342687) (lf 15100813465)) (node (lf 7449485359) (lf 141302345474265) (lf 11274838056) (lf 7449485359))) (node (node (lf 4630585349) (lf 35738356162593) (lf 68727731888189) (lf 15772467302)) (node (lf 10268876933) (lf 5436465223) (lf 3260715) (lf 10268876933)) (node (lf 10773132750418740527108) (lf 53332555817045) (lf 3219847) (lf 10773132750418740527108)) (node (lf 62126769446959) (lf 468430992672604198) (lf 14362001460) (lf 62126769446959))) (node (node (lf 13356032135) (lf 13758931077) (lf 140754602934462) (lf 17046683768)) (node (lf 972865490711117960) (lf 53331750395921) (lf 3326271) (lf 972865490711117960)) (node (lf 468400752277372964) (lf 53332690001999) (lf 92369177608216) (lf 468400752277372964)) (node (lf 11289668610479358230546) (lf 1908905) (lf 1925184) (lf 11289668610479358230546))) (node (node (lf 10268778629) (lf 972891882010476680) (lf 3178761) (lf 10268778629)) (node (lf 104464343318670) (lf 51132995510293) (lf 3244363) (lf 104464343318670)) (node (lf 3288703013) (lf 140202699612375) (lf 1335348) (lf 3288703013)) (node (lf 4228358203) (lf 69826572574823) (lf 1597552) (lf 4228358203)))) (node (node (node (lf 548883) (lf 1432179870104240174) (lf 1007667) (lf 14362214486)) (node (lf 5570224147) (lf 1053962173398220994) (lf 3227941) (lf 5570224147)) (node (lf 15100813457) (lf 123159866687640) (lf 3342691) (lf 15100813457)) (node (lf 7449600047) (lf 9445746397716005126304) (lf 123156577386536) (lf 7449600047))) (node (node (lf 4630683653) (lf 35738289045536) (lf 68727664771132) (lf 917611)) (node (lf 1252047976952643590) (lf 7449731143) (lf 3227955) (lf 1252047976952643590)) (node (lf 56628003282983) (lf 68725987057749) (lf 92368640737296) (lf 56628003282983)) (node (lf 62125695672361) (lf 130857454854342) (lf 1925172) (lf 62125695672361))) (node (node (lf 22541666164743) (lf 56630687883271) (lf 2105568) (lf 22541666164743)) (node (lf 7969822190145161560200) (lf 14027448465) (lf 3227973) (lf 7969822190145161560200)) (node (lf 101716168335497) (lf 69825364418639) (lf 13087473688) (lf 101716168335497)) (node (lf 33538661720085) (lf 876643) (lf 17046683712) (lf 33538661720085))) (node (node (lf 11342651529) (lf 1044953874766004360) (lf 3326217) (lf 11342651529)) (node (lf 122058542678158) (lf 50583239688212) (lf 3178833) (lf 122058542678158)) (node (lf 7315234853) (lf 17114587351) (lf 1335363) (lf 7315234853)) (node (lf 4501284810151336230938) (lf 69826438291503) (lf 1597564) (lf 4501284810151336230938)))) (node (node (node (lf 1335431) (lf 1564859) (lf 67076786634802) (lf 126458870415456)) (node (lf 46730922074131) (lf 6241755205) (lf 3162407) (lf 46730922074131)) (node (lf 811043) (lf 8255152219) (lf 3309933) (lf 811043)) (node (lf 11745419407) (lf 129757942939812) (lf 11275206696) (lf 11745419407))) (node (node (lf 1105927) (lf 581699) (lf 69827243532351) (lf 1015915)) (node (lf 18143619751945) (lf 14966989007) (lf 3244349) (lf 18143619751945)) (node (lf 10847144907794593103878) (lf 12839492374438441861196) (lf 9664364560) (lf 10847144907794593103878)) (node (lf 62125695639569) (lf 1908841) (lf 17046683700) (lf 62125695639569))) (node (node (lf 9740061023700435124228) (lf 15503843527) (lf 3219847) (lf 9740061023700435124228)) (node (lf 1532059) (lf 123709085556881) (lf 3162439) (lf 1532059)) (node (lf 385069) (lf 140202833862875) (lf 126454038577176) (lf 385069)) (node (lf 32988905898004) (lf 1941613) (lf 14362894422) (lf 32988905898004))) (node (node (lf 13758734477) (lf 647235) (lf 3211543) (lf 13758734477)) (node (lf 53330676293657) (lf 51682885648406) (lf 3277149) (lf 53330676293657)) (node (lf 12684992677) (lf 53332690051105) (lf 15436374118) (lf 12684992677)) (node (lf 35738222026805) (lf 140203773255855) (lf 15033172052) (lf 35738222026805)))) (node (node (node (lf 873787397950718084) (lf 17114325167) (lf 8523833435) (lf 15033368672)) (node (lf 46732801155093) (lf 15906513101) (lf 3326247) (lf 46732801155093)) (node (lf 29140078370853) (lf 14967087323) (lf 3285391) (lf 29140078370853)) (node (lf 1450033) (lf 56631493189671) (lf 524340) (lf 1450033))) (node (node (lf 2617434119) (lf 1613893) (lf 69827176415294) (lf 983152)) (node (lf 17593863929864) (lf 8781650092566125265038) (lf 3211583) (lf 17593863929864)) (node (lf 15503515783) (lf 123160135155916) (lf 9664659472) (lf 15503515783)) (node (lf 97318390276241) (lf 66528037642281) (lf 14362001472) (lf 97318390276241))) (node (node (lf 10268778631) (lf 14027366537) (lf 3293443) (lf 10268778631)) (node (lf 990879889287708812) (lf 6107603027) (lf 3293511) (lf 990879889287708812)) (node (lf 10994736881380318609442) (lf 15101321431) (lf 10201563160) (lf 10994736881380318609442)) (node (lf 1507494) (lf 13429788191944845393964) (lf 15436636262) (lf 1507494))) (node (node (lf 927837190414786694) (lf 12175328519692063703106) (lf 3326231) (lf 927837190414786694)) (node (lf 1319065) (lf 122060287959238) (lf 3244383) (lf 1319065)) (node (lf 15906218125) (lf 436900847076114464) (lf 1335420) (lf 15906218125)) (node (lf 68723839311925) (lf 62129856946225) (lf 917588) (lf 68723839311925))))) (node (node (node (node (lf 548869) (lf 1564735) (lf 508966138500743216) (lf 126458199326806)) (node (lf 1543675923) (lf 1925327) (lf 3326241) (lf 1543675923)) (node (lf 15100813457) (lf 123709622509721) (lf 3162467) (lf 15100813457)) (node (lf 4228243495) (lf 141302345441489) (lf 13087604776) (lf 4228243495))) (node (node (lf 2483134469) (lf 35738221944865) (lf 68726792364093) (lf 15435956326)) (node (lf 47830433718291) (lf 6376005711) (lf 3309867) (lf 47830433718291)) (node (lf 11611218085) (lf 68725987057755) (lf 3277179) (lf 11611218085)) (node (lf 62125695688721) (lf 495453140528185382) (lf 15033172020) (lf 62125695688721))) (node (node (lf 891803995215036551) (lf 1613957) (lf 1153061708313116862) (lf 17046683772)) (node (lf 972878685320454292) (lf 62128917192721) (lf 3350935) (lf 972878685320454292)) (node (lf 468396903785332744) (lf 69825498701911) (lf 10200973336) (lf 468396903785332744)) (node (lf 33538661834789) (lf 1925227) (lf 917568) (lf 33538661834789))) (node (node (lf 92919001391241) (lf 1044949476048404616) (lf 3211529) (lf 92919001391241)) (node (lf 122056529363086) (lf 50583239802948) (lf 3260747) (lf 122056529363086)) (node (lf 4094042157) (lf 14967070935) (lf 524323) (lf 4094042157)) (node (lf 4094124083) (lf 69826572574799) (lf 983107) (lf 4094124083)))) (node (node (node (lf 9518817198302440767492) (lf 1432213955031851066) (lf 811091) (lf 14362280022)) (node (lf 10335977619) (lf 5436448837) (lf 3260709) (lf 10335977619)) (node (lf 303139) (lf 1794139) (lf 3178861) (lf 303139)) (node (lf 4058562945784431820814) (lf 9445746397715736690848) (lf 126455112319016) (lf 4058562945784431820814))) (node (node (lf 4630814725) (lf 35738154827808) (lf 563017030879117372) (lf 1925232)) (node (lf 1253401) (lf 7449862223) (lf 3277107) (lf 1253401)) (node (lf 56627600613383) (lf 68725987057741) (lf 9664102416) (lf 56627600613383)) (node (lf 62126769446957) (lf 130857454854310) (lf 917556) (lf 62126769446957))) (node (node (lf 22541666164741) (lf 12027664488512300269574) (lf 3162371) (lf 22541666164741)) (node (lf 155035032051730) (lf 123709085573265) (lf 3260741) (lf 155035032051730)) (node (lf 128105521160359) (lf 12913153249393756520526) (lf 10201235480) (lf 128105521160359)) (node (lf 32988906012708) (lf 1007723) (lf 688195) (lf 32988906012708))) (node (node (lf 9731940485) (lf 647245) (lf 3178773) (lf 9731940485)) (node (lf 1318945) (lf 1761367) (lf 3293521) (lf 1318945)) (node (lf 7315365933) (lf 17114587343) (lf 1335380) (lf 7315365933)) (node (lf 12819341499) (lf 110620845065368920025317422) (lf 17046683715) (lf 12819341499)))) (node (node (node (lf 1597575) (lf 17114325179) (lf 8523849851) (lf 15033262176)) (node (lf 46732801122323) (lf 7315497029) (lf 3211559) (lf 46732801122323)) (node (lf 1351843) (lf 6376087635) (lf 3342701) (lf 1351843)) (node (lf 12819226767) (lf 1892455) (lf 11275272232) (lf 12819226767))) (node (node (lf 1543577607) (lf 680003) (lf 69826438225983) (lf 1925244)) (node (lf 17593863946260) (lf 16040714439) (lf 3277117) (lf 17593863946260)) (node (lf 11342766215) (lf 12839492372788973043788) (lf 123154966773776) (lf 11342766215)) (node (lf 62126769446929) (lf 66528037642343) (lf 548928) (lf 62126769446929))) (node (node (lf 84122371432583) (lf 15503909063) (lf 3227907) (lf 84122371432583)) (node (lf 1794203) (lf 15101206673) (lf 3211591) (lf 1794203)) (node (lf 483373) (lf 15101321435) (lf 15771828248) (lf 483373)) (node (lf 12752191654) (lf 68727060930637) (lf 15033172035) (lf 12752191654))) (node (node (lf 9731956871) (lf 745551) (lf 3227927) (lf 9731956871)) (node (lf 53330676293649) (lf 47834259308566) (lf 3293533) (lf 53330676293649)) (node (lf 11611185293) (lf 53332689952801) (lf 1335408) (lf 11611185293)) (node (lf 68723839311931) (lf 1076488969238724782) (lf 15435874388) (lf 68723839311931)))) (node (node (node (lf 1089541) (lf 2089151) (lf 8523833403) (lf 15033401440)) (node (lf 46732801122309) (lf 15906480269) (lf 3162411) (lf 46732801122309)) (node (lf 29139809902597) (lf 14832853147) (lf 3342703) (lf 29139809902597)) (node (lf 35737416622121) (lf 61029808136231) (lf 548916) (lf 35737416622121))) (node (node (lf 4764917767) (lf 11953868503918561476612) (lf 69826371108926) (lf 1015920)) (node (lf 101715094446217) (lf 1712209) (lf 3244351) (lf 101715094446217)) (node (lf 8486285992611741450374) (lf 1826911) (lf 9664692240) (lf 8486285992611741450374)) (node (lf 97318457409704) (lf 1908967) (lf 15033172032) (lf 97318457409704))) (node (node (lf 92918464454789) (lf 14564237449) (lf 3318163) (lf 92918464454789)) (node (lf 990895282853200020) (lf 5704933395) (lf 3342663) (lf 990895282853200020)) (node (lf 1433773) (lf 140202833862863) (lf 139648178307096) (lf 1433773)) (node (lf 1556646) (lf 15906480301) (lf 876611) (lf 1556646))) (node (node (lf 2951695233922430500872) (lf 1679555) (lf 3244315) (lf 2951695233922430500872)) (node (lf 1319057) (lf 14899937495) (lf 3277151) (lf 1319057)) (node (lf 1433647) (lf 53332622934048) (lf 17046986878) (lf 1433647)) (node (lf 68723839311917) (lf 508967238281003088) (lf 983124) (lf 68723839311917))))) (node (node (node (node (lf 155655) (lf 69823350956091) (lf 1007715) (lf 14362173526)) (node (lf 3422724115) (lf 1794243) (lf 3178789) (lf 3422724115)) (node (lf 10805780625) (lf 14564384921) (lf 3228003) (lf 10805780625)) (node (lf 7449468967) (lf 8302034753247350751392) (lf 11274977320) (lf 7449468967))) (node (node (lf 4630618117) (lf 35738289143856) (lf 68727664902236) (lf 15436054630)) (node (lf 47830433718279) (lf 7449747535) (lf 3326251) (lf 47830433718279)) (node (lf 774711505958748292) (lf 68725718605909) (lf 3342715) (lf 774711505958748292)) (node (lf 35737416605737) (lf 131407277777063) (lf 15435874356) (lf 35737416605737))) (node (node (lf 1122313) (lf 1630279) (lf 140203706269886) (lf 1122313)) (node (lf 972878684850651272) (lf 12396644407632502292496) (lf 3178821) (lf 972878684850651272)) (node (lf 468400752277372936) (lf 69825498701903) (lf 10201071640) (lf 468400752277372936)) (node (lf 33538661834773) (lf 893035) (lf 983104) (lf 33538661834773))) (node (node (lf 10268844169) (lf 1044953874094915720) (lf 3227913) (lf 10268844169)) (node (lf 122058542678170) (lf 50583239802900) (lf 3293515) (lf 122058542678170)) (node (lf 7315267629) (lf 17114587355) (lf 1335360) (lf 7315267629)) (node (lf 8254890043) (lf 69826572574767) (lf 1597560) (lf 8254890043)))) (node (node (node (lf 1335429) (lf 1432213955031851054) (lf 811059) (lf 14362312790)) (node (lf 1220629) (lf 6241787981) (lf 3309861) (lf 1220629)) (node (lf 319523) (lf 6376104027) (lf 3195245) (lf 319523)) (node (lf 11879702671) (lf 9445746396616225063072) (lf 11275165736) (lf 11879702671))) (node (node (lf 11074117765) (lf 1597507) (lf 68726725247036) (lf 983147)) (node (lf 18143619768341) (lf 6375989263) (lf 3309875) (lf 18143619768341)) (node (lf 10846892702916925472774) (lf 68725718556749) (lf 9664200720) (lf 10846892702916925472774)) (node (lf 35737416572945) (lf 127558852591782) (lf 983092) (lf 35737416572945))) (node (node (lf 22541666230281) (lf 12027736546106338197510) (lf 3187075) (lf 22541666230281)) (node (lf 155037179535378) (lf 15101206733) (lf 3293509) (lf 155037179535378)) (node (lf 8560118005452542083208) (lf 12913288357932669026382) (lf 117657945423896) (lf 8560118005452542083208)) (node (lf 32988906012692) (lf 1941739) (lf 1597524) (lf 32988906012692))) (node (node (lf 11611021453) (lf 630851) (lf 3277077) (lf 11611021453)) (node (lf 35736342700049) (lf 52232641372183) (lf 3178845) (lf 35736342700049)) (node (lf 11879686309) (lf 1843297) (lf 14362632278) (lf 11879686309)) (node (lf 12685107355) (lf 140203773452495) (lf 17047249022) (lf 12685107355)))) (node (node (node (lf 1335443) (lf 17114325179) (lf 8389615707) (lf 15772418144)) (node (lf 29138736029701) (lf 7315628109) (lf 3227943) (lf 29138736029701)) (node (lf 1368227) (lf 8255168603) (lf 3211631) (lf 1368227)) (node (lf 16040583343) (lf 61029942616135) (lf 11275305000) (lf 16040583343))) (node (node (lf 2617319431) (lf 811075) (lf 69827176546398) (lf 17046683755)) (node (lf 13745371906056) (lf 16040845519) (lf 3326269) (lf 13745371906056)) (node (lf 15503532199) (lf 15101305051) (lf 15771762704) (lf 15503532199)) (node (lf 91882494582086001678942224) (lf 62129454243881) (lf 1597504) (lf 91882494582086001678942224))) (node (node (lf 9731907719) (lf 14430036103) (lf 3252619) (lf 9731907719)) (node (lf 10403094669) (lf 1008921229322190992) (lf 3227975) (lf 10403094669)) (node (lf 483375) (lf 123710025162959) (lf 10201464856) (lf 483375)) (node (lf 12752191654) (lf 68727060930605) (lf 15033983072) (lf 12752191654))) (node (node (lf 11745239183) (lf 876623) (lf 3277079) (lf 11745239183)) (node (lf 1297089471455625232) (lf 51682885550102) (lf 3342685) (lf 1297089471455625232)) (node (lf 12684992653) (lf 53332555735073) (lf 1335416) (lf 12684992653)) (node (lf 68723570860085) (lf 1144045712696787118) (lf 876628) (lf 68723570860085)))) (node (node (node (lf 1409359877) (lf 35738356260913) (lf 114248139091603012690067514) (lf 139653010145376)) (node (lf 10182836929063844724740) (lf 8707854109071898083468) (lf 3195179) (lf 10182836929063844724740)) (node (lf 29140078338053) (lf 122060556427418) (lf 3252619) (lf 29140078338053)) (node (lf 26941189333009) (lf 495453140528414790) (lf 1597492) (lf 26941189333009))) (node (node (lf 4765048839) (lf 1459208065340948484) (lf 140754603065566) (lf 17046683760)) (node (lf 119309428007061) (lf 62128917192783) (lf 3277119) (lf 119309428007061)) (node (lf 1384489) (lf 53332690034775) (lf 139647641436176) (lf 1384489)) (node (lf 3959857203) (lf 15638257833) (lf 15435874368) (lf 3959857203))) (node (node (lf 9731907717) (lf 15638077577) (lf 3326211) (lf 9731907717)) (node (lf 990895282853150860) (lf 6107619411) (lf 3162443) (lf 990895282853150860)) (node (lf 1053944579064430754) (lf 15101321423) (lf 11275624488) (lf 1053944579064430754)) (node (lf 12416524441) (lf 130307833036972) (lf 1925187) (lf 12416524441))) (node (node (lf 7674566190327676371080) (lf 1925325) (lf 3178785) (lf 7674566190327676371080)) (node (lf 1843361) (lf 14497276102) (lf 3293535) (lf 1843361)) (node (lf 3288719399) (lf 53332622835744) (lf 11274715176) (lf 3288719399)) (node (lf 68723570810925) (lf 508967238281003056) (lf 1015892) (lf 68723570810925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc220fc3cd083d 0x2d2323c2490686 0x105421d46498136 0x193616c82f28c97) (w 0x193e213840905c9 0x73a328c4090875 0x66403d46538136 0x195e20882f28cab)) (q (w 0xbea32cc2d905cd 0x32232dc35704a2 0x148c270465d8206 0x19861da84028cbf) (w 0x198e18483070c05 0x762332c21d03a9 0xf0c2c04667843a 0x19ae0ef85808cd3))) (q (q (w 0x4dc1d7466d8a8e 0x19c612a83ae8cdf 0xbfa339c6670b95 0xd6c17e467584aa) (w 0x19e620484368cef 0x187a33dc3090b79 0x3ec064467d8612 0x1a0623980a88cff)) (q (w 0x392071c0fb01c5 0x117423c40e581f6 0x129428084e688bb 0x129a23cc15b04f6) (w 0x752253c15b08c2 0x3ec0614683826a 0x1a1e28f84748d0b 0x13ea344c1df0afd)))) (q (q (q (w 0x11ea23ac4750a3e 0x1a2e054847b88c2 0x15de2bb85e70035 0xbfa2f3c2d905d1) (w 0x8540af468d84ae 0x1a3e20d843a842b 0x56a348c41105d1 0x45c0ed44a5894a)) (q (w 0x1a5603380c28d27 0x73a34bc4150855 0x197c28b46998822 0x115234dc3ed04f6) (w 0x34250869d8a3e 0x3434e84e28d3f 0x114c340469d84f6 0xbc2229c00d08a2))) (q (q (w 0x118422f46a1868a 0x113c263823e88bf 0x1a8e13d84df08c3 0xdf2352c415084d) (w 0x10440e846a781e6 0x3cc11446a98136 0x7ec11646ab83f6 0x1abe07981b10d5b)) (q (w 0x10a2358c21d0881 0xb141bf46b387ae 0x115c22a800c8d6b 0x74420882e688ab) (w 0x1ade06980e688af 0x10aa35cc2d90d41 0xa5421346bb83f6 0x1a7e34f815a8d7b))))) (q (q (q (q (w 0x73a22bc09b08ad 0x7ec04d86bf8816 0x12840ad46c18d76 0xb9c20484268943) (w 0x138e271827a8d87 0x1b1617284090855 0x742363c69103a1 0x102c21d46c98136)) (q (w 0x113c226800c8d97 0x34230844c889f 0x118604d8658889b 0x82a366c32b06f9) (w 0xb6417a46cf8976 0x1b4e10e84468da3 0x2ea36ac1b10459 0x102c21546d7812e))) (q (q (w 0x34404646d9839e 0x1b6e09b8580811b 0x1b761eb81ff0851 0x197e13d865f09f1) (w 0x1ea0f7c1ef0405 0x1ac065407b8326 0x64e0d7822c8197 0xe1a101c3e7086d)) (q (w 0x10341cf46df86b6 0xf8c21b440d85ea 0x1b8e1a882f88dc3 0x76a264c5230991) (w 0xad41fb40438086 0xfa41f58478856b 0x10c0c8813c8dcb 0x10e17f81db03b2)))) (q (q (q (w 0x10a0c8c415086d 0xf8c2fa40438d26 0x117c00646e78bf6 0x1ba61ac82fa88bf) (w 0x852375c07701d5 0xd6417e42158436 0x4a410281d48437 0x1bbe1f183fe8ddb)) (q (w 0x14e60d881af0a71 0x171215dc0790575 0x105421c46f18366 0x1bd61ea86a28de7) (w 0x1bde0af82170885 0x1ea32ac2b90ca9 0xf441fa40418082 0xfd6181865a80f7))) (q (q (w 0xfda09ec1170279 0xf3c1ef43f787a2 0x45608a8126879f 0xf6a093c3d10569) (w 0xf1c1ec42b5878e 0x4c6087813087b3 0x4ca097c10f025d 0x4440e1410f821e)) (q (w 0x70e118823e8267 0x93a11fc2330499 0x8c411e424d8466 0x93e1e483ec847b) (w 0x4821c8c3cb0721 0x4340914121821a 0xf6e1e386f48247 0x321efc3c90dc9)))))) (q (q (q (q (q (w 0x114400643ed88b6 0x3622c800c88a3 0x56a22cc49d02b5 0x128c0ad445b893e) (w 0x1276255813282b7 0x4ca24fc4ad0265 0x137c13d4133895e 0x12ae270827a8947)) (q (w 0x9ea256c4e504f5 0x13a413d44af89ce 0x137e283839084f7 0xe42270c50b0721) (w 0x14141c844e58a12 0x139e292841e8723 0x12e220fc527083d 0x148424944b98a42))) (q (q (w 0x134e29084d28927 0x128a22cc52108b1 0x14841c844a38a42 0x122629184888723) (w 0x1142274c5230a1d 0x148c22d44518a46 0x12ae29184aa88b7 0x122a233c51f08cd)) (q (w 0x147c24b448b8a3e 0x132e28f84ca892f 0x127226bc51f09ad 0x147c26f449d8a3e) (w 0x123628d848c89bf 0x1362266c51b0999 0x146c00644d98a36 0x56e28d815a801b)))) (q (q (q (w 0x11a2256c51b0959 0x140423844698a02 0x120e280848288e3 0x136a267c501099d) (w 0x140427644db8a02 0x13d628084f489db 0xfb227fc50109fd 0x140425743ed8a02)) (q (w 0x130e26284c2895f 0x126a248c4c50921 0x1314235449b898a 0x12de26284b688d7) (w 0x6a242c4c50909 0x8bc00d42818502 0x8e611c801a845f 0x6a13ec27d0035))) (q (q (w 0x161400d4287850e 0x14062e7801a898b 0x6a282c5b70035 0x17bc00d45078bd6) (w 0x142e2f1801a8a13 0x6a287c5d30035 0x152c00d451b8bb6 0x14862eb801a8a3f)) (q (w 0xa2a00dc59f0035 0x4414540198032 0x5600a828a8023 0x1382117c56b045d) (w 0x44c272428b8226 0xe46089839089c3 0x1312089c11309bd 0x15b428044c58abe))))) (q (q (q (q (w 0x13962b3850489bf 0x1422280c57b0a0d 0x15d428545058afa 0x14262b7850e8a0f) (w 0x147a285c5730a35 0x15c4290450f8a82 0x6e2b1801a8a37 0x7421edc23107b5)) (q (w 0x6fc34f451f881e 0x73c08e85218382 0x642bb452383a6 0x14963188011002a) (w 0xd761a9835d0029 0x149e2d683e30b4d 0xeb22a5c1b50455 0x1a440e7456d826e))) (q (q (w 0x4ac096869e8adf 0x16161a0868e8ae7 0x167e15f82c104f5 0x16de1e383c907fd) (w 0x173e055800d08ed 0x174e25785130569 0xb922ebc08f05d1 0xd041be45db8646)) (q (w 0x55c10745e38646 0x642724157841a 0x20a106c011002a 0xca423c420f80da) (w 0x10ec1bc83e5083a 0x14122f5c585087a 0x141631c8011002a 0x17be261841d0415)))) (q (q (q (w 0xe0232dc3e3073d 0xf8c1fe468f8582 0xf3421486328d23 0xf3421346e5878e) (w 0xda61b482fa8deb 0x10e237cc4190855 0xb9237dc1810306 0x13aa37ec2350462)) (q (w 0xf1c37a44eb8946 0x1bfe0b2842e8deb 0xe8a380c1f50df1 0x26405d4703807a) (w 0xab41cf4705809a 0xec38147078552 0x13cc04983348e07 0x1c2627184ad08aa))) (q (q (w 0x1c2e1e683c9086d 0x1c36103841d0875 0x10da387c2550755 0x1c461a3837f054e) (w 0x1bfa389c2070451 0x112c22146ff82ce 0x8362e1820c8e2b 0x8e238bc41d0871)) (q (w 0xa4432747198032 0x7f434f464f851a 0x1c4e0fa87128d3f 0x1c6e0ce81a70949) (w 0x142238ec2090455 0x182400c8011002a 0x1c7e25f82108a13 0x12ba390c2db05c9))))))) (q (q (q (q (q (q (w 0x138a391c3470682 0x176a392c3470682 0x6428245db85b6 0xb0c1c045058c72) (w 0x94412b87188587 0x6400a85068e33 0x90c13547278c5a 0x1bc202fc05f05a2)) (q (w 0x1bf42e64243835e 0x1ca61b584468de3 0x8fa383c70706fd 0x133c289472b807e) (w 0x1cbe1ec872d8386 0x1c1c15382a3073d 0xbe61b182f88e0f 0xf621b1c1fb0851))) (q (q (w 0xe32398c4590a1a 0x642399c35f0592 0xc1433b473587c6 0x1ce616284048e6f) (w 0x11e239dc3e30879 0x10ec15583e7083a 0xb9a39ec2f1087a 0xf9421b473f8136)) (q (w 0x7f437f822c8e83 0xc3c18a82e68dff 0x8d404d82e8862b 0x105420947438462) (w 0x1d1e19586fc8e8b 0x94e1f782530755 0xeae11a82330d41 0x30a1f7c1b10bc1)))) (q (q (q (w 0x441174749860e 0xd84222474b8032 0x1d3e24581208e9b 0x3023a8c1010d29) (w 0x8aa032c10100ca 0xba42e64753835e 0xb3c1c34755811e 0x1d661f186f28eaf)) (q (w 0x1d2e2ef80150e95 0x1d2a3adc17b079d 0x1d121abc35106ae 0x1aca3a2c237046a) (w 0x3fc1c346b383fa 0x5e41e7475d8672 0xc7e19b831e879f 0x17523afc1b10805))) (q (q (w 0x7ec0e647618756 0x1d9619582e48ec7 0x177c2b5871905fd 0xd961b282fc8ad7) (w 0x384064456b8ad6 0x772070c2fd03b2 0x152c09e8767840a 0x16d408a80f502ba)) (q (w 0x17541c980e103be 0x95c12a85e10a62 0x99c16882cf0536 0x51a070c56b04d6) (w 0x5760ee813d8252 0x6bc07a822b040a 0x15ae39b85d48537 0x17641dc85b50536))))) (q (q (q (q (w 0x19c2c185310cea 0x1794070804700d6 0xb3c1ab82fc81c3 0x178407a854a8537) (w 0x1d2c3b3805f0a62 0xee41d1812906ca 0x8cc0ef85b50b06 0x175412a85d9046e)) (q (w 0x9ac13382b10536 0x28c063405f80c6 0x1794070806300be 0x16c046822e80bf) (w 0x1a12070c0bd00c6 0x8c411a82e9011e 0x17b2070c0e10b9a 0x8d411986a10cce))) (q (q (w 0x175402f85d101c2 0x40c3aa80c480bf 0x38411a805f0462 0x1d1c08485d480bf) (w 0x175c06240e18bd2 0x1734118823501c2 0x17343a3856a81c3 0x8740ee422f8bd2)) (q (w 0xa6e07a822c84d7 0xe1c0a485d50396 0x19c12f85390a62 0xcf407d80c3008e) (w 0xba41788321011e 0x8bc2e885cd0de2 0xecc11882350466 0x77c2c185b500be)))) (q (q (q (w 0x2a202fc0e10b3a 0x24139834f08ea 0xbd417882790016 0x2b411a82330017) (w 0x175418285d10862 0x1d1c2f440e180be 0x38607085cd045f 0x17c1d583070ba1)) (q (w 0x1752070c0e10bda 0x17e02f80e10612 0x302070c13703b5 0x3ec02f80c504ba) (w 0x8c411a82e9011e 0x1ac064405f8b9a 0x8dc119865a818b 0x97e182821a84bb))) (q (q (w 0x17b412f800b0ba1 0x175411a80ad0466 0x97e24b810e8017 0x72435984a10286) (w 0x1054104820704ba 0x6c4113800b0e8a 0x160c00485dd0ad2 0x173411882e903be)) (q (w 0x16742f481fb046a 0x50a004c05f0b6a 0x16d43b3812907de 0x1d140e481df0b06) (w 0x167411882e90bd2 0x8d611a85cd00be 0x89c0ce81a70e61 0x10540df8429046a)))))) (q (q (q (q (q (w 0x9bc2ee85690e8a 0x17a40fd81df0b06 0x2402f85b50b3a 0x262e6822f0016) (w 0x1782005c1750229 0x17942c180090776 0x137a004c05f03be 0x17e400a80110032)) (q (w 0x28405184de80bf 0x5d612486b8822b 0xe7c1d18187025d 0x8d616582ba845f) (w 0x9be04a809d08bd 0x4400a80190a1d 0x7ec15a42738aaa 0xb24167801484f3))) (q (q (w 0x7b60f6815e8563 0xaee31680110e4d 0x10aa165c521039d 0xb4229435783fe) (w 0xb8c0e781d30382 0x114e1df866e87df 0x10a414b816b0e61 0x5ac21744758856)) (q (w 0x66415c807a8a43 0x7fc29081cc80f7 0x43408887628333 0x8ec1c9410d8ac2) (w 0xae609c83ac8223 0xbca290c33d0601 0xd1421b45318cf2 0x3ec0604539882a)))) (q (q (q (w 0x158619586588a97 0x15922b4c3d90851 0xc24065410d821a 0x3022b2c1df0197) (w 0xca4347456b80d6 0x70c26684b48b6b 0xa3c19a44b58402 0x17461a286a6866b)) (q (w 0x1c4415184090d41 0x43608685788baf 0x19d22bcc0f30459 0x95422945d9860e) (w 0x2600485488bbb 0x44a270c23709c1 0x8dc1454113846e 0x8de11b83908517))) (q (q (w 0x2214ec29d0eb5 0xf1c2e943918e86 0x9e60b482788a93 0x9ea2e9c32f0c9d) (w 0x11322f2c3230652 0x294179444d821a 0x294124869c8c9f 0x196e086864d05e2)) (q (w 0x19e625584f9069d 0x1a1613d832705c9 0x1a3e086845f089a 0x1a7619786bd05c9) (w 0xb94215802b0d3d 0x27a34fc10d05ce 0x1a9e086844f08da 0x100a378c1630245))))) (q (q (q (q (w 0x1d02393c17f030e 0x59c2a447318812 0x10aa39bc3fd0806 0x5dc0f6474183fa) (w 0x39406d80dd032a 0x95437140e581ce 0x106c1a4843682ef 0x7b626e824c832b)) (q (w 0x4341a4834b08f1 0x194e0df86528dc7 0xb3616982cd0021 0x1d0e1bf828f06f9) (w 0x17aa1efc10d07bd 0x43429145eb821a 0x15ce08685728a47 0x32227c10d089d))) (q (q (w 0x434228400d821a 0x117e086845e88a3 0xfb222ac10d08a9 0x43425243ed821a) (w 0x129e08684a6894b 0x1162250c10d0941 0x43422d4459821a 0x56e086815a88b7)) (q (w 0x11e22e7c10d0b9d 0x43438d4479821a 0x1c2608687088e37 0xfba39ec10d0e79) (w 0x43416543ef821a 0x11d608684748597 0x1a5a086c10d04dd 0x132c0e1426f83f6)))) (q (q (q (w 0x28405185768e8b 0x1d2e0ef855a8e8f 0x1292387c3bd0e1d 0xefc1d6475587da) (w 0x113c231475b826e 0x123a3b4c0530ec7 0x4ba3b5c12107da 0x10f23b6c4a1092e)) (q (w 0xd1421e476f8696 0x146a273c41309ce 0x185c00c8011002a 0x1dce22f827a8ee3) (w 0x5e60bd817901bd 0x5ee25184ef0661 0x7340e780290ed5 0x10dc15283fc8ed7))) (q (q (w 0x1144340477587ca 0x840b182ca8d03 0x2d405d81d3014e 0x1c7e0ad871e8597) (w 0x1a9a34ac3070d29 0xcfc2714777810a 0x60c12747798686 0xec609b83b08ef7)) (q (w 0x18d23bec32b05cd 0xd14325477f8656 0x16441dd862c8f03 0x138c26b824c8f07) (w 0x1e1e08984e28f0b 0x1d32275c4eb058d 0xac351474d87a2 0xb6432c819505ca)))))))) (q (q (q (q (q (q (q (w 0x1e261f185df078a 0xc843c483030a11 0xcf4152838d0716 0x100c21b83d5057a) (w 0x18e41f184150dde 0xa24142827f0e9a 0x17e42c8862d076e 0xa161eb847884ff)) (q (w 0x442144c2c50805 0x117c0f641118232 0xede1e8856c83db 0x8e22b6c2e10825) (w 0x41c06180a30142 0x1e261e8875a8e9b 0x19721d8c3d10761 0x1e36035878b8612))) (q (q (w 0x18d23c7c1df03a9 0x1ca431c479183f6 0xf441ac84468f27 0x7cc0fc84a686b3) (w 0x1e5e19586c08f2b 0x1423ccc11d0291 0x3cc11547638ec6 0x6f609f81bc8f37)) (q (w 0x1a523cec361088d 0x1a0234ac1cf011e 0xed4316479f812a 0x1e8e08c81cc8f43) (w 0x1a5a3d2c4150851 0xb6417247a78656 0x1eae1a283788f53 0x10da3d6c1bf0399)))) (q (q (q (w 0x8f23d7c34707d2 0x8f636481d1012e 0x5123d8c4590a19 0x26c2b747b3873a) (w 0x1ede10387168f6b 0x17e236fc3030dbd 0xa5c3dcc27b064e 0xf94253842b0852)) (q (w 0x192c21b82090442 0x1acc2ef83c50e1a 0x18223ddc62d082a 0x89c0fa86e30e1e) (w 0x100c1ea83e7086a 0x177c1e283d1080a 0xeec20a86b30362 0x1bca3dec6310c5a))) (q (q (w 0x1a5c213822107f2 0x1ef415e838b0642 0x3b420a87bb067a 0x81413f47bb8c5a) (w 0x3b43dd86230eb2 0x9fe31685910362 0x9fc11681fb0b55 0x10c40d886350892)) (q (w 0x9fe31685910c2e 0x1eee23c81e30de5 0xe1a367c45b0d9d 0x9fc2e147bd85aa) (w 0xe04253859e84ff 0x5b43bf82070412 0x3cc116822b0bc6 0x18b42aa85df078a))))) (q (q (q (q (w 0xb9c04c86a28eff 0x10dc204841b05ca 0xde416082bf07f2 0x155431685df078a) (w 0x10260c2814687f3 0x170a3bfc77f0b85 0x3cc2e147bf8362 0x1f0e38786228f83)) (q (w 0xeec1e883fd07c6 0x1f1630486310c5a 0x1dfc0d083fb0f75 0x1a5c1fc8341068e) (w 0xf5c2ef83c50656 0xfe62fc862d07aa 0x78c23c81fd0b85 0x177c1e2864b0406))) (q (q (w 0x10a419683250eea 0x18b41dd83f9084e 0x1f12101c631082a 0x109c101834506e2) (w 0x9fc31a841507f2 0x8743ce42038b22 0xfe631c827f87a2 0xf443ce47758406)) (q (w 0x185a3bfc639040a 0xc3c21347758eea 0x112c220479d882e 0xdbc101863907a2) (w 0x1962101c2050eea 0x167a220c64d015e 0x1eee1be837f064a 0x1f1605280a708bd)))) (q (q (q (w 0x1554101879b0b85 0x7dc21442038eea 0x1efc10147758832 0x11e2101c62d0b22) (w 0x91c1d847bf865a 0x1d6c31147c78c46 0xed41db86228f93 0x18b431887cb8766)) (q (w 0x1db41d047cd8406 0x1b842988407014e 0xf4410387c907c6 0x80c09f862d078a) (w 0x82435987cd0aaa 0x18d43bf862d082a 0x192c1fc45318c2e 0x18d430b85310eff))) (q (q (w 0x1b843e445318b86 0x1054316820307a2 0x185c10283590c72 0xd6631a85310c12) (w 0xd6431a877f0c2d 0x14c611d85e686b3 0x1ac631c83d10d61 0x170a3bfc7c10d99)) (q (w 0x1dfc2fc47c18d56 0xd661ac85550c6a 0x12b625684f30665 0x88c0bd828f0805) (w 0x88e31685df078a 0x1b8c147829707f9 0x81c111822d035a 0x177c1e284350412)))))) (q (q (q (q (q (w 0xd641a4834b0c5a 0x33e06781ea835b 0x188a0f5c2930959 0x117c123824b0762) (w 0x2bc04980990da2 0x88e10185550bbe 0x196419082d50715 0xd2434e827b0446)) (q (w 0x18e422484150696 0xf14077853704fe 0x15541ac833d0bbe 0x3b430482d90c6a) (w 0xec614784048447 0x1a5c21483d502f5 0x18e420a834b0692 0x177c1e2822304fe))) (q (q (w 0x18b4304861706b2 0x170c2d5863503f6 0x109c14783fc8447 0x6b434b427f87aa) (w 0x111c31c41ad8c6a 0x81404d81ad0eff 0x8b411481a30596 0x177c1e283d103f6)) (q (w 0x15543048359067a 0x88c2d5862d0c6a 0xc0c1c441ad8b86 0x7ec22486970642) (w 0x6b430b8359067a 0x3fc31a84310b56 0x185c1fc85c30c2e 0x82410384a4835b)))) (q (q (q (w 0x9fc39185c30447 0xf1420a84350dba 0x18b431a83590bbe 0xcf41e882050efe) (w 0x1f042d581ad06b2 0x18d42aa81ad0b56 0x18c431682030f96 0x80e1f183a4835b)) (q (w 0x1ee2165c2d90d39 0x1b8c253843707ca 0xf141138209040e 0x1b8a1acc4150bbe) (w 0xfec21b8439040e 0xf1435983590346 0x10a434b82970bbe 0x16ac0fd862d082a))) (q (q (w 0xe221acc5c30c6a 0xc14084835b0892 0x10c40d683590c12 0x16ac0fd86970642) (w 0xd6631a85c30c2e 0xfe22aac2ab04f5 0x17aa1acc61706b2 0x7e42fc873d0582)) (q (w 0x10f42c2822707ce 0xd142ef83c50ca2 0xf943df43f986b2 0x14e434b83250dba) (w 0x82431a841503f6 0x177c1e281b107f2 0x18e41a2870d0b56 0xf16316859106b2))))) (q (q (q (q (w 0x1b841fcc4070741 0x4a431185df87c6 0xd641a2878f0f12 0x1f1c35045eb835a) (w 0x17ac10286510e76 0xf143168359068a 0x12c410043c58c72 0xf142e145eb88b2)) (q (w 0x10c422586b0878b 0xf161ac836f078a 0x1282161c32d0585 0x62c1d045f98e9e) (w 0x1a540d64617830a 0x1f0a31ac3c50c12 0xf4431a840b0dc2 0x14dc07683c50c12))) (q (q (w 0xd640d8822d01ea 0x18241e887930b56 0x76231ac205078a 0x6b431a859103be) (w 0x16462e1862d040a 0x1a521e8c3d10e51 0xf44316c6390d96 0x3b41e28609035a)) (q (w 0xd6411480f50a6e 0xf462e185ab0b22 0x14dc1e8821d0c59 0xd6411480ed01ea) (w 0x16ac1e28609035a 0x10aa1acc5910b86 0x1e441ac43d18656 0x98a1acc5c30b56)))) (q (q (q (w 0xc1c0624537857a 0x16ae18382fc8b23 0xcf41e28609035a 0x3d43a941ad86b2) (w 0x18c43c181ac86b3 0xedc3d08622878b 0xf1431881ad0766 0x12c05380b6835b)) (q (w 0xf1601f8146876f 0x100a2e1c24d0072 0x1dda304c2ad054a 0x19341788623807a) (w 0xbd2316c00905b2 0x18d632686318552 0x6140f181690949 0x8b40a3814907da))) (q (q (w 0x2bc05880a70456 0x18e622682e48457 0x1f1422f824b05e9 0x174c1ea84048d2b) (w 0x70c18787208ba7 0x1b4234ec4d104f6 0x4b41258147006a 0x133c111876e8d63)) (q (w 0x1c8611881c30d46 0x138c11480af0c69 0x7d4209832703d2 0x115425284190e02) (w 0x24c04c82d907da 0x13440e186848c6b 0x1ca618984128d0b 0xbc439ec2ab0321))))))) (q (q (q (q (q (q (w 0x3bc02947538696 0xc5427b83328edf 0x8c417a82f10f8a 0xb6417382e90526) (w 0x1e0e13a83328eff 0x117c17a804b0789 0x105c21547898f8a 0x10ec2e5478f864e)) (q (w 0x1e4e0f481328f23 0x5140a4817f021d 0x13bc15484a28f43 0xa4c18a83330efe) (w 0x1dfe16c82e705d2 0xd0c05a87c50bc9 0x1ee616c82e706e6 0xbd43dfc03f0289))) (q (q (w 0xcca3e0c0a70096 0x29422647c389de 0x1f2611980a70f8f 0x15a23e5c29305e2) (w 0x11e428687cd8832 0x10a23e7c3270946 0x54c08747d18832 0x1e843788123028e)) (q (w 0x294118844c8fa7 0x128c3e787c28fab 0x1f5e1fe862a8f87 0xe023e6c1f50f99) (w 0x1f662f282e5051a 0x1e2422f86f10f81 0x1bc40a347898922 0xa4c22647c1828a)))) (q (q (q (w 0x1f76011844c8fb7 0x2dc15480230d45 0x8c05d47df85ea 0xb9c3dc83730fc3) (w 0x1f7a3dcc2d905d2 0xba4149864d062a 0xe2a3f1c2d905ce 0x9ea1c5c2d50892)) (q (w 0x199c2d947d98fb2 0x1f9e21281d28fcb 0xf1c1e683630b81 0xba43e5864c8fd3) (w 0x1e423e5c2d905ce 0x754332840b040a 0x16b23c8c59b0d92 0x1e440d8822503a6))) (q (q (w 0x1c140a281490252 0xba43e58023005a 0x6c42d6479185b2 0x16a42cd822b0fd7) (w 0x7843c8809b0132 0xbc4119864d014a 0x11e2115c0ad05b2 0x8cc0c8870b0556)) (q (w 0x1fb612484788f23 0xedc2d487d50fbd 0x70420947d58462 0x1f8c3ee83cd0796) (w 0xedc3e347df816e 0xedc3ea87df0462 0xba41498231062a 0x1f1e11582d905ce))))) (q (q (q (q (w 0x16c2099c3ed0265 0xb2c13d47d58136 0x1f7e1a4834b082a 0x1f543ef81e10fc9) (w 0x16a416c80930f12 0x26c056822b0b3a 0xd2c3e147c78f8e 0x69c0d882250b66)) (q (w 0x2b40f0859b0cca 0x1c1418a80050b52 0x4a417382930456 0xb40a2814902fe) (w 0x13416c809905d2 0x170437146658f8e 0x1f5605681e10ce6 0xab424a839f0f41))) (q (q (w 0x5240bf847908b6 0x5943ea47ef828a 0x1b240e981bf044a 0x5140a4817f0cca) (w 0xb9c1748293005a 0x1404c804d0e0a 0x1616c822b0f8e 0x1c14115c0f30b35)) (q (w 0xa3422646658f96 0x1794172837b0f8f 0x125424787d30492 0x2c43e2845107da) (w 0x16a43328099015e 0x8cc32680a7014a 0x1f5a058c2d905e2 0x17aa1bdc3c70792)))) (q (q (q (w 0x5240df816502fe 0xb436481d3028a 0x3cc1bb837b0f92 0xca419587dd0176) (w 0x2c404d82e705d2 0xbc405280a70466 0xe02058c2d90c9a 0x11462cd837b81e6)) (q (w 0x9ec2f282e5051a 0x1ee404c80930f12 0xd0c16c859d0b52 0x199600280b1067e) (w 0x1ee431b81e10ccd 0xd1433283910136 0x1605680050162 0x10ec21e83130aa9))) (q (q (w 0x1f22058c3ed0446 0x88436545558526 0x155401686c903a6 0x199c2cc87dd0176) (w 0xa4c2c1858103c2 0x15fc04d82e705d2 0x29c05282d905e2 0x155600280ad0c9a)) (q (w 0x644325818b0f21 0x2d401c876e8ccb 0x11ac3e282f5016e 0x74c0fd83328edf) (w 0x128c3e284ef005a 0x199c2cc834b04f6 0x160c2c081e10fc6 0xb9c17482930b1e)))))) (q (q (q (q (q (w 0x26c2aa831505b2 0x155605680050afe 0x1f7405d80f30b01 0x1ee432680a5014e) (w 0xb9c17482930aaa 0x15fc2c1858f0136 0x104a2aac2d9000a 0xc4c0ca824d0732)) (q (w 0x1e46199878984ea 0x131c26584d309e2 0x2422681c30112 0xb64178803d0526) (w 0x1ecc3c244f18c9a 0xaac3518023005a 0x1fb23d9c3270322 0x128424e810f0f12))) (q (q (w 0x1c6c26d845b092a 0x5fc2cd870d034e 0x8c0168149028a 0xa4c00484f10006) (w 0x193416c82f1007a 0xf414980090f66 0x127632682d905e2 0x1382278c45d0151)) (q (w 0xc4c126841309b6 0x48c0a147b384ea 0x89c1088153030a 0x104c20c84230e36) (w 0x133c25c82370922 0x92404484c709a2 0xa4c351844d0386 0x7d43e144b9807a)))) (q (q (q (w 0x1f423e1c32708f2 0x1f3422d47c983ea 0x1e8424a84e989d2 0x69c0d887c30492) (w 0xb40a4814502fe 0x12e43e5c2930046 0xc9c01e82d90b36 0x1d4618487508973)) (q (w 0x2424e84b90b61 0xb6417882e705d2 0x70a24ec5550c9a 0x1f3624784b9899e) (w 0x18ac2dbc1b10b6d 0x12743eac5c10fa7 0x2c622f80b0893b 0x1f5e124812b08f1))) (q (q (w 0x2a212fc25f0941 0x1794351847b0006 0x1fb619182930012 0xa8c155875f0b59) (w 0xf42aa859b0fda 0x16a432682d905e2 0xb6417382e9093a 0x177c376873a893b)) (q (w 0x4ee09d83ae8ddb 0x1fc600f80290291 0x1fc4278c4f10e35 0x1c34340803d010a) (w 0x1554004859b0e16 0xbc401e849d010a 0x1123f9c64d05b2 0x90c297807500aa))))) (q (q (q (q (w 0x514068812909ca 0x7c01487f101ca 0x40c1b0862d003a 0x16f42a385670b96) (w 0xbc41238321011e 0x104a022c1ad05b2 0x1a0202ac3cd0796 0x193416c82f1007a)) (q (w 0x67c25042438012 0xbc40158622833f 0x2416c864d05ca 0x46c0fc81d28acf) (w 0x52410f86ca8c47 0x8c01681d103a6 0x1e7e04e879e843f 0x87c05847f58012))) (q (q (w 0x2c617486230526 0x87e08d816503a5 0x5223fbc41b04f5 0x2434047f982ce) (w 0x12b23fec03d0ff7 0x10ec21e841b0556 0x1ffc25c82228fff 0xf400487768973)) (q (w 0x200e1f3843c9003 0x201601e809d0d01 0x201e04a809d0485 0xa4c17884b90b91) (w 0x1c2c16c82e705d2 0xc9c0fb86648973 0x90c0e081cf0972 0xbc4004811d0236)))) (q (q (q (w 0xb6417382e90526 0xc9c0ff86648973 0x7040df80b10b92 0x1c2c25c81d103a6) (w 0x1934178803d0012 0xb6417382e90526 0xe740c882008973 0x116424b84b10f42)) (q (w 0x6fc0bf821f0942 0x7440e981450292 0xbc401e811d0046 0xe7616c82e90c9a) (w 0xf4004879f0971 0x1fcc32682d905e2 0xaac25744b98aaa 0x102c36584370f26))) (q (q (w 0x125c3d046658e16 0x1b2e0a284a10fae 0x10ea3c9c6470d45 0x1e1220ec41d03c6) (w 0x1f5e19483230e16 0x1f5c15587210969 0x7040e78793083a 0x2408e811b0486)) (q (w 0xba432682f1007a 0xb9c19583290646 0x90a25ac70b05b2 0x7440e080b1073a) (w 0x1c2c00482e7096a 0x193416c82f1007a 0xbc401e80090f3e 0x15543f9864d05b2))))))))) (q (q (q (q (q (q (q (q (w 0xa8c1bf40b18972 0x2408e86808487 0x13c40a4439d807a 0x7440df87fd0046) (w 0x11321cec03d073a 0x12d61498009023a 0x12e617387db05d1 0x193416c82f1007a)) (q (w 0x12c4193820089e3 0x87c0bf84590d96 0x13c401181450292 0x12d40e881d3037e) (w 0xba41498009073a 0xb64178803d05ce 0x9e41ff44b18c9a 0xe6426785130c7a))) (q (q (w 0xc4c20987b30386 0x6740fd829305b2 0x13cc26681c284f3 0x1282189c2930666) (w 0xc4c13c84b58e8a 0x46c14981f303f6 0x131c124823684f3 0x108c20981c30d46)) (q (w 0x1722189c2930626 0x2416c8313064e 0x7040e881cf04f2 0xb9c17484b10006) (w 0x193416c82f1007a 0x9e62aa849d0faa 0x6ae0d581a10941 0x12c6197832709c5)))) (q (q (q (w 0x5120cfc1a9033d 0x12840cf817f0ec6 0x1eb20cfc00908aa 0x9b43c141a983ee) (w 0x13ce042880489e3 0x67c0a147218012 0x50a0cfc0090ae6 0x107c0b284130736)) (q (w 0x12cc0cf81ff0402 0xbc20cfc00908aa 0x1554403441f8e42 0x2143fd44b384f2) (w 0xb64178803d0ae7 0x1d4429647218c9a 0x1fc40d785a50a8a 0x9e404785550e42))) (q (q (w 0x11417247458966 0x2c42aa87210056 0x1d1425982d904f2 0x9b42788638808b) (w 0x10ba058c45f09ee 0x1a3c1728279852a 0x139a259c4550962 0x13340f98221046e)) (q (w 0x70c0e7837f098e 0x70432382a30556 0xf41ce87ed0006 0xc8c32682d905e2) (w 0xe763e982e30652 0x133622687dd0f31 0x154209879309c1 0x46c25b820103ce))))) (q (q (q (q (w 0x73c0e884d1099e 0x79e00181c10386 0x6fc0bf85c10d95 0x47410f81d1028a) (w 0x79c22687dd099a 0xf400482e3073a 0xc8c32682d905e2 0xb6420f41e78652)) (q (w 0x79c40382e8843f 0xa341bc41e785b2 0xb94042809d089a 0xf400481e705ce) (w 0x11432682d905e2 0xa3434241e78aaa 0xde404e810d0546 0xcac17382e50dea))) (q (q (w 0x1934178803d03ce 0x1142aa800905b2 0xa43f58148808b 0x12742aa862d003e) (w 0x1142cd41e7808a 0xe43df404583ce 0xec01a814483cf 0x1a8a0f3c1e705ea)) (q (w 0x6bc07b439d813a 0x72c11182270452 0xdc4256449d8236 0x188c1498549080a) (w 0x16dc17382e9062a 0x1012266c1b10c12 0xa5c1d844e7852a 0xbc00543b1895a)))) (q (q (q (w 0x182418783b08017 0xaf41848386805f 0x87422383e10ebe 0x11c0ae43b18ab6) (w 0x110c1d883830186 0x156c30e821d0212 0x23c0d8833d0c8a 0x167c273827a82bb)) (q (w 0x101414a85488707 0x46c0e5822d06ea 0x16dc1c1810d03ce 0xb6426681b10c12) (w 0x72c0f34383867e 0x17941b9810d045a 0x18242db838305ca 0xe0e16c84cd0362))) (q (q (w 0xa542a481f9044d 0x18243af8405086a 0x12740f343b18362 0x9ec2578485021a) (w 0xb941a483b1051a 0x13341c1802f02ba 0xb640d885b70c12 0x18f402285550012)) (q (w 0xd2c1a486a2805f 0xbe01785c882bb 0xe0e13d860907b1 0x113c22f819d0a1a) (w 0x74c08e86230a46 0x11621d8c1cf0382 0xf640a3850d033a 0xbd43af80350076)))))) (q (q (q (q (q (w 0x1a8c15482a5055a 0x102c0df84290762 0x74c0e786e5023a 0x11321d8c1fb0c46) (w 0xe9221ac0090382 0x13e4095834f07be 0x138c25584790226 0x133626881c2893b)) (q (w 0x131c11b812b0749 0xab426684a70386 0x108c1898413093a 0x7440e7811b03ee) (w 0xcbc195843500aa 0x24174831505ce 0x6ac2b4443585b2 0x70c26784cb0a26))) (q (q (w 0xbd401a803b028e 0x71437286a30552 0x46c004840b037e 0x133c27041c583ce) (w 0xec1d2849d8386 0x1a8c20982f5055a 0x1540e784230626 0xcbc1958435038a)) (q (w 0x24174831505ce 0x1b2c3f741c585b2 0x6fc0ff817f0b82 0x74c0a28149081e) (w 0x408e802303a2 0xc5419783b1038a 0xb6400482e705d2 0x10b414a844c828b)))) (q (q (q (w 0x79c0e3840b05c6 0x25404e82d90392 0x1a0431841c58012 0xb640f384550962) (w 0xc4e0048095013a 0x71c0e282e50dca 0x7160a282d90392 0x66421782950705)) (q (w 0x7ec380871b0f1e 0x71e28a82d900aa 0x72c0fb819f03d9 0x9c434084b305ea) (w 0x1f7c0e381c304da 0x2408683ed09a2 0x71402a8095013a 0x67e0a282e305b2))) (q (q (w 0x10640d583d9085d 0x132c11b85130826 0xe940e184c7099e 0xbd401a803b028e) (w 0x2433c82a9055a 0x46c1718055013a 0x9e416c81e70396 0x79c0e586970f1e)) (q (w 0xb640e282e3033e 0x1554022802f028a 0x10bc14a86a28357 0x72c0d58343067e) (w 0x24171819f03ce 0x71402a8145013a 0xb642aa8045005e 0xaa405482f4833f))))) (q (q (q (q (w 0x3413d84770357 0x27400482d9021a 0x6c43e7400d812a 0xd3a0e3c32f033a) (w 0x13e40e382270446 0xc3c19584af0956 0x84411441c7865e 0x56c24184bf01ee)) (q (w 0x44c288415b894a 0x1f4420981c987b2 0x6bc0ce815b0832 0xd401d8147074a) (w 0xab41a582f50ebe 0x240e382a9054a 0xcbc19582d900aa 0x4b41258202838f))) (q (q (w 0x104c214811307b2 0x144c27c834f082a 0x2425884af0956 0xc3c19582d900aa) (w 0x724214412d865e 0x55c06741c98826 0x44c25e847d0942 0xff40d084210826)) (q (w 0xec0a383a50b8a 0xab41a582f5006a 0x71c09682a9054a 0xc4c08d81cb001a) (w 0x67c172830f065e 0x51404a81c500aa 0xb6401780450aaa 0x1f02017c5b1001b)))) (q (q (q (w 0xbd401a803b0f9a 0x1a8c067c0010552 0x24351412d8002 0x6b40af41458056) (w 0x57e0d6821482af 0x420cfc1ad0ded 0x6b400a4011835a 0x660d68018802b)) (q (w 0x1c620e2c1ad06b9 0x6b415841c7835a 0x80e0d682cc8397 0x18ca072c1ad01c9) (w 0x5ac09141ad8dea 0x104c0f2849e842b 0x854243848d046e 0x51418b879d0f1e))) (q (q (w 0xb8c01780050dea 0x33c0f380070056 0xb6409f8045001a 0x131c11b841283cb) (w 0xc5c34781c3010e 0x2402282d9028a 0xac09f802f000a 0x15cc318423783ca)) (q (w 0x16a402281e5046e 0x4fc002800d0056 0xd43e041e585b2 0x170c01dc2f50076) (w 0xbd211bc1e70de2 0x136411b8573049a 0xd3c27c84fd0912 0x9b413882950d4a))))))) (q (q (q (q (q (q (w 0x11400282d903ca 0xb8c09f802f001a 0xaa401d41e58056 0x11b423784a3091a) (w 0x1c000809f0b52 0xaa43c2403b8012 0x8de004857305ea 0x1264255845d0355)) (q (w 0x7c01487a1092a 0xec00482370006 0x1ac424686f0803f 0x27c353846f03ce) (w 0x14004800d05b2 0x342cd41ab827e 0x15cc17a4237827e 0x33e13682a9019e))) (q (q (w 0x170a13cc0110035 0x116c26982b18256 0x14417a846508c6 0x79c0a181490ae6) (w 0xbd4158814683cf 0x27c003808500a2 0x134c22c846908e2 0x79c0918487091e)) (q (w 0x10bc07a81fd044a 0x51414682950702 0xcfc1a1800d000a 0xcac38081ad008a) (w 0x1d940158237027e 0xb2c23c400785b2 0x50a04fc7010e82 0x7f422d81230256)))) (q (q (q (w 0xa54244871b085e 0xd3c33c84f909fe 0x24006804503ca 0xac3808007000a) (w 0xb6409f823705ca 0x8540ce8142835b 0x1a741cd8491094e 0x21c3a082f50826)) (q (w 0x9c418b879d010a 0x1140f281ad0356 0x1c0028009001a 0x8dc172802b0e02) (w 0xac06782d9027e 0x11400282d905ca 0x19e2067c13f001a 0xb643bb82f50552))) (q (q (w 0x1c0028009001a 0xcbc09f8045061e 0x2a42748472835b 0x1f0c15482f503cb) (w 0x1fc40ce81a70362 0xcbc01d81ad0006 0x11416c80cf061e 0x4fc0028009001a)) (q (w 0x342d48007046e 0x11d40a140cf827e 0x88c0d781fd0d66 0x1bcc0288209040e) (w 0x104c1cd83990f82 0x6ac3bb808705ea 0x7c1a584af0076 0x341a484150596))))) (q (q (q (q (w 0x1f7c235849105b2 0x1140028009019e 0x1f0a00fc13f046e 0x1fc40ce81a70362) (w 0xb640a282e5003e 0xd2400380050012 0x105416580450696 0x16a409f8237019e)) (q (w 0x104a003c13f001a 0x12d200fc423093a 0x22400f83a50256 0xaa415682f50d02) (w 0x7d4004812d0cf2 0x6bc0ad401f83fa 0x1f34091403b833a 0x61412f40518286))) (q (q (w 0x106401d822700a2 0x1cbc214403b8392 0xee01d839f080e 0x84425d84c90385) (w 0x5540a981a7044e 0x1d7c34080890076 0xaa415282ad05ea 0x7c004812d0cf2)) (q (w 0xc541748005001a 0xb9c1978561008a 0x4fc11b82d9000e 0x69c0d881e4803f) (w 0x1f2c0a482f5033a 0x1584001802d0046 0xb9c19782e9025a 0x3411b8007062a)))) (q (q (q (w 0x4fc0028009008a 0xd2c351403b85b2 0x14004803b003e 0xcbc022831505d2) (w 0x4fc16c800705ce 0xbc09f800d0b52 0x6143794005827e 0x642804007830e)) (q (w 0xb3c16481cb0022 0xb3c1648504801b 0x142aa8542803f 0x166c39f8546805f) (w 0x11600a82788077 0xb6401d40518032 0x1433686668077 0xec2e58087815a))) (q (q (w 0x9b4138834e8077 0x169c0498694819f 0x1292091c2d90a8a 0xe4a096c7010dfe) (w 0x10ac1e9840b0f46 0x54e1b7844a828b 0x1d3a018c06d0061 0x102c3bc81cd0332)) (q (w 0x7ec217842b052a 0x8a20adc5970afe 0x7ec096822d0302 0x61e0fd842e825b) (w 0x2e422f803905e9 0xb6407980930f8a 0x6b620581cc8357 0x6be2ad86bb0a89)))))) (q (q (q (q (q (w 0xdec0d5828d04f5 0xb64172802b0dfa 0x3d429f41c98cb2 0x19142d9812d00ca) (w 0x72404786670aba 0xac0ad8343067e 0xb6417286fd0cb2 0x110a032c0050076)) (q (w 0xcf42ae821d02a6 0xec1a1833f0392 0x12bc14a8186825b 0x199c03286450b66) (w 0xac0ad812d03be 0xcfc32c82e50dfa 0xec00282d90686 0x32e08180ca80cb))) (q (q (w 0x1292096c06904c9 0x16920a9c1f303f2 0x154a0adc5510136 0x4641cf8393077e) (w 0xf4c0e682a9055a 0x101c0c381fb0cf2 0x1940d785450816 0xec172823b0dfa)) (q (w 0x11320e4c02f05b2 0x19e415482f5014e 0x1bf403281c90126 0x196416c82e50056) (w 0x33e28180ce8393 0x79612384530246 0x79417a87c5019d 0x72414a81870a8a)))) (q (q (q (w 0xb9401586fd00ca 0xbc01d865905b2 0x114c0918684819f 0x1a120e4c2d9048e) (w 0x26c0e482f50f8a 0x9d41388317035e 0xac37e802f019e 0xec32c82d905ca)) (q (w 0x7260d6842a819f 0xe7c1c983bd0b19 0x73415482ad0232 0x1e3c20584070cf2) (w 0x7ec1e982950856 0x8ec37e857f030e 0xec03282d905ca 0x77c3f24065800a))) (q (q (w 0x482032c0cf00ca 0x6640e680cf8f9a 0x7ec14a842b0816 0xb940158065030e) (w 0xec00282d90cb2 0x1963a586668077 0x19142d882e70136 0x1416c803b0b2e)) (q (w 0x6660ef86668077 0x6aa0f2c0fb0ad5 0x18c26241ab8132 0xc241c380c30396) (w 0x39406880d503cf 0xcac197867883eb 0x15942bf4215861e 0x97e1878678846f))))) (q (q (q (q (w 0xec13cc32b0b61 0x97e12f803a8563 0x6c02e8203041d 0x3ac06880d500ea) (w 0x6d410e852d01ce 0x166c12f86090336 0x167419e80ff0b5a 0xac42d280050afe)) (q (w 0x83e2d8803b065e 0x9ac1cf81370c25 0x16f40fd81cf081e 0x56c10a82a9055a) (w 0x142c585d5041e 0x146a10ac03b0656 0x852158c0a10146 0x14195858b0332))) (q (q (w 0x26c2ad42158076 0x1ee42ad42cd841e 0x187410782cd0722 0x1942cb42cd842a) (w 0xb340028065815a 0x4341744215842a 0x19e41a782930a06 0x5341c942cd861e)) (q (w 0x74c08c866704d6 0x17141fe83d3084a 0xc3c33c82ad054a 0x26c174823b06de) (w 0x85410782d90a8e 0xc4e01d832f005e 0x1cc02e82030105 0x1dc0ab850f04e6)))) (q (q (q (w 0x34c06880d500ea 0x3ac073819b0a52 0x155c10e8609036a 0x176150833d0a82) (w 0x113c0b584870241 0x74c205802d0852 0x29c05287b5039e 0x17203bc0050136)) (q (w 0x7ec368807701fe 0xc3c33c82a90626 0xbc10a836f041e 0x83c1c8803b065e) (w 0x1f40b2820080bb 0x12dc24280f9037e 0x13dc05d81d103a6 0x13c4011802d004e))) (q (q (w 0xb3417482a5055e 0xb6404d877f0002 0x8541b7820f0076 0x1164098818c804f) (w 0x89411081f90926 0xab427781bf073e 0x147c0e982a9055e 0x12b419980bb03a2)) (q (w 0xa4c011802d0002 0xe4417480270efe 0xb6402e855b0136 0x83c01d830f000a) (w 0x16fa013c21506de 0x19ec062405d88a6 0x21e04380268263 0xc8419e808f03cd)))))))) (q (q (q (q (q (q (q (w 0x131405181e6831b 0x63417483ef0066 0x87407380d101aa 0x2b40048321067a) (w 0x19e415482f50332 0xdbc187800505b2 0x9c08180ad0012 0x7ec01d832f042a)) (q (w 0x140328087041e 0x142cb4027804e 0x86410981568067 0x21e01385b280cb) (w 0x18a2062c67d0189 0x1dc318418d88a6 0xcac2f682d904be 0x172c0fd803b065e))) (q (q (w 0x312043c087004e 0x21c2ae810903be 0xcac30f80050b32 0x19fa01dc0270076) (w 0x1912043c67d00d6 0x1a02013c0270076 0xdf4015803d0882 0x21417286fd05e2)) (q (w 0xee16c864d0cb2 0x6ac3e287e105d1 0xa8c2f240c585b2 0x3cc0ccc0c506fe) (w 0x193417882330a8a 0x9c16c803b0b36 0xdfc02385368077 0x3c4297419b8176)))) (q (q (q (w 0x99c02380690176 0xbc411d82470cd2 0x19cc336809b05d2 0xbc013800505b2) (w 0xec1b782ed0616 0xf43fa865881e3 0x6ae32682d905e2 0x179c11d83c304c1)) (q (w 0xaf415185e5021a 0xdbc176830b06fe 0xb6417882470722 0x79e1e18266821b) (w 0x1fd42f3823b00d2 0x6ac08680f50a52 0xdbc176830b005e 0xb64178803d048e))) (q (q (w 0x9c01d80f10c9a 0x3cc0cc873e821b 0x19341c882f1021a 0x9c16c803b01e2) (w 0xb642b382e68077 0xdb41f9823481e3 0x3c605680f0821b 0x15aa0ccc0050b01)) (q (w 0x1964047837d01da 0x1433681990357 0xcac2e44199815a 0x666013803b0332) (w 0x1f1a101c02d0971 0xde417280850056 0xbc401e80090cb2 0x14b2107c64d05b2))))) (q (q (q (q (w 0x9e4107421380ea 0x85601d8027015a 0x5211ac0f50d69 0x1b42628157021a) (w 0x34406a806f00e2 0x157c06e80df01a6 0x1fc168801480db 0x3ac1b380d706da)) (q (w 0x284262807501c6 0xfbc0f8806d0146 0x87407d87f505d2 0x19c19080ad0012) (w 0x91c2c982350a56 0x193416c82f1007a 0x85400280ad041e 0x1b601d80270332))) (q (q (w 0xdfc15e83c304c9 0xba411d82f1048e 0x1a0c28340d785b2 0x15ac05180a1043a) (w 0x77c03580d701da 0x85432680ad043e 0x376036803b004e 0x89420182ab0fd9)) (q (w 0xf4004837707de 0x1ac06b40e385d2 0xbc4326821f01c6 0x2b4107821505b2) (w 0x66406e806d0076 0x68c31a403b804e 0xff420184e107ae 0x196c13d82a30556)))) (q (q (q (w 0x8cc04c87c507da 0x29416c82f1007a 0x105c18c406d8c9a 0x68c2e9806c81af) (w 0x35c22086ff0942 0x26422a847d019a 0x1c041788233007a 0xb6432680a505ce)) (q (w 0x35e16a812c819b 0x84a066c0cd0b59 0x7405d801b01de 0x1b417484b90fba) (w 0x3ac07380d10b5a 0x334197832701fe 0x2942d88361043a 0x8cc01e85450b4a))) (q (q (w 0x9c16c864d05e2 0x6a00ec59b0076 0x394030805901a2 0x1e2a030c5630182) (w 0x284051801b00b2 0x8da00dc10900c2 0x79a02cc109000a 0x2f405f82e90476)) (q (w 0xd8400d8059011e 0x3c4190857f0b4a 0x1416c82f1048e 0x6e013803b003a) (w 0x14d200ec1fb00ed 0x11c03480bb01de 0xba411d83c304ce 0x56c17882470b7a)))))) (q (q (q (q (q (w 0xb64176830b0aa2 0xec002858b004e 0x186158856a80b3 0x80a036c0ad0fe9) (w 0x73c0e982e90382 0x7ec03680bf85b2 0x187401e85d500db 0x16f432682d905e2)) (q (w 0x9c00d803b00b2 0x33604d854680b3 0x99403d83850889 0x3ac0a586db04ce) (w 0x3fc1b0821d04d6 0x14339823b0cd2 0x33416c82e9048e 0xbc400d8059005e))) (q (q (w 0x2fa066c02705b2 0xe440fd801d0fea 0x26c3fa40bf807a 0xb6417880dd807a) (w 0x38e00d80270c9a 0x9ac0a6814b04c9 0xba411d800d0cce 0xd8410e80e701aa)) (q (w 0xbc16c824701fe 0x193416c82f1017e 0x6c02c80cd01c6 0x4c42c0400d804e) (w 0xec002866b0212 0x1b201dc00d00b2 0x1b601e80ad0012 0x193416c82f10066)))) (q (q (q (w 0x6c006803b004e 0xc240ef80c88037 0x3ec00d803380d6 0x172c006c059001a) (w 0xdf406285e48037 0x342d9403b81e6 0xc2c079819a80b3 0xbc412382ed0c3e)) (q (w 0x157404d82e90476 0x4b429f40bf85b2 0x8c05d80ef0786 0xc3400f84b90476) (w 0xdbc1498247095a 0x26c002859905d2 0x2fc1788249014a 0xb6439f85ed003a))) (q (q (w 0x6c32680a700b2 0x634013800d0aba 0x9c16c82f1048e 0x6e00680050b32) (w 0x193400d80ad043d 0x76013800d0b66 0xba401e82490fd9 0x7405682d905ce)) (q (w 0x6c0ef80e10c52 0x9c32682d905e2 0x21c00680050b32 0x6c002859903be) (w 0xa8c13d400d801a 0xdfc2f187430f8a 0x8cc1a280af0132 0x76229850a8037))))) (q (q (q (q (w 0x138200fc7c50fbd 0x10dc0f484130732 0x26422f4027882a 0xfac3e140598126) (w 0x8c435140878eb2 0x3161f38438817f 0x27c352822307b2 0x12bc28982e30e82)) (q (w 0x1a7a04fc4150596 0x2a410486870962 0x8cc38684150c96 0x193416c82f1007a) (w 0x2643e240a9801a 0xb2c054832704f6 0xb941788233082a 0x193416c82e9010a))) (q (q (w 0xbc40c882ab001a 0x1a7a054c00d05b2 0x1992066c08505c6 0x1e141cc84130112) (w 0xaac0668659064e 0x192c0c882cb0412 0xf4119870d082a 0x166c32682d905e2)) (q (w 0x13dc3c84089801a 0x1c3422f813309ba 0xb64178803d0466 0x1b8420d84ac819b) (w 0x1a2406540e38492 0xf04123866e81cb 0x1f7c00f812305ea 0x151404c859d05b2)))) (q (q (q (w 0xf843ad852681e3 0xa5c14785ad07fa 0x23c07280f1095a 0x167416c82e905ca) (w 0xd2c1a480050afe 0x39600683450b4a 0x3c622981270eb5 0x142bf86890f19)) (q (w 0x43600683450b4a 0x2ec077838b0a59 0x1dbc190802301fe 0xb643ef809f0cb2) (w 0x169419e859d0862 0x3940868545068a 0x166c00283490696 0x35c296409f801a))) (q (q (w 0x27e04f85b081af 0x16940ba868b0bc9 0x1a2407080cb0b4e 0x142bf859d015a) (w 0x21404782f1007a 0x34172864d05d2 0x16b2072c09f05b2 0xa5c147810d8d22)) (q (w 0x13c40f687890cb6 0x16409984dd09ee 0x3942a2801b0132 0xba417280a9010a) (w 0xbc401e870d0b3a 0x166c04f864d05b2 0x6ac2d24085801a 0x15fc04782e30196))))))) (q (q (q (q (w 0xaf439b40a9800a 0x16b42938263032a 0x384035859d0612 0x32c3f685a48197) (w 0x92405486590526 0x2b434480e10b4e 0x8ec326803d048e 0x3416c82f10112)) (q (w 0x27c04280050afe 0x3bc1e180d68153 0x169406680230176 0xb64178823b048e) (w 0xa4c17180a50afe 0xec07982428197 0x43201dc2d905e2 0x70c0f6828d052a))) (q (q (w 0xac02c84d10162 0x29401d80cb05ce 0x21404480a90a8a 0x27c32682f1007a) (w 0x1674006859b05b2 0x23c2a54059800a 0x77c16c806b05d2 0x10e41fd8226810b)) (q (w 0x7ec21486dd0446 0x1dec1134089882a 0x2242ab409f8872 0xe441a4834b095e) (w 0x151c00680590136 0xb6419782e90136 0x155a054c08500b2 0x1d6c2a940b18136)))) (q (q (q (w 0x32e1fe83e107c6 0x12b414b828f0162 0xb641c882e90136 0xd2c1a4834500b2) (w 0xb9404280a9001a 0xc840fa408585b2 0x40c17482e5011e 0x2142af802f0b16)) (q (w 0xd1419e800505b2 0x1adc0ab4085801a 0x21c04f40a980ca 0x5840fd80890872) (w 0xce0818032810f 0x19204fc6fb044d 0x1a0c2de8205010e 0x15ac04782b10cb2))) (q (w 0x12ac25780fb0a2e 0xd2402c84150596 0x77c04282310696 0x341a280330ae2) (w 0x10f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,57180443811881),(3,69827377356839),(4,548888),(5,11275640973),(6,567511834144989269),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,2576128492271751886428165143453717),(14,7305671841799350550630),(15,21104029996757999467983707289224929284),(19,1000293939749469428471892009019),(23,756688307261988949),(24,7231862348606625349765),(25,15100879001),(29,2150175606767665305966606706483223),(32,113260906021007),(33,1035946675980927144),(34,981897982155833396),(40,119860593524788),(42,7181320242),(44,477438740945084468),(46,108862993383488),(47,119860593524820),(48,67706635061434667123130464),(50,12819202210),(54,378847434163305635111655350295),(59,2535558718281902982471864914485271),(61,16040902799),(66,3911178170220312961092),(67,418469979303222249650706374741),(68,122106193817084351813787701),(70,1212563),(79,4686022469615054454831),(84,999894786331918496),(88,684608721716158485),(95,3911115110478942609412),(98,572024230469156911),(101,418469677145585849685269676056),(103,2804215871770080878596),(110,382845004546236437),(112,15503655081),(113,1416266118938182985889985506815526433769185346),(120,139653480300713),(135,1324114368627269638),(136,129757941899301),(137,26643054691),(138,84122639843412),(144,1315075283132653572),(151,1324083581899038726),(157,127558852591751),(158,752158315597078536),(162,70124929224335269256724533),(169,14905446628856040955950),(171,102266259734690),(174,314468810017979606455976214532),(175,140200551743650),(187,1040455223679320279),(188,1067474069577007252),(189,262472305979671137239970709570),(195,563009333223759925),(200,69827377872990),(201,292766963879641105),(202,69826371084375),(207,9445881505701738938530),(212,68723436593188),(214,67623992074276),(215,684614219744157720),(222,97318457409577),(225,178125984538628),(226,1148541615004549255),(227,8043748802220791185540),(228,563000534983155748),(229,123709689569415),(242,101166412406932),(245,307041169819187842248950194242),(246,30830486412040401280090116),(247,12684984475),(262,119860593524800),(269,140202833805527),(273,14905541226988472623148),(277,53329803878425),(279,88859885128367218314510342),(284,896305396087570564),(286,97925795604661681705484313),(287,1468220762757849094),(294,1468229558850871302),(295,13503521126143398363182),(297,140203303690447),(302,572019282063188035),(309,2089126),(311,572025878327337013),(313,981897982155882520),(317,15053020595190753755202),(318,923326993851793540),(319,4612235519711716900941),(320,932334193106534532),(322,20771479616327491572077834781940203566),(323,986377388634980484),(324,4169459613798484017169),(325,27381252195),(333,436884902009765905),(334,1941645),(346,1639378441399271468),(348,130857454854319),(349,119860593524848),(353,563003284902903825),(357,563017029469773901),(380,1148538315999994054),(394,52232909922324),(399,123709958086810),(410,12839492372788973043793),(427,563017029805056045),(428,436884902143926289),(433,563017030878896181),(434,14698610903),(436,118761685901510),(456,5704802357),(462,2150158272886700134585768392171541),(469,69825498636355),(475,391835709247488007),(482,3837242549296160636935),(487,15906472125),(488,563017030140862524),(492,1639371844329504812),(493,37783101318059662709923844),(495,314470321470415540720478142508),(502,1823994134176776196),(503,1886474563802689492889026456379398),(506,15101255887),(507,139654017433774),(508,554003234286264358),(516,3837206520499544596488),(518,4058752127208035762198),(526,69825297096763),(527,232759024658543926704322306069),(551,1751936540138848260),(552,436899746758950937),(554,1787965337157812228),(555,414377898519330841),(556,1751958533056086060),(557,1769972931565568044),(558,3318039),(559,1842008532686258180),(560,414379000178581529),(563,3252489),(572,262470492037476332793191841836),(573,3350807),(577,3318049),(580,3219749),(581,3252517),(584,3350821),(587,3252519),(589,3350823),(592,1783483730447679532),(593,14352044320389790793794),(594,1819512527466643500),(595,1842030525603495980),(597,14499618272979467206722),(599,14942340130748496445506),(600,119688268305299409180672066),(603,3350845),(604,25692699230087530059710468),(609,3350847),(610,756685010740740136),(615,3318085),(619,3252551),(621,3318087),(623,80273342496852),(624,27112816739),(625,14610298737421724516418),(626,80273342496832),(629,262472305868950137102397882384),(630,3318097),(632,1567320846489067599),(633,25692293401736050794225685),(634,3318109),(639,3318111),(640,80273342496892),(643,80273342496880),(644,981902380337037398),(645,1035908187637710950),(656,14430027871),(657,2150098844208105591415721020260358),(658,119860593524856),(659,126452360929332),(664,108307734503444),(668,572025879535558743),(676,37480722203628425615786028),(682,756661917842055193),(688,563003285574426644),(690,1013402835629580436),(694,549493036447842323),(695,382843355748802580),(699,80273342496888),(700,436884902009765913),(706,69825498669118),(712,968375086297120921),(719,123314603042287727034376258),(725,14899929241),(730,508960089911697440),(731,508965588744806441),(743,3173137230899041058820),(744,4685909894469454929945),(747,4685909891720273322016),(748,15503909017),(749,53332421550148),(750,15503909033),(751,4685981958661636603942),(753,572010485097603104),(755,47834460618772),(757,37480611406061045989883948),(759,15090008677071349866542),(764,32038674249289998237212676),(772,508963938873499696),(779,468430992672546863),(785,292763115857453076),(804,382835107532316694),(805,69827377741886),(806,51682885672982),(807,423386199231766547),(808,69825297276990),(809,382838957635182617),(810,131401304367238),(811,51682885394454),(812,50583374045204),(814,1013428675763445896),(815,12950091770787864870978),(816,4464621033075656753200),(817,119307280056406),(819,2089144),(822,101709120864280),(824,127558852731046),(826,15503917271),(827,15101264087),(833,104465954054279),(835,3252503),(837,1841985443277717510),(838,14497276039),(841,1507491),(842,1012666085185398941849200246788),(843,69827377725500),(844,45633759518740),(845,2271904730338006202848682145497134),(848,572010484829143110),(850,69827377856604),(852,382851601616109593),(853,4612122903329531928601),(854,562985691106377760),(855,37783101264002721608179737),(857,563017031214440493),(859,122058542899360),(860,572010484829167686),(862,563017029805252677),(863,67623992074260),(864,4612100396326712680473),(865,563009333223923732),(866,563000536661000252),(867,382843355278901268),(868,382835108740366361),(870,563003286044188704),(871,3910998008641085620268),(873,17114710238),(874,508942496047636512),(875,238708374114467845),(876,563000534983155732),(878,563017031214342189),(879,1013430876867526816),(880,572024230469492830),(881,2576128491667288936085707345477676),(882,876604),(883,126452360929364),(884,1148541614534877382),(885,999903582626250897),(886,6788973838407178182750),(887,4685981960860727042096),(889,69827377872958),(892,68725651243067),(893,69827176046639),(896,68725651284027),(897,468430992672219143),(898,382828510462550021),(899,3837386691975785865248),(900,168797668150216573936684183442075429158916),(901,8523702366),(902,69825297129531),(903,15973802199),(904,572024229395554336),(905,572025876515348512),(906,140202766745790),(907,69826370846779),(909,14905446628855839596585),(910,571992890025566240),(911,4649056922773817245740),(913,122408425186410819356295234),(914,119688342092277903713206338),(915,508963937866604583),(916,441403896880578610),(917,1468220762757849127),(918,200665972908036),(919,4132561606656395673604),(920,572019281391935567),(921,1153045214162182304),(922,572025879736934494),(924,4169450606599229276177),(925,572019281996005438),(926,572025878461669447),(927,414377900465627161),(928,563017029805154349),(929,53332622811168),(931,84122639843448),(932,968361891083747464),(933,101716167983128),(934,65289336792998573841121414),(935,1787953244006555652),(937,572025877991931983),(938,262463237744553761983627837444),(939,8302034753247350726816),(940,572025879736934462),(941,15973802153),(942,1013431976446263501),(943,4169459613797343305769),(944,123153825849411),(947,1359935),(948,19948751844240868136501252),(949,163426221028544491710826299398),(950,32038674249289998237229062),(952,1008926177124515936),(953,262470492037476332790507159556),(954,68726724976693),(956,119687567288493311217205314),(958,563003285440184340),(960,572025878663061566),(962,262474119257666047147430658054),(963,32040297801484556246286402),(970,15089914069593136472110),(971,4612122914324849532953),(973,436884902143983641),(976,88859885123832280323784710),(978,69827377856572),(979,572025878663045180),(980,50583374045252),(981,572010485164728400),(983,572024229798355023),(984,1643872141999194156),(987,69826370871355),(989,1010196855158174857030877593632),(990,8302034753247350358161),(994,15089828501747556081668),(996,68726725025851),(998,161083554308100),(1004,8275485590897981956027835883208736),(1006,2804215883863232159750),(1007,1010197460063806521014512951362),(1009,32039744336098752479805460),(1011,4612176961917619044372),(1012,8389484597),(1016,468400752277233669),(1018,3136185196506557620230),(1019,123315119627687931564097602),(1020,4021858607171692167176),(1023,21104009714348698306058638328865505342),(1024,2619671858843062804484),(1025,572019281391763503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533235,get4 s2533235 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533235 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c41a5834903d5 0x792066c00d068a 0x21c0668659011e 0x482043c08503be) (w 0x10a40e9816b005a 0xf9c1ff40d783f6 0x8bc37d862501cb 0x109420786e301c2)) (q (w 0x1dc11e81ff03ee 0x1f8c000802d05de 0x131c24d85470386 0xd241a582cb0946) (w 0x1f7c24882e301ae 0x21404384150462 0x436002800d00b2 0x1a9404e83db0aad))) (q (q (w 0xd24086873f0cb2 0x3404380850696 0x16fa086c2d900b2 0x103c0be822f01e2) (w 0x7fc0fb823d0dc6 0x7c03b80a7005a 0x35c33687e305de 0x124402c8431000a)) (q (w 0x128c26387df0936 0xd241a584150596 0x4340428231001a 0xb8c0d78546803f) (w 0x3420a801f0136 0x7e043808500b2 0x7e00f80cd0109 0x274042823102b9)))) (q (q (q (w 0x164006801f0cb2 0xa3414a80ca80ef 0x21432c80b100ee 0x16400f873f001a) (w 0x160200fc08705b2 0xb9a03bc2e301ae 0x1f7c2488077073a 0x16416c84150596)) (q (w 0x214118834b0692 0x165c002801f001a 0x12c200fc005003e 0xb9404a809d08aa) (w 0x35c105407785d2 0x12bc24584bb004e 0xb8c19384b10956 0x1dc0c584150596))) (q (q (w 0xbc401e81910556 0x1d52013c2d90722 0xd5c20e8095013a 0x62c013869705ce) (w 0x19341788191007a 0xb6420a864b0722 0x7c02c800d000a 0xbc404d84f2804f)) (q (w 0xb641c8864d05d2 0x74a03bc01f00b2 0x12e405d802d0442 0x8c416c80a50fba) (w 0x21601e829305c6 0xa4c11887ff0aae 0x13c4126408786de 0x136c27a85df012b))))) (q (q (q (q (w 0xfbc0fc82230eda 0x1ffc0438209010a 0x16400680050e1a 0xf41b782930462) (w 0x7c32682d905e2 0xbc4123805c810f 0x1714071805d85b2 0xdbc1498231001a)) (q (w 0x17ba058c2d905e2 0x177c370827b030a 0x3402e873b0492 0xbc403b82930462) (w 0x2c202ec01f05b2 0x1dc013801f010e 0xdfc30940338066 0x88c1ef843c810f))) (q (q (w 0x2c40fc83ee8163 0x2c61498231095e 0x81407d868300c1 0x1860ef83230ffe) (w 0x2c601e82490161 0x7541108137010d 0x10f42058205039e 0x1e1415182ab086e)) (q (w 0x8c438680610162 0x77c056829305c6 0x3842df4061807a 0x1842e286ed03be) (w 0x3416c864d05e2 0x1dc013801f00b2 0x1ffa030c1df0066 0xa4c1188551010a)))) (q (q (q (w 0x10f411083ee810b 0x1e1415182ab06fe 0xc8c01d80878162 0xa4c118870d010a) (w 0x193416c82f1007a 0x16403b85c50077 0x7c013803300c2 0x16f4191805d001a)) (q (w 0x18402c80270076 0x3400f80770066 0x8c43868086804f 0xce01e83230526) (w 0x1cfc00f841f0c99 0x16401382d905ce 0xee3fa82e8804f 0x38c26d84f50129))) (q (q (w 0xfbc0fc85930446 0x1b401d82930ffe 0x160c2aa8059001a 0xb64178803d005e) (w 0x141b7801f0c9a 0x140138581004e 0xee3fa82e6805f 0xf42aa8059005e)) (q (w 0x9c32682d905e2 0x5a4090402f803e 0xcc2c0405d839e 0xbc42aa800d00ee) (w 0xbc2c5801f0c9a 0x14013805905b2 0xf42aa80590076 0x9c32682d905e2)))))) (q (q (q (q (q (w 0x362d48005803e 0x1400687e90c65 0x360da8288800b 0xb64326801b05e1) (w 0x7e03d80e88037 0xeb2013c35f0a49 0x3cc366402f87c2 0xee1ea82848067)) (q (w 0x16619b83390031 0x18620282a707fd 0x11619b80590089 0xd8a036c209013d) (w 0x39203bc1fb0d7e 0x91c17840858346 0x1ec223408784ce 0xb42b7409581d6))) (q (q (w 0x2c6195826e813f 0x32e197832708f1 0x1ada066c7b107b1 0x1e9c32140d7842e) (w 0xf4c1b140e383f6 0x43610c81dc81cb 0x8b2091c13701e2 0x482093c0ef036a)) (q (w 0x4b60e781d103f2 0x4c617481eb05cd 0x1032099c1b50e71 0x155a0a5c0a70496) (w 0x18920a6c5430776 0x15fa0adc58d0776 0x12e20aec5ad0776 0x17120b4c3910382)))) (q (q (q (w 0x81c1ef41758776 0x2ea0c6c43b086e 0x7320ccc04f01de 0x12c05c419b8236) (w 0x6be0b683fe8357 0xae2086c1390219 0x87404a41cd87e2 0x796110837c812b)) (q (w 0x16da0bbc30302ed 0xed437741e78776 0x7ae11981ec83d3 0xea0f6c2330f09) (w 0x40c399403b878e 0x9e1aa802683e3 0x19603286eb0151 0x7420fac0d501cd))) (q (q (w 0xee42c94203823a 0x1c2c00d420f876a 0xeec30c401b868a 0x1a8412383ae8427) (w 0x85e1cb82f0842b 0x169a10cc19701e1 0x186210fc5ad076a 0x7040e84225876a)) (q (w 0x8ce05382f28463 0xdfa087c037021d 0x67438e42358bae 0x8de08e87a0833b) (w 0x194211ec07901d5 0x8561a282150ece 0x73a10cc2190eb5 0x58c1164243837e))))) (q (q (q (q (w 0x7aa123c1f903a6 0x29c0d541eb8072 0x8a4103871a8357 0xd0c0f54249845a) (w 0xbca0f5c2f305ea 0x98e1a4825f85be 0x48203ac07500fd 0x43c0a14025804a)) (q (w 0x50e0c5871e821f 0x1b5a132c04d0f89 0x1c2c31b426f809a 0x79e0f3862a84f3) (w 0x93a11ac3450469 0x7b2127c4370316 0x7b617882f3007a 0x6520bac1750b01))) (q (q (w 0xa4090419587c6 0x25c048845e8053 0x154c1da8556850b 0x17141da85be8513) (w 0x29c12582f6851b 0xa3e170864e8497 0x1782155c10b0f79 0x17742c742af84ba)) (q (w 0x79e0f385c08563 0x181c310862f0562 0x86e181821a8563 0x137424d81e7025d) (w 0xe7c1d0803f047e 0x56413b862b076a 0xac431783cb0792 0x56607a8192825f)))) (q (q (q (w 0x17ea0c9c69905cd 0x7fc0cd41e7876a 0x9de192827a8337 0x1c441a285d10e86) (w 0x116c25d8211082a 0x16ea108c0f3094e 0x145415a42b1800a 0x7ec11342cb894e)) (q (w 0x102c0728392859b 0x7ec0e981cf0232 0x4660ef869281cb 0x5ea169c2d30eb9) (w 0x197c1a6417b852e 0xbbe00284de85c3 0x141a179c1170ecd 0x8140fd82270362))) (q (q (w 0x464262811703ba 0x15ec00b8013001e 0x4c00b800f09ca 0xbd619c87568233) (w 0x4662a081190ac5 0xe7a186c2dd05cd 0x9aa189c3a10e56 0xd241194317822e)) (q (w 0x24419883ed05be 0x8ce27a80970136 0x142a01bc037016d 0xbcc0f082190eb2) (w 0x2b408b869303ba 0x3c08c83170afa 0x3e2bd8013002e 0x1dc4079830704e5))))))) (q (q (q (q (q (q (w 0xa1c18082ff06b6 0x3c13e82810472 0x3c11c85208027 0x137c3668500802f) (w 0x5c180835b0ee2 0x9f41408239050e 0xfb2009c013001e 0x83200bc0930132)) (q (w 0x9f414382810026 0x135c1894013801e 0xeec177411789c6 0xa0400985090aee) (w 0x466007828704fa 0x15dc00283b50039 0x137c08c84c50472 0x9f414380130a12))) (q (q (w 0x642009c00f0502 0x4a00ec60907ca 0x6415d81198022 0x1d20e5c2cf0396) (w 0xcb41c0405780ae 0x8360d882cc80eb 0x8660b681670459 0x36e06d81ef01bd)) (q (w 0x3920f7c35105f9 0x142f383b30476 0x5940b181d284e7 0x71c12880108503) (w 0xacc14c80508023 0x28c06140518636 0xa1e1f280ca838f 0x45e2da8707022d)))) (q (q (q (w 0x169419082bd0701 0xacc11585448567 0xac400422b8b4a 0x87a015c2f10c9a) (w 0xaf43d585a30bb2 0xace11585a50642 0xc1c17c8255043d 0x16cc14c833b0456)) (q (w 0xf3c1c942ef8566 0x494047823b01b2 0x67c17382e500de 0x112c38a843f032e) (w 0xb6416b815d020e 0xacc2d982ef0b46 0xcec141831d0456 0xa6402883210ac6))) (q (q (w 0x112083c5a10766 0x41c14c80458592 0x14602885aa820f 0x114200fc01f088d) (w 0x1442a28321057a 0x14402285a480a3 0x142d040458532 0x41c02280518b46)) (q (w 0x178c08b40458b5e 0x45e127843a820f 0xe22032c0fd00c9 0x116081838d008a) (w 0x107423c81fd0415 0x105421d81910316 0x15a092c4af0982 0x4a4017405785a2))))) (q (q (q (q (w 0x4ea017c14707fe 0x65c0ee413b84b2 0x15d20cbc1390572 0x4c283400f801e) (w 0xab4187869a8027 0x10ec21c818307f6 0xd8c14b86e5044e 0x67e0fd8697082a)) (q (w 0x7f6325818b0321 0x56a069c0d301d1 0xc240f840e9841e 0x7c61e382ca82b7) (w 0x492107c0910461 0xeec31e41258e16 0xed431342278b2e 0x8c606284a48457))) (q (q (w 0xecc04d853101c9 0x89c0ae824f800a 0x12141c00502ea 0x5140c3429982ba) (w 0x5160fd823b05c6 0x2c06d817301bd 0xa740bc80da8017 0x37e12d80c281b7)) (q (w 0x7141a980190025 0xe3c1c3844904a6 0xe4c120824501be 0xb94190800b01b6) (w 0x424139808f028a 0xa0c0a683090532 0xb64074822702ea 0x1594005c0050766)))) (q (q (q (w 0x37e115863c81b7 0x964146821f04e6 0x179c009823b04ce 0x36c04780a10146) (w 0x1ac18480050766 0x48a06dc1030016 0x37c091c13704d6 0x9ac078414d800a)) (q (w 0x141d98137032e 0x93c14440f18016 0x53400280f1051a 0x87a06dc00b01b6) (w 0x36c00580050246 0x36e13c81ec8017 0x57a078c2170321 0x1e1c2094123801e))) (q (q (w 0xd2408b405580aa 0x5363fb851d04f6 0x16ea0afc23905fd 0x5ce2e385b90016) (w 0x15a0bac3bd0ce1 0xaa439e405780e2 0xa9c152819082f3 0x65e25b827a830f)) (q (w 0x6160c2818b0749 0xd9c0c5c0fb03e9 0x18e03181c6838b 0xc7a0e3c2f50021) (w 0x2c32041ed81aa 0x11543bc808683eb 0x29c02380230652 0x2d405d82e7014a)))))) (q (q (q (q (q (w 0x17a431985e70476 0x2b418583b305b2 0x7d430e800505da 0xa8c1918708810f) (w 0xdfc326837d007a 0x17a431982f10e86 0x2640fa861d05b2 0x1a540f580b8814b)) (q (w 0xcfc3ec82d90f8a 0x26404980a50686 0xb642f48633010e 0x1722043c1f50c3a) (w 0x7d430e808701e6 0x89c3a580e0810f 0x21c320800501be 0x7e06a801e810f))) (q (q (w 0x2ea049c11d08bd 0x1d2052c0b504ca 0xd0c19f827b0b3e 0xd140fe40758f76) (w 0x95c033874c81bf 0xcac3d440e185f6 0x49410c87a483d7 0xdf43a18211064a)) (q (w 0x1c4c06f87110c96 0x166c1a2841501e6 0x16cc2d8859d0b52 0x7d600585a0824b) (w 0x4962d781250b4a 0xea41fb82b70601 0x5d409285a30272 0x168c38781250b46)))) (q (q (q (w 0x11240224125824a 0x4942a2830506b6 0x7d42d740458b4a 0x1162d280450b46) (w 0x8c2092c1e50c95 0xf5409287230446 0xf442ce85a90b5a 0xcac35287410e02)) (q (w 0x1142d984150b42 0x9ac022c59b0b62 0x5742d74125826e 0x1692092c051024a) (w 0x95418041398606 0x494022815d86d6 0x38618380e0808b 0xbf422183030895))) (q (q (w 0x4e2092c21d06d6 0x9fc11182fd0e46 0x10543ac833d0d66 0x4942d985270e6a) (w 0x16b410f80510b62 0x1142d3859d0b52 0xa4421340458b5e 0x166a028c32d06f2)) (q (w 0xc0c0e34045808a 0x71e14986bc8273 0x183c0f2c0870bfd 0x8462b0808683eb) (w 0xd540f642178136 0x87e0fb86f883db 0x10a113c2950e5d 0x10e18385910bb2))))) (q (q (q (q (w 0x15b2074c0e90009 0x2c2a7422b8382 0x2c30042318a9a 0xf4c08842398c22) (w 0x1424005805e8223 0xbfc0f7801080bf 0x5ac0e940118606 0x95e0ff87a5049f)) (q (w 0x92200dc01b0ac1 0x1daa0a9c19d02a6 0x1b12124c1cf0122 0xcfc12f4145828a) (w 0x6d60da829a84b7 0xcac0fd81450db1 0xaec00a8118828b 0xce402c8337002b))) (q (q (w 0x5600c801480b3 0xea00cc41b05c1 0xdb411e411987ca 0x9441838368847b) (w 0x161c002858884a3 0x9960fd86d884bf 0x99e1f386fb0805 0x1b740fb81bf0491)) (q (w 0x5ac0f4426b882a 0xd8c0b181ac83d3 0x58e0fc8219045a 0x8c01086a905d1) (w 0x192c15682e08047 0x74a0d6c4150872 0x80a04ec09d013e 0xb240e5409f812e)))) (q (q (q (w 0x80e06880128397 0x1d22139c11b0ff1 0x28413e427980b6 0xa5c1ec40a18146) (w 0x7ec21583630147 0xa0e388847884fb 0x28e0aa80a30ee9 0x95a0aac40b0851)) (q (w 0x6ac1424289811e 0x82a052c075014a 0xa0a0a6c14d0986 0xcb419281670e26) (w 0xd8c079806d045a 0x59e20a81fb0d2e 0x177c21e81290ecd 0x1db2094c3e3076a))) (q (q (w 0x7cc121403f807e 0x164c09485948417 0x14ac1b580e08253 0x16242c0855f01ea) (w 0x16642c3839501d2 0xcac2cb40e18252 0x161c07080e986fa 0x150c07980e881c3)) (q (w 0x16542c0858701c2 0x38410d858a81c3 0x1652074c1290b32 0x162c07485890016) (w 0x200a070c58701c2 0xcc2c340e98412 0x7ac015877c8067 0x2c2c58033028a)))))))) (q (q (q (q (q (q (q (w 0x16542c4808705b2 0x42015c5810b0e 0xc0c0e582610482 0x9541de855f02ee) (w 0x150c01985968023 0x162c2c08675060e 0x16341de802b0022 0x1f9c22b401181c2)) (q (w 0x1c9c1fc402b8136 0xbf2019c3e304ce 0x5fc1fc40e1867a 0x38400841298df6) (w 0x1143cb85968023 0xc0c183858b0a86 0x462c085870022 0x162c2c081450089))) (q (q (w 0x21c12f800b0766 0x16542c380110b12 0x3861f181068023 0x41e13783ed02a5) (w 0x9fc3db82090dc5 0x1acc1f187590e6a 0x1d6c0084177882a 0x7ae19586c282ff)) (q (w 0x1210dc3bb0009 0xed4002425f8772 0x53e0a7801084c3 0x129a0f1c1e30e2d) (w 0x8a41168207034e 0x620cec19d0f2a 0x43c0a440198522 0x69e00285f2821f)))) (q (q (q (w 0x33202bc0fd00ad 0xf2434d40cd878e 0x4a60c18128845b 0x7a08cc3e70231) (w 0x1054036401f86ce 0x6e00d808680db 0x42011c0990045 0xefc00840998376)) (q (w 0x6e60dc80108307 0x42034c0690021 0x77c008406b80d6 0x4de09b80108377) (w 0x4209ac1350021 0x4fc0f0401182a2 0x7fc13987a4827f 0x77e12b86ce82a3))) (q (q (w 0x7420f0c1ab020d 0x8604b80b70042 0x70a0b4c41102d1 0x53a139c2e90526) (w 0xfb20a7c1bb00d6 0x11e200bc017061a 0xcb41a3837104ce 0x1a343a34283882a)) (q (w 0x6ec0358307018e 0xa361ad85f0818f 0xa4630787a50c21 0x6fc0d48029039d) (w 0x122422d802983ee 0xe401e80b6852b 0xa6e04d85f28533 0x89630d8225034d))))) (q (q (q (q (w 0x76e09b81bb03b5 0x17ca14ec2250c26 0x58406682a38436 0x36c19e80a882c3) (w 0xb64193875301f6 0x10c42b881610be6 0xd8c14b806d040e 0x43420a81fb0856)) (q (w 0x175402285bd033e 0x184c30d861d053a 0x6ec33340a9844a 0x186c10981a681b7) (w 0x2a6054861f01b6 0x9ea086c1f70485 0xec1ea81a90126 0x5861a2824a8127))) (q (q (w 0x16e20d3c36b0129 0x2a430142138562 0xdac10e84428153 0x4842458510844b) (w 0x92e18887288487 0xbaa064c1bb0191 0x26c22b81eb0222 0xd8404a41118656)) (q (w 0x90c13e429d8212 0x1ac07d80c88487 0x112c112427d860e 0xca43e6812c854b) (w 0x70416e830d05d2 0x2ec01180350b9e 0xa9e079809b0c92 0x15bc197816b019d)))) (q (q (q (w 0x1b0403b809d03a6 0x1b7a0b5c09b03f6 0xc8407f81ed0396 0x106412181a883db) (w 0x33403b42438e3e 0x25c1214077821a 0x12a40db82c300ee 0x15e41148181052a)) (q (w 0x6de0fd80f302c6 0x180c06d82a70a9d 0x21a114c391000a 0x90e30c860b028a) (w 0xed430981450c4d 0x8a611483b30486 0x2a430e816b0aa1 0x8a609282288487))) (q (q (w 0xc24084806b0191 0x5ae0b581f48193 0x8a400580c90a9e 0x4442a34229824a) (w 0x16f41d981f501b6 0x49411481730426 0x71411e80148453 0x4d408a41018202)) (q (w 0x87407d80c103aa 0x4d6114806b0376 0x6dc12483fb0295 0x1c7c3e481bf03f6) (w 0x3cc356818102c6 0x4d42a685ff0d56 0x17342fb84310be6 0x8a42dc85f10bea)))))) (q (q (q (q (q (w 0x52e14e8135824a 0x204038807900bd 0x34a03cc1050106 0x6e40ab86d300f6) (w 0x41400f80790132 0x49c29982d500d2 0x8741b081fb001e 0x52c2a685fb0bfe)) (q (w 0x4d409282290b72 0x7e11485f503ce 0x42c13483370271 0x3c16a80690556) (w 0x7c02240798606 0x184c1308602803f 0x20609b817480f7 0x5140fa40d3803e))) (q (q (w 0x34c121801f0306 0x5bc09181d681a7 0x1ac0dd814f0022 0x151c008c1370306) (w 0x34c2de85c90222 0x1ba2069c01f0306 0x7a082c30304aa 0x4140b540118022)) (q (w 0x414008854f003e 0x5cc069800b003e 0x34e00f80d3020a 0x20a082c09b03d5) (w 0x1be07e806f0132 0x129a04cc0d30089 0x58c0d184910052 0x7ec079857900ea)))) (q (q (q (w 0xa4008854c8053 0x16e415285f103ea 0x17ec2f985cd0bee 0x1bc03240298132) (w 0x14cc1b082d500d2 0xa400781fb024e 0x442a685ff0bf6 0x11404c85b90132)) (q (w 0x181430b871e8023 0xa61dd821b041a 0xa4312825f0c15 0x46c1e684070832) (w 0xcac0fd81c90856 0x4421882a503ea 0x1864112807a8053 0x16ea014c44b0052))) (q (q (w 0x4410d8029054a 0x69a014c0290b8a 0x252032c02901fe 0x182c00886d501da) (w 0x7ec1b0800b0b76 0xa400585bb03ea 0x1960ae802980ca 0x180c2dd83bd0289)) (q (w 0xa40fa80110436 0xe9c369406980ca 0xbd4129805e80df 0xa40c58309077a) (w 0x874034810306c2 0x1bc0eb405f80ca 0x15bc102823b01ca 0xd840fa81fb059a))))) (q (q (q (q (w 0x17c2a7813f0136 0x86c03485bb0362 0xa603280290022 0xecc02fc1450b89) (w 0x2c00280870c32 0xa603280290c16 0x176a030c061058d 0x5b42a482b50e5a)) (q (w 0x19633083ff057e 0x17fc014c0290089 0x8640f9814280d3 0x4cc006815906b2) (w 0x80a006c3bb01ea 0x5c40b780d90062 0x20c03f818f037a 0x19c16881150063))) (q (q (w 0x5403880570482 0x3ec0e28533047a 0x17ec2fb8431001a 0xa410e80110be6) (w 0x17fa006c0290b72 0x15340d880f30d5a 0x17cc2fd800d0b72 0x3602280290022)) (q (w 0x18c1de813b0025 0x39c06880950612 0x1ab4076854d06c2 0x17ec006820d040a) (w 0x16e400880690052 0x4fc0ec400d8052 0x1a41068205015a 0xa400680110bf6)))) (q (q (q (w 0x16e2006c0290b72 0x442fd800d0362 0x148a006c0450052 0xba2008c0010fe2) (w 0xca40e140298386 0xcbc066406985d2 0x17aa037c42b0852 0x50c106407583c6)) (q (w 0x66c066407b8ebe 0x74c01680be80ff 0xcac2fe40838ade 0x7b430d40998c82) (w 0x69420140998132 0x34e1f38286819b 0x3660fb81ff0941 0x1492072c3650029))) (q (q (w 0x3f618183f503de 0xc0c1fa81ef0029 0x40e0078156802b 0x282085c00f02bd) (w 0x1b042fe400f801e 0x19042e385590132 0x15da050c0c70133 0x16e02d80bd011a)) (q (w 0x15c36a80f50a75 0x30c320874703f6 0x18c021852500b6 0x28407d825106ca) (w 0x264183861b0b8e 0xbd407e40438c76 0x10c084830506b6 0x87408040438132))))))) (q (q (q (q (q (q (w 0x4ac094814680b7 0x28604d85b88133 0x64205ec23309c1 0x20a063c3e50696) (w 0xcbc193809b03f6 0x19042ac862f0bfa 0x18ec32080c70b8e 0x20e021860d0c86)) (q (w 0x18342ac84610bf9 0x1b3a041c0830086 0x3d61a4864b03fa 0x1ce03983dd053d) (w 0x171c32087970bf9 0x87407340fd8ab2 0x1494122807281cf 0x4ec12981030026))) (q (q (w 0x72c04a83bd039a 0x39c06b80d101aa 0x186c041836101fe 0x1564360832101fa) (w 0x18342fe80870b8e 0x5ec21440138086 0x1952039c4150d2e 0x1041d683af04b2)) (q (w 0x21a020c3bd04a6 0x10c30685fd01c6 0x90401840838b8e 0x40403882d100ae) (w 0x6d4047853b00ce 0x87406d80fb04ca 0x17f4043832b03f6 0x171c04180130c76)))) (q (q (q (w 0x1972018c0430c1a 0x9a021c30900d6 0x1641c4838f059e 0x424184844902b6) (w 0x9e018861b0026 0x87407580410129 0x186c084802706c2 0x16a020c0130062)) (q (w 0x9c184836105a6 0x10400980310c36 0x9e192821e8027 0x187a018c0af05ed) (w 0x148a020c601042e 0x5940d7405780da 0xf941a3843680b3 0x68420480c480b7))) (q (q (w 0x1c61c885cc80cf 0x4c14081e903a5 0x194c2fc81d28107 0xe7c01f83a0812b) (w 0xf8c02c8082807f 0x125c11b845480b3 0x95c0c286ce8107 0x9aa068c10d0eb2)) (q (w 0x1b7413180f5014e 0x5540e740d5882a 0xa5c119851281af 0x8ca051c7750146) (w 0x5443d28223052e 0x36e0fd819f0d2e 0x1912071c00d0c51 0x4dc10a40e7801a))))) (q (q (q (q (w 0x1464392811681d7 0x1bec003814681fb 0x14e430a4007882a 0x5ec10f40ff8792) (w 0x342e541018eea 0x446006861e8207 0x35a08ac00d0c6d 0x17aa06bc1ff049e)) (q (w 0x18420241178502 0x2ac010406183e2 0x2d401a80ba8237 0x33616280cc8247) (w 0x14a092c0030155 0xdd423380bb0246 0xc08d40538e4a 0x3143cd80188237))) (q (q (w 0x3a410484030c12 0x660d1808507ce 0x189a042c00d0c7d 0x3a60f2860f0102) (w 0x65a034c08b00d1 0x49e191820100b6 0x1d0c1be80290669 0x104c20d843306fe)) (q (w 0x22c0a0828b0f36 0xd408381c1041e 0x67413780b50176 0x3cc0a984f5099e) (w 0x115411081228053 0x104416e8651039e 0x9b4138834d0262 0x125c0878061023a)))) (q (q (q (w 0x129425084ed09fe 0x4bc1dd81b10032 0x18f4009820b0332 0x26c2e480290c46) (w 0x17a431980e70bfe 0x66074801305da 0x102c0df8293024d 0x74422b86c703a6)) (q (w 0xa3c0f040298136 0x7d201ac34501e6 0x1940e740198032 0x16d405d840f0282) (w 0xf8c00983b901c2 0x192030c11d0136 0x1d40d080330582 0x1b82032c3e30772))) (q (q (w 0x73c0c9840b06e6 0x1b22030c06100ca 0x17604d816900ba 0x133c00b808b04e5) (w 0x174243848f089e 0x2ec09180230136 0x45a02ec09b016a 0x27404c8149037e)) (q (w 0xee4026811d013e 0x8fa032c0130136 0x103c01f822f07d2 0xc00080ab0042) (w 0x125425284db08ba 0x86097820b08b6 0xa6438180370745 0x103c0e083ed006f)))))) (q (q (q (q (q (w 0x11642438021025a 0x86105812f094a 0xdc2e78769016d 0x74c20781c1023e) (w 0x91c0fc80ef039e 0x135c27d40218042 0xe7c1548313069a 0x10e421e84070836)) (q (w 0x26c01083eb0412 0x17a415385c88043 0xa201bc5ff0036 0xee404d805900c2) (w 0x18f4009801b00ca 0xfb200dc5e90c66 0x48c267801700d2 0x3cc324870502a6))) (q (q (w 0x17fc04d80370036 0x5e31985e90032 0x3bc29e835b00f1 0x172401083b300ba) (w 0x7d4043861d0bd2 0xd6c3ae80148037 0x17240cc853d05aa 0x26c0fa83030036)) (q (w 0x6400b861d0bfe 0x1a9200ac01301ce 0x192c2c281190506 0x1a1c09240178de6) (w 0x1c940298123016a 0x9fc0c880cd06ea 0x5c36783e704ce 0x4bc12b810d082a)))) (q (q (q (w 0x89c1a387308033 0xbac0e3802d017e 0xcac082802b05b6 0x95c09785b90efa) (w 0x6e0508015082a 0x6a2010c10d03bd 0x35436784e30e9e 0x1441d586dd00b6)) (q (w 0x192c0108097082a 0xdbc07f80df068a 0x5e401882348053 0x9c0a6402d868a) (w 0x84014802d045a 0x37c29c864b00a2 0x6c1d580ff068a 0x6e00a841506de))) (q (q (w 0x9e3f4807102cd 0x184200dc0150036 0x38c0408029801a 0x1802018c0130036) (w 0xc410b8037801a 0x6200dc0130036 0x171400983b504ba 0x2e200cc0150036)) (q (w 0x6141ba803d0072 0x4840d486cf0066 0x1c8c392848f08aa 0x1b8436e825d04fe) (w 0x4c1da83e30eb2 0x25c04885c5082a 0x5400d812f0032 0x4a00cc0130206))))) (q (q (q (q (w 0x643cb8027006e 0xc9434b4019802a 0xa1422a827b01b2 0x192c0288021012e) (w 0x37c1a28167051e 0x5841d587af01fe 0x9da013c36f082a 0x9c01b4031865a)) (q (w 0x6c00c8013042e 0x1742dc4019802a 0x94015401b80e2 0xd340c3840100fa) (w 0x3e40c88189062a 0x120437d83e7018a 0x1a1c244845b0a06 0x2dc055847308f6))) (q (q (w 0x105400180010046 0x5fa000c10d01ae 0x84150817d07ee 0xcbc379819105c2) (w 0x35c218832701a6 0x1c40098103021a 0xf5406740038b7e 0xc352845705d6)) (q (w 0x5406b85b90002 0x6c00980190206 0xa3417e40018b8a 0x17cc001c5f10606) (w 0x6000809b0032 0x122423d811b0241 0x103c26a84dd03a2 0x5e414c8617047e)))) (q (q (q (w 0x1d6406b80d10042 0x4c0818013076a 0x400a80a10b8a 0xbb40b985bc8003) (w 0x8e00580368037 0x170400c801b0001 0xbc4053824c8003 0x9d41a482df04c6)) (q (w 0x26c04e80948037 0x136c27a801b0662 0x1e9404486dd07aa 0x7ec20a806d0d2e) (w 0x8c00940258fd2 0x4c01281110047 0x1fa41578176804b 0xdc015c013076a))) (q (q (w 0x96009802504c2 0x4c019c00b0bf5 0x40128619004a 0xa012c0150032) (w 0x6414d80250136 0x4bc03680948073 0xfe0fd809d01ae 0x401c80250006)) (q (w 0x6401f85f3002a 0xe401280150002 0x18440f68264807f 0xe401f8111001a) (w 0x4c00c8001004a 0x6c400e4001802a 0x1b403b80cb0776 0xcbc06b812f0416))))))))) (q (q (q (q (q (q (w 0x4c04d839104ca 0xe001801983f6 0x16ec012c3030ced 0xe00a80010006) (w 0x70404580d100a9 0x135c22a80b5047e 0x9fc1a0872506ea 0x99c026804b0322)) (q (w 0x5c367800707ce 0xeec08680d7025e 0x1e009841500b6 0x16f200bc6cf002d) (w 0x171200cc5f30032 0xe6097807102ce 0x59c01c80a1000d 0x4038812f0032))) (q (q (w 0x15a001c003002a 0x35c03b400783f6 0xfb402680828033 0x12843ac828b0456) (w 0xeec01084a5094e 0x1b741db8007021a 0x13aa01cc013082a 0x99c1a5804f04fe)) (q (w 0xe40fe806707ce 0xedc086800701ea 0x105400986dd0776 0xedc06b80068073) (w 0x98c3a98072800f 0x54c03f80af0822 0xa5c00382330146 0x7ec34b836300da)))) (q (q (q (w 0x1c41b784150b72 0xfe009800b0bee 0xac36a80b301b5 0x13600983bb03f6) (w 0xef407c81b3005d 0x1b9c08c804b0356 0x1284379847f08aa 0xdbc07a86cf08b2)) (q (w 0xbe1dd800b0bee 0xf540ca80bd0495 0x6fc10f87750202 0x4c063800b06de) (w 0x12c13f8772809f 0x3d4017806707ce 0x25c048804d009e 0x17dc038836f0072))) (q (q (w 0x105436e83bb0016 0xc009803f018e 0x1712005c0150002 0x6a003c0ff000e) (w 0x14407e822d09ae 0x14e41a28027005a 0x1c30c841501be 0xa8c009400781fe)) (q (w 0xf1200dc761000e 0x96c17b809307f6 0xa3c05780b30eea 0xd43c08021002e) (w 0x29406f8539068a 0x1b741dd80ff0036 0x1d8400380c7082a 0x54001800b0026))))) (q (q (q (q (w 0x26c01b40038002 0x212003c0130006 0xa2005c0130006 0x3b415e83210dbe) (w 0x7ec36a807b0db2 0xeec08680d7022a 0x5400381030026 0x4009800b0006)) (q (w 0x2e0428012800f 0x5e0cd840b0db9 0x4c00586af0205 0x5400980070222) (w 0x8c000c0030002 0x3402040078006 0x400180070026 0x153a001c5570003))) (q (q (w 0x156a003c001004a 0x15742a685470162 0x1c2a88013001a 0xb6407840078002) (w 0x417682308017 0x42a88013000e 0x34075855c802b 0x1c00a80010306)) (q (w 0x9842a640158026 0x4c00380150aa6 0x153200ac0010aae 0x4c00180070436) (w 0x324000c001002a 0x1e0ed80008007 0xd1410880dd0c99 0x94407240158d72)))) (q (q (q (w 0x98431f401b860e 0x1c00f86010c52 0x542fa40218026 0x16e40058212802b) (w 0xa24060400b868a 0xcb419280fb031a 0x1ac00581fb0d2e 0x2b40048345002a)) (q (w 0x105400081bb000e 0x10c054400b8042 0x7d400081bb0016 0xf4400186028017) (w 0x184420a85f103f6 0x2c0098007003e 0xe0fa800b0b76 0xe001827d0001))) (q (q (w 0x18c13c808d0215 0x3a003c00101f6 0x1c000801b0d1a 0xc2003c001060e) (w 0x1a843a9803d0d16 0x1fc20881c10cae 0x14410383250232 0x14e41a286970f4a)) (q (w 0x2406f84150f02 0x7ec0018001015a 0x3e003860e8017 0x17c430880b10b75) (w 0x400980a9001a 0x30a00ac007001e 0x54404780470cc6 0x1054084806f0032)))))) (q (q (q (q (w 0xcbc03681ad040e 0x17c40fd8697064e 0x3c00180ad0012 0x41b785bb0c0e) (w 0x4c00680150472 0x7401d4019800e 0x6b410380190362 0x1a5c193832f00da)) (q (w 0x342f882390522 0x541b785bb03f6 0xc00080ad0012 0x3c00386070026) (w 0x3c00285fa801f 0x3c00285fe802b 0x400580a88033 0x17dc0068601000e))) (q (q (w 0x64009800f000a 0x774024813c8017 0x1284089822b07da 0x120c102820701ee) (w 0x5c10686d50022 0x540d880890056 0x7ec036800b06de 0x2b40048019082a)) (q (w 0x3430080030002 0x4c00780050bee 0x1600780050b72 0xc00283bb0c15) (w 0x7d2004c0070026 0xeec2fd400b800e 0x17c0098003000a 0xc00283bb0766)))) (w 0x22005c00b0026 0x2c05483bb0066 0xc00980070002 0x45000a))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h75 h78 h79 h91 h96 h100 h114 h120 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2533235 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1524 u14 14),(R (R Z2883 u64 64) u184 184),(R Z4123 u106 106)⟩,⟨Z404,(R u101 Z1894 101),Z3471,Z404⟩,⟨(R u79 Z808 79),(R (R (R Z2222 u75 75) u105 105) u123 123),Z3756,(R u79 Z808 79)⟩,⟨(R u21 Z1131 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4019 u96 96),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z38 1),Z1609,Z3166,Z4148⟩,⟨(R u78 Z486 78),Z1958,Z3521,(R u78 Z486 78)⟩,⟨(R Z906 u50 50),Z2329,Z3866,(R Z906 u50 50)⟩,⟨Z1189,(R (R Z2616 u59 59) u179 179),(R (R Z4039 u90 90) u106 106),Z1189⟩⟩,⟨⟨(R u65 Z126 65),(R u114 (R u100 Z1750 100) 114),(R (R Z3259 u123 123) u125 125),(R (R Z4165 u124 124) u126 126)⟩,⟨(R Z612 u75 75),Z2025,Z3611,(R Z612 u75 75)⟩,⟨Z1001,Z2385,Z3921,Z1001⟩,⟨(R u57 Z1245 57),(R u100 Z2683 100),(R Z4073 u96 96),(R u57 Z1245 57)⟩⟩,⟨⟨Z181,(R u100 Z1865 100),Z3328,Z181⟩,⟨(R u79 Z760 79),(R u57 Z2080 57),Z3663,(R u79 Z760 79)⟩,⟨Z1076,(R u79 Z2418 79),(R Z3983 u90 90),Z1076⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z2806,(R Z4095 u120 120),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1562,(R u57 Z2924 57),Z4128⟩,⟨(R u1 Z420 1),(R u101 Z1901 101),Z3489,(R u1 Z420 1)⟩,⟨(R u78 Z816 78),(R u100 Z2267 100),Z3773,(R u78 Z816 78)⟩,⟨(R u21 Z1143 21),Z2484,Z4024,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4153⟩,⟨(R (R Z533 u15 15) u27 27),(R u37 Z1969 37),Z3546,(R (R Z533 u15 15) u27 27)⟩,⟨Z936,Z2340,Z3895,Z936⟩,⟨Z1194,Z2639,(R Z4044 u90 90),Z1194⟩⟩,⟨⟨Z147,Z1782,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),Z147⟩,⟨(R Z616 u75 75),(R u100 Z2042 100),Z3633,(R Z616 u75 75)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2394,Z3926,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1296,(R u37 (R u21 Z2716 21) 37),(R (R Z4077 u96 96) u126 126),Z1296⟩⟩,⟨⟨(R u100 Z186 100),(R u100 Z1869 100),Z3357,(R u100 Z186 100)⟩,⟨(R u79 Z774 79),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3670,(R u79 Z774 79)⟩,⟨(R u21 Z1081 21),(R u79 Z2426 79),Z3989,(R u21 Z1081 21)⟩,⟨(R u21 Z1458 21),Z2823,(R Z4099 u126 126),(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1579 u15 15) u27 27),(R u57 Z2928 57),Z4132⟩,⟨Z462,(R u37 Z1908 37),Z3496,Z462⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z2281 37),Z3813,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1166 85),(R Z2511 u50 50),Z4029,(R u85 Z1166 85)⟩⟩,⟨⟨Z87,(R u37 (R u1 Z1666 1) 37),Z3211,(R Z4157 u124 124)⟩,⟨Z567,(R u101 Z1985 101),Z3598,Z567⟩,⟨(R Z960 u27 27),(R Z2351 u14 14),Z3904,(R Z960 u27 27)⟩,⟨Z1200,(R (R Z2646 u113 113) u123 123),(R (R Z4048 u90 90) u126 126),Z1200⟩⟩,⟨⟨(R Z163 u36 36),(R u100 Z1796 100),Z3319,(R Z163 u36 36)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z2050 100),Z3641,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1040,Z2409,Z3931,Z1040⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 (R u85 Z2742 85) 101),Z4083,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1875 37),Z3418,(R u78 Z288 78)⟩,⟨Z795,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3745,Z795⟩,⟨(R u85 Z1104 85),Z2437,Z4000,(R u85 Z1104 85)⟩,⟨Z1500,Z2850,(R Z4114 u106 106),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 (R u79 Z1596 79) 91),(R u57 Z3112 57),(R Z4137 u120 120)⟩,⟨Z474,(R u101 Z1933 101),Z3505,Z474⟩,⟨Z883,(R Z2299 u173 173),Z3821,Z883⟩,⟨(R u85 Z1171 85),Z2606,Z4033,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4161⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z2000 101),Z3606,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z980 91),(R u78 Z2370 78),(R Z3914 u120 120),(R u91 Z980 91)⟩,⟨Z1214,Z2656,(R (R Z4068 u96 96) u106 106),Z1214⟩⟩,⟨⟨Z175,(R u100 Z1801 100),Z3323,Z175⟩,⟨(R u78 Z718 78),(R u57 Z2067 57),Z3647,(R u78 Z718 78)⟩,⟨(R u21 Z1052 21),Z2414,(R Z3937 u124 124),(R u21 Z1052 21)⟩,⟨(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123),(R Z2776 u50 50),Z4089,(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1882 37),Z3428,(R u79 Z335 79)⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z2217 u105 105) u123 123),Z3752,(R (R Z801 u14 14) u15 15)⟩,⟨(R u85 Z1111 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4013 u126 126),(R u85 Z1111 85)⟩,⟨Z1511,Z2862,(R Z4119 u106 106),Z1511⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R Z2884 u64 64) u184 184),Z4124⟩,⟨Z405,(R u101 Z1895 101),Z3473,Z405⟩,⟨(R u79 Z810 79),(R u100 Z2254 100),Z3757,(R u79 Z810 79)⟩,⟨(R u21 Z1133 21),Z2473,Z4020,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z39 1),Z1614,Z3168,Z4149⟩,⟨(R u78 Z496 78),(R u37 Z1959 37),Z3522,(R u78 Z496 78)⟩,⟨(R Z908 u50 50),Z2330,Z3868,(R Z908 u50 50)⟩,⟨Z1191,(R (R Z2618 u59 59) u179 179),(R Z4040 u90 90),Z1191⟩⟩,⟨⟨(R u65 Z130 65),(R u100 Z1751 100),(R (R Z3260 u123 123) u125 125),(R Z4166 u124 124)⟩,⟨(R Z613 u75 75),Z2026,Z3612,(R Z613 u75 75)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2387,Z3922,(R (R Z1011 u28 28) u148 148)⟩,⟨(R Z1256 u27 27),(R u114 (R u100 Z2689 100) 114),(R Z4074 u96 96),(R Z1256 u27 27)⟩⟩,⟨⟨(R u100 Z182 100),(R u100 Z1866 100),Z3351,(R u100 Z182 100)⟩,⟨(R u79 (R Z771 u75 75) 79),Z2135,Z3665,(R u79 (R Z771 u75 75) 79)⟩,⟨(R u21 Z1077 21),Z2420,(R Z3984 u90 90),(R u21 Z1077 21)⟩,⟨(R u21 Z1449 21),Z2811,(R Z4096 u120 120),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1574 u15 15) u27 27),(R u57 Z2925 57),(R Z4129 u120 120)⟩,⟨(R u1 Z421 1),(R u101 (R Z1904 u69 69) 101),Z3491,(R u1 Z421 1)⟩,⟨(R u78 Z818 78),(R (R Z2272 u106 106) u124 124),Z3774,(R u78 Z818 78)⟩,⟨(R u21 Z1144 21),Z2485,Z4025,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4154 u120 120)⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 Z1970 37),Z3557,(R (R Z538 u15 15) u27 27)⟩,⟨Z943,Z2341,Z3900,Z943⟩,⟨Z1195,(R (R Z2641 u113 113) u123 123),(R Z4045 u90 90),Z1195⟩⟩,⟨⟨Z149,Z1785,(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),Z149⟩,⟨Z617,(R u100 Z2044 100),Z3635,Z617⟩,⟨Z1023,Z2399,Z3927,Z1023⟩,⟨Z1305,(R u37 (R u21 Z2719 21) 37),(R Z4078 u96 96),Z1305⟩⟩,⟨⟨(R u100 Z187 100),(R u100 Z1870 100),Z3359,(R u100 Z187 100)⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3689,(R u79 (R Z775 u75 75) 79)⟩,⟨(R u21 Z1083 21),(R u79 Z2427 79),Z3991,(R u21 Z1083 21)⟩,⟨(R Z1470 u157 157),Z2824,(R Z4100 u126 126),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 (R u79 Z1591 79) 91),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4134⟩,⟨Z463,(R u37 Z1910 37),Z3498,Z463⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z2284 37),Z3816,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1167 85),(R u114 (R Z2590 u113 113) 114),(R Z4030 u120 120),(R u85 Z1167 85)⟩⟩,⟨⟨Z88,(R u37 (R u1 Z1672 1) 37),Z3227,(R Z4158 u126 126)⟩,⟨Z576,(R u101 Z1986 101),Z3601,Z576⟩,⟨(R Z962 u27 27),(R Z2353 u14 14),(R Z3907 u106 106),(R Z962 u27 27)⟩,⟨Z1201,Z2647,(R Z4049 u90 90),Z1201⟩⟩,⟨⟨(R Z164 u36 36),(R u100 Z1797 100),Z3320,(R Z164 u36 36)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2052,Z3642,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u21 Z1044 21),Z2411,Z3933,(R u21 Z1044 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2753,Z4084,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z293 78),(R u37 Z1878 37),Z3424,(R u78 Z293 78)⟩,⟨Z796,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3746,Z796⟩,⟨(R u85 Z1107 85),Z2439,Z4004,(R u85 Z1107 85)⟩,⟨Z1501,Z2852,(R Z4115 u106 106),Z1501⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u91 Z1597 91),(R u57 Z3117 57),(R Z4138 u124 124)⟩,⟨Z475,(R u101 Z1934 101),Z3506,Z475⟩,⟨Z894,(R u101 Z2304 101),Z3823,Z894⟩,⟨Z1182,Z2610,(R (R Z4035 u90 90) u96 96),Z1182⟩⟩,⟨⟨(R u1 Z102 1),Z1712,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z4162 u120 120) u124 124)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2009,Z3608,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z982 91),(R (R Z2376 u106 106) u126 126),(R Z3915 u124 124),(R u91 Z982 91)⟩,⟨Z1220,Z2665,(R Z4069 u96 96),Z1220⟩⟩,⟨⟨(R u100 Z176 100),(R u100 Z1857 100),Z3325,(R u100 Z176 100)⟩,⟨(R u78 Z719 78),(R u57 Z2070 57),Z3649,(R u78 Z719 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u79 Z2415 79),(R Z3938 u126 126),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123),(R Z2778 u50 50),Z4090,(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123)⟩⟩,⟨⟨(R Z349 u69 69),(R u37 (R Z1888 u5 5) 37),Z3430,(R Z349 u69 69)⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z2218 u75 75) u105 105),Z3753,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1112 85),(R (R Z2457 u44 44) u176 176),(R Z4014 u126 126),(R u85 Z1112 85)⟩,⟨Z1513,Z2863,(R (R Z4120 u106 106) u120 120),Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1553,(R (R Z2885 u64 64) u184 184),Z4126⟩,⟨(R u1 Z408 1),(R u101 Z1896 101),Z3475,(R u1 Z408 1)⟩,⟨(R u79 Z812 79),Z2256,Z3765,(R u79 Z812 79)⟩,⟨(R u21 Z1140 21),Z2478,Z4021,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z41 1),Z1620,Z3178,(R Z4150 u120 120)⟩,⟨Z516,(R u37 Z1960 37),Z3524,Z516⟩,⟨(R u114 Z922 114),Z2332,Z3870,(R u114 Z922 114)⟩,⟨Z1192,(R (R Z2619 u59 59) u179 179),(R Z4041 u90 90),Z1192⟩⟩,⟨⟨(R Z139 u75 75),(R u114 (R u100 Z1754 100) 114),(R Z3261 u125 125),(R Z4167 u126 126)⟩,⟨(R Z614 u75 75),Z2031,Z3613,(R Z614 u75 75)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2388,(R Z3923 u90 90),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1293,Z2700,(R (R Z4075 u96 96) u120 120),Z1293⟩⟩,⟨⟨Z184,(R u100 Z1867 100),Z3352,Z184⟩,⟨(R u79 (R Z772 u75 75) 79),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3666,(R u79 (R Z772 u75 75) 79)⟩,⟨(R u21 Z1078 21),(R u79 Z2421 79),(R Z3987 u96 96),(R u21 Z1078 21)⟩,⟨(R u21 Z1452 21),Z2814,(R Z4097 u124 124),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1576 u15 15) u27 27),(R u57 Z2926 57),(R Z4130 u124 124)⟩,⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R u37 Z1906 37),Z3493,(R (R (R Z455 u75 75) u89 89) u105 105)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2276,Z3810,(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1154 u151 151),Z2486,Z4027,(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z3183 u58 58) u190 190),(R Z4155 u120 120)⟩,⟨Z565,(R u37 Z1972 37),Z3559,Z565⟩,⟨Z946,Z2343,(R Z3901 u90 90),Z946⟩,⟨Z1197,(R (R Z2642 u113 113) u123 123),(R (R Z4046 u90 90) u120 120),Z1197⟩⟩,⟨⟨Z155,(R Z1787 u36 36),Z3317,Z155⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z2046,Z3637,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z1024,(R Z2404 u15 15),(R Z3929 u106 106),Z1024⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 (R u21 Z2720 21) 37),(R Z4081 u106 106),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z284 78),(R u37 Z1873 37),Z3412,(R u78 Z284 78)⟩,⟨Z777,Z2170,Z3694,Z777⟩,⟨(R u21 Z1085 21),(R u79 Z2428 79),(R Z3996 u106 106),(R u21 Z1085 21)⟩,⟨(R u85 Z1475 85),Z2829,Z4101,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1592 91),(R u57 Z3106 57),Z4135⟩,⟨Z469,(R u37 Z1911 37),Z3500,Z469⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z2287 37),Z3817,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1169 85),Z2594,(R Z4031 u124 124),(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u37 (R u1 Z1677 1) 37),Z3231,(R Z4159 u126 126)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1996 101),Z3602,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z970 91),(R Z2354 u14 14),Z3909,(R u91 Z970 91)⟩,⟨Z1202,Z2652,(R Z4065 u96 96),Z1202⟩⟩,⟨⟨Z172,(R u100 Z1799 100),Z3321,Z172⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z2055 100),Z3644,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u21 Z1046 21),(R u79 Z2412 79),Z3935,(R u21 Z1046 21)⟩,⟨(R u91 (R (R Z1388 u75 75) u89 89) 91),Z2767,Z4085,(R u91 (R (R Z1388 u75 75) u89 89) 91)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1879 37),Z3425,(R u79 Z331 79)⟩,⟨Z797,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3747,Z797⟩,⟨(R u85 Z1108 85),Z2444,(R Z4010 u120 120),(R u85 Z1108 85)⟩,⟨Z1504,(R Z2855 u120 120),(R Z4117 u106 106),Z1504⟩⟩⟩,⟨⟨⟨Z35,(R u91 (R u79 Z1598 79) 91),(R u57 Z3118 57),(R Z4139 u126 126)⟩,⟨Z479,(R u101 Z1941 101),Z3517,Z479⟩,⟨Z897,(R u101 Z2311 101),Z3825,Z897⟩,⟨Z1187,Z2613,(R Z4036 u90 90),Z1187⟩⟩,⟨⟨(R u1 Z103 1),(R Z1734 u36 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z4163 u120 120) u126 126)⟩,⟨Z605,Z2011,Z3609,Z605⟩,⟨Z985,Z2382,(R Z3916 u126 126),Z985⟩,⟨(R (R Z1230 u96 96) u120 120),(R u114 (R u100 Z2676 100) 114),(R Z4070 u96 96),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z179,(R u100 Z1859 100),Z3326,Z179⟩,⟨(R u78 Z720 78),(R u57 Z2074 57),Z3651,(R u78 Z720 78)⟩,⟨(R u85 Z1060 85),Z2416,Z3939,(R u85 Z1060 85)⟩,⟨(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123),(R u114 Z2798 114),Z4091,(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123)⟩⟩,⟨⟨(R Z376 u136 136),(R u101 Z1890 101),Z3445,(R Z376 u136 136)⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R Z2219 u75 75) u105 105) u123 123),Z3754,(R u79 (R u78 Z805 78) 79)⟩,⟨Z1129,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4016,Z1129⟩,⟨Z1515,(R (R Z2880 u64 64) u184 184),(R (R Z4121 u106 106) u124 124),Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1557,(R u57 Z2923 57),Z4127⟩,⟨(R u1 Z414 1),(R u101 Z1898 101),Z3488,(R u1 Z414 1)⟩,⟨(R u78 Z814 78),(R u100 Z2258 100),Z3769,(R u78 Z814 78)⟩,⟨(R u21 Z1142 21),Z2483,(R Z4023 u106 106),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z42 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4152 u126 126)⟩,⟨Z521,(R u37 Z1961 37),Z3525,Z521⟩,⟨(R Z930 u90 90),Z2335,Z3872,(R Z930 u90 90)⟩,⟨Z1193,Z2627,(R Z4043 u90 90),Z1193⟩⟩,⟨⟨Z141,Z1765,(R (R Z3263 u123 123) u125 125),Z141⟩,⟨(R Z615 u75 75),(R Z2033 u36 36),Z3632,(R Z615 u75 75)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2390,(R Z3925 u96 96),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1294,(R u37 (R u21 Z2710 21) 37),(R (R Z4076 u96 96) u124 124),Z1294⟩⟩,⟨⟨(R u100 Z185 100),(R u100 Z1868 100),Z3353,(R u100 Z185 100)⟩,⟨(R u79 (R Z773 u75 75) 79),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3668,(R u79 (R Z773 u75 75) 79)⟩,⟨(R u21 Z1080 21),(R u79 Z2424 79),(R Z3988 u96 96),(R u21 Z1080 21)⟩,⟨(R u21 Z1456 21),Z2815,(R Z4098 u124 124),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1578 u15 15) u27 27),(R u57 Z2927 57),(R Z4131 u126 126)⟩,⟨Z459,(R u37 Z1907 37),Z3495,Z459⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z2278 37),Z3811,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1158 85),Z2487,Z4028,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1659,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4156 u124 124)⟩,⟨Z566,(R u37 Z1973 37),Z3560,Z566⟩,⟨(R Z957 u27 27),Z2346,(R Z3903 u96 96),(R Z957 u27 27)⟩,⟨Z1199,(R (R Z2644 u113 113) u123 123),(R (R Z4047 u90 90) u124 124),Z1199⟩⟩,⟨⟨Z158,(R Z1788 u36 36),Z3318,Z158⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z2048 100),Z3639,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z1039,(R Z2406 u15 15),Z3930,Z1039⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 (R u85 Z2736 85) 101),(R Z4082 u106 106),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z287 78),(R u37 Z1874 37),Z3417,(R u78 Z287 78)⟩,⟨Z794,Z2188,Z3742,Z794⟩,⟨(R u85 Z1103 85),Z2435,Z3998,(R u85 Z1103 85)⟩,⟨(R u85 Z1481 85),Z2849,Z4102,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u79 Z1595 79),(R u57 Z3111 57),Z4136⟩,⟨Z473,(R u37 Z1913 37),Z3501,Z473⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z2290 37),Z3820,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1170 85),Z2600,(R Z4032 u126 126),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u37 (R u1 Z1678 1) 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4160⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1998 101),Z3604,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z971 91),(R u78 Z2359 78),Z3913,(R u91 Z971 91)⟩,⟨Z1205,Z2654,(R Z4066 u96 96),Z1205⟩⟩,⟨⟨(R u100 Z174 100),(R u100 Z1800 100),Z3322,(R u100 Z174 100)⟩,⟨(R u78 Z702 78),(R Z2061 u120 120),Z3645,(R u78 Z702 78)⟩,⟨(R u21 Z1050 21),Z2413,(R Z3936 u120 120),(R u21 Z1050 21)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2768,Z4086,(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1880 37),Z3427,(R u79 Z334 79)⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3749,(R (R Z799 u14 14) u15 15)⟩,⟨(R u85 Z1110 85),Z2450,(R Z4012 u124 124),(R u85 Z1110 85)⟩,⟨Z1507,(R Z2856 u120 120),(R Z4118 u106 106),Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1608,Z3129,Z4140⟩,⟨(R Z480 u14 14),Z1957,Z3519,(R Z480 u14 14)⟩,⟨Z900,(R (R Z2325 u105 105) u125 125),Z3854,Z900⟩,⟨Z1188,(R (R Z2615 u59 59) u179 179),(R Z4037 u90 90),Z1188⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1735 u36 36) u50 50),(R (R Z3258 u123 123) u125 125),(R Z4164 u120 120)⟩,⟨Z607,Z2019,Z3610,Z607⟩,⟨Z989,Z2383,Z3917,Z989⟩,⟨(R u57 Z1242 57),(R u114 Z2677 114),(R Z4072 u96 96),(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 Z180 100),(R u100 Z1863 100),Z3327,(R u100 Z180 100)⟩,⟨(R u78 Z723 78),(R u57 Z2076 57),Z3661,(R u78 Z723 78)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u79 Z2417 79),Z3982,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u91 Z1428 91),(R (R Z2803 u120 120) u126 126),Z4092,(R u91 Z1428 91)⟩⟩,⟨⟨Z401,(R u101 Z1892 101),Z3469,Z401⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z2220 u75 75) u105 105) u123 123),Z3755,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1130 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4017 u90 90),(R u21 Z1130 21)⟩,⟨Z1518,(R (R Z2881 u64 64) u184 184),(R (R Z4122 u106 106) u126 126),Z1518⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
