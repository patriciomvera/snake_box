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
private def s2613086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201464856) (lf 57349) (lf 57349)) (lf 368675) (lf 7449731087) (lf 1076488969238724782)) (node (node (lf 92919001325703) (lf 1597547) (lf 92919001325703) (lf 92919001325703)) (lf 3959857203) (lf 47834259308566) (lf 2056315)) (node (lf 46730922074117) (lf 1423205656064114732) (lf 16980353229) (lf 3227913)) (node (lf 1818766) (lf 127007486173319) (lf 56631493189671) (lf 3342663))) (node (node (node (lf 1597587) (lf 15033720928) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 62128917192781) (lf 811091)) (node (node (lf 1207006484530044932) (lf 136353669906516) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 29140413874196) (lf 136904298930389) (lf 68727731888189)) (node (lf 117108257235077) (lf 174826577149998) (lf 140202833862871) (lf 3293467)) (node (lf 10773096719422698307588) (lf 1044953874766020804) (lf 1908841) (lf 3244383))) (node (node (node (lf 10000375941) (lf 13087604776) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 5704933395) (lf 1859795)) (node (node (lf 11745222791) (lf 138553498501216) (lf 11745222791) (lf 11745222791)) (lf 16510238886) (lf 14832853203) (lf 2089087)) (node (lf 17593863946260) (lf 680003) (lf 53332689952801) (lf 3309863)) (node (lf 10847144907794593103878) (lf 1794253) (lf 909419) (lf 3187075))) (node (node (node (lf 11208351879) (lf 126455917625396) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 134705007239381) (lf 16712130775)) (node (node (lf 936845489248256136) (lf 16643981424) (lf 936845489248256136) (lf 936845489248256136)) (lf 12416524441) (lf 12839492372788973043788) (lf 141304224751841)) (node (lf 1532059) (lf 1613957) (lf 13060772241828601151522) (lf 3326269)) (node (lf 468400752277372964) (lf 14832771277) (lf 139104127393965) (lf 9664593936)))) (node (node (node (node (lf 155655) (lf 11274616867) (lf 155655) (lf 155655)) (lf 876591) (lf 16040730831) (lf 62129856946225)) (node (node (lf 92918464454789) (lf 16643981379) (lf 92918464454789) (lf 92918464454789)) (lf 12550840499) (lf 1108007568621101266) (lf 8523833435)) (node (lf 10182981044251920580612) (lf 139100906021045) (lf 69825498701915) (lf 3162383)) (node (lf 1335331) (lf 14564253893) (lf 468430992672604198) (lf 3260747))) (node (node (node (lf 2483101701) (lf 1335403) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 12396644407632502292496) (lf 2023669)) (node (node (lf 13758505101) (lf 126458199326806) (lf 13758505101) (lf 13758505101)) (lf 6936804533563976614036) (lf 15101272217) (lf 68727664771132)) (node (lf 14295670933) (lf 17248526521) (lf 17114603743) (lf 3244321)) (node (lf 99517145063557) (lf 1044953874766020744) (lf 66528037642281) (lf 3342687))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 14698586323) (lf 16980582645)) (node (node (lf 1187857) (lf 15435956326) (lf 1187857) (lf 1187857)) (lf 16711622837) (lf 14967070875) (lf 69827176415294)) (node (lf 101715094446217) (lf 1728707) (lf 53332622934048) (lf 3244331)) (node (lf 11342766215) (lf 1925327) (lf 1958123) (lf 9663963152))) (node (node (node (lf 13745036271623) (lf 136351522422836) (lf 13745036271623) (lf 13745036271623)) (lf 26941055115281) (lf 134705007206549) (lf 2089207)) (node (node (lf 1812111379) (lf 139654620758136) (lf 1812111379) (lf 1812111379)) (lf 1531963) (lf 139103053766869) (lf 1157564759124410592)) (node (lf 12684845197) (lf 1630279) (lf 15637979301) (lf 3309887)) (node (lf 97318121824421) (lf 13758931085) (lf 62129856897103) (lf 10200834072)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 13893165199) (lf 508967238281003056)) (node (node (lf 11342520453) (lf 17046683715) (lf 11342520453) (lf 11342520453)) (lf 12550824083) (lf 123709622509781) (lf 16980599003)) (node (lf 117108257235091) (lf 16980091061) (lf 69825364451415) (lf 3277077)) (node (lf 811043) (lf 14564253833) (lf 128108608413863) (lf 3211601))) (node (node (node (lf 4630618117) (lf 16643981347) (lf 4630618117) (lf 4630618117)) (lf 12685025453) (lf 15101206733) (lf 2007219)) (node (node (lf 918828891648401540) (lf 136353804124246) (lf 918828891648401540) (lf 918828891648401540)) (lf 9002857884217955877012) (lf 1794139) (lf 141304224653533)) (node (lf 1252013892092182534) (lf 140750106329264) (lf 140202699579599) (lf 3195173)) (node (lf 12148121765) (lf 647235) (lf 16712016103) (lf 3342691))) (node (node (node (lf 1543577607) (lf 136350717116456) (lf 1543577607) (lf 1543577607)) (lf 7449600047) (lf 8043744303020015894674) (lf 2072821)) (node (node (lf 2951695242168969052172) (lf 917611) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12416524441) (lf 68725987057755) (lf 1153061709118554334)) (node (lf 972878684850651272) (lf 1459212463857246274) (lf 141302345490649) (lf 3178801)) (node (lf 15503581351) (lf 1679437) (lf 68727060930637) (lf 9664225296))) (node (node (node (lf 22541129293829) (lf 14228676692) (lf 22541129293829) (lf 22541129293829)) (lf 11216124826914795126800) (lf 9002984002601856041108) (lf 2039929)) (node (lf 10403094675) (lf 4228341811) (lf 139103322218709) (lf 3227907)) (node (lf 120958896783508) (lf 12027736546106338197510) (lf 1062977070576468132) (lf 3227973)) (node (lf 101716168335497) (lf 1695823) (lf 69826438291535) (lf 10201096216)))) (node (node (node (node (lf 1597573) (lf 14228414548) (lf 1597573) (lf 1597573)) (lf 1433763) (lf 8781650092566125265038) (lf 508966138500743216)) (node (node (lf 11342651529) (lf 126458065109076) (lf 11342651529) (lf 11342651529)) (lf 29140480991253) (lf 123709622509721) (lf 9372081034554964132026)) (node (lf 10268876933) (lf 12685058221) (lf 123710025195735) (lf 3293463)) (node (lf 1859747) (lf 15638143185) (lf 9076870068535266394278) (lf 3277149))) (node (node (node (lf 2508919334607006007301) (lf 17046683683) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11611185293) (lf 1008921229322190992) (lf 2023603)) (node (node (lf 9731956871) (lf 15033262176) (lf 9731956871) (lf 9731956871)) (lf 135252279705766) (lf 6376087635) (lf 9445872513900345000124)) (node (lf 18143619768341) (lf 140750106329264) (lf 9371954918371161194702) (lf 3162407)) (node (lf 1368103) (lf 876635) (lf 1908905) (lf 3342701))) (node (node (node (lf 4764917767) (lf 13087703092) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 50583239802900) (lf 2007221)) (node (node (lf 792713258540826760) (lf 16912449643) (lf 792713258540826760) (lf 792713258540826760)) (lf 12416622745) (lf 68725987057741) (lf 17249067261)) (node (lf 155035032051730) (lf 1679557) (lf 1153045214564942032) (lf 3178813)) (node (lf 1384489) (lf 6241755205) (lf 13429788191944845393964) (lf 123154966773776))) (node (node (node (lf 9740061023700435124228) (lf 15033983072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686289) (lf 52232641470535) (lf 9445854497302812229816)) (node (lf 29138736029715) (lf 1548349) (lf 16980386013) (lf 3318163)) (node (lf 1261710) (lf 15503909063) (lf 1892455) (lf 3162439)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 140203773452463) (lf 123155503644696))))) (node (node (node (node (node (lf 155653) (lf 136349643374616) (lf 155653) (lf 155653)) (lf 483373) (lf 4058707078566841466894) (lf 1144045712696787118)) (node (node (lf 10268778631) (lf 1925315) (lf 10268778631) (lf 10268778631)) (lf 3557187603) (lf 51682885550102) (lf 8523849851)) (node (lf 46732801155093) (lf 12685107381) (lf 9298167940976811344076) (lf 3326217)) (node (lf 53328528744465) (lf 127008023044231) (lf 61029808136231) (lf 3162443))) (node (node (node (lf 873787397950718084) (lf 15435874339) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 53331750395921) (lf 811059)) (node (node (lf 9731940485) (lf 138552693194836) (lf 9731940485) (lf 9731940485)) (lf 32988905898004) (lf 16711885013) (lf 68726792364093)) (node (lf 117110136316053) (lf 174830805049402) (lf 15101321431) (lf 3326235)) (node (lf 10773132750418740527108) (lf 972891882010476680) (lf 66528037642343) (lf 3277151))) (node (node (node (lf 11074117765) (lf 116559507521576) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 6107619411) (lf 1859763)) (node (node (lf 13892706439) (lf 139653010145376) (lf 13892706439) (lf 13892706439)) (lf 1515701) (lf 16846135515) (lf 69826438225983)) (node (lf 13745371906056) (lf 811075) (lf 53332555735073) (lf 3326247)) (node (lf 11745435815) (lf 1925325) (lf 876643) (lf 3219847))) (node (node (node (lf 13356032135) (lf 12080472116) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 121510599237781) (lf 2040055)) (node (node (lf 936845489248239752) (lf 16912449648) (lf 936845489248239752) (lf 936845489248239752)) (lf 16711622825) (lf 123709890978005) (lf 17249050873)) (node (lf 1794203) (lf 14295867589) (lf 1892579) (lf 3162431)) (node (lf 468396903785332744) (lf 15906513101) (lf 1135037413930401964) (lf 136349106503696)))) (node (node (node (node (lf 548871) (lf 11275624488) (lf 548871) (lf 548871)) (lf 483363) (lf 14027448463) (lf 62129856716849)) (node (node (lf 9731907717) (lf 16644595832) (lf 9731907717) (lf 9731907717)) (lf 12148170899) (lf 1108004270019068102) (lf 8523833403)) (node (lf 10182981059645083369476) (lf 16980091067) (lf 53332690001999) (lf 3211535)) (node (lf 303139) (lf 15637995717) (lf 495453140528185382) (lf 3293515))) (node (node (node (lf 4630585349) (lf 1925283) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 15101206735) (lf 2056437)) (node (node (lf 11610988677) (lf 14362173526) (lf 11610988677) (lf 11610988677)) (lf 9002857885867424759972) (lf 136904298930329) (lf 563017030879117372)) (node (lf 7822230218758660702340) (lf 17248526513) (lf 140202699612375) (lf 3293473)) (node (lf 12148088997) (lf 1044953874766004360) (lf 16712016103) (lf 3162467))) (node (node (node (lf 13221798021) (lf 11275165736) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 14295916691) (lf 2040053)) (node (node (lf 44533509529617) (lf 136354877866086) (lf 44533509529617) (lf 44533509529617)) (lf 1515689) (lf 9224371956933029675162) (lf 69826371108926)) (node (lf 101165338624136) (lf 1859779) (lf 53332622835744) (lf 3260715)) (node (lf 15503532199) (lf 1794243) (lf 1925347) (lf 10939924496))) (node (node (node (lf 22541129293831) (lf 138550545711156) (lf 22541129293831) (lf 22541129293831)) (lf 62125695672361) (lf 9003002018649834406084) (lf 16577781975)) (node (node (lf 3422740499) (lf 139654889193596) (lf 3422740499) (lf 3422740499)) (lf 4228358203) (lf 14832853205) (lf 3162371)) (node (lf 14832328845) (lf 56630687948871) (lf 15906414757) (lf 3326271)) (node (lf 101716168335525) (lf 15906611405) (lf 62129856897071) (lf 10939990040)))) (node (node (node (node (lf 1106053) (lf 1335363) (lf 1106053) (lf 1106053)) (lf 1417379) (lf 16040845519) (lf 4169459615997977296944)) (node (node (lf 92919001391241) (lf 17047249022) (lf 92919001391241) (lf 92919001391241)) (lf 1482805) (lf 14564384981) (lf 16980598971)) (node (lf 12147925139) (lf 1548461) (lf 69825364418639) (lf 3211543)) (node (lf 1351843) (lf 14564335813) (lf 127008828350631) (lf 3244369))) (node (node (node (lf 2483200005) (lf 16644333688) (lf 2483200005) (lf 2483200005)) (lf 11879686285) (lf 14027432081) (lf 2056439)) (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (lf 9002857885867424645268) (lf 6376104027) (lf 141304224653501)) (node (lf 10256777027746147745798) (lf 17181409464) (lf 14967038159) (lf 3227941)) (node (lf 11611185285) (lf 745551) (lf 15638257833) (lf 3178861))) (node (node (node (lf 2617319431) (lf 138549740404776) (lf 2617319431) (lf 2617319431)) (lf 4058562945784431820814) (lf 1744981) (lf 16980549845)) (node (node (lf 2951695242168969052168) (lf 1925232) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 16711622825) (lf 68725718605909) (lf 1153061708850118878)) (node (lf 118759605084296) (lf 11953868503918561476612) (lf 9445746397716005191888) (lf 3211569)) (node (lf 127005338427527) (lf 5436448837) (lf 68727060930605) (lf 13087408144))) (node (node (node (lf 22541666164741) (lf 14362001475) (lf 22541666164741) (lf 22541666164741)) (lf 11879702697) (lf 9003002017000365523092) (lf 141303956283577)) (node (lf 12013707411) (lf 8254906427) (lf 15101305045) (lf 3252619)) (node (lf 120958896783500) (lf 14430101703) (lf 1099005867595432100) (lf 3260741)) (node (lf 128104984289445) (lf 5436465223) (lf 69826438291503) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 1532079) (lf 1712209) (lf 1007715)) (node (node (lf 6198790635083801870468) (lf 14227955796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 33538661720085) (lf 16711885015) (lf 2072701)) (node (lf 12147957909) (lf 139100905971885) (lf 140202833862875) (lf 3326231)) (node (lf 1351717) (lf 14564335753) (lf 9076843046387410583718) (lf 3293533))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 1728595) (lf 2056419)) (node (node (lf 113809185431687) (lf 15772418144) (lf 113809185431687) (lf 113809185431687)) (lf 16510288050) (lf 8255168603) (lf 9445872513899808129212)) (node (lf 13745439023113) (lf 1597507) (lf 1843297) (lf 3211559)) (node (lf 56628003282983) (lf 12175328519692063703106) (lf 16712016041) (lf 3285391))) (node (node (node (lf 4765048839) (lf 116560312827956) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 46734747664404) (lf 16443416757)) (node (node (lf 936828446616682632) (lf 16913358972) (lf 936828446616682632) (lf 936828446616682632)) (lf 16711622837) (lf 68725718556749) (lf 141304358969569)) (node (lf 155037179535378) (lf 13758931077) (lf 1153045214564909264) (lf 3244349)) (node (lf 26940786663461) (lf 7315497029) (lf 16980484301) (lf 126453501706256))) (node (node (node (lf 84122371432583) (lf 15435874371) (lf 84122371432583) (lf 84122371432583)) (lf 11879653521) (lf 52232641372183) (lf 9187586568371679461560)) (node (lf 46730922074131) (lf 68723570860085) (lf 139103053717709) (lf 3326211)) (node (lf 14899429518) (lf 14430036103) (lf 61029942616135) (lf 3211591)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 131407143362735) (lf 126454038577176))))) (node (node (node (node (node (lf 286725) (lf 138548666662936) (lf 286725) (lf 286725)) (lf 385059) (lf 14027448519) (lf 62129856946281)) (node (node (lf 11342520455) (lf 917571) (lf 11342520455) (lf 11342520455)) (lf 11289668610479358230546) (lf 9076798002144061571270) (lf 8389615707)) (node (lf 46732801122309) (lf 1548475) (lf 1826911) (lf 3260685)) (node (lf 158336117121048) (lf 8486466157489704943750) (lf 495453140528414790) (lf 3195211))) (node (node (node (lf 1089541) (lf 15436374118) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 62128917192721) (lf 679987)) (node (node (lf 95117487743109) (lf 139652204838996) (lf 95117487743109) (lf 95117487743109)) (lf 101716973625493) (lf 14564368537) (lf 68727664902236)) (node (lf 12147925125) (lf 174830805049390) (lf 140202833862863) (lf 3178785)) (node (lf 95119098552453) (lf 1044949476048404616) (lf 62129454243881) (lf 3293535))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 5839151123) (lf 1728691)) (node (node (lf 13892968591) (lf 15435915366) (lf 13892968591) (lf 13892968591)) (lf 12416622761) (lf 14832853147) (lf 69827176546398)) (node (lf 17593863946248) (lf 1614019) (lf 53332622934096) (lf 3162411)) (node (lf 96218610196615) (lf 1695939) (lf 1007723) (lf 3342715))) (node (node (node (lf 891803995215036551) (lf 15772057652) (lf 891803995215036551) (lf 891803995215036551)) (lf 62125695688745) (lf 119311307415701) (lf 17114783975)) (node (node (lf 1204243) (lf 17046683760) (lf 1204243) (lf 1204243)) (lf 16711622809) (lf 139103322218715) (lf 17249050849)) (node (lf 10403094669) (lf 13758931077) (lf 15906709701) (lf 3211583)) (node (lf 468400752277372936) (lf 14832738501) (lf 1957999) (lf 138548129792016)))) (node (node (node (node (lf 286739) (lf 12080021539) (lf 286739) (lf 286739)) (lf 876603) (lf 14966972615) (lf 62129722499121)) (node (node (lf 92919001325701) (lf 16912449603) (lf 92919001325701) (lf 92919001325701)) (lf 1532083) (lf 1108007568621101254) (lf 114248139091603012690067514)) (node (lf 10268876947) (lf 12685058221) (lf 69825498701911) (lf 3178773)) (node (lf 319523) (lf 14564335815) (lf 495452590436827174) (lf 3342667))) (node (node (node (lf 1409392645) (lf 917539) (lf 1409392645) (lf 1409392645)) (lf 7315365933) (lf 14027448465) (lf 2007267)) (node (node (lf 13758472325) (lf 15772336214) (lf 13758472325) (lf 13758472325)) (lf 9002857885867424759956) (lf 16711884953) (lf 68726725247036)) (node (lf 47830433718291) (lf 17248493745) (lf 14967070935) (lf 3326241)) (node (lf 11342749829) (lf 647245) (lf 1908967) (lf 3228003))) (node (node (node (lf 7231862348606289805445) (lf 15771959336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 14698602707) (lf 16712114389)) (node (node (lf 2951623176328392572936) (lf 138553901154406) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1515673) (lf 1810525) (lf 1153061709118619886)) (node (lf 118757524668552) (lf 1613893) (lf 53332488618016) (lf 3309867)) (node (lf 127004935774343) (lf 1925339) (lf 2056427) (lf 92368640737296))) (node (node (node (lf 22541666164743) (lf 139650057355316) (lf 22541666164743) (lf 22541666164743)) (lf 62125695639569) (lf 8117540287063797563540) (lf 2023655)) (node (lf 5570224147) (lf 4094124083) (lf 16980353243) (lf 3187075)) (node (lf 103364428988556) (lf 56630687883271) (lf 1099008067021586628) (lf 3350935)) (node (lf 97318121824393) (lf 15906480269) (lf 69826572574799) (lf 92369177608216)))) (node (node (node (node (lf 1204357) (lf 1597603) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 14966972559) (lf 508967238280806448)) (node (node (lf 10268844169) (lf 117661971955796) (lf 10268844169) (lf 10268844169)) (lf 33538661834789) (lf 136903762043093) (lf 17114816731)) (node (lf 14295408787) (lf 16980091053) (lf 12913153249393756520526) (lf 3227927)) (node (lf 1368227) (lf 15638143173) (lf 131407143297191) (lf 3342673))) (node (node (node (lf 4630683653) (lf 16912449571) (lf 4630683653) (lf 4630683653)) (lf 15906250925) (lf 123709085556881) (lf 2023651)) (node (node (lf 1216014781417381894) (lf 139652339056726) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 12416606375) (lf 6241869907) (lf 9445872513900345131228)) (node (lf 1252047976952643590) (lf 17181409456) (lf 17114587351) (lf 3309861)) (node (lf 12148056197) (lf 876623) (lf 2040041) (lf 3195245))) (node (node (node (lf 4764803079) (lf 139649252048936) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 51132995510293) (lf 16980549813)) (node (node (lf 2951695242168969035784) (lf 16643981419) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16711622809) (lf 53332555767885) (lf 1148555360443678942)) (node (lf 972878684850651272) (lf 1459208065340948484) (lf 1013431976714764496) (lf 3309873)) (node (lf 15503515783) (lf 6241787981) (lf 62129722466349) (lf 116557896908816))) (node (node (node (lf 22541666230281) (lf 14362894422) (lf 22541666230281) (lf 22541666230281)) (lf 11879702673) (lf 9003002018649834291348) (lf 9445854497302812360920)) (node (lf 945853788618653843) (lf 4501284810151336230938) (lf 139103322218701) (lf 3260675)) (node (lf 120958896734348) (lf 15503843527) (lf 1099008066618687652) (lf 3293509)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 110620845065368920025317422) (lf 116558433779736)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 1925295) (lf 62128917192783) (lf 1007699)) (node (node (lf 1155085) (lf 15772319828) (lf 1155085) (lf 1155085)) (lf 32988906012708) (lf 14564384921) (lf 68727732019293)) (node (lf 14295441557) (lf 16980091061) (lf 15101321435) (lf 3244315)) (node (lf 29140078370853) (lf 15638077577) (lf 9076870068535266164902) (lf 3342685))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 5839167571) (lf 2056403)) (node (node (lf 11745239183) (lf 15033303136) (lf 11745239183) (lf 11745239183)) (lf 135252279705766) (lf 4501428942933745877018) (lf 9335178535360133824700)) (node (lf 18143619768329) (lf 565315) (lf 53332690051153) (lf 3227943)) (node (lf 56627600613383) (lf 1695949) (lf 1925227) (lf 3309935))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 50583239688212) (lf 17114800375)) (node (node (lf 7674638247921714299016) (lf 17046683755) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101716973658265) (lf 12839366271999406669900) (lf 17249067257)) (node (lf 155037179789339) (lf 1745093) (lf 1153045214430691536) (lf 3277117)) (node (lf 26940786663433) (lf 7315628109) (lf 16980484269) (lf 9664552976))) (node (node (node (lf 92918464454791) (lf 15436636262) (lf 92918464454791) (lf 92918464454791)) (lf 797232803100295312) (lf 51682885648454) (lf 9445854497302006923448)) (node (lf 46732801122323) (lf 68723570810925) (lf 14832804045) (lf 3350935)) (node (lf 1818778) (lf 15503777927) (lf 61029808365639) (lf 3227975)) (node (lf 8560118009301034107016) (lf 5302181903) (lf 1144045712696983758) (lf 10201423896))))) (node (node (node (node (node (lf 548869) (lf 139648178307096) (lf 548869) (lf 548869)) (lf 483375) (lf 14966989007) (lf 62129856946257)) (node (node (lf 84122371432581) (lf 1597552) (lf 84122371432581) (lf 84122371432581)) (lf 1482931) (lf 999917878962176198) (lf 8389615675)) (node (lf 10182836929063844724740) (lf 16980091067) (lf 53332690034775) (lf 3326221)) (node (lf 158336117121040) (lf 14027382981) (lf 495453140528414758) (lf 3244363))) (node (node (node (lf 1409359877) (lf 1925155) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 12396716473473078771788) (lf 67076786634802)) (node (node (lf 11611021453) (lf 123159664394326) (lf 11611021453) (lf 11611021453)) (lf 103915996881045) (lf 16711950553) (lf 68727664902204)) (node (lf 14295408773) (lf 12685090993) (lf 15101321423) (lf 3211553)) (node (lf 11611218085) (lf 1044953874094915720) (lf 66527500754985) (lf 3318163))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 14430150867) (lf 9224480056518695862450)) (node (node (lf 927837190414786694) (lf 15772467302) (lf 927837190414786694) (lf 927837190414786694)) (lf 12416622745) (lf 16846151899) (lf 69827176546366)) (node (lf 17593863929864) (lf 1630403) (lf 436900847076114464) (lf 3195179)) (node (lf 127005338443943) (lf 1794255) (lf 1941739) (lf 83572547584016))) (node (node (node (lf 1122313) (lf 12080513076) (lf 1122313) (lf 1122313)) (lf 62125695688721) (lf 134704738771093) (lf 17114783959)) (node (node (lf 1543675923) (lf 138555109113976) (lf 1543675923) (lf 1543675923)) (lf 136901614182553) (lf 15101305051) (lf 17249018081)) (node (lf 14832328853) (lf 14295801989) (lf 15906709669) (lf 3244351)) (node (lf 468400752277356552) (lf 15906480325) (lf 69826572574823) (lf 139647641436176)))) (node (node (node (node (lf 548883) (lf 12080930868) (lf 548883) (lf 548883)) (lf 10994736881380318609442) (lf 16040714439) (lf 508967238281003088)) (node (node (lf 10268778629) (lf 16913031292) (lf 10268778629) (lf 10268778629)) (lf 1466515) (lf 1108007568553951430) (lf 17114833147)) (node (lf 99516071190675) (lf 1548469) (lf 69825498701903) (lf 3227925)) (node (lf 417827) (lf 15638077639) (lf 131407277777063) (lf 3178833))) (node (node (node (lf 2483134469) (lf 1335408) (lf 2483134469) (lf 2483134469)) (lf 11879686309) (lf 123709085573265) (lf 2007251)) (node (node (lf 13758734477) (lf 14362214486) (lf 13758734477) (lf 13758734477)) (lf 9002839869819446395028) (lf 9150593986187843240088) (lf 141304224768237)) (node (lf 47830433718279) (lf 12617973936) (lf 17114587355) (lf 3178789)) (node (lf 99517413499013) (lf 745549) (lf 15638257833) (lf 3309923))) (node (node (node (lf 1105927) (lf 11275206696) (lf 1105927) (lf 1105927)) (lf 4228243471) (lf 14430134419) (lf 16712114357)) (node (node (lf 2951695233922430500872) (lf 139653412798566) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 2039993) (lf 53332555817045) (lf 1153061709118619870)) (node (lf 118759605084308) (lf 46734412128261) (lf 123710025212121) (lf 3326251)) (node (lf 11745419399) (lf 1053962173398220994) (lf 1941613) (lf 98965710602256))) (node (node (node (lf 13745036271621) (lf 14227767363) (lf 13745036271621) (lf 13745036271621)) (lf 11215841098488869093392) (lf 9003002018649834406036) (lf 2023639)) (node (lf 3025491222364862709779) (lf 8254890043) (lf 123709890928845) (lf 3195139)) (node (lf 120956615032972) (lf 12027664488512300269574) (lf 1099008067021586596) (lf 3178821)) (node (lf 128104984289447) (lf 8707854109071898083468) (lf 69826572574767) (lf 98966247473176)))) (node (node (node (node (lf 1335429) (lf 14227767331) (lf 1335429) (lf 1335429)) (lf 1925293) (lf 16040714383) (lf 508967238012370992)) (node (node (lf 11342585993) (lf 123159530176596) (lf 11342585993) (lf 11342585993)) (lf 33538661834773) (lf 15101272279) (lf 17114816699)) (node (lf 117110136283283) (lf 2072765) (lf 12913288357932669026382) (lf 3277079)) (node (lf 1466531) (lf 14564237449) (lf 9076870068535266394310) (lf 3178845))) (node (node (node (lf 4630814725) (lf 16912769148) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 15101206673) (lf 2023635)) (node (node (lf 1216014783430647814) (lf 126458870415456) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12349489318) (lf 8255152219) (lf 9445872513900345131196)) (node (lf 1253401) (lf 17181376688) (lf 17114587343) (lf 3326245)) (node (lf 6641602578041397330052) (lf 745539) (lf 16712016041) (lf 3309933))) (node (node (node (lf 2617434119) (lf 12080144436) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 50583239802948) (lf 2007253)) (node (node (lf 97316511015053) (lf 16644923512) (lf 97316511015053) (lf 97316511015053)) (lf 12416622761) (lf 68725987057749) (lf 141304359002337)) (node (lf 1269787) (lf 14295867589) (lf 1153045214564942040) (lf 3309875)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 13429734148749316948012) (lf 117657408552976))) (node (node (node (lf 9739988966106397196292) (lf 15033172035) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879686313) (lf 1761367) (lf 9445854497302812360888)) (node (lf 1220629) (lf 1126003273486450842) (lf 15101305037) (lf 3293443)) (node (lf 14966546575) (lf 13893165191) (lf 1099008067021340836) (lf 3342661)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 140203773452495) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 62127843434513) (lf 1007667)) (node (node (lf 1207006484530069517) (lf 14227996756) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 32988906012692) (lf 15101272277) (lf 68727732019261)) (node (lf 99516071190661) (lf 16980091053) (lf 123710025162959) (lf 3277083)) (node (lf 29139809902597) (lf 15638143113) (lf 9076870067985174806694) (lf 3211615))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 6107603027) (lf 2056371)) (node (node (lf 13892722831) (lf 136354475212896) (lf 13892722831) (lf 13892722831)) (lf 16510288038) (lf 14967087323) (lf 9445872510601273245884)) (node (lf 18143619751945) (lf 581699) (lf 53332690051105) (lf 3260711)) (node (lf 10846892702916925472774) (lf 1679555) (lf 893035) (lf 3252619))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 1071953480082833550) (lf 121510599237829) (lf 16712130791)) (node (node (lf 936845489248256140) (lf 17047576702) (lf 936845489248256140) (lf 936845489248256140)) (lf 136901614280873) (lf 12839492374438441861196) (lf 17249067233)) (node (lf 1269907) (lf 14295801989) (lf 1859683) (lf 3309885)) (node (lf 26940786647049) (lf 14027432133) (lf 15906480301) (lf 15771762704))) (node (node (node (lf 9731907719) (lf 1925187) (lf 9731907719) (lf 9731907719)) (lf 1466419) (lf 51682885648406) (lf 9445854496202495295672)) (node (lf 29138736029701) (lf 1423171021246464044) (lf 16980353237) (lf 3178761)) (node (lf 14899429518) (lf 127008023109831) (lf 61029808365607) (lf 3293511)) (node (lf 385069) (lf 7449862223) (lf 1144045712696983726) (lf 15771828248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11f2346c5c50d19 0x1af2476c36b0a16 0x18e415f48ef89fe 0x18c415942b7856e) (w 0x6bc18c82a98552 0xa1c15d41af824a 0xafe34186c88567 0x115a478c43d08fd)) (q (w 0x1b22479c6a50c3a 0x1b7c2ae48f58c3a 0xfa61f480b091ef 0x1aee35f862b0d75) (w 0xab235fc103053d 0x121247cc30f05b2 0x15da47dc6670a62 0xcba2b8c5710c5a))) (q (q (w 0x31a0f6c1f103da 0x190c2cc41f184ba 0x14741e745778c72 0x189423f48fd8a4e) (w 0x12408a802291ff 0x11b2480c46b08de 0x11ba236c4750c5e 0x10f422c44758c7a)) (q (w 0x241633384889207 0x121e24386370919 0x1cfa246c51f06e6 0x1b9c460473f8f76) (w 0x128c42d49078dc6 0x1294450490990d2 0x12a445f490b895a 0x129c3fc490d895a)))) (q (q (q (w 0x1ae2486c90d1006 0x23aa487c68f0db2 0x19f2488c6dd0dc6 0x1e1233ec67f0c52) (w 0xeec385867f8f86 0x244e0038001016e 0x245617282e110a1 0x245e1888655121d)) (q (w 0x246629486df0aad 0x246e25484a5112d 0x229a48ec5a30c2d 0x23a248fc4a9093a) (w 0x248648888e70db2 0xaea491c5bb0cf9 0x16e42b649258cd2 0xb3416587ec924f))) (q (q (w 0x24ae1bc859a9253 0x122a496c66f0575 0xb8c401492f86f2 0x1b12498c9150fda) (w 0x24d623e89338c3a 0x24de16c82d70fd9 0x1ada49cc35708d5 0xa1c492493b8d1e)) (q (w 0x24fe1bd8486927b 0x4c24a0c69305ed 0x18e415649438e26 0x251e13b821e928b) (w 0x11b24a4c4ad10d1 0x1ac42b6494b86ae 0x13342e786bc929b 0x193c324886a929f))))) (q (q (q (q (w 0x16ec331867a92a3 0x1be438c495392a2 0x192432988a08df3 0xb64170883c8e33) (w 0x1954329885a92ab 0x1d343d3878a92af 0x21a24acc20f0776 0xab24adc6550c92)) (q (w 0x257e08b895d8516 0xff61fe84011269 0x1ae2200c5bb0cf5 0x258632a89358622) (w 0x1d3e10786fd0e9d 0xaea4b1c1c9056d 0x1a4c10f4965851e 0x25a63df871492cf))) (q (q (w 0x11ba4b5c6310579 0xf3a4b6c4ff0ca6 0xea24b7c4eb09fa 0x1e821efc3a707be) (w 0x1c6a38ac7150f7e 0x222c011471b8dfa 0x10f422d47a19066 0x25c61bd848a9117)) (q (w 0x16724b9c15f0045 0xc74156459d8cda 0x25de0e182b692eb 0x7e24bcc6450915) (w 0x1b224bdc193032a 0x191415e497d8d12 0x19a415e497f8c6e 0x260e27683ce9303)))) (q (q (q (w 0x83a4c2c62508b5 0x197433c474d8e9a 0x26262948180930f 0xaf24c5c8f508fd) (w 0x26360ca81970cde 0xa1c4bac65512e9 0x264618b8338931f 0x11b2480c96f1201)) (q (w 0x8c27e8357024e 0x2404224844b079e 0x25be27e894a9203 0x15ba4c9c35d08e1) (w 0x1a0c35449958b9e 0x26661f1856c932f 0x22924cdc64b0cf5 0x4640aa499d8dba))) (q (q (w 0x26862648538933f 0x268e0c08179081a 0xa7a4d2c35d0ae5 0x128c48049a78c4a) (w 0x18c0ca834706ea 0x24e2480c64d0ffe 0x66c2b749a989f6 0x26b63df86f09357)) (q (w 0x178a4d7c0110e92 0x26c62b685730476 0x178c11a823b03f9 0xc2418d821e9367) (w 0x444d687868613 0x18fc36a431b8776 0xabe14382ae935b 0x15b24dac50d08f9)))))) (q (q (q (q (q (w 0x58c26549b78b9e 0x58c27684ca9373 0x26f62ed856c9377 0x26fe14886930c8d) (w 0xaaa4e0c2f90559 0xc7c10f49c38362 0x14044c1430b8616 0x27160d5856e9307)) (q (w 0x1a9237dc6fd0df5 0x44c01146fd932a 0x271e1468646932b 0x10f436e89b5100d) (w 0x1bb43b783549393 0x27361dd87831397 0x1fd41bc89c90fed 0x2572480c3691202))) (q (q (w 0x44c4c7495d8226 0x273e146821e9393 0x3a622c80e902b1 0x87a4e8c6830d49) (w 0x1a4434983cf0bc2 0x260c18586bb0d72 0x1a0c4db86a48bc3 0x197c16786769307)) (q (w 0x192c4808591136f 0x40c31282a09203 0x275617c833493a7 0x19d24ebc64b0ced) (w 0x1a5c10f49d98946 0x2776251884293b7 0x152a4efc161043d 0x197c4eb49e1884a)))) (q (q (q (w 0x424f1c2cf0b22 0x1bf2378c6f30de2 0x15b2379c19b0c96 0x189422c46fd8c96) (w 0x279e0cd857093cb 0xa824f4c2550661 0x95419a49e593ca 0x27b60b0817c93d7)) (q (w 0x5124f7c43d1369 0xb2443649f180ea 0x27d61ed86a493e7 0xaea4cac0471329) (w 0x27de0ca81d1139e 0x87a4fcc2870555 0x5840b949fb838e 0x26be4d7820e93fb))) (q (q (w 0xaba4ffc1b113f1 0x40c4f242af8592 0x280e30f829e9403 0x1a923a4c749041d) (w 0xeea502c4590c3a 0xc0c10f47878f0e 0x18743544a078632 0xac2505c4571413)) (q (w 0x26e2506c9610c7e 0x26fa507c6950a5e 0x261415049bf889e 0x284e08182a09423) (w 0x27e250ac0a302e9 0xb241594a178592 0x286e2ee856e9433 0x1b2250ec34d08b5))))) (q (q (q (q (w 0x1bac0084a1f8c3e 0x57c0be46ed8dda 0x285c4ca82ac9443 0x265614382c9140e) (w 0x1bae00889cb0dd5 0x19dc21e89b51221 0x16441b482cf0cbe 0x244632583791166)) (q (w 0x135c4e5c1031205 0x288e2828548942f 0x15224edc5cd13b5 0x7444ca4a2589ae) (w 0x237c4ca886c944f 0xd1c0ca81d10dba 0xda44da864b00c6 0x63c5094995887a))) (q (q (w 0x285c4ca4a298316 0x1a0c3798a00932b 0x164c2c886dd116a 0xde44f1899509ae) (w 0xd1c51346f39202 0x289e3258063032a 0x2654379885d115a 0x24041bc891113c6)) (q (w 0xc82480c6e30de7 0x1e143e189118eca 0x58c1e749958776 0x28b614682f69457) (w 0x1b32517c43d0901 0x22b42f04a318d1e 0x27bc46f85e09467 0x6541b483471466)))) (q (q (q (w 0xdd42ca81d11462 0x197c37986491202 0x22742f046f386f2 0x19d41a383750946) (w 0x19242c8865f032a 0x178637181d10de6 0xb24480c4a30cf5 0x28d61b385729467)) (q (w 0x193c2c8865f1465 0x28cc44e8a269467 0xe2433d4a278de6 0x173c32586fd059e) (w 0x28ce2c885930cbe 0x8ec0db804702e9 0x1bf42b989b107da 0x197c325867b0712))) (q (q (w 0x72c2c98591032a 0x1a9c26682f9059e 0x1784451889d0d4a 0x164e51986f3144e) (w 0x278c2c986831339 0x164e37985e11146 0x178631886730575 0x5c2339c0ff028d)) (q (w 0x187c35446f382be 0x28c4b949e3853e 0x119422f817502e2 0x197c167890088bf) (w 0x11962c9864d0b22 0x11aa2c9c36708d9 0x143442a497386ba 0xa3c3234a27908a))))))) (q (q (q (q (q (q (w 0x57c07a4a338896 0x112c1478115146f 0xb54256899a9473 0x119632f859108ca) (w 0x1a9a0bdc0f102f5 0x1e7a51dc5d305fa 0x31a33fc3bb0cfe 0x2640aa4a3d84b2)) (q (w 0x153251fc4ad05ce 0xb5433d4a4189ae 0x10942a64a438c96 0x193c1648676948b) (w 0x5f42088a2a8593 0x23f61a388fd0302 0x15ba515c5230aa9 0xeaa523c57307ce))) (q (q (w 0x19344804a49807a 0x292e2da867c9203 0x1612526c5b50cf5 0x29462408a4f8c42) (w 0xcdc1998275140d 0x1adc2b382aa94a7 0x19f433c86330c72 0x2f407045678c9e)) (q (w 0x295e2f386c494ab 0x19e632684a10cf1 0x9f252cc5630b35 0xcdc19982570462) (w 0x8c4182821e94b7 0x121252ec3370666 0x122a52fc44d0a32 0x298e3378a61889e)))) (q (q (q (w 0x299633785210d9d 0x299e18888db140d 0x87a534c5ab0ced 0x1b3a535c3050626) (w 0x197c5344a6d8a52 0x29be207860294d3 0x29c62f885f312b1 0x1662539c64b10d1)) (q (w 0x1740a94a758ac6 0x29e6331899a94ef 0x157253dc61b0b09 0x29fe27a8a7d8862) (w 0x1b122b3c3110acd 0x148c2ad4a818d06 0x2a1627b855c9507 0x11b2543c08f133d))) (q (q (w 0x95419b4a89899a 0x2a3605e825e9517 0x1ae2547c1d10571 0xbda548c6e509f2) (w 0x17942cb4a9382c2 0x299636f8a64952b 0x15d254bc16102e1 0x179c44c4a998b9e)) (q (w 0x17c2cd4a9b913e 0x18b432182aa953b 0x2a86332859a953f 0xcda551ca9f0add) (w 0x95c3664aa584ae 0x1bec0084aa7866e 0x2aa611a85748df7 0x1b32545ca8b0571))))) (q (q (q (q (w 0x1f9a555c62b0c52 0x602556c8e504da 0x2e40704aaf817a 0x2ace12d82b89563) (w 0x2ad6334868f0d9a 0xaca547c66d151d 0xdf41d44ab78cda 0x2aee0dc82b69573)) (q (w 0x1b5255ec5e70c21 0x9640c04abf8bca 0x95415b4ac1856e 0x2b1602181749587) (w 0x2b1e2e786810d79 0x2b263e3826d1001 0x238a20cc0bf0831 0x227a565c7e504da))) (q (q (w 0x362566c7d504da 0x276a567c05d00c2 0xda454a4ad184ae 0x2b4e32886b6952b) (w 0x2b5618582571461 0xcda56bc63f0d99 0x1a0c3634ac39586 0x2b6e2e889cc95b3)) (q (w 0x1ad456ec63b0ae9 0x2b864ed86ce95bf 0x1b4636886330da5 0xfa20f8c41703e1) (w 0x18451e4045808a 0x1a662e6869887d3 0xe122fec5c90bf9 0x17243004385868e)))) (q (q (q (w 0x17fe2e485fe8c03 0x1232228c34908a1 0x6540eb448d892e 0x180e2e4860283af) (w 0x6da2f1c5c70bc5 0x198c50c41b78326 0xabe32782ae8da7 0x24f2164c6630591)) (q (w 0xb1c49e4a198586 0x29be2e48a6e947b 0x176247cc11b11f1 0x16fc2eb45d98b7e) (w 0x6fe0c681be8baf 0xa120e0c18d0381 0xcf41a84285831e 0xd5619e835486a3))) (q (q (w 0xdc21b7c33f06dd 0xcf41a94371867e 0x17d62e085f486a7 0x6822b0c5c30ac1) (w 0x62c0d141a18316 0x269632b89a48347 0x28d250dc6511435 0x198c2f04a358cae)) (q (w 0x254e16989528bc3 0x27da56fc65115bd 0x171c4d949f78cda 0xff628983fc9367) (w 0x2b6a56ac32b15a9 0x17045384adb8b7e 0x117e1a2845e94e3 0x4237bc6f70021)))))) (q (q (q (q (q (w 0x1bd400846ef8dde 0x1bd63a2820e8023 0x83a3a2c747041d 0x1d5c142420f8e96) (w 0x1d1e3c183ba850b 0xeea3a5c7850775 0x1e2c1dd47578f12 0xeee3c683ba8f07)) (q (w 0x15823c2c7ad0ac1 0x1ebc2b047898f62 0x15863d585608f17 0x1d8a346c7c50d19) (w 0x1f0438447638f82 0x1ce63e087388e13 0x1bd23bcc7c10ef1 0x1f043a346f58f82))) (q (q (w 0x15863e085608e8f 0x1ed2398c7c30e61 0x1f0c377478d8f86 0x1d163e187448ddf) (w 0x1c023a5c7c30e95 0x1efc38747018f7e 0x1cce3df87328e1f 0x1dc239ec7bf0e79)) (q (w 0x1efc3be47718f7e 0x1e163df87848efb 0x1c123b9c7bb0ee5 0x1eec00847058f76) (w 0x83e3dd820e8023 0x1c823abc7bb0ead 0x1e9c39547218f4e 0x1dd63d387748e57)))) (q (q (q (w 0x1e6a3bfc7a70efd 0x1e9c3d2479b8f4e 0x1bde3d386f68f4b 0x1daa3c1c7a70f05) (w 0x1db439b476b8eda 0x1c8e3b687228e6f 0x1c0a3a1c76d0e85 0x1db43b047038eda)) (q (w 0x1c1e3b687068ec3 0x8a396c76d0e59 0xf14011476d9106 0xd261a48022878b) (w 0x8a1a2c3450045 0x220401147a79022 0xcee19d80228f57 0x8a1a3c3470045))) (q (q (w 0xefc011434b8696 0xf2e1e58022877f 0x8a3d6c8410045 0x223c01147af90e2) (w 0x1ed644980228f63 0x8a3ddc8870045 0x21f401147bf90ea 0x1f0e3f980228f83)) (q (w 0x8a3e2c8790045 0x1f4c01147f390b2 0x8601083ce8047 0xf3a3e9c815079d) (w 0x741e740198032 0xf3e41587d2803b 0x1e9a3b6c82b0ed9 0x20a43d547a78312))))) (q (q (q (q (w 0xcee409833a8f57 0x258a1a5c1990695 0x6443c447d38596 0x1e2e0c8878a8f13) (w 0x1e122b0c1910ac1 0x202c3d647858322 0x1ebe40c87ae8f5b 0x1ed23d8c8370f61)) (q (w 0x20bc3dd47b59076 0x1efe40e87be8f77 0x1f0a3e0c8250f81 0x20843e247c38fd6) (w 0x1fce40787f28f8b 0xada011c7cb0045 0xcf456d47cb93ee 0xa0c14089ae9023))) (q (q (w 0xa8c14f819f102b 0x7401087a09057 0x166a420c8d70032 0x21c60e588598cda) (w 0x21d643385e710c1 0x21e64bf81c90691 0x79a43ec1cb0b31 0x8c4568488180ea)) (q (w 0x220613688809107 0xcda443cad5066d 0x223e199830b04ea 0x1ae2449c43301c5) (w 0x221c19949f78c62 0x2b4602382aa910f 0x2b56220843f0635 0x259a4c2c985053d)))) (q (q (q (w 0x259e35d86b9046a 0x26be0dd81bd135d 0x78256dc68f0d9d 0x87a571c19b0372) (w 0x38a572c27904ea 0x14244be4ae780ce 0x107421083ba92fb 0x15344a7861895d3)) (q (w 0x2bae1448a92929f 0x2bb62df85c10c21 0x2bbe0c6818b03c1 0x1a44296844d1375) (w 0xa2c22780f49377 0x1f8a578c11302be 0x2bce41988d715ca 0x2bd609a80110e2d))) (q (q (w 0x2bde3c187b70bb1 0x2be614382c30575 0x3dc22d4afb8cde 0x2bfe267845695fb) (w 0x2c0626785090a91 0xc92581c66715b5 0x27e2191c323040e 0x19c0f343258586)) (q (w 0x1b6429a8b02960b 0x1c4600887109607 0x23ea583c3770745 0x14b442048fb86e6) (w 0x2b1c3624b098a66 0x13544ac4ac78c1e 0x1b242a285ed0d16 0x1ed2585c97d0d96)))))))) (q (q (q (q (q (q (q (w 0x2c3646f8019003a 0x38a587c17701bd 0x2c4e0518b118116 0x2ac258ac6d915b5) (w 0x133422c4ab180fe 0x2c662e7860e962f 0xcba58dc5e70b09 0x10b40714b1d8586)) (q (w 0x2c7e051808b0032 0x183a590c4210a99 0x2362591c5bf0b82 0x2c962df85c50d4e) (w 0x1bd4593c75905fd 0x10cc5894b2985de 0x1a942e28b289657 0x17143524b298d5a))) (q (q (w 0x2cbe249846e965b 0x1aa2598c533090d 0x2ac43d04b338d0e 0x6ec2c34b359626) (w 0x9243634b378bd6 0xcf422b4b39848e 0x1b6449d4b3b8682 0x2cfe07b8146967b)) (q (w 0xab25a0c7470f1d 0x12225a1c2870586 0x2cb25a2c4470926 0x62c0f14b2d8b7e) (w 0x8943564b47831a 0x42e388810a9693 0x51a388c0590b11 0x16125a5c0730202)))) (q (q (q (w 0x2d0a5a6c3f907fe 0x1c425a7c6550622 0xc444fc471180ae 0x23aa5a8c2c30caa) (w 0x13825a9cb511432 0x1d5c378879901f6 0xc843634b558f0e 0x2d6631f86b896af)) (q (w 0x2d6e2e285c10d89 0x2d7647186d911c9 0x228a506c6551419 0xde42cb4b5f8cb6) (w 0x152c1fb86c496c3 0x7441604b638a1e 0x2d261138b4896cb 0x2d9e2238493125d))) (q (q (w 0x299a5afc65516bd 0x1b1a533c311106e 0x5ac06f4b698d16 0x2db6010834696d7) (w 0x23ce1e983d711e5 0x8400c801d0f7d 0x18ec36a4b6f915a 0x2dce337848896e3)) (q (w 0x2dd632d81171325 0x115a5bbc66f12e1 0x1a4c35e4b79887e 0xc3c0948b4296f7) (w 0x1e041b74b7d8cb6 0x2e0605180de96ff 0x2e0e28785090f05 0x2e1628785090f0d))))) (q (q (q (q (w 0x2c3257fc43f15fd 0x2292586c8df0042 0x108c2a64b878a6a 0x65c0c982aa8847) (w 0x2e2e1b4848e9713 0x2db25c6c30f0551 0x1eea5b6c37306f6 0x2e3e4698021003a)) (q (w 0x2e46219835b0755 0x12125c9c6850d49 0x2e5e1b98b958a66 0xe825c8c08b1721) (w 0xab21d4c3a9007e 0x10cc1d14ad195a2 0xd225ccc08b06b6 0x10243014b9b889e))) (q (q (w 0x2e7e09482b0973b 0x152a5d0c5350da9 0x16c1b74b4d969a 0xd543ba87b69747) (w 0x16125d3c5d7174b 0x2d345d4c3f707e6 0x2eae2f28586969b 0x149c5d6c42b0ab5)) (q (w 0x2ec62f38a80975f 0x1eb25d9c64d08e1 0x54c0878bb58106 0xde45314bb7829e) (w 0x23c08f81549773 0x2ef6278846c9777 0x2972443c669110d 0x2a7252ec6df1586)))) (q (q (q (w 0x1b744c34a9d80ba 0x221e36c8886930f 0x18c12d859503ad 0x2f0636c8a30977f) (w 0x5d25e1c0bd02f1 0x2f1e0558bc58232 0x122a53cc5b514f1 0x192c4c34bc992fe)) (q (w 0x2f3621286189797 0xd22553caa714d5 0x16d44cd4bcf8106 0x2f4632c88f89337) (w 0x54a5e9c28b0f59 0x179c365407b80f6 0x2f5e282893e97ab 0x15ca5ecc1f10da9))) (q (q (w 0x2c525edc6290c6a 0x9e41974b158cd2 0x2f6631f8bd897bb 0x11ca5efc313065d) (w 0x11942cc456b8ad6 0x21c0a544658b2e 0x158c37e4be18232 0x111c2454be38b56)) (q (w 0x2f9e08987ac97cb 0x128c5f4c35d08d9 0x17e456b898097d7 0x2b9419b4ad783a2) (w 0x13fc4874bed860a 0x40c22c4bef862e 0x2fce2f686c497e3 0x100a5fac2350661)))))) (q (q (q (q (q (w 0x192433b43fd87fa 0x16d433b44038dc6 0x24062da890097ef 0x19ea5fcc44708d5) (w 0xcca5fdc5b50936 0x95c5354bed97da 0x2ff619b83330da2 0x1b443678ab313b5)) (q (w 0xc3618689c297ff 0x1b3a4e1cae5065d 0x2bec5134c018dba 0x301624f89729807) (w 0x1aea603c49f17d1 0xc644ff4c0989e2 0x27fe0928be68633 0x12e625984b908b1))) (q (q (w 0xcf41a0810308b5 0x11ac024846e97cf 0x2cee26b8b3a9817 0x19d2606c3170d71) (w 0x9740c04c0f8b6a 0x49c2c94c118da2 0x17dc1ba85968b27 0xcfc4da4c138cca)) (q (w 0x12940a64c158682 0x30662158554982f 0x166260dc66b16c1 0x14943684c1d83d2) (w 0x264e32b8992983f 0x8ec0db4c21888e 0x309618b86ba9847 0x309e18b86290d71)))) (q (q (q (w 0x3032497c66b125d 0x30ae36c8c298ca2 0x30b60d582d70551 0x1b42617c5290da1) (w 0x194c4774c318a6e 0x30ce2b189a491df 0x1af261ac35d0ae1 0xb9c2004c378bb6)) (q (w 0x198424d867485cf 0x30e62ed86ba8803 0x52a61dc2db0559 0x2b9419a40938126) (w 0x30fe172814e987b 0x12ac17286e70cf9 0x31063258c0e8957 0x19f2621c5ab0ce9))) (q (q (w 0x13bc2364c45894e 0x197c3258c42988f 0x30ee3278c3a9887 0x15b22b3c2db0acd) (w 0x12b41734c4986ba 0x312e07b829e85cf 0x124c4d4c6531351 0x60c4f04c4d888e)) (q (w 0x314659d888c989f 0xdf42b181cd1541 0x314e041814c9543 0x24fa62ac0f71325) (w 0x21ba62bc523092e 0x13cc6034c59823a 0x3dc22d8c5898b7 0x3176218855498b3))))) (q (q (q (q (w 0x30b262fc5e715b1 0x1562616c0f7061e 0x48c5f44c618a52 0x318e225846e8247) (w 0x264a632c23f0bc5 0x158c2b94c678896 0x31ae293855498d3 0x2fba49ac6e51269)) (q (w 0x10243684c6d8ca6 0x68c0f34c6f880e 0x31ce11e85e298e3 0x11f263ac22f1435) (w 0x21da63bc341067e 0x13342a64c79982a 0x1c3e387875a98f7 0x115a091c4a50245))) (q (q (w 0xd745fc4c7d89ae 0x31fe226848897f3 0x267e04782cd133d 0x11c2640c65708d5) (w 0x321632b8c83823a 0x19042b98c230ad9 0xa3c51b8c238c5e 0x52404780830676)) (q (w 0x5320a4c2c705a2 0xcf41a0845b01ee 0x28dc642886e946f 0x4840a64c858292) (w 0x28dc4378c851846 0x52616382d10292 0xd0419e8c59029d 0x44463341498292)))) (q (q (q (w 0x31660418152946f 0x16240dc897f1905 0x168443d8343067e 0x53a0a4c1490b5a) (w 0x21bc641c45b01ee 0x52619e83410292 0x21bc19e83411905 0x52616681490cae)) (q (w 0x8ec2b6865118a1 0x145c38a813098a3 0xedc007800b0762 0xd0419f848108fa) (w 0x126443986c1026e 0x1562005c14910ee 0xec6282800f8836 0x5f462885f913bd))) (q (q (w 0x194434785730daa 0x12944378b3b111a 0x158c336887f1026 0x141400581490b5a) (w 0xede24e81488017 0xedc439800b08f9 0x21ca005c341067e 0x22440a48c15093a)) (q (w 0x12a443b400b8016 0xb02005c1490016 0x19a436a43b78cde 0x17944efc68f0933) (w 0x161444688910a0a 0xcfc59d89b508fa 0x221259dc3430682 0x21cc4378b3b0b46))))))) (q (q (q (q (q (q (w 0x12a424e84a510ee 0x2e005887b0292 0x52400584ad1111 0x52632282ba8017) (w 0x2cee278865308d5 0x2f22628c1cb0579 0x2f26337805d00be 0xa7a641c11d029d)) (q (w 0x321e15d8c8584fe 0x24ea644c35d0015 0x16d45214bf597ea 0x52a521c4ad0cc6) (w 0x2c645c14f072e 0xcf41a0845b01ee 0x54a005cc8910de 0x2c6a644c4a90132))) (q (q (w 0x70258dc343067e 0x8e40db4c8d8e7a 0x2e166800a991f 0x26b4648c6690581) (w 0x16140dc85e51927 0x22c1d14c958b12 0x6401087ae992f 0x2e6a64cc89d003a)) (q (w 0x19ac24384890706 0x43408c87ae9737 0x327612b86029937 0x327e0d582890555) (w 0xeea4a3c273128d 0x2d9a650c3dd0966 0x19b44e34b678cd6 0x328e02581b6938f)))) (q (q (q (w 0x16142c4824d037d 0x329e2b18870994b 0x2dea20cc42d0831 0x1bea5bdc21f0616) (w 0x282a654c0fd020a 0x843e14a0b89ae 0x32ae3ff8019003a 0x32b621584310039)) (q (w 0x2e3e4698019171d 0xfa4657c2cd056d 0x13f42758b8e9963 0x205640a829e9967) (w 0x1aa25fcc65717f1 0x12940aa4cb585fa 0x2540a54cb78132 0x32ee2ef85749973))) (q (q (w 0x1ada653c5af194d 0x13bc49c4cbd862e 0x32fe11586ac9273 0x330612e84170c01) (w 0x32fe17e8cbf0539 0x2a9c545c63f1515 0xb3436f833314d6 0xfcc1b84aa78cd2)) (q (w 0x2a1c08687a69987 0x14344784cc5829e 0x332621e8626998f 0x332e25680f7187d) (w 0x15c2480c6631201 0x6245034ccd869a 0x179c2c34ccf904e 0x20b40c8818d19a3))))) (q (q (q (q (w 0x20b4668882299a7 0x16840c8818d0b5a 0x334450c883899a3 0x2eae5d5882299a3) (w 0xaaa66ac2c50565 0xa1c66a8629199e 0x6ac1628977058a 0x1b54282847e999f)) (q (w 0x33660e88a7499af 0x3344143866d1566 0x20e42d38cd299a3 0x334441182b30cd2) (w 0x333c40486d31062 0x334e2d4882c99a3 0x205a668c2c319a1 0x334c4044c219842))) (q (q (w 0x336e3698831199e 0xcba499c93308fd 0x337e5778cdd84c2 0xb0c667880919b6) (w 0x6246688827140e 0x334603a8146999f 0x6400e80210f4d 0x33862db867699b7)) (q (w 0x264a671c1b11435 0x205c672c4470926 0x33a632089a499cf 0x2a8a675c70300ed) (w 0x2d82551c1ab0b72 0x337c4044b618ac6 0x33b6577880899bf 0x33be36a863d091d)))) (q (q (q (w 0x3322678c50514ad 0x295a664c191031e 0x1b12679c6830a1a 0x240a67ac6830a1a) (w 0x175c3534cf789ae 0x33ee24b848899f3 0x2dd267ec4130039 0xc0c64f4b758896)) (q (w 0x264a181c2d70cb2 0x52a67fc11d094a 0x18243524d018102 0x208c2668aef0b0e) (w 0x16e42d684731012 0x10ec0c6865706ba 0xa8407b81910c4e 0x62c667880d031e))) (q (q (w 0x205c681c82d0b42 0x341e0c185489a0b 0x209c27e84eb19b5 0xd7432b847299b7) (w 0x181c23c85449a13 0x208c2d185870b12 0x195c1ae856d0ac6 0x13cc352881f0b9e)) (q (w 0x34240c8818d099a 0x10ec6828d0b905a 0xa8407b81910c4e 0x63c40b89011062) (w 0x2406667880d0316 0xa8407b843b1a15 0x203431382cf1062 0x205c0c78191199e)))))) (q (q (q (q (q (w 0x205c68189010316 0x158c27e89b09203 0x208c32b835d1a12 0x1684413882d0b46) (w 0xdf42cd4d038d36 0x26940d687a7039a 0x112c41685a31046 0x34162d086370c82)) (q (w 0x341468180f70541 0x333c406818b031e 0x3416171867a9a07 0x20c432684a30cba) (w 0x168434188391a06 0x197436e86749a07 0x20c2685c64d0946 0x340c4048d0b19a6))) (q (q (w 0x340e2d086831072 0xe9420d860f1059 0x335c24085e506d2 0x78c033813b06ba) (w 0x63433482cb1012 0xb343f44d0b8316 0xa7434f8d0b1a1b 0x20340c5818f0542)) (q (w 0x20e430e8681199e 0x205c4808d030d06 0x98465b8cec9a17 0xa8407b87e9065e) (w 0x63c0c5829d05f2 0x24046818ccf101a 0x329c66f4cb7902e 0xda42f285871046)))) (q (q (q (w 0x6440c6848119ae 0x251c1974cdf8cd2 0x24945a3828d1012 0xbe465b8cdf0276) (w 0x6240c782a1053a 0x333c406818b104e 0x1a0c41c861d0d02 0x32de40b89011a06)) (q (w 0x2eac66b4cdf9a16 0x20240f1813b0b5a 0xa8468686690596 0x20e46818cdf196e) (w 0x2404340861d0d06 0x6440c5818f031a 0x240640b8ccf101a 0xeea5d5c3e30755))) (q (q (w 0xa3415c4cb78ed6 0x208c4a381cb19bf 0x6242d485a31012 0x9ec3e44ced904e) (w 0x2bbc30c8809084a 0x98440f882d19da 0x20e41978669154e 0xb3466486830d3e)) (q (w 0x6240c7829d05f2 0x333c406818b104e 0x290c418469f9202 0x198c682469f8d3e) (w 0x333c514880c8f93 0x240434f87e9105b 0x240616683328d3f 0x2640a54aef862e))))) (q (q (q (q (w 0x19c66981e29993 0x20240a5818b031a 0x1fa416688311992 0x1354590418d905a) (w 0x62c0c782a09643 0x3dc669cccf101a 0x1dcc3ae418d831a 0x33823aec30106aa)) (q (w 0x1fa2670c66305a6 0x63c51482a11996 0x332e667880d0316 0x13fc35c418d831a) (w 0x340e31e847299db 0x33b2682c2e10665 0x1c3c0844ced8d1e 0x80400680050602))) (q (q (w 0x101c2ae40058416 0x63434f8004801b 0x110c3448626800b 0x13820c8c191031e) (w 0x1414e455d87aa 0x20340c5818f19a6 0x30f40224005999e 0x58431e823f08e6)) (q (w 0x5d40b886b90d76 0x62466980f7062e 0x13c43728653104e 0x1a7c41a818d102e) (w 0x1d8c19088f48313 0xc0409c875908fe 0x1434669829d0a92 0x62c0c78189103e)))) (q (q (q (w 0x1a7c10582050402 0x1c3e0028ccf101a 0x152c09c83211315 0x1d7c3b1879b0aba) (w 0x81410083010eb2 0x14340c6869f0416 0xfcc30e89b48403 0x80414e420596c6)) (q (w 0x62c0c78cd30322 0x1c3c0028ccf101a 0x6463368cd8800b 0x160028189103d) (w 0x20e20c4c28d1525 0x205c329800517de 0x1634f8835031a 0x336a0c6c6691781))) (q (q (w 0xa8407b846f172e 0x111c330818b031e 0x1440d84950c9a 0x278a100cccf101a) (w 0x332c40b420b89ae 0x23c1d342018402 0x113467e469f86c2 0x2a74497848707be)) (q (w 0x165c34f8bb90f4e 0x209c335856306f2 0x1ad21efc0051036 0x28a440b469f8a02) (w 0x1e9e13089908e1f 0x2cba40fc49d125d 0x209e27f84470ca6 0x1fa241ac379194d))))))))) (q (q (q (q (q (q (q (q (w 0x206c24e84930e1e 0x1c3e667880d000a 0x1c3c0a98bc91989 0x20e616580051036) (w 0x40c0028ce71035 0x20e43f48cd301ee 0x208a41ccccf101a 0x20c42d085a707be)) (q (w 0x20e4404870f0402 0x19c387814c8403 0x202415080f7168e 0x333c406818f1072) (w 0x20b461043df8316 0xa8407b83df0fd2 0x1440d818b031e 0x62e667880d0e1e))) (q (q (w 0x205c669844718a9 0x62c10087e9105a 0x16002881b0e1e 0x1e2a005c00b0fe1) (w 0xd0c3c2418b8686 0x8061a18788831f 0x31921efc3430ac1 0x2f9c005456187da)) (q (w 0x1e162498bf88e1f 0x11923c4c4a5146d 0x196418c44658cbe 0x1e2e32b8c048633) (w 0x2f923f4c65d1801 0x195449a47f18cde 0x20362df8ca09013 0x340240bc659193d)))) (q (q (q (w 0x1964551481b85a2 0x20b62df8af69047 0x223a418c66d15ad 0x19a45ff48398dca) (w 0x23ce26d88f2911f 0x24be42880850f41 0x19bc245898d10f1 0x13541dd487994c6)) (q (w 0x18f42b54935899e 0x13fc35c86bb141a 0x78a18ec129063a 0x1baa2b5c1bd00da) (w 0xb4c33b46eb800a 0xf9c35d498b8cc6 0x28a63348ada941b 0x28de34786690c8d))) (q (q (w 0x23aa551c6d91849 0x2b5e4358805147a 0x7e257bc12d08fd 0xc6a597c0810392) (w 0x23c423e812d06d6 0x1e7c28b431b800a 0x11342474b478e96 0x134c22b4bb98cce)) (q (w 0x1bec3758bc98776 0x27d422b4be5800a 0x1c340834be789b6 0x3322083c0050dda) (w 0x88c0d142dd85ba 0x64010802297df 0x155a5fcc7df003a 0x135c2a2400d801a))))) (q (q (q (q (w 0x300616582b697ff 0x3016122824d0c2d 0x2cea5f9c61d17e5 0x89c4164c218922) (w 0x297a61ec60f0c2e 0x325a52fc66b06f2 0x14443624c5586be 0x1e041b84c658d12)) (q (w 0x327e58b8554992f 0x14288851312b1 0x1afe14086be9943 0x11ca36bc6d71451) (w 0x1522662c62d0c82 0x29c2665c54b07aa 0x145854a71800a 0x20ae002882a9617))) (q (q (w 0x1bb24d7c005135d 0x1400846ed800a 0x1bbe00286ee8023 0x1bea56ac00515a9) (w 0x1437846fb800a 0x1bde00286f68de3 0x1d3a3a6c0050e99 0x143a4474f800a)) (q (w 0x1bd600286f48e93 0x83a3a2c0050e89 0x14594420f800a 0x2bd60028af49653) (w 0x2d524acc00512b1 0x140854b55800a 0x205600288148217 0x1e82002c0051951)))) (q (q (q (w 0x2012654c10d0232 0x1d5c3cc4ccf85a2 0x22a266cc55d19a7 0x16b45b04c339866) (w 0x336e37b874c96c3 0x158c0e585af0b31 0x33f631b897299cf 0x1a4c15e81c3043d)) (q (w 0x1bfa680c6330c7e 0x342e03c86ff8dda 0x34360d086f70e69 0x6fe3a4873d037d) (w 0x1b2a687c5130d95 0x743e24d118a1a 0x344e45d80210032 0x282268ac6fb0775))) (q (q (w 0x345e26b845d0536 0x2b6c25f84131955 0x245c1f586d91782 0x2cf61888655167a) (w 0x2cf268cc6230b0d 0x113c5b94b3d8cd2 0xf961f28a0c9a37 0xaea4fdc19513f5)) (q (w 0x191431b8a0d859a 0x1d1c3cb84dc9a3b 0xa7c0198d0c9a3f 0x8d419a4d0d853a) (w 0xfd4307423d847a 0x250a690c5ed0d8a 0xb144fc49438dde 0x7341c1859a93f3)))))) (q (q (q (q (q (w 0x39c0834d238cd6 0x142c2838786820f 0x273e0e189ce9a4b 0xb4c33182b70576) (w 0xadc4e789249a4f 0x31463368c50939f 0xd7c09084a508d9 0x18ec32182f69a53)) (q (w 0x40c0a787fe9a57 0x17345694d2d81ee 0x34b44814ad38b8e 0x34c617d89589a5f) (w 0x1162699c66d19cd 0x1aec46d4d3589ae 0x34de2e384cd09ae 0x171c32b85ad1891))) (q (q (w 0x143415f4c498b96 0x34ee624889c9a73 0x165c0f483890ae1 0x172c2e385c90b32) (w 0x7a41c4859c9a7b 0x34f4314856f0ada 0x34f62e585c70b92 0x34fe42685a911a5)) (q (w 0x7826a0c5a11a7a 0x165c0dc838913ce 0x172c2e385c90b32 0x17240f98c1c8713) (w 0x1df41b841f38b96 0x63c3c349e78f0e 0x350e086814e983b 0x15b235bc6490d6d)))) (q (q (q (w 0x172c2e3835d0cae 0x171c2e686b69a8b 0x351e08181428d6f 0xae26a4c49d0911) (w 0xd3422e4d4b8372 0x135c68b84569a9b 0x116414d86a89a2f 0x345c4e6843f0d0a)) (q (w 0x14142a28421083a 0x344c37484d70daa 0x1e4425c874a9a2f 0x18845f2842901fa) (w 0x1b142e883f500aa 0x1a0c30b858b0b0e 0x1b7c46f85e7157a 0x17242e68d170a76))) (q (q (w 0x16f41e683c90786 0x67c46d88d310fe 0x219444e81e103ca 0x195c32586511a96) (w 0x98431486310cb2 0x32442688d30b4a 0xcb410e821704fa 0x1bec2f48b7e9a2f)) (q (w 0x188422085870b12 0x54c655806d08b6 0xf341e483c31116 0x2dfe2d2806710fe) (w 0x3dc69682a910c9 0xd741ca889d16fe 0x15d41a688d3109a 0x7940cd80290ade))))) (q (q (q (q (w 0x16942e585c703c2 0x10a25bfc84d11a6 0x2aec5bf4d2d9682 0xcb419582611a2e) (w 0x19843258bfa96ff 0x265c17c833297f7 0x352e33486cc9a2f 0x135c68b8d4f91be)) (q (w 0x354644e85c90b9a 0x236c6a9c31715a5 0x17246174d519aa2 0x153c69788ac9aab) (w 0x237c36686d10cce 0x1aa4187868310ca 0x22742e485cd099a 0x153e46d833305f2))) (q (q (w 0x1a0c30b83b10d89 0x153c6aa88df0bce 0x22ec199831711b6 0x27321d8c5a51aa2) (w 0x240c6328457006a 0x179c43f85bd087a 0x34bc24b8b6e9a5f 0xfd42ad8559099a)) (q (w 0x1b142e8841b0a0a 0x179c3418abd0c2e 0xf241e18d5511be 0x213446985a5079a) (w 0x1b41b74d2f913a 0xb340f2858b1956 0x2e144ac877d0376 0x174c175841d0a12)))) (q (q (q (w 0x33d430b86c50ba2 0x1a0c62f8abd132e 0xf341e483c30bce 0x35462d2887f0b7a) (w 0x34bc6898d371a9e 0xec41938ad311b6 0x17242e68261113a 0x234c1e683c90786)) (q (w 0x15d21d8cb7f109a 0x172c2e38ad386ba 0x17346a54d2f8cae 0x354468b4d378b92) (w 0x169436286170a7a 0x156a68bc6830bce 0x185c282841b093e 0x236c34188d30d8a))) (q (q (w 0x352c68b8d129a97 0x237c2f38d5311b6 0xf0c13083b11a6e 0x234c2d283cd0792) (w 0x22b21d8cb7f109a 0x174c4ac4b7f99ea 0x352e37186b69a2f 0x35126a7c2cb0761)) (q (w 0x2e826a8c89d0b72 0x17242e68ba18cce 0x7b408e814a9aab 0x151426b8c01113a) (w 0x172433486d50a0a 0x1b7c68984250b9a 0xf341e48bf91a6e 0x3dc6844d578786))))))) (q (q (q (q (q (q (w 0x152c28284989ab3 0x10946ab8cab0306 0x34dc19586df1a26 0xf341e4827b17f2) (w 0x353c1d888d30786 0x354a69bc5cd0b92 0x356e46d8d578db2 0x173465e4d379a6e)) (q (w 0x247265ec8db0b8e 0x1b946898d5d884a 0xf2413d8bf904c2 0x234c2f383c3079a) (w 0x357e69b88df0762 0x236c6af86511979 0x235c18b8d4a997b 0x344a65ec8db197a))) (q (q (w 0x248c253849b16fe 0x179c1e683c90786 0x35142a7855896ff 0x106c21288bb0b72) (w 0x179c52b891d0a0a 0x2dfc46b86830d36 0x234c6a78d3711be 0xf341e4827b17f2)) (q (w 0x32f413083b10786 0x2dfe25681528a9f 0x12a40a94d4b8132 0x352c64486e89abf) (w 0x34dc6a783b10d36 0x341a644c54f197a 0x22b468984d70a1a 0x35145fd86e7113a)))) (q (q (q (w 0xf0c2d085a311ae 0x185a6b0c3cd0792 0x1b9c6898d63884a 0x179c1e683c90786) (w 0xdc1514d659ac2 0x240c44586a3139a 0x12e43a5879f0a2a 0x208c44e88650206)) (q (w 0x174420f85b91a8a 0x14ec52b8abd123a 0x35846b288d70dd2 0x179c43f85c70b7a) (w 0x237c46986830d36 0x153c1958c891956 0x2fe46a78d37197a 0xf0c13083b104f6))) (q (q (w 0x231a1d8c3cd0792 0x1b9c25383b11886 0x17242d884651176 0x153e1d888c70b96) (w 0x34ea2d8c6650d99 0x156c282847d087a 0x72c1b4827d086e 0x85c33685990b2e)) (q (w 0x172c60d88ad043a 0x208e1d888c70b92 0x165c1b489ef1a75 0x17342d888df0cda) (w 0x17242e58c1b115a 0x208c68983b1118e 0x16c61e183c9079a 0x2132411c19b1999))))) (q (q (q (q (w 0x19b42cc81cb0712 0x35042e485cb04c2 0x153c46b83b1118e 0x1d40f243898b62) (w 0xec42d688c68a9f 0x325a1c4c3890b63 0x274446d4bf98df6 0xb02621c4cd09e2)) (q (w 0x135c6964c898cda 0x325e43f85bd09a6 0x32f61d8866d118d 0x9fc31889ab1425) (w 0x227457c82bb10ca 0x32f42e585c71892 0x231c2d88389065a 0xf241e68cab0762))) (q (q (w 0x172c43e43898786 0x26ae336887d8b92 0x12ae25584651a25 0x15c42b6862903e5) (w 0x5520f9c5cb0b8e 0x7cc1a6845b01ee 0x227417080991a7a 0xec446383891892)) (q (w 0x15bc651856c83e7 0x172c2e38217197b 0x34de2cc8629199b 0x306c0f9843d1159) (w 0x16a4624884d113a 0x231c1c484ab11ae 0xf241e685cb0762 0x22721e1c5c90786)))) (q (q (q (w 0x31240f988ad087a 0x231c2e585c91836 0x18c450641f38762 0x7840cd856f0c52) (w 0x172c42685c70372 0x234c1e181f31a6e 0x231c2e585c904c2 0x7ce14983890762)) (q (w 0x7ca1c4c4450c4d 0x4640a541f38b62 0x12ae4b2876c8787 0x2be22d8c6651781) (w 0x7cc4328bc18cda 0x6020f9c3b1118e 0x4440a743b180c2 0x34f6166814e9a6f))) (q (q (w 0x143c29e8ad508ad 0xd1a6a0c87f0b7a 0x2712024c04901e2 0x30824e2c5cb0b8e) (w 0x17246994c21888e 0x353e16882b69a8b 0x5c24e2c6591389 0x26ba020c1730082)) (q (w 0x2e126b0c2810506 0xb1c0a74d658de2 0x148c68d4d678236 0x35ae1b083a49ad3) (w 0x1fc6b6c0b900c9 0x35c60cf81e69adf 0x1a9237fc6ff00ed 0x1b526b9c68509a6)))))) (q (q (q (q (q (w 0x18e41554d758a52 0x3f44a14d778c52 0x75c03187f09af3 0x168c4694d7b8926) (w 0x35fe0cd829c9afb 0x33326c0c5eb12b1 0xb24666c2d30c96 0x333616d8ccc8593)) (q (w 0x1ada6c1c6830d4d 0x22b235bc8db062e 0x197433088df19e6 0x172c23288c713ae) (w 0x1adc16485c911a6 0x22ec1648c448d6f 0x33cc46342c98d6e 0x234c2e585c908ca))) (q (q (w 0x1b9c45d86dd11be 0xb2616486e311b6 0x33341648bfb1159 0x119637b87408593) (w 0x2562164c5b50591 0x14342a246b785d6 0x3116342895893af 0x1512666c047036d)) (q (w 0x19bc5a24d8589a2 0x39405c876c9b0f 0xbec17e89ae81cb 0xa8414e802501f2) (w 0x85c0cd81b703c6 0x2194426887f0b7a 0x362626b8bf0842f 0x117a6c5cad508b1)))) (q (q (q (w 0xa0414e4d8d809e 0x143c2f886c49b1f 0xa8407f83529b23 0x160c0f143539426) (w 0x38407286fa9b27 0x21fc033807300da 0x3ec0a140e583e6 0x40c4c24d95825a)) (q (w 0x79402d8a2e9b2f 0xeec37880e5025e 0x366643f85bd0f0e 0x11f2515c4971455) (w 0x36525f9c3f317e6 0x16f41dd8d9901ca 0x19ac5b04d9590fe 0x354a6ccc8ad16c3))) (q (q (w 0xc3c58e4d538dca 0x256435f88651b37 0x21fc2de84d31b3b 0x1ffc3548d9f83e6) (w 0x234c2f685ef0d06 0x12f407d81589b43 0x2564390843f08b2 0x368417586a30e9a)) (q (w 0x174c2e88c49113a 0xafc43f85bd0c32 0x1a0c36285ed0bde 0xb2446b85a90ffe) (w 0x1d464b4da391a6 0x134c4ac822903ce 0x325e1ea887f0b7a 0x1cae3a6872b030d))))) (q (q (q (q (w 0x1a9c1758c971a75 0x17b46d186070d4a 0x1a0c15f86c50bde 0x16a445d8d5311b6) (w 0x213446982c911ae 0x79a6d1c8c70ffe 0xd340cd888b027e 0x306c2b6856f115a)) (q (w 0x172c2e385c90b5a 0x369e624889d1b4b 0x12e44ac82fb0d7d 0x369c32c88650206) (w 0x17442f785ed113a 0x186430b8c490ba6 0x16a43ff887f0b7a 0x36a616488d711a6))) (q (q (w 0x367c0c3824b0a9d 0x174c303872d15b2 0x21fc4cb86a7101a 0x236c47983f50d06) (w 0x16a43ff88bb1aa6 0x36ae16488d711a6 0xd409f810318e1 0x1bd45bc84b90e5e)) (q (w 0x31c643f85bd12b2 0x1cc036813f1b15 0x1a8c638824b03ca 0x1b0c17586110ba6) (w 0x16a43ff887f0b7a 0x1b0e16488d711a6 0x1e7c313843d0a29 0x1e0c3a582ed0316)))) (q (q (q (w 0x181c35284b3192e 0x36ac3618ad90bde 0x1a0c43f85bd11e6 0x236c4638da907ea) (w 0x235c2d488bb1aa6 0x34ec3ff88d30592 0x31c642688c71b46 0x354c46d86c31b55)) (q (w 0x392361c3f51176 0x10a407187950086 0x79c03380750fbe 0x1b0c44e8d2f0336) (w 0x317c2e8841b07ea 0x179c55e8a57123a 0x236c34181f318e2 0x235c2d488bb1aa6))) (q (q (w 0x1ffc42688d30592 0x134c26d86b68d87 0x17b430486a50d4e 0x21fc2de82bf0d8a) (w 0x1cb40c346b78d06 0x265c353880d0f2b 0x31c635b868310fe 0x1cae2de82eb0e55)) (q (w 0x1a9425987950775 0x31c43958ad90c12 0x9b4341887f0b7a 0x236c132826b0d6e) (w 0x1e5646988bb1aa6 0x362e2e485131b31 0x36662e884db0d49 0x1a0c35b8d8b0f2a)))))))) (q (q (q (q (q (q (q (w 0x99445d8d5311b6 0x34ec46388d304d6 0x1cac6384795918e 0x9b445d8d5311b6) (w 0x31c6469826b04ca 0x284c69dcafb10c9 0x16142c5862303b6 0x31c428983f9115a)) (q (w 0x1a0c52b8c5f0bce 0x16a445d8d5311b6 0x234c16488d70ffe 0x2c741538c0683b7) (w 0x12cc68f4c7190ca 0x21fc2de89971b47 0x24463a289109b53 0x16f46d48dab85d6))) (q (q (w 0x85c1538b1c9b53 0x124431181dd1326 0x22b42c2858b088e 0x34bc6d4851307f2) (w 0x183c2e881db113a 0x1e542f38a5718be 0x354c46d868303e6 0xb2446b85a91176)) (q (w 0x1b0c13582650ffe 0x1a9a0edc8d3109a 0x182c3068ad90e56 0x9b4132826b03b6) (w 0x354c46d86830d86 0x76e42688d31176 0x236c3418da10d89 0x3a425e42179aa6)))) (q (q (q (w 0x25643a6843f0e42 0x174c10b86a305d6 0x17bc15f887f0b7a 0x236c34186c50bda) (w 0x325a074c8d31aa6 0x1a94353861905d6 0x235c46985a90ffe 0x174407442178592)) (q (w 0x1b142f785ed042e 0x354c46d8683057e 0x12cc6ce40e991a6 0x7cc43f85bd132e) (w 0x85e45d8d5311b6 0x12e43ac810305fd 0x21fc2de89590dea 0x21940f98b1c85ff))) (q (q (w 0x1b0e17c82ff05f6 0x185c2e985ef042e 0x16a46a988db0c32 0xb2446b87ff11a6) (w 0x10a210bc8bb01d2 0x92c0f2872b80ea 0x12cc3a587911b3e 0x174c43f85bd132e)) (q (w 0x354c46d860715b2 0x1ffc46985a91176 0x11623cac2c911ae 0x2b545f2886501f2) (w 0x92c0f2806d163a 0xbe435182eb05fe 0x174c3038ad90f2a 0x236c0f9887f0b7a))))) (q (q (q (q (w 0x234c2d488bb1aa6 0x1e5616488d70ffe 0x325c17d8b1d10c9 0x1a9c30882f90bde) (w 0x7cc10b87950d4a 0x2d2c6a988db0d06 0x235c3ff88d30b52 0x85e45d80e90592)) (q (w 0x1e561fa85ed0c2d 0x3a43ca8d99042d 0x22ec6a988db0d06 0x234c16488d70b52) (w 0x85e62488c681d3 0x236c3418c9794ae 0x366644e88d31aa6 0x85e46985e7042d))) (q (q (w 0x367643f85bd1b45 0x34ba6d0c5bd1221 0x92c0f08da38336 0x36744cb82eb1b42) (w 0x174c2e8821715b2 0x1e5444e8d5311b6 0x22ec0ed80e91b32 0xb2446b884d0b52)) (q (w 0xf5468f421791a6 0x85c35286190966 0x16f40748d990f2a 0x354c46d868310fe) (w 0xb2446b85a91176 0x3a60ed884d11a6 0xbfa10bcd9f132d 0x1baa10bc21705d6)))) (q (q (q (w 0x133464f845701f6 0x28ac24b8621037a 0x231c2c2858b086e 0x144c1fc8d8b115a) (w 0x18242e88ad9042e 0x141413687df10fe 0x236c13582650d6e 0x235c2d487ff1aa6)) (q (w 0x1b0a10bc8d30592 0x348435286a709b6 0x1a0c5a586b7042e 0x235c2d48d5311b6) (w 0x9ac13287ff0592 0x31c210bc8bb11a6 0xbc4697819b053a 0x265c26684b312b2))) (q (q (w 0x9940f9887f0b7a 0x76c10b889d04d6 0x18243628ad90ba2 0x354c46d868301d2) (w 0x36ac469884d1176 0x2b6413582650b7a 0x354c46d80e90c12 0xbfe42688d31176)) (q (w 0x162c4c981dd167d 0x22b446384470922 0xbfc28983f91b16 0x236c34186090d8a) (w 0x235c2d488bb1aa6 0x22743ff88d30592 0x21340ed80e9042e 0x1a0c6d586a683bb)))))) (q (q (q (q (q (w 0xafc2de8d5311b6 0x354c46d826b04ca 0x155217fc84d11a6 0xbfc282849f086e) (w 0x85c44e81dd1886 0x76c074826d0fbe 0x3a645d88d3109a 0x115c22c81011399)) (q (w 0x181c362861d0d12 0x16f42a28421083a 0x76e3ff88d310fe 0x185c6d385e7118d) (w 0x1af426681db0a82 0x171c2e683170ca2 0x235c46985a90ffe 0x92c0f241db8592))) (q (q (w 0x85e18b86bc83bb 0x171c2e68549099a 0x173418b894e85ff 0x79c02981e08d6f) (w 0x20b44e6822b1a82 0xbfc28786b70842 0x76c5808b4b0ca2 0x16a43ff887f0b7a)) (q (w 0xb2446b88db11a6 0x1b14345891083b7 0x234c43f85bd1616 0x2d3c43242ff81d2) (w 0x14fc22e80f70206 0x1adc1ee854c8d6f 0x14242878c3d07b6 0x9ac304860d05fe)))) (q (q (q (w 0x3a443f81db04ca 0x234c42685a90ffe 0x76e46d82c911ae 0x171c2e6831711dd) (w 0x1e1235bc8db05ff 0x1adc44e46c389fe 0x19446d241db83b6 0x15c09a46b791b6)) (q (w 0x5140a381e501ce 0x1c6c5898d9501ca 0x1adc5808b4b15d2 0x231c0f9887f0b7a) (w 0x106c30885ed157a 0x186421287df0842 0xb2446b85a90ffe 0x1a2c4ac46b791a6))) (q (q (w 0x107430586c50d12 0x1e5643f85bd0842 0x133418b86510d79 0x171c2e687950a8a) (w 0x1adc135826511b6 0x2d84463479591a6 0x16a42e4860f0bce 0x2c2e16488d711a6)) (q (w 0x2da417586bf1a75 0x2c2c210860b12b2 0x1424287850d115a 0x1adc132826b0f2a) (w 0x234c3ff887f0b7a 0x1adc17f889c8d6f 0x361c45642ff91b6 0xbfa35bc5050a1a))))) (q (q (q (q (w 0x76e42680e903b6 0x1a6c37481f30669 0x265c17c853b0d82 0x234a17fc2c909ae) (w 0x227435b8683192e 0x3a607481db05fe 0x19a42e485cd1ae9 0x3a417fc8df03b7)) (q (w 0x173424c46b79176 0x3a446f87958b92 0x12cc3524b0b8a0a 0x355c46f4b3f8d0a) (w 0x4e44814c4381d2 0x2e844564c7191e2 0x173426b8a2518e2 0x23fc1504ba18b92))) (q (q (w 0x368c0f3813d027e 0x2e8444e8b7d10ca 0x237c35b8c4311b6 0x234c42685a901d2) (w 0x310e16488d70ffe 0x15242a584d115d1 0x3a46ad88de992f 0x4b409786fa993f)) (q (w 0x21940a286731a5f 0x1f7c5898b7d01ca 0x134420d842515d2 0x227462185490a96) (w 0x7cc43f85bd1742 0x234c64f80e911be 0x3963ff884d0d6e 0x3943efcd551159)))) (q (q (q (w 0x39658580e911be 0x34c23cac5050f29 0x16f430786a707f6 0x368c14e4b0b90fe) (w 0x23fc30e8b0b0d46 0x9ac132847f0906 0x3a446f8ba1113a 0x1ffc2a284d909a2)) (q (w 0x327c16488d70b52 0x1adc469884d01ca 0x7040cf81e29617 0x256439d86f10bd2) (w 0xbec30787450e92 0x4f409c882b0d46 0x1364585812d025e 0x21fc2de854509a2))) (q (q (w 0x2df4432826b04ca 0x39464f8ba1113a 0x16a43ff80e911be 0xb2446b86b7109a) (w 0x1a1c6224b0b91a6 0x107430685430d4a 0x21fc2de8b0b0842 0x327c13582650d6e)) (q (w 0x2c2e469884d01ca 0x2df435382fb10c9 0x107430689590d0e 0x15242a58ccb09a2) (w 0x16f45d0889d1616 0x1ffc07488df10fe 0x327c13582650d6e 0x396469884d01ca))))))) (q (q (q (q (q (q (w 0x1ade34382fb0d4d 0x3943ef484d92b2 0x237a072c0e911be 0x3a407287958f2a) (w 0x168c4d588c681cb 0x234c16488d70b42 0xb2c4c840e981ca 0x236c37280e503e6)) (q (w 0x8944ac47df9176 0x231c5d882fe9323 0x1f7c45d80e51a8a 0x16cc43e42ff91a6) (w 0x168c60d88c690fb 0x235c2e585c90b42 0x35140724b0b8592 0x161c0dc8c009837))) (q (q (w 0x310e52b85e70c36 0x3a40728c1b118e 0x21f407240e991a6 0x306e113860e90fb) (w 0x237a622c34d1115 0x236c2e480e9031a 0x34c626a8958993f 0x2e8469dcd5101c9)) (q (w 0x1ffc64f80e911be 0x31c451240e985fe 0x1e6426f42ff89ae 0x127c2aa4ba18eae) (w 0xbd264fc41b18e3 0xf645d0415b82b6 0x3506165833685eb 0x162a3cac50d0f29)))) (q (q (q (w 0xaec0dc86451716 0x21f44638c010bce 0x355c45688df0cde 0x141407287950596) (w 0x1f7c46d88d301d2 0x40c44588ac8f2b 0x2194585889d069a 0x27143288c490ada)) (q (w 0x1e542d085a3118e 0x235c2e585c711b6 0x39446987ff0592 0x1f7e21b85588f2b) (w 0x21f643281f31b35 0x68244ec3d50c31 0xa8c35380370ba6 0xeec39b832f05f2))) (q (q (w 0x21fc2de86830a26 0x1e5407481d903e6 0x365c07282cb11a6 0x265c2e88d1f0206) (w 0x174e19782f90d4e 0x174435283d50c1d 0x271624c88de91b7 0x1a0c28985110ba5)) (q (w 0x16f416581db11be 0x3a407281f310fe 0x1e543ff88ad1176 0x33520edc87d11a6) (w 0x16f60ed80e50cde 0x174e19782f9190d 0x174a43ec2f91909 0x19bc07282cb03e6))))) (q (q (q (q (w 0x21943ff810303b6 0x183a0edcd3b0b7a 0x35022decae90ba2 0x3940f986c10dd2) (w 0x14ec16487950d36 0x14142e485cd138a 0x162a072c1db01d2 0x10f45f340e98bce)) (q (w 0x1726254814e83b7 0x3922e6c4a901c9 0xcda2e9c76d021a 0x13e4612476d859a) (w 0x18c415d47958dca 0x53c53b85d28fff 0x173407282b7150e 0x173645d80e5059a))) (q (q (w 0xb722e9c1b90b15 0x186c2c342dd8236 0x22ee2f38a5710ff 0x353c6a281b9118e) (w 0x234c07285cd0a1a 0x19b45f084aa91a7 0xadc658806103ae 0xf2410e82cd0302)) (q (w 0x1d64180421d81ca 0x14e410e49c58dea 0x11dc1e683c90a76 0x16b42cb421d8b9a) (w 0x87446988de8793 0x17401f84aa843b 0x3dc0cd85750296 0x172c2e3829f053a)))) (q (q (q (w 0xf0a1e6c2b701ca 0xbe41e644ab811a 0x219413f8631065e 0x19a41668a3d124a) (w 0x87610e80e503e6 0xcd21e6c4d90845 0x9442c34423862e 0x4840a845cd8496)) (q (w 0x12741c5848a82a3 0xa740cd85750ade 0x22b407285cb0b8e 0x219413f8631043a) (w 0x34741668afb0576 0x87445680e50cde 0xe2e26b86a8843b 0x7cc2e3c2cd065d))) (q (q (w 0x39610e82f901ca 0x3920f9c22d0c31 0x87616488d71a7e 0x16844d58d7d118d) (w 0x87416488d701ca 0x1b4097814281cb 0xb2602d81e4843b 0x172e1ff83f50c2d)) (q (w 0x11f4083c059020d 0x2196005843d11e2 0x79a36bc5290dad 0xfe424048ad806e) (w 0x1bec1b68480918f 0x174430c48d39a5e 0x2de246fc8f311af 0x1ddc1dd83550966)))))) (q (q (q (q (q (w 0x1ddc1aa8bc891e7 0x28f625b86269357 0x78253bc3fb1501 0x330c23e4b0b8496) (w 0x120403682c896f3 0x1aa25c5cd2f0df6 0x233a5e4c4d30d0a 0x1954188890f1782)) (q (w 0x2f9e178828497c3 0x58c21b8cad03e1 0x26240be85590da2 0x7c607285290dbe) (w 0x7024c4cbc11199 0x31260f181e7048a 0x24d2643c2c3056d 0x14fc28581411a5e))) (q (q (w 0x2f8269dc43d08b2 0x16c0f14be18a26 0x4bc03684811a7f 0x35163cb84de9a83) (w 0x35460d182030509 0x4bc6a9c12d0dd5 0xf6423e8d55867e 0x1af434086c49aaf)) (q (w 0x1ecc3438cf89ab7 0x35d6269874712b2 0x68c0f281ff0381 0x2c720d1cc4917de) (w 0x6e46434d7d8622 0xac01b81e31b17 0x116422d8d571b2b 0xaa26ccc43d11e2)))) (q (q (q (w 0x2c726cdc19b0586 0xc3c6cd81e704c2 0x23c46cc80f70276 0x366e19e86ea9b33) (w 0x15fc3134d9d825a 0x1d1c6ba8d449b3f 0xbb46cf8ad89a8b 0x1a0c4ac8d4505d6)) (q (w 0x61c28b826d04d2 0x1d0c39687a31892 0x14fc21e83bb0eae 0xbb60f381e3048a) (w 0xf6410e8d951b39 0x1e8e21e845908b6 0x10a46a2c60f11a1 0x16fc2e087710f26))) (q (q (w 0x1d429f89cd06aa 0x50c0a083f900e6 0xcf41ec87a30902 0x10f422c845b0972) (w 0xf4c2a647a39b32 0x35026bac93508ae 0x1cdc5c586fb17de 0x1a2c2c186c69717)) (q (w 0x23ce1d788f29a83 0x365618786591685 0x2fbc0f24d9981ee 0x2d245944bef83c6) (w 0x1e8a6cfc61904ca 0xf6437547a39b32 0x368e01586ea9b43 0x50c1fc802b1399))))) (q (q (q (q (w 0xac0a34da58902 0x116c22c8d3b0a7e 0x5840bc4d3b887a 0x27fc12a8061043e) (w 0x2d0c58e82b70632 0xc3c32c880b0586 0x12e46d24da781ca 0x116422d83d911e2)) (q (w 0x1e8c6d34da9887a 0x35d66ba83ba8f47 0xa8a6d3c92510d9 0x355c4784dab8d46) (w 0x355e21e845908b6 0x21ac42f86d710d9 0x68c55e88669b5b 0xc5c19a82610b9e))) (q (q (w 0x21ac6d686e50f2a 0x7c44364daf90be 0xeec1fd8a811b63 0x218c19f84cd09a6) (w 0x36d612883209b67 0x36de54082bf05d6 0x18fc6484db9932e 0x1b7c6ddc66914da)) (q (w 0x6e42c18a8110da 0x217c6d78bef0346 0x1cd46ab81030276 0x4b437786f70e76) (w 0x11f419f88f1025e 0x1b942114daf887a 0x137a6dec85f10d6 0x1d7c37a879b0772)))) (q (q (q (w 0xa0411283010eb2 0x9846de8a130546 0x37062c18c489b7f 0x36cc43687431502) (w 0x10f423e885f03e2 0x25626e1c1e3099a 0xcfc5408b5b07f6 0x233c1b589589b8b)) (q (w 0xb04336866911ba 0x9fc14082fd1b8a 0x134c6e18a130546 0x79c0dc82451b7e) (w 0x116c1ec803703c6 0x36bc080807308b2 0x23c423e812f067e 0x36926d7c7a3087a))) (q (q (w 0xcf410e88631b3a 0x170c14186269b4b 0x50c6d48da30b8a 0xcf410e8d529b7f) (w 0x12e410e8da51b7e 0x116422d83d9067a 0x144c6d84d53887a 0x36bc3d18d529b4b)) (q (w 0x1a0c0ed83ba9aa7 0x2c26d8c5110a26 0x1a4421584370032 0x15640ba823f0bb6) (w 0x1e5418b86510d72 0x8fe07286e509f2 0x218c42b83b311e5 0x115c26681f091e7)))))))))) (q (q (q (w 0x1204436812f1b3a 0x10f41dd83f90a26 0x145a6cec86310ae 0x217c4798d9d075a) (w 0x8fc4358db10f52 0x215c431885f1716 0x354c07b810301f6 0x36bc28287a3087a)) (q (w 0x36f46d282ec91e7 0x4003886310be 0x13346d78b4b0972 0x79c130845907b2) (w 0x10f4080845b006e 0xbb647980730f46 0xffc39d85851891 0x79c12289590e8a))) (q (w 0x32244624d5383c6 0x8946a985c10b0a 0xa8c13f86230502 0x79c0dc82ed1426) (w 0xf6401b847b03c6 0x116422d84b90286 0x1c000810100e6 0x1e21e8daf11e6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,50778721778975155612360729),(5,548888),(6,1153045214430691535),(7,1153045214564941905),(8,1805979735667294212),(12,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(32,120958896783493),(34,108313439240333),(36,7342691439533838475398),(61,972878684850626695),(73,828755250437587089),(114,235),(116,4685981958661636407334),(131,21460868502577773818322948),(133,25389877416323669033009156),(145,120960574726297),(164,16510509240),(168,7969952807728494739589),(173,698235057715145910666859528210),(189,122055791108238),(196,16778756283),(197,27112816739),(198,17114833134),(199,26643054691),(200,130857454854319),(208,1315075283132653572),(209,5963751411892368446702149406081028),(215,101167217877125),(219,810742502202318980),(223,32038674249289998237229062),(224,1324114368627269638),(235,1035923583082487942),(237,563017029469773901),(238,3837206520499544596488),(246,103365435777161),(248,17114603740),(249,4169432579004164341805),(256,27381252195),(258,4685909891720273322016),(261,4612122914324513988628),(263,1806001728584532012),(267,1139548161054703836),(270,391835709247488007),(286,17181810861),(287,139103322226836),(322,1819486138784964626),(340,846777897163456660),(343,136901345706132),(345,16510288053),(347,1507494),(351,69827377741886),(356,3837242549296160636935),(366,12148088985),(371,1121531563521417369),(378,307041169819187842248950194242),(383,4612122919274128515097),(385,12550840489),(388,9335106447525834768546),(389,1139539361270186146),(390,1098979476296319149),(396,12349513901),(397,1182079707477549035912689670677829907248103428),(398,1153060609204068533),(401,21341651007),(402,134153036538020),(413,80273342496835),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,124804368744580),(424,178126521466949),(425,97925795604661681705484313),(426,178125984538628),(439,1468220762757849094),(440,1468229558850871302),(450,1035945575865442438),(452,549493036447842323),(453,563017030140862524),(468,1044953874766020741),(472,14899536007),(475,14429864102),(477,15053020595190753755202),(479,923326993851793540),(481,101165338525829),(482,932334193106534532),(484,1108016365720846534),(485,986377388634980484),(486,563003284902903825),(487,119860593524899),(495,26106183779),(498,1153060606586691772),(500,113260906021007),(510,38387453479846891496267846),(512,1153058410180968663),(513,1139547611433074872),(524,1071978770998018193),(529,17181941936),(552,981902380739747986),(559,65592084914381524554621062),(562,1328598175166021636),(566,990910679573102740),(570,9261364524272049627284),(579,122060287959238),(582,15101255887),(588,140204511707358),(597,101166412406917),(604,52232909922324),(679,3837138962656239230993),(686,12839492372788973043793),(688,16913375373),(691,1153060609539637429),(693,3837386660635610390535),(696,129757942939812),(699,1071984270166614182),(713,120960776315013),(718,1071984270166769830),(728,140204713033959),(734,67793163366038864226610669230240669762),(739,12617908377),(740,123707407409300),(741,508963938873499696),(742,468430992672546863),(745,752161617890566214),(747,1639371844329504812),(748,1639378441399271468),(752,17249018101),(753,138554371571884),(762,13503521126143398363182),(766,139654017630414),(767,139654017630382),(768,131407076245678),(769,139654017433774),(825,238708374114467845),(828,9445854497301537136824),(830,1153058409375531192),(831,12950091770787864870978),(838,15053110685878018850874),(844,1144052860663316666),(847,9445872513900345131213),(859,68726724976693),(861,1153060608667254972),(863,382838957635182617),(865,16980304085),(872,140754603065566),(873,2039989),(875,17114833121),(885,2804215883863232135172),(886,1751936540138848260),(887,1769950938648330244),(888,1787965337157812228),(889,120958896734355),(890,1751958533056086060),(891,1823994134176776196),(892,3318039),(893,1842008532686258180),(894,1121526065158439108),(895,19948161548430509430849540),(896,3252489),(897,3350793),(898,3285261),(899,3350797),(900,3186959),(903,5704802357),(904,468430992672219143),(906,2875671),(908,139104663568468),(909,3350807),(912,3318043),(913,3350811),(917,831924723608170158328480210953),(918,3350817),(920,3219749),(921,3252517),(923,3350821),(924,3186983),(926,3252519),(927,3285287),(929,3350823),(930,1769972931565568044),(931,14352044320389790793794),(932,1783483730447679532),(933,14499618272979467206722),(934,1819512527466643500),(935,1842030525603495980),(939,14794766178158820032578),(942,37479504623934621553623044),(944,3350845),(945,3187007),(949,3350847),(950,17181311129),(952,3252549),(953,3285317),(954,3318085),(956,3187015),(958,3252551),(959,3318087),(961,14942340130748496445506),(962,14765711573),(963,14610298737421724516418),(964,14295441555),(965,123709823819986),(966,3219821),(970,16980476129),(973,3318109),(976,1116972980930379896),(977,6678478016600699740185),(978,3318111),(979,140754468405297),(981,80273342496875),(982,756685010740740136),(983,954843394345042004),(984,1134987379439861884),(986,1143994578694602878),(989,80273342496880),(991,963850593599782998),(992,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(996,1121530463204868265),(997,128658364104876),(1001,1384583),(1007,1153045214564941969),(1012,140204511797470),(1016,118761685950662),(1017,810728206269186100),(1023,16510787768),(1028,1139548159779504309),(1030,15053034108739421585474),(1032,37783101318059662709923844),(1034,2150098844208105591415719610859524),(1035,846779546632364201),(1037,92919001415815),(1039,127008023134361),(1041,129757941899301),(1043,139102651064468),(1045,2150098844208105591415721020260358),(1046,37480722203628425615786028),(1048,1153061707843043503),(1050,15503909033),(1052,9335106467317245296785),(1056,1117012568181407864),(1062,20771378196846996932004104412875571244),(1068,1044962122311188646),(1074,28412966877247168307175428),(1080,1044962122311188649),(1082,1035926878865449012),(1084,7969961822626411520132),(1086,103915861745684),(1087,554003234286264358),(1088,4169432557562009690129),(1089,9408970012502665863330),(1091,1148557008905371810),(1093,47834460618772),(1095,77380661294714143345311906),(1097,923334690366128264),(1102,4169450606598961078320),(1110,3837233542096905895941),(1117,4685981958661636603942),(1123,427889798859579414),(1129,1012666085185398941849200246788),(1131,4612194982365254754352),(1133,4612235519711716900941),(1135,4612194982365590298672),(1142,463924093772251215),(1143,1139548160517644476),(1144,51682885672982),(1146,69825297276990),(1147,1148541614803321040),(1148,134152566751385),(1149,1148536666665402575),(1150,128657961615559),(1151,51682885394454),(1152,17181409433),(1153,50583374045204),(1154,1148539965267435730),(1155,141303955292256),(1156,977380083239649332),(1157,119307280253012),(1158,119305065463832),(1159,1148557009576755388),(1160,477416199010238508),(1161,32039854985043496312889349),(1162,101715094208552),(1163,140204712886453),(1164,140202833838296),(1165,119307280056404),(1166,4464621033075656753200),(1167,119307280056406),(1168,141295700902008),(1169,1153058408301527209),(1170,17114267826),(1171,1099008066618687657),(1172,12415467544),(1173,9076843046387410722982),(1174,14429913266),(1175,9150242661430939549736),(1176,101712878960664),(1177,572017632124526614),(1178,123314344747336099095494722),(1179,101716972601368),(1180,9003024536647971258573),(1181,9445881522748867313852),(1182,17114267829),(1183,122060287959175),(1184,1139514072368562330),(1185,2435078316766309433348),(1186,9113790554088039424148),(1187,1053944579265732770),(1188,977380085454536756),(1189,990910679573176468),(1190,77682819061747089103626436),(1191,42041906573270440252408935167459459104),(1192,136905640345652),(1193,1121515065813467188),(1194,101715093651496),(1195,139104663273524),(1196,262470492037476332793191841836),(1197,139104663568436),(1198,1098981675520925843),(1199,9002970478057333629075),(1200,1153060609606779061),(1201,12349415559),(1202,16510288019),(1203,5192923329947815094563755007525026),(1204,3252503),(1205,135256373395622),(1206,1139529467276443796),(1207,118761551667348),(1208,1108004270019068039),(1209,1098999269854716114),(1210,1139511872942653588),(1211,12349464745),(1212,1108004270018969779),(1213,1044936279962443912),(1214,69825498669118),(1215,14161477798),(1216,140200082030758),(1217,73753035303663857338130524),(1218,382843355748802580),(1219,1148554810553467064),(1220,138550612820070),(1221,1153058410180968617),(1222,14429913251),(1223,139100570427540),(1224,2150158270771006118243477641109550),(1225,118761551708308),(1226,262470492037476332793527484462),(1227,69827377725500),(1228,9003056067342652514500),(1229,136905708208312),(1230,1157562007659987028),(1231,14496768133),(1232,9371954918370892693659),(1233,1144037465017344142),(1234,127558517170340),(1235,45633759518740),(1236,1139529467276443853),(1237,8275532635339373413657462557917188),(1238,1148553160883421363),(1239,2150190453584585897409895756611588),(1240,76171329700799479589470404),(1241,76171071437359852419358856),(1242,572010484829143110),(1243,1153058410180968679),(1244,1126021967399051474),(1245,16980336855),(1246,9335151507164628623556),(1247,76473634987712128721838227),(1248,9002839869819446263869),(1249,8633923005492946550929),(1250,4575269945379467411500),(1251,9224471042172615540923),(1252,139100570427539),(1253,414379000178581529),(1254,32039854985043497856811012),(1255,9408893421071289884834),(1256,69827377856604),(1257,382851601616109593),(1258,17181311037),(1259,572010485164728400),(1260,9445854497302812360917),(1261,1148555905367113890),(1262,1121515615501844520),(1263,140204713033950),(1264,508960090515308561),(1265,563000534983155732),(1266,414377898519330836),(1267,262474119257666047147430658054),(1268,1153024871049322663),(1269,140750106255527),(1270,1818811),(1271,572010484829167686),(1272,184665178586136593),(1273,1144051206965936180),(1274,563017029805252677),(1275,9445872513898734125235),(1276,1098981675319500964),(1277,8634116660276118233255),(1278,120958897053836),(1279,815243901531111464),(1280,414377898519330841),(1281,67623992074260),(1282,563009333223923732),(1283,1053946228801650850),(1284,68725651431484),(1285,563003285440069692),(1286,16510238873),(1287,140202498285778),(1288,382843355278901268),(1289,382835108740366361),(1290,990895282047819909),(1291,4612122915425703338009),(1292,2089141),(1293,1139538264241578148),(1294,108307600261140),(1295,69825297104947),(1296,1818771),(1297,122602056810528),(1298,563003286044188704),(1299,9371909852130196578344),(1300,140754603188446),(1301,123709823836368),(1302,137451571470490),(1303,47834460635158),(1304,1153061709319946478),(1305,9224480056518695886995),(1306,1044959372659425413),(1307,9408979022453182972082),(1308,1745043),(1309,563017031214342189),(1310,441403896880578610),(1311,136900540309652),(1312,563003285440167968),(1313,2039961),(1314,508960090381090833),(1315,1099005867595505828),(1316,8560262142083107954821),(1317,140754200232120),(1318,1121531563521802424),(1319,495453140528291910),(1320,4058752127208035762198),(1321,9445786909219312910481),(1322,936845491261546632),(1323,572024230469492830),(1324,1108013067185733798),(1325,1153052908595773584),(1326,1148546562940928162),(1327,1040455223679320279),(1328,1108004270018969747),(1329,118761685827731),(1330,140204511600855),(1331,103915996954748),(1332,1153058410180960440),(1333,128655545450658),(1334,1153061709118619873),(1335,139654017376430),(1336,314470321470415540720478142508),(1337,134702254981172),(1338,1108016365787996326),(1339,572025878461669447),(1340,16711876792),(1341,554003234286264390),(1342,1153045214430691533),(1343,1153060607929024717),(1344,69827377872990),(1345,1153045214162247888),(1346,1153045214162190541),(1347,118759605084293),(1348,972894630654935133),(1349,1153059509826420911),(1350,1071953480082833553),(1351,127005942497455),(1352,1139548161054613692),(1353,137451571470514),(1354,9076843046387409870919),(1355,120958897053844),(1356,1099002567047020653),(1357,1035944471051493460),(1358,9076843046387410083975),(1359,1022420481855627428),(1360,1148545463831830663),(1361,140204713017564),(1362,140753528881327),(1363,1148546562940747929),(1364,9003029029250066129060),(1365,140754603122926),(1366,1143993478645424169),(1367,14899601553),(1368,114361021636743),(1369,1108016912322150575),(1370,9445881522744840306863),(1371,15503655093),(1372,8560329700476370092167),(1373,1507367),(1374,4685981960860727042096),(1375,1148555360443547759),(1376,14899675311),(1377,17181376687),(1378,990895283188695173),(1379,42041784819391696973237511897744130128),(1380,684626311486185496),(1381,1134986279256465449),(1382,954842291477291049),(1383,792725353370058887),(1384,9002857885867424759941),(1385,1099008066618826916),(1386,262468981064678267941168398340),(1387,1134976383651840024),(1388,69827377872958),(1389,1153061709319946462),(1390,1130537662727880868),(1391,9445872506202152796324),(1392,77380661402821424854696098),(1393,752191854459879465),(1394,1053944579265675409),(1395,936845489248239625),(1396,123314603042287727034376258),(1397,137451571470517),(1398,62129588469808),(1399,17181941913),(1400,14429888659),(1401,1116994974048518160),(1402,3173137230899041058820),(1403,423386199231766547),(1404,2015413),(1405,1761461),(1406,81919321194564),(1407,53332421550148),(1408,572010485097603104),(1409,17114833111),(1410,617050326775963684),(1411,7969930302377627287687),(1412,1117015317564457080),(1413,3837206520499544596516),(1414,1144034165945630846),(1415,8228184702364379390092),(1416,936845489248239749),(1417,114361021636741),(1418,17114833118),(1419,121501739794452),(1420,1067415241476603984),(1421,572019282063188035),(1422,12617949360),(1423,8634058123376835305605),(1424,508960089911697440),(1425,62129588469840),(1426,16912310332),(1427,1747430194417139756),(1428,4612172457768168833068),(1429,112711754195077),(1430,8389484636),(1431,8560118005452407775367),(1432,118761685901510),(1433,68725651243067),(1434,9150521906049252991096),(1435,4169432591651031081001),(1436,69827176046639),(1437,9335065929974743187652),(1438,1148557005348339736),(1439,68726725271643),(1440,12433582936723997425730),(1441,134153036538004),(1442,135254830145749),(1443,311992929976338370547801489474),(1444,68725651152941),(1445,382828510462550021),(1446,3837386691975785865248),(1447,16980025492),(1448,16980025508),(1449,99516809199740),(1450,168797668150216573936684183442075429158916),(1451,11732701255109542625326),(1452,9445872510600199241907),(1453,8523702366),(1454,141295700902000),(1455,134702322122836),(1456,15973802199),(1457,572024229395554336),(1458,135255433822383),(1459,15503909077),(1460,69826370846779),(1461,8154397726069541183630),(1462,70730204196258027511496836),(1463,981902380337037398),(1464,1148553160883462366),(1465,122060287959250),(1466,118761551470739),(1467,118761685926023),(1468,98531217857769513719308294),(1469,626471413061316077540284399778),(1470,1745077),(1471,136901546942600),(1472,936845489248256133),(1473,122408425186410819356295234),(1474,119688342092277903713206338),(1475,1004420928631717972),(1476,1098981675520925859),(1477,67958890870528956026093921653445771268),(1478,101167217803412),(1479,119860593524848),(1480,1044953874564259973),(1481,68726725247067),(1482,9076770979996205965510),(1483,1108004270019068111),(1484,972890232742617221),(1485,8523395679932774629508),(1486,139654017458350),(1487,9002970478057132277924),(1488,307041169819187842248950251586),(1489,1468220762757849127),(1490,200665972908036),(1491,4132561606656395673604),(1492,468430992672694351),(1493,8744801644812892143752),(1494,1153045214564909263),(1495,140752589619407),(1496,572025879736934494),(1497,9187451443338951557268),(1498,6198795139782940852264),(1499,65288783476253002348658728),(1500,1148539965468762310),(1501,972878686729740421),(1502,9335065929974743072916),(1503,131404995559591),(1504,1892533),(1505,11745312913),(1506,990895282383323269),(1507,990895283725607045),(1508,68725584339004),(1509,140204444418232),(1510,4169450606599229276177),(1511,7785255666367503343748),(1512,12148162713),(1513,6678527591384127406120),(1514,572019281996005438),(1515,118761685311583),(1516,77078097798414408218697862),(1517,135805256892580),(1518,103366442459281),(1519,12349472941),(1520,76472675473225341526007887),(1521,136905037242564),(1522,20771337580031890127038055711911231492),(1523,1819488887564034066),(1524,120960776315028),(1525,136903963353236),(1526,1153050159816654993),(1527,88255421988844984502124548),(1528,414377900465627161),(1529,4685981953163004616783),(1530,77380661434358717813817517),(1531,1153058410315284664),(1532,30830486412040401280090116),(1533,16711868600),(1534,9445881512302030028962),(1535,563003286044188752),(1536,1384614),(1537,9371761233342493351976),(1538,508963937866604583),(1539,123709823819924),(1540,9445872506202488479932),(1541,9003002018649834406021),(1542,1153060609606975708),(1543,1153058410315284696),(1544,140754602934447),(1545,1148545463832297679),(1546,69825498636355),(1547,117108257226888),(1548,1013431976714764495),(1549,4169459613797343174701),(1550,32040297801484556246286402),(1551,1153061708313141455),(1552,1139534415213011140),(1553,8560239617486827618436),(1554,140754468831452),(1555,1153060609607000284),(1556,140754468946140),(1557,140204713132252),(1558,12148088853),(1559,140754603065569),(1560,140754603065551),(1561,8560253137630484283478),(1562,129757943079076),(1563,9335178535359059959996),(1564,1153060607593390268),(1565,1121499673456427156),(1566,2515298598550982996049172416266306),(1567,136903694426260),(1568,140754200477912),(1569,6235571516195891634270),(1570,108307734503444),(1571,8302007727800557535380),(1572,88859885123832280323784710),(1573,81917643235378),(1574,139102651064525),(1575,508960090515251217),(1576,127005942497449),(1577,118757524668551),(1578,7969952820925654245509),(1579,15101255815),(1580,118759605084295),(1581,15101239444),(1582,1013431976714764493),(1583,572025879736934462),(1584,1153061707440685264),(1585,9003002018649833898131),(1586,69826371084375),(1587,118761551200403),(1588,1099005867930976420),(1589,1013430876934635727),(1590,17114833109),(1591,140754602827983),(1592,1013431976714739920),(1593,138554371571901),(1594,1139538264241610925),(1595,6308945987),(1596,123153825849411),(1597,121502545084448),(1598,563003285440184388),(1599,1108007568822436055),(1600,990910679573217476),(1601,118761551495321),(1602,98410317651988),(1603,1482918),(1604,15503605926),(1605,108314244620436),(1606,1787985130246430726),(1607,810740302977540228),(1608,17114218662),(1609,1148553160883421350),(1610,77078097798373173780824134),(1611,1010196855158174857030877593632),(1612,981901280825409620),(1613,954847243642388564),(1614,139654017433777),(1615,1013431976714739793),(1616,2576128491667288936085707345477676),(1617,887308094182588581),(1618,88859885128367218314510342),(1619,15503769769),(1620,1116976830227726456),(1621,981897982155882520),(1622,1053966022494265479),(1623,1360025),(1624,113259966496911),(1625,121510330744944),(1626,563017029805056045),(1627,11769500150070453567554),(1628,101165338624145),(1629,9003029034199143522468),(1630,73753182904654541010337960),(1631,563000534513369133),(1632,16040902799),(1633,1468229559052197894),(1634,1022438075987951764),(1635,572010484829167638),(1636,101166412406932),(1637,53332622811168),(1638,810742502202318997),(1639,1135008822265348120),(1640,184665178586120209),(1641,12876304794493026664514),(1642,16510263465),(1643,77078245480485820719317014),(1644,2515281262251981731508037960171586),(1645,262463237744553761983627837444),(1646,12617973809),(1647,135252481081510),(1648,140754200461481),(1649,1139538264241643693),(1650,14430150804),(1651,135255904018601),(1652,127557644738724),(1653,15089544747482167164932),(1654,9445881522748867125436),(1655,9408947493956988100806),(1656,1004372544080191591),(1657,4686036006804967399511),(1658,572025879535558743),(1659,563003285574426644),(1660,110016861820450414577287212),(1661,1108009218291196114),(1662,1112523263144820949),(1663,14295908505),(1664,76473819410093776913637538),(1665,9261364524271848161428),(1666,140750106206361),(1667,436900847075663889),(1668,120960574963860),(1669,19948751844240868136501252),(1670,163426221028544491710826299398),(1671,572017631654699070),(1672,572017632325853246),(1673,1008926177124515936),(1674,262470492037476332790507159556),(1675,20771479616327491572077834781940203566),(1676,495453140528029734),(1677,122060287959187),(1678,1728665),(1679,262472305979671137239970709570),(1680,4686022496006420889679),(1681,8560329705974398263431),(1682,119687567288493311217205314),(1683,1121524961619812514),(1684,120960574496901),(1685,124807187751066),(1686,262472305868950137102397882384),(1687,15089828501747556081668),(1688,17614238568165740802326436309092384812),(1689,15973802153),(1690,563003285440184340),(1691,972894629849669779),(1692,572025878663061566),(1693,262472608284899506942170570772),(1694,14496768148),(1695,3837242545447534395399),(1696,4685936904520669290535),(1697,118759605084307),(1698,495455339820154960),(1699,382835107062530056),(1700,1108007568553951385),(1701,136901547073689),(1702,108308070047764),(1703,11342758041),(1704,122112280913831813676417028),(1705,79328117714731251028505786785693058710411083075616774),(1706,26296940801510896774078468),(1707,3468379745755899002884),(1708,120960574963733),(1709,626471413061253009550160543838),(1710,36574175502955781263065105),(1711,123707407409288),(1712,2150190453584401461496005454520324),(1713,4169459613798484017169),(1714,2576128492272046993798198600974340),(1715,14496997529),(1716,123709555400851),(1717,1044949476047913093),(1718,891803995416363143),(1719,108862792409223),(1720,3837161484502867968005),(1721,68726725238869),(1722,8275485590897981956027835883208736),(1723,1112492474403037348),(1724,210469755910001258964296187908),(1725,8486470664935945076903),(1726,16980025520),(1727,90713736257586),(1728,18777597050402363529304283675741339692),(1729,69827377856572),(1730,563003286044237904),(1731,14899929301),(1732,4612122914325990383641),(1733,1482791),(1734,65592084914381524554620935),(1735,32989308690468),(1736,572024229798355023),(1737,33551528880983088218537992),(1738,1482900),(1739,382843355748802585),(1740,1482773),(1741,342311506039324676),(1743,309519165960714326864380198953),(1744,3431405182369356890116),(1745,2804215883863232159750),(1747,828761299429081140),(1748,32039744336098752479805460),(1749,4612176961917619044372),(1750,810717210481524788),(1752,1010197460063806521014512951362),(1753,67795191772887727686946171688317411380),(1754,174829798416442),(1755,1432214508881559613),(1756,1432214508881559644),(1757,140754602959014),(1760,5963303277597003391369372397273094),(1762,2576175533086661006099687254900780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec61e87431b81 0x2b1a176c1e3067e 0x21b443382ed07f6 0x150c3288317121e) (w 0x355c0398b4b006e 0x133c26a84d710d6 0x11f422c845b099a 0x23c4431812f087a)) (q (w 0x151c1e986ea91e7 0x68c1b5893508ae 0x1bbc37b873b0e6a 0x40409c813b1a5e) (w 0x4bc096886311e6 0x10f423e833f11e2 0x16fc2e08d448a8f 0x89412289c491e7))) (q (q (w 0xa8c0f181e70502 0x23cc6aa80371426 0x135c6d181470a86 0x40c22c845b09aa) (w 0x4b4097833f0a8e 0x151e21e88f108fa 0x2c544358d9f10cd 0x24d422b83d307b6)) (q (w 0x40407d8b8b0776 0x215c431886d1a76 0x14342858505087a 0x1c3d185470a0e) (w 0x236458a88dc9717 0x40c22c8d3b09ae 0x14142868b8b0e1e 0x1e8c21e80070a8e)))) (q (q (q (w 0x151e1ec8d54800f 0x18cc4b389eb0581 0x194437286b9066a 0x9446e24b8b81ca) (w 0x21526a2ca81057e 0x134c17e8d4503e2 0xa0417c8b8b10a6 0xdc50982a304fe)) (q (w 0x202c478847d0a8e 0x116422d83d9099a 0x1e8c21e883d0206 0xb022a3c007108e) (w 0x57c33687ad00c2 0x9fc3118ca51092 0x34bc01280371426 0x355e097883f0e86))) (q (q (w 0x18ec21883991361 0x1b3c2ab85590c56 0x215436f86690dae 0x6046ab83bb0a26) (w 0x12e46d4847b02fa 0x20fc42385470a0a 0xf641a684cd1096 0x20f4081845908b6)) (q (w 0x3943d1843d000e 0x265612889948a8f 0x21543628a1f07f6 0x187c14082f9121e) (w 0x194401b8a130546 0x23c423e88531aaa 0x151c69d84cf09ae 0x116422d84cd07b2))))) (q (q (q (q (w 0x20f441f884b0206 0x151e21e87a3000e 0x1f123d1c4a91acd 0xaf456881d5021e) (w 0xb641438b430cda 0x355e0f888069aab 0x1fec2f289eb0b3d 0x200410f8a570d8a)) (q (w 0x1a0434986bb0bba 0x202437286330c76 0x10f423e83690622 0x279a4f5c0e50fd6) (w 0x273401580371b26 0x20142698a8107f6 0xf64266800b13d6 0x23c421e847d00b2))) (q (q (w 0x116c3fc8d570fde 0x27ae21e8459099a 0x263e08d82c7131d 0xdc4313877f0315) (w 0x2fba6abc3b3096e 0x1ddc31387370b02 0x27341aa80eb096e 0x2fbe02c83d90dd6)) (q (w 0x359e19c8ac314cd 0xb646b386e511c5 0x9b42144d67917a 0x219a176c1e705da) (w 0x1e3c1768d679ace 0x9842c18c650e8e 0x2fbc01b81e703c6 0xdac478805907b2)))) (q (q (q (w 0x3192176c43d08fa 0x3ac25b86270afa 0xbb40158da3139a 0x11f402c83d906d6) (w 0x68a176c8f1087a 0x1dbc3bb87390e6e 0x176430741a386aa 0x330c1fd8d6704d6)) (q (w 0x1d043c6877f06e2 0x79c62482610e76 0x1641ec81a3006e 0xc446aa88b68e6f) (w 0x1e364c488090caa 0x12a43c7c2cd02a5 0x189c340878d10be 0xd54075876f07be))) (q (q (w 0x1cdc033802b1b46 0x1641ec84cd05da 0xbb6478843d08fa 0x1cd439bc77506a9) (w 0x245c3d188c28f1b 0x1e8e2668ad71b5a 0xce618886e50671 0xbb600582ed0f45)) (q (w 0x1df401b8d9306e1 0x2a041fd8787139a 0x23c421e847d00b2 0x202608d8d948f47) (w 0xb34492819714b9 0x202442f886d14bb 0x2c3d18bef81ca 0x151c17684d307b2)))))) (q (q (q (q (q (w 0xfec5408bee8f47 0x134c3d1802b139a 0x151c00589eb05da 0x11f422c845b07b2) (w 0x9fc47c42ed887a 0x1ff443186270cb2 0x151c17685c50b86 0x6ec4ac42ed887a)) (q (w 0x32343a447a386d6 0x1c6c001813093d7 0xf640058935139a 0x33ac3bb4bef899e) (w 0x22b20d1c3550346 0xfec4f348ad8056 0x201459e8806991b 0x1f2c3fd4b3d8fde))) (q (q (w 0x39400589cd11da 0x355655d81e299d7 0xc640cd8ceb0056 0x1fbc40282c316a2) (w 0x8d4121827c99d7 0xbcc6ad832f0642 0x343c36280c90caa 0xfec3b181a31312)) (q (w 0xd544e6876f11da 0x326005847d00b2 0xac01b8cdd03cd 0xc3c16c80c90347) (w 0x17743e540c999d6 0x23b41fd88611ab6 0x394328847d139a 0x21ac18b82cd0346)))) (q (q (q (w 0x3260058ceb0192 0x21b40d1c68f1855 0x32459e880910d6 0x133421e88f10a8e) (w 0x32626b84cf07b2 0x1ff4431898f11b1 0xbb426b80c91013 0x151c21e845908b6)) (q (w 0xbb655d88ba8193 0xaea615c1d50b35 0xcc0f34ceb8c66 0xb1c4024d0f804e) (w 0x17142e186269acf 0x263e4c788069b27 0x36661498d990191 0x36761f983fb0c1d))) (q (q (w 0x10f423e80591285 0x1d226d2c00b11e2 0xd4083426384c6 0x10f4478845708fa) (w 0x3242a381078016 0x36f60828d789b5f 0x8941514dbf8016 0x2c4a14dc1833a)) (q (w 0x179c63289cc9b87 0x1646bc4dc586d6 0x414478843d08fa 0x21943d38d0e9af3) (w 0x217c37287ef059a 0x1e9e2a38d990192 0x2d665c5865116b1 0x13e418b87eb0dca))))) (q (q (q (q (w 0x18fc5064b8b8a8e 0x194435c86331b8f 0x372e17c8dc98dca 0x13346d28283053e) (w 0xa8a6e6c43d08b2 0x13346e6819f1b96 0x37226e5c43d08b2 0x4144a14dc9862e)) (q (w 0x35e46e54dcd80b2 0x1e9c2a38b8b0016 0x1f2c2ee85749717 0x22f46e288b70ac6) (w 0x11f4005819b033e 0x116422d83d9069a 0x19443fc82cd087a 0x35526bcc0e51172))) (q (q (w 0x35e415082831b46 0x11f402c800b059a 0x116c1ec87f911e2 0x36926aac43d08b2) (w 0x35546bcc0fd020a 0x1e9e2a387a71716 0x3dc5c5c2cd0b91 0x3246aac7ef10be)) (q (w 0x35126cccd990a8e 0x357a6a2c4d305f6 0x9840dc81e500ce 0x2014166832f056e) (w 0xa7c17c8d451b8b 0x116c1ec847d0506 0x23626e5c43d08b2 0xc026e7c5c11502)))) (q (q (q (w 0x1d6462485831502 0x37043a486f50e7a 0x78c0f38281048a 0x67c01582a10546) (w 0x116c478847d00b2 0x35144604dd1887a 0xa8414f819d1b96 0xf646e88da50506)) (q (w 0x10f423e845908b6 0x1640058dbd1b9e 0x3664478843d08fa 0x31223d3c5470f4e) (w 0x1c5c3a5873f11da 0x1cf46244d458e26 0x1e8e0f187490f46 0x2bfc26a8d450261))) (q (q (w 0x9c01a803308ae 0x1645ad800b10ca 0x23c4073843d08fa 0x35163d385470192) (w 0x1b226e5c8ed1399 0x1d746e7c68b05d6 0x6746d28283053e 0x135c26a845b033e)) (q (w 0x36926e9c43d08b2 0x374c15082831ba2 0x1640058dbd16b6 0x3514478843d08fa) (w 0x21aa3d3c7a70a8e 0x9343094d459b2a 0x2832309c26503ca 0x67c3754da58cd2))))))) (q (q (q (q (q (q (w 0x116a6dec3d90016 0x1646d0c4591b42 0x3746478843d08fa 0x1e8c3ac84d30601) (w 0x79c6e082450dea 0xa046e8802b03c6 0x2c6de82a10546 0x16422c845b07b2)) (q (w 0x1d66478843d08fa 0x137c3cc877306a9 0x134c3ae479987b2 0xdac1ef475d87b2) (w 0x189c1aa89cd0ede 0x1e661ec87990d42 0x184403b842701a1 0x1b943b6407783ca))) (q (q (w 0x194448788071186 0x3446e288c081a3 0x6142ec807704c2 0x1edc3c980b70142) (w 0x1c2438187070e5a 0x1dbc3bb87750ee2 0x355c1aa857d0b02 0x134c3ae8627040e)) (q (w 0x10f43cc83b3096e 0xbe41ec84cd0016 0xa0c150829f033a 0x116422d87590006) (w 0x23c421e847d00b2 0x19a413f8a0c80ef 0x1dc3fe88dd1b26 0x1e9c2a3843d0192)))) (q (q (q (w 0x9ac132874880ef 0x3461ee85d88143 0x61626d84d30f0d 0x78a131c26904c5) (w 0x1d2413182450dfe 0x363a131c00b0de2 0xb343f7426985f6 0x37321d9ca19056e)) (q (w 0x12de005842781ce 0x2c4d7826303c1 0x189c2c081e084c7 0xbf4180868d044a) (w 0x2c378875b04c6 0x12de25b847c84c7 0x1de03b85471af1 0x36622c0c0e71b85))) (q (q (w 0xf6c356407780ee 0x6145f284570d1b 0x187c35246ff8de2 0x1bac6d18d708e07) (w 0x189c6e5818a8e0f 0x1d8418082ef1b26 0xa843bb8775033a 0xc1418355053e)) (q (w 0x1e8c64888dc85df 0x9fc14081b9048a 0x67c6e082a103c6 0xbbc3758da30e0e) (w 0x11f402c800b08aa 0x135426788f1087a 0xbbc6bc845a85df 0xf4c2a242ef887a))))) (q (q (q (q (w 0x115c07381050dd6 0x16400582ef08b2 0x1dc478843d08fa 0x26aa177c5470f4e) (w 0x41400283f307a6 0x116422b8b2d0a8a 0x11f402c82ef09ae 0x151c005843d11e2)) (q (w 0x245c4c742ef80ee 0x1c1c1d9886c8e0f 0xcc0f181b91a8a 0x3dc2a38865004e) (w 0x135c26682ef0192 0x36ba019c7a700ee 0xaa2019c03305de 0xc2c61b407785b2))) (q (q (w 0x105c66085f9171e 0x5f40c086d502c6 0x1a3c328882f0cd2 0x13e445c40c981ca) (w 0x60420b86d485df 0x13b42808b8f0767 0x141434780c90cd2 0x1c1e472803311c6)) (q (w 0x5d2384c0551a7d 0x1440f1472d815e 0x1c26384848100ae 0x116c1ec88d11741) (w 0x4144e6475988b2 0x2e3c2548c188eb7 0x23443ad875d87a2 0x1d745d04793917a)))) (q (q (q (w 0x5f40b1879308ae 0x234440088bd09f2 0x144428987590a0a 0x2c38380330a1a) (w 0x1c1e471843d0a8e 0x23944178aa71179 0x28a23acc0e51002 0x13e46e4475d8a0a)) (q (w 0x2e841ee889c8f27 0x219651488c28f4f 0x15d444ec043191d 0x172c25987a6922f) (w 0x26ae4d785868f4f 0x28a63348dc714d9 0x201a5f2c6e51185 0xae2577cb1515de))) (q (q (w 0x230260cc197032a 0x394475880514ba 0x2f9636c8be494bb 0x29762828a5d15de) (w 0x78430c819d1059 0xadc19781b904c2 0x277c40382cd062e 0x2c61e85e50a0a)) (q (w 0x19a46e386d493bf 0x17944ef88eb100a 0x2c26a853d187a 0x19c0f249df8a0a) (w 0x52c13081b915df 0xb3418b832f056e 0x30de2828b15100e 0x52c0dc8acb15dd)))))) (q (q (q (q (q (w 0x201416682b71972 0x277c22c80f7186e 0x10f452e850b0a0e 0x277e38380330a8e) (w 0x8242e0876316ad 0x2e843cb85c5041a 0x3c30744df89be 0x3e2df85c11172)) (q (w 0x116422d83d909bd 0x14342888513087a 0x277c01985470016 0x144c28889cc89bf) (w 0x3a3cbc1050ec7 0x3e45c82ef0dca 0x1db43728cb90fb1 0x8fc3fc42ef859a))) (q (q (w 0x98413682ee8edb 0xf4c1ed861905df 0x1e5e07b850d0f2e 0x1e5c22b82ef0f4d) (w 0x137c07b800f0eda 0x14142a3800b087a 0x1c1c4ef80330a1a 0x15d411a832e801f)) (q (w 0x116c14f834d05f2 0x21c56581e485df 0xbbc07b814b00ce 0x18c414787b10366) (w 0x19b43e582bb04fe 0x18412c81d70ac6 0xb3415b81810372 0x151c21e800f100a)))) (q (q (q (w 0x3e07280330a0a 0x21e00582830dd5 0x6ec28b8a710b15 0x1d2c4ac818f0f3e) (w 0x1ddc1aa42ef8f0e 0xf7c0dd858a89bf 0x137c3a783550ede 0x1e6431382ef07fe)) (q (w 0xa7c0ce82fb0d42 0x135c0438d930542 0x116c25c845909b6 0x2c92043c43d0016) (w 0x28467c42ef8d36 0xd543ba87710f6e 0x1204028805703ca 0xa5417789cd07f2))) (q (q (w 0x674005861f0502 0x1dd40c542958e12 0xffc02b858b06aa 0x1e644e686270902) (w 0xa546c9829f0d42 0x116426d84d7010e 0x10f4005845b0972 0xa562e387fc810f)) (q (w 0x91414a87a31aa5 0xa0417c82fd04c2 0xa8c0f181e70c46 0x40cf802b0542) (w 0x116c25c84db010e 0x21e21e800b08b2 0x115435583db0dd5 0xa6438482970c3e))))) (q (q (q (q (w 0x2c07e8105087a 0x6144a188c6852b 0x41421e87090de2 0x2c94177c00b01fa) (w 0xa6414b829508ae 0xa56043843d0d36 0x2fe214bc6690d9d 0x120414d82fb04c6)) (q (w 0xeb41d789430dfe 0x143bb8db106aa 0x364c07e81050016 0x98e043843d052a) (w 0x1a1c05085d70d59 0x1dc41ef87b70c4e 0x162c1aa876f0eea 0x1204028805703ca))) (q (q (w 0x2c5a383f907fe 0x67422a8d93020a 0x1a3421e87090536 0x1c2414d89971792) (w 0x10f414a845504c6 0x151c019800f010e 0x1ab41ed89cc8533 0xa6c14c850b0a0e)) (q (w 0x2c22a82630e12 0xa546c98087020a 0x10f42a38033001e 0xfe4098848084c7) (w 0x1400883bb0e2e 0x3f4082800b087a 0x6f41b680e88023 0x189c353818f0bae)))) (q (q (q (w 0x1edc3cf85170d06 0x2c0c287830e96 0x12cc26b843d1b26 0xc8c0ad40e989b6) (w 0x63c3b3871d0e92 0x183c132869d0c4e 0x15c0f2858b0eb2 0xffc289848100a2)) (q (w 0x4407483f907ea 0x136c177819d0536 0x98c22b84d70966 0x21c07e82951b26) (w 0x10f400780330a8e 0x461d68354801f 0x4c428b8d410901 0x3a61668980810f))) (q (q (w 0x1d2c3cf8713010d 0x2c3c187411892 0x30f4138408783c6 0x244c24080cd0b06) (w 0x21c5f7853d0a7e 0x79c6248203040e 0xc41428be703c6 0xd5400180370056)) (q (w 0x1d1c3a087550ede 0xf6425c800b0f06 0xc621e845908b6 0xdc015873f1891) (w 0x3ac09889430e2e 0xfe41ff84810b0a 0x116c311800b0062 0x1cd46a84031887a)))))))) (q (q (q (q (q (q (q (w 0x2400087090e6e 0x116422d83d90062 0x2d4442f4031887a 0x2f9443240879182) (w 0x141428585131182 0xcc2a3803081d7 0x151c4044031801e 0xbd2018c031001e)) (q (w 0x12e422c800b1b26 0xcc018843d08b6 0x6e465740318a8e 0x2b5c5f0858b167a) (w 0xfe41ff85131b5a 0x10f422c84cd0062 0xc600780330a8e 0x1a3c3348abf1879))) (q (q (w 0x56e43688670263 0x56c4c781310191 0x1164266853d09aa 0x142c282800b087a) (w 0xc42868ad70a0e 0xc600780330a8e 0x32601a800b1399 0x1fba098c63b0ad9)) (q (w 0x35520adc85f1716 0x17220c2c0f7169e 0x21ac40288c11ace 0x3c2a380f7030a) (w 0x2c5443641858062 0x2d3c28685050407 0x6142868ad701ee 0x3c01985470062)))) (q (q (q (w 0x6162ee81b68063 0x87a131c5ad0b35 0x3943e5421f81ca 0xa16072830a84e3) (w 0x26c214ac0e5140d 0x394535429981ca 0xc2e07288fc85df 0x294a184c0e50611)) (q (w 0x39400c43af81ca 0xf7e07289668033 0x7226fc0e515c9 0x394010401d81ca) (w 0x145e0728b1e8043 0x2db22ebc0e5110d 0x3944e1468d81ca 0x1bfe0728bec8d3b))) (q (q (w 0x20e2383c0e517f9 0x394553471781ca 0x1cfe07289468e6f 0x2dea3aac0e51959) (w 0x394693475981ca 0x1dde07289fa8edb 0x34023cbc0e5139d 0x2cb446c40e581ca)) (q (w 0x1e8e0a588068f3f 0xb6413f86591381 0x1ff44318d930d56 0x782355c5bf0b8a) (w 0xaa4197819b04c2 0xbe443382c31b16 0xf4c1ed8d9f0d5a 0x135c63e86ab0192))))) (q (q (q (q (w 0x3dc0078007087a 0x76401985070a16 0x56a018c1d90062 0x76400780071b2a) (w 0x223a018c03101ee 0x1fca064c2870632 0x2aec0f0415b8032 0x2c7419282610336)) (q (w 0xc661618659061e 0x1fcc19782331789 0x57c03082ef043e 0x6040ca825902c2) (w 0x1fbc16682b702fa 0x1c48184cd0632 0xcc0188505001e 0x92c56c400783b2))) (q (q (w 0x1bd4593400f849a 0xce101886a8063 0x1f02101c0210f61 0x93600c8021003a) (w 0xc6600385470fd9 0xa5c19b86970e7d 0x1fac3fc89290dbe 0x18fc0ca89808d57)) (q (w 0x19a436f8a6d0e0e 0x240c081885f0596 0x1aae18c80070d56 0x1f2e4368bf1100d) (w 0x202619e8b211399 0x183c5a482491651 0xcf44e6881111be 0x30b418c4839806a)))) (q (q (q (w 0x276c0c448659206 0xcbc13982770e7e 0x1a1c1ed8d16910f 0xbbc35486ad0486) (w 0x221c18c468785f2 0x200434389290fd6 0x2c3f5880518fa 0x20e2443c007087a)) (q (w 0x31f443388090a82 0x221c080810310d6 0x202621e850b0a0e 0x141421e86ab0f95) (w 0x219421e87cb1012 0x56e00e815a8d57 0x2f2434348098042 0x1aac481468785f2))) (q (q (w 0x2c46f89cc8d57 0x24a41974839806a 0x141c343883904c2 0x115c405800b0a16) (w 0x1a1e003843d08b2 0x213c3438737108d 0x1c405885510a6 0x1cfa343c6ab026e)) (q (w 0x1e5a41cc32f13da 0xb8466448658626 0x1a1e355868701ee 0x3a60cb819501d1) (w 0x602343c6871205 0x206c492809317b2 0x1cfc19740938cd2 0x1a1c2828b148d57)))))) (q (q (q (q (q (w 0x3dc11f885e9037 0x30b422c48878206 0x10f418c881b0f96 0x6401087ac911f) (w 0x237e39f8336918f 0x4dc3d181ed1a9d 0xb8419747a385c2 0x3dc18b87a291fb)) (q (w 0x1e8e481800710aa 0xce619c83030e7d 0xccc183c30711bd 0x223c40d87a29227) (w 0x18a44a246878d0e 0x206e16283188f47 0xa72447c0a30099 0xb1c40d49438c3e))) (q (q (w 0x206e2d78c68858f 0x80e00c801d0405 0x25163fc810310bd 0x6824a1c9430d51) (w 0x33040c0478d8f1a 0x2b8433286d1128f 0x2004081886692cf 0x259e6088966931f)) (q (w 0x27e24d8c2d10125 0xb1c49e49c18356 0x24f63518610858f 0x1d544e1c08f0f59) (w 0x58c2548555029a 0x22da4e7c17d02be 0xae40dc81cb0b16 0x19a45a383f907fe)))) (q (q (q (w 0x136c5a349df90ee 0x237a4fcc4b309ae 0x1b7c46fc333060a 0x281e05e80d893f7) (w 0x1a1c28284d70065 0x1a40a24033858e 0x297616589fa94a7 0x217c4078007107a)) (q (w 0x3212019c2c70066 0x22f430789df0d46 0xfd41ff84b30596 0xcc149894513f2) (w 0x1c423887709b6 0x1f12163c68709ae 0x22da4efc10d0232 0x258c4ef4a6b994e))) (q (q (w 0x211c16382d11362 0x1a1c282800709ae 0x20042f28c3c858f 0x26c6402868f0daa) (w 0x19a429e85050206 0x1c3c25984d50a16 0x26c2553c0330d0e 0x1c3c28585051a76)) (q (w 0x14f426a8aa70cd2 0x26c601986870966 0xf6425980eb1741 0x251443b843d08b6) (w 0xcc14986871362 0x24c4294033858e 0x3ae07485d68127 0x87a049c2cd0126))))) (q (q (q (q (w 0x5d40b880a702c2 0x1f4c3d849b1850a 0x43408c80eb10a6 0xcc00382cd0126) (w 0x2972019c505058e 0x24e33482cb1832 0x682163c3190066 0x1a9c376822b0e5e)) (q (w 0xa7c151861f006e 0x40c097812d1b2e 0x202c39b4aa7800e 0xb1c56bc0070126) (w 0x2c5442940338066 0x270632c89c0858f 0x162c4674ae1861e 0xffc15b81b90396))) (q (q (w 0x224434389f907f2 0x1c01988550596 0x1f4c4e487b48d0f 0x1954143831115a2) (w 0x2726475886d0596 0x244a4fcc2cb1225 0x27240818d3b17ca 0x224400388550596)) (q (w 0x201c34388eb1076 0x58435549c98066 0x14140be831715a3 0x23ac4e482d11076) (w 0xcc00388550d0e 0x1e5c13b8bde8067 0xcc413b87968d0f 0x1e5c39f8bde9393)))) (q (q (q (w 0x19a44928c19051a 0xc64165831915cb 0x52c02e89c295df 0xadc147845901ee) (w 0x24a421e8669141a 0x33224e1c137000e 0x270c506c90301ee 0x270e09b80071252)) (q (w 0x24a440585d710a5 0x3a434345d7826e 0x1c2eb81371252 0x3a657789c309ae) (w 0x1922ebc0371b41 0x7160e286878182 0x286442f880f14b9 0x3224e1c31901d2))) (q (q (w 0x211c41e86df0a52 0x32600389551016 0xb7607489c305ba 0xb7440789fb10bd) (w 0x1c4e189550192 0xf8c1d240c981d2 0x270e14787f285bb 0x9fc14f82f9065d)) (q (w 0xb2c3cb892504ee 0x25144108007108e 0x32607480c90526 0x258c17089df1991) (w 0x1c423879785c2 0x116c14185d693bf 0x175c1504a5d8546 0x277c06445d788b6))))))) (q (q (q (q (q (q (w 0xdc3cc40c981d2 0x3a619f829f0542 0x1643ccc1031b7d 0x2bbc56b80c893bf) (w 0x231e00e88c68193 0x26425482d102a5 0xbfc0d58b5295af 0xe9a17fc00710aa)) (q (w 0x300419781ed03de 0x11f41a6836903db 0x40c475831708b6 0xbfc3e5886d09ae) (w 0x11dc22988c3095e 0x201c1658671087a 0x1c06488550066 0xaac0f48b1c85ff))) (q (q (w 0x33540e18629052a 0x20ec43682871802 0x1f2e00388550596 0x18d40f781e90ae5) (w 0xbbc15d832f0c52 0x20ec26980e904fe 0xd3423e853b0596 0x10f45f8810308b6)) (q (w 0xbfc3e58c010386 0x1c42a8033100e 0xa1419940338192 0x70c01988eb17ca) (w 0xb2c17f853b1802 0x32441d800710aa 0x3a626b8a0c8067 0x4340f7c9630f69)))) (q (q (q (w 0x21541708cc90232 0xce01980c9000e 0x87a064c5eb0c2d 0x21c217fc285152e) (w 0x1f2e2d98c510c86 0x214a083c4d7020d 0x1eb4145810712ea 0x14340a5808f0106)) (q (w 0x1c41e83190a8e 0x1724423497581ee 0x1c18c80f712ea 0x23c0418bd28b93) (w 0x195408d814b11f2 0x1c18c8cf710a6 0x12a45dd8bb692eb 0xc642e48975108e))) (q (q (w 0xc644aa8007107a 0xeea2e4c033000e 0x2c046658d2f07e6 0x143409c81010a96) (w 0x14340834975867e 0xab414486aa820f 0x41c40286550622 0x25d43f587ef126e)) (q (w 0x23c42e4800701ee 0x10f401989b50a1a 0x1aae57085c8820f 0x1aac435831703d9) (w 0x14ec25785c90596 0xda4229867108ee 0x116c1a68cf7136a 0x41e019843d020e))))) (q (q (q (q (w 0x7b63e085b310e1 0x5c254bcc2d0b91 0x70c6004aef95a2 0x20e440782ef163f) (w 0x14142e486ab101e 0xaca593c5c90596 0x70c64342b38f46 0x2502159c2b314ce)) (q (w 0x6a43e2873f01e2 0x1f4c1438d7d0622 0x21e41088c1010e 0x25060c98b51106d) (w 0x299e43586e51225 0xbc4313857d0315 0x36d2178c6830d8a 0xcf44ca4b298ed2))) (q (q (w 0x10f423e86c507f6 0xcf41fd878305e2 0x134c22d847d0d8a 0x1a0c15f890309b6) (w 0x26224cac033087a 0x250419c88e31886 0x41c01982b3010e 0x2a5c4ca85c905ae)) (q (w 0x36cc6dc4087964e 0x76c378847d0ece 0x1a0c478812f1a5e 0x27e2159c857087a) (w 0xacc43583398dca 0x1fbc40780fb0202 0xacc4ca8a668567 0x21c407885f0596)))) (q (q (q (w 0x17240198107164e 0x41e1838d04810f 0x255466442b38dca 0xc1e2e48087000e) (w 0x9dc30c85cf0eb1 0xe9447e841b04c2 0x71432885b910ce 0x26d4040834d06d2)) (q (w 0xc5c08687f308b6 0x217c50684cd0232 0x203c0038955087a 0x21ac01985c9010e) (w 0x2c9c18380f7132a 0x265443582b30d56 0x1aac407830701ee 0x17240438955164e))) (q (q (w 0x12a462c4087800e 0xace2548c52838b 0x5340478a210f59 0x1bea159c4a90566) (w 0x7b2183c0fb0202 0xcf44e641ed8696 0x1aae2f786c68b93 0xdac52b86891741)) (q (w 0x329c5378ce68eb3 0x65460049558cda 0x116c07b814a9313 0x2656168843d0132) (w 0x2bbc4e6c97705dd 0x3dc08187eb1252 0x21c003843d08b6 0x20024cac4cd132a)))))) (q (q (q (q (q (w 0x34cc3fd4a0d8206 0x299e30785e50bce 0x265621e899508ad 0x115c07b84cd139d) (w 0x265418c884708b6 0x14342828007087a 0x27b410f49958066 0x2a5e1778838939f)) (q (w 0x1e5a577c2ef15a1 0x1e5e019850d15ae 0xcf4289851105e9 0x2a5a17ac0330a1a) (w 0x184254bcac10fd6 0x2ce44648ad78bde 0x188c6508c51194a 0xbf417d86a304fe))) (q (q (w 0xdc23d8aa706a6 0x2a5c1aa8da90002 0x1d1c3b787430a0a 0x1154288851303b6) (w 0x1e5c341833d1b62 0x1c0198087132a 0x414408880086a7 0xd4c5f8890313a2)) (q (w 0x1e5c4ca85130a22 0xb2c21e80870066 0xd4c17a899486a7 0x265419e876286a7) (w 0xcc1a98903020a 0xf6c5334455810e 0x240c506845507a6 0xd4c5f88033132a)))) (q (q (q (w 0xd4e3cb843d010e 0x57c3d68bc7043d 0x6040be806102c2 0xb3456082ef056e) (w 0x116222ac80b099a 0x1a0c0ed84550eb6 0x14442828087087a 0xc644ca833d0a26)) (q (w 0x115600383530066 0xbd422c80f70565 0xd4c18c884708aa 0x10f4282850d132a) (w 0xc82159c033000e 0x1d2c3c1876505e2 0x94434181db09a6 0x1c3c23e8a8107f6))) (q (q (w 0x41466d42f1887a 0x116465a8dcf01fa 0x16412882f1132e 0x1c3c478847d1502) (w 0xcc21e8683057e 0x233207ec2b3010e 0xbc60e581950672 0xbd60cb8c511049)) (q (w 0x116c23e8103084d 0x21c21e870f11e2 0x309c15d43538566 0x1b9419c819719d6) (w 0x3002213c2cb11c6 0xcc213875905e2 0x14ec1ec833d099a 0x3f4159843d08fa))))) (q (q (q (q (w 0x68415040fd86a6 0x4343e987ba85e3 0x109e1688cc90232 0x46408689630f81) (w 0xb443e584559992 0x11f421382ed06d2 0xb441598033087a 0x22dc17688bc85a3)) (q (w 0xc82213c2cb0f96 0x188c1408a1f0b9a 0x200418d80371426 0x23241b589350ed6) (w 0x133c02c833d0f96 0x10f423e8369084e 0xb4407e803311e2 0x21c159835307b2))) (q (q (w 0xa1437442d18596 0x9844bb8337065e 0xbd41f983fb0c2e 0xb4416582ed13ce) (w 0x1b043388427099e 0x1641b483d9067a 0x3f4478843d08fa 0x3f601982b306a6)) (q (w 0x2fc415984b711e1 0x21c07e843d08b2 0x2a1c08687ac81fb 0x12a416681c5029e) (w 0xb4600380fd0632 0x68217acdbf08b1 0x185a18dc29f0452 0x279c1f983fb19ba)))) (q (q (q (w 0xb3418b884f05da 0x135c26a84cf10a6 0x16418c883f0066 0x211c15988f108fa) (w 0x1c07e843d05a2 0x1642a3808705ea 0x3f4478843d08fa 0x161c46240338566)) (q (w 0x170c2e081b90396 0xcc003884b056e 0xcc003884b0596 0x203c1578832800f) (w 0x129c33d40338326 0x29bc2cc40878b76 0x23a43348cd481fb 0xace2538922855f))) (q (q (w 0xb462b885610099 0x11f217ac1cb056d 0xc6621e88f112ea 0x217c19ec6e711bd) (w 0x8b401843538a1a 0x25444c5403184a2 0x109e43586e30b76 0x1fbc19e831910bd)) (q (w 0x21a407b8353147e 0xce07b8033185a 0xabc327830f0559 0x3382157c0f7050e) (w 0x21b436e83538c96 0x1c01982af10d2 0xabe2828abe8067 0x109a25bccc102fd))))))))) (q (q (q (q (q (q (q (q (w 0x10f419e885f1a6a 0xcc5708869101e 0x69c50d4033800e 0xb4c1628868867b) (w 0x2baa019c0070066 0x2102162c21f13b6 0x14bc42044278a4e 0x1d1e07087e28a8f)) (q (w 0x87a3acc5e714f5 0xc2440b8a9f1436 0x16e40fc81fd04aa 0x54a12ac1ab0132) (w 0x1bc469240818102 0x1d6e64e85968613 0x87a3b1c5e50b31 0xd6463947978486))) (q (q (w 0x18d46bb85730ade 0x6ac2dd864f010e 0x193e2e88d16810f 0xaca3e5c1830fcd) (w 0x82043c0870dc2 0x34b2159c4e709ee 0x205e30c861107ee 0x1b6e32e86db0ce9)) (q (w 0x151a481c4f90aad 0xacc0ad45478a6e 0xda423e415b89ce 0xeea49ac3a71247) (w 0x33044d649639a5e 0x60466086d492eb 0x6b41b085709317 0x25d40c049958b72)))) (q (q (q (w 0x26b6320829892eb 0x1f224c2c0371309 0x1f2632585b7094e 0x28360d6836117b5) (w 0x26ca029c0530b11 0x15bc1a283e7011a 0x2cbc321828f0ae6 0x9dc177832e811b)) (q (w 0x20e251fc76d12ee 0x98430b48398656 0xcac568817294cf 0x136c269895894f7) (w 0x9ec29383e8952f 0x2bbc197817d02f2 0xb2c600897705de 0x1f240038833153f))) (q (q (w 0x28fe1718a3e954f 0x1c55388bf1042 0x2afe5f88802954f 0x1512074c0e911cd) (w 0x3a44014ae195d2 0x1c55381d91262 0x135c019843d17e2 0x3a6553800711ce)) (q (w 0x28fa173c5e105cd 0xb9c4034b27905e 0xb9e33186dd0a1a 0xcbc11b85b70119) (w 0x17843b682bb04ee 0x3a433182e31312 0x1a0c52b87fa811b 0xb9c046880705ea))))) (q (q (q (q (w 0x3a436e82e3164e 0x352c402408d954e 0x23607482e3011a 0x28fa171c1831489) (w 0x3a40468a17106e 0x1cfa046c033154e 0x2de42a242e799be 0x26260e582c08bc3)) (q (w 0xd4a46fc2cb11bd 0x5ba046c0e9011a 0xc1454940e982c6 0xdb41b58d1482df) (w 0x13b40588a7a86a7 0x5e420a85390782 0x9dc13d883915a2 0x11dc255831711fa))) (q (q (w 0x2a82255c6c11066 0x143445f48398b72 0x291634d89210dca 0x232a4c4c66d1311) (w 0x3945164a7b94ae 0x25dc13b873f15de 0x2a86165832f01cb 0x2a82553c27b065d)) (q (w 0x1c419808d062e 0x22fc4868902811b 0x22fc4868a7e9543 0x2ebc28e884095a3) (w 0x2cbe20b8180964f 0x2c9a59ec2f902e9 0x22fc4868aa115a2 0x28362dc8a0c921b)))) (q (q (q (w 0x1ad2550c06f1a5d 0x19442ed83590262 0xbac11489c48263 0x272616589c895a3) (w 0x2c9e097836d14a1 0x11625a3cc450ae5 0x12b461f4b4989aa 0x2d5e331867696a7)) (q (w 0x2b6a5b6c317121d 0x2de634786cd0826 0xcd24f8c18313e1 0x60c6684b7b89be) (w 0x19241678bf69717 0x1cf40504ba18dc6 0x2e825dbcc4903ce 0x8bc0714ba18cc6))) (q (q (w 0xa0c5094bbb8472 0x2f1e21683a4978b 0x1fb25e4ca93043d 0x8dc0db4bd3895a) (w 0x2d5e1678b5697b3 0x2102060c0c1043d 0x24ec48783eb097e 0x16c45bc85f9050a)) (q (w 0x2f7e328883315b6 0x15b402186b102e9 0x9744d14be18ae6 0x2fb6166880297cf) (w 0x1e825f7cba1000e 0x19945ef4bfd83aa 0x3046188833297bf 0xccc1428aa50321)))))) (q (q (q (q (q (w 0xf0e04783c2954b 0xaec0ea828f0f42 0x2f82613c66d056e 0x2f8632883610232) (w 0x2fbc4658c271005 0x52a5f7c0071742 0x6bc3d08c278106 0x1a1a0d7c11b12ba)) (q (w 0x87c1be808303a6 0x6bc5f082890f42 0xc444198bd112ba 0x166a0d7c5ad0ac6) (w 0x1a1e10f837d03a6 0x6162b681850ae5 0x2a925e8cba117d9 0x232c5e88bef0b42))) (q (q (w 0x612552cba11066 0x2bf464541858ca2 0x2bf65f08185069a 0x10f414985a1062e) (w 0x200c5e88aa50ac6 0x2f865d088cb17de 0x2f445f0853b0955 0x2a965d08aa51006)) (q (w 0x2a9445f86e51219 0x2f7c474490d9742 0x1a6c4868921154b 0x3042486cba11196) (w 0x6ba5e8c80305b2 0x6d42b941af85b2 0x6bc4654bdf86c2 0x2434434895b17a2)))) (q (q (q (w 0x20020d7cba11006 0x24a2486c7ed0b52 0x6bc486895b83b2 0x1fac4894bd197de) (w 0x2fbc0d7890d17a2 0x178400287809227 0x1d6a002c43d08b2 0x1ae419a86290c5a)) (q (w 0xfc41fd86c50d02 0x133426a84cf13ce 0x23c41b48059000a 0x1b0421e850d136a) (w 0x1a4427286b8800b 0x29fc5d78b8f0eb7 0x231a5e8c8bd0952 0x12a453f8baf0eb6))) (q (q (w 0x19445e885a9108e 0x244c2d0800b000a 0x1618b8bef035e 0x1d6e04c897b020d) (w 0x244c00282e10b42 0x1cfc0fd400597de 0x16a44644bd192f6 0x41a616c84917c3)) (q (w 0x2094616810785c2 0x6bc5f78005186f 0x16a447240059226 0x16a44174c4390aa) (w 0x612629c80b188b 0x740108019068a 0x314c56d8b79097e 0x1994487893b07d6))))) (q (q (q (q (w 0x168432885631886 0xa142fc85b098d3 0x31a46218c530b63 0x25ee04c897a98d3) (w 0x1d6a639c5f90b31 0xa4c2d08c6905c2 0x2fbc4898005186e 0x16a441e4005835e)) (q (w 0xb64199475b90ce 0x6bc5f7890d0eb6 0xc443ad4913800a 0x140d78bef1226) (w 0x30de08387ee9227 0xcf439f877703e9 0x7d62b183030356 0x7642d08c37126e))) (q (q (w 0x1fac170897a8607 0x24dc0028302926f 0xc0e5f785a11226 0xb645f082551091) (w 0xc0c3fd882510c2 0x1600281af17de 0xb34149843d15f9 0x1a1c3dd42558b42)) (q (w 0x23e44ae86390512 0x158c5ef8ce305b2 0x1eb2181c5a10ca2 0xb6408d895d184e) (w 0x2e242d483028c73 0x1d6c16c8bdf0c72 0x19442d0856304aa 0xc443598cbc84ab)))) (q (q (q (w 0x30b42b18255062a 0x2fbc2d0890d0ca2 0x256c002c005035e 0xd840d6881a835f) (w 0x140d782f484ab 0xc0e3bb8bd0835f 0x6bc3fd82e108a9 0x16a44684005800a)) (q (w 0x6bc083884a835f 0x235400387fd1052 0x2d6a083c0051742 0x1b6445c88dd0a1a) (w 0x1600281070dca 0x41e17080990605 0xcca181c1af1095 0x95c300445597da))) (q (q (w 0x11565d084548c73 0x1a1e4708bed05d9 0x214449886e50955 0x291447086870b4a) (w 0x1a6c40184551242 0x23f222ac0051742 0x200441782e101ca 0x1c2d385a3109e)) (q (w 0x1618b800508aa 0x3960b086931459 0x11562868c4f15e6 0x22fa255c2570321) (w 0x165a343c45509f2 0x1a1c1ef46b3965e 0x16b432888330956 0x244e07e859a91fb))))))) (q (q (q (q (q (q (w 0x1447088fd0669 0x232c5528ba11196 0x137c05848fd9742 0x23f618b88fc8163) (w 0x19b416081d11791 0x87c5f3859a9263 0x24c414682b50aee 0x158c3368cbd0d5e)) (q (w 0x177450e856c926f 0x11dc2d68563126e 0x10f446581d91066 0x19445d088690206) (w 0x1b9436c80050586 0x1154197495b91fa 0x1b9445f88e1000a 0x257634d89211742))) (q (q (w 0x2baa4bdcaf31639 0x25ee627897b0d26 0x23f647e895b12b9 0x21444adc2cb05e9) (w 0xc5c47e495d9742 0x23f65d088cb12ba 0x115619a845511c1 0xcd4470868716b1)) (q (w 0x144198455117e 0x176c49d44559742 0x23a458a85470ca2 0xe8a22acba108aa) (w 0x186c52b468780ce 0x175c30f86c492bb 0x10f4663812f025a 0x248447085e71112)))) (q (q (q (w 0x1443481030d36 0x115437288bf148a 0x144bd8ba111fa 0x1b9445f88e1148a) (w 0x115618b8ba108aa 0x23f638782831b41 0xd3c2678c8d0d89 0x368422c861f136a)) (q (w 0x10f4387888b0bae 0xdd429386b2869f 0x2d6427a84e5171e 0x16845f0866d0ac6) (w 0xd3c45e85a70b52 0x4b45f081af18d2 0xa4c08188f1025e 0x31142d385a903b2))) (q (q (w 0x16a443341af800e 0x248407b8b4e9243 0x33aa4bdc007035e 0x13344b0863f0586) (w 0x6bc490843d08b2 0x22f20d7c97b000e 0x1aca4b0c5a9047e 0x13d42728b8f06ea)) (q (w 0x158c19a84ab07be 0x143445e866d0ca2 0x16841498be118d2 0x31142d385a903b2) (w 0x1ace0d78505000e 0xa942ac83930ae5 0x19544b084f91206 0x2f842b185a10666))))) (q (q (q (q (w 0x14142d488bd0b4e 0x6bc28686b31242 0x199456d42a5800e 0x14141528c2d11ca) (w 0x169c2d481d9035e 0x31a461641af800e 0x6be18b81ae854b 0x213c1c9c2cb0665)) (q (w 0x213c19c88bc8d67 0x6bc3594921835e 0x4b401286ea8d67 0x23c40c283d9025e) (w 0x158c445834d08b2 0x20fc41e8c2d0206 0x1bae00385a1087a 0x258600385a313f2))) (q (q (w 0x27044bdcbc11859 0x1c2d18961145b 0x202c4aa882492c3 0x1acc2d189610432) (w 0x1ace0d780070d82 0x20bc4b0c9c911c9 0xbd44674a45909e 0x2b6e4e48aa58596)) (q (w 0x1c52285a3054a 0x16840fa88ce854b 0xa944bd89c905ae 0x7d60038a450b46) (w 0x1ae432384c108a1 0x209434786650ca2 0x7c0cb81991076 0x1acc52285a303ea)))) (q (q (q (w 0x6bc003847708a6 0x7d4286892083eb 0x12ac58b83de854b 0x16846168651066a) (w 0x141421e888713f2 0x1c2d181f50a1a 0xa942d18a2d054a 0x19445a342a5800e)) (q (w 0x141400385a1110e 0x11460cc81930a1a 0x114432a82d71711 0x7d40d782a51016) (w 0x1a6c1638854854b 0xa940fa8505035e 0x2b6a0d7c00508aa 0xa9400389610b46))) (q (q (w 0x6be0d7800508aa 0x14140d78b151075 0x1422a82a503ea 0x7d61658980835f) (w 0xd3a0d7c317035d 0x1434478821d025a 0x1d6c46888bd131e 0x4dc0ec85a90b4e)) (q (w 0x143437542a5800e 0x1c42788470b46 0xa3c15c42a5854a 0x19b40e5837d068e) (w 0xb2c4308255194e 0x263c163c5a30ca2 0x29aa255c1370206 0x187c362857b069e)))))) (q (q (q (q (q (w 0x4bc09683690bae 0x10f4478847d16b6 0x22da1a7c70f000e 0x22f416585a305ea) (w 0x15ee003834f0a1a 0x12ac2bd82c710cd 0xd3a163c2a5000e 0xb1c228880f0206)) (q (w 0x1b9422a8005054a 0x2f044644005835e 0xa9600385a90b4e 0x270442785a312f5) (w 0x11540038005054a 0x310c2d18aa4854b 0x1154003869b16ba 0xa920d7c1af0db2))) (q (q (w 0x160d780050622 0x199410f877718e5 0xa961ac89bc835f 0x15ba0c4c189043d) (w 0x36a163ccbd045e 0x1804518434f885a 0x115617c829e88a3 0x62635e85dd0311)) (q (w 0xa72255c5db0d3d 0x290c3f6457b833a 0x16d433186748baf 0x1a7e28e8b8e8ceb) (w 0x512359c3d71059 0x8b430846eb80da 0x119623281c0910f 0x2c3410f85fb0321)))) (q (q (q (w 0x1a4434985db0bba 0x248641d86b90d76 0x26ba228cb7908a1 0x8dc2ba4961825a) (w 0x6462fc819092f7 0x12624dec5e91b01 0x2a41f74947928e 0x176c1ac85010866)) (q (w 0x46608c8a14945b 0x5d40b9815f0255 0xc7c50d81b30472 0x28563368b64863f) (w 0x297a518c11d1935 0x14ac5dc4a45892e 0xc7632c831c94bf 0x2f7a535c6df14d9))) (q (q (w 0x19442554a6d8cb2 0x2a961a08ad48957 0x2fe255ec5a31579 0xcfc6d14ad5867e) (w 0xb1614a82c495b7 0x279a083c5b3020d 0xcb417349e7867e 0x193e2df864e85cf)) (q (w 0x26f21a9c33f06a5 0x18fc67549bd8b82 0x272636c89c895e7 0x62257ec3f517e5) (w 0x2bb43d341898ca2 0x11ac2b2867c8f4f 0x13c435a84a10c6e 0x1b8432486790c66))))) (q (q (q (q (w 0x19e602a8ada8acb 0x21a075c2cd01d5 0xa140c4408785be 0x18cc31f82c08313) (w 0x109e28e842685bf 0x19f62f685e715a9 0x62557caaf139d 0x106256dc4310856)) (q (w 0x5f2597c5370bee 0x67c1504b4782c6 0xd842da83a6969f 0x51403383a49713) (w 0x1bc469285489773 0xd3e05f834e9793 0x5d2343c3690d0d 0x169c4274045808a))) (q (q (w 0x2d6c18c4bdf8b46 0x16a445e43198a1a 0x169c4674be1908e 0x10ac6354be790aa) (w 0x18d432182ba97db 0x2fce1be834697df 0x19b44da836914b1 0x18ec31686b894b3)) (q (w 0x190c14681ae8c5b 0x2fe613f82c0835f 0x30de43385a310c1 0xbda622c5a31179) (w 0xa0c15042918522 0x31ae096814098d3 0x1e0c66184b508f9 0x4bc23f477f8efe)))) (q (q (q (w 0x31f6222867c98e7 0x11c5f54c859266 0x276437e81850d62 0x9c24ecc35d134a) (w 0x11c5de4937926e 0xd744d2849f030a 0x231a5dec5630b5a 0x26da5f5c4e909f6)) (q (w 0x112c4b649b78dc6 0xdf46b74c87822a 0xb3c2b24c8b83aa 0x323600d87ae8acb) (w 0x323e2828b15144d 0x1c644dbc5ab136d 0x16c44874719800a 0x6140238ac49937))) (q (q (w 0x13fc2d6835d134a 0x11c2364ac58ac6 0x32d618b8ac4995b 0x1c6638c80051142) (w 0x1b9453f84270aad 0x9d41ef4427917e 0x29fe18b83df866a 0x109a65ec2f907bd)) (q (w 0x109e45f84f1093e 0x227a3aec75d11c9 0x14343ae4cc7800a 0x22445e4475d8a92) (w 0x14342108b1511ba 0x1534039812d0a0a 0x8740a381410a92 0x20bc64d475d8eba)))))))) (q (q (q (q (q (q (w 0x334644f865311ca 0xf7c1938a550509 0x227c41787e10ca6 0x2bcc18a89f694ab) (w 0x1452a82710576 0x2f414249f78cda 0x152c20d89f694ab 0x51c0338cd10a1a)) (q (w 0x2ba24fbc0051716 0xa8437d81df15da 0x11f431283410886 0x33462a5841d15aa) (w 0x16b44908a550301 0x22943f3883b0ca6 0x146688505162a 0x21b2490c5a90af2))) (q (q (w 0x248440789571936 0x1bec5744921800a 0x2b544da83410886 0x14345ad854b083a) (w 0x1cc09689210683 0x2e2c10e81470282 0x1d74266857913ee 0x110c4da475d8e32)) (q (w 0xa465e82a29243 0x213c21283410f9a 0x1442668c9b10aa 0x51c0a085490a96) (w 0x20f43298c8f18d6 0x11dc3ae880b1086 0x1eba3aec579000a 0x7c00b801b09fe)))) (q (q (q (w 0xcd407284de92af 0x39640c87d5062e 0x3924daca7f0fc1 0x1d740c18005196a) (w 0x2d742108bc88ebb 0x153428688dd1122 0xd0445249f78a92 0x142bc8ac5113e)) (q (w 0x8142a54a55862e 0x1cc0968a54840b 0x1b6410e81470282 0x287c6da86c494ab) (w 0xa8c1508dcf0c3e 0xd043bf80290ed2 0x332c2a58051083a 0x31ac0a381410a92))) (q (q (w 0x20f4647884f10aa 0x1b6452a883f1096 0x29563ae857908ee 0x5840b584df01bd) (w 0x2fc2a281790836 0x1f544528c990a1a 0x13fc4ab850109da 0x32324abc005099a)) (q (w 0x15cc49b8361003e 0x19442b185ad063e 0x373c5db431f8336 0x143418f89378546) (w 0x216c44f88a50b52 0x87429d84771136 0x15e44ab813d062e 0x60c3ae86d9000a))))) (q (q (q (q (w 0xa8218fc71914aa 0x2ba24abcbb70502 0x17862a285e10886 0x184c0508dcf1055) (w 0x17842a180d10c32 0x1bec378877b0f66 0x14345ad86ef0dda 0xc5c562831e81a3)) (q (w 0x11fc6428482863f 0x178644f88a50a1a 0x1434241867d1265 0x19f6282817c8c27) (w 0x50c0398ac50bc1 0x87436c8317063e 0x34218fc75d000a 0x4f449b819d033e))) (q (q (w 0x346286869b025a 0x120c499807318f9 0x346068814308fe 0xc5c0028ac51085) (w 0x7445fc431f863e 0x19b417c8285053e 0x1456287f48ebb 0x24de3f787eb0eba)) (q (w 0x67c624431f863e 0x1c94377873914ab 0x49c0ba47278e4e 0xfe456a47398146) (w 0x189414188ff0902 0x2f2605f8180976f 0x13d464c4bf98a4e 0x5c3d74c4989ca)))) (q (q (q (w 0x322c61c875d003e 0x31243ef851d1932 0x9f25fcc6e517f2 0xcd411e8b590432) (w 0x2fe427c83170f2a 0x225c372800510b6 0x13fc1ef423d800a 0x3126410865317f3)) (q (w 0x36606c80bf0031 0x9c4684832d0892 0xa942ee80470086 0x16b40c2856d134a) (w 0x312427f856306ba 0x51c03380750fb2 0x20843ae88470ca6 0x16b44d2475d90be))) (q (q (w 0x101c0704c498ac6 0x15d2635c0bf0302 0x31f632985db06c6 0x15e45f08727030d) (w 0x1c9e42f8877108e 0xb7c0e082430311 0x79437781b90e76 0x2f844ab826d033e)) (q (w 0x4f439384ff117a 0x22e411e812d0eba 0x211c10e882110ee 0x1c6418f885f0af2) (w 0x1c9e0cd8c488e33 0x50c0398bb70542 0x217c38c821d0af2 0x1c6618f823d108e)))))) (q (q (q (q (q (w 0x1cee11582230c31 0xc7c11e8bbd0e31 0x13ec420423d926e 0x32740fb431f89d2) (w 0x158c0d68a348e33 0x1b142f28a748ebb 0x19b42868a590c3a 0x66c2078718926f)) (q (w 0x190c2bb82a110e2 0xd1a207c1cb04fe 0x103c4388a9d0122 0x19b40cb8643051e) (w 0x19b44fc86d9057a 0x272215ec2cb0396 0x19b41658c190b62 0x217c49b886c881f))) (q (q (w 0x103c19c81cb057a 0x19b41658c190b5e 0xa0414f423d847a 0x103e08a87f2857b) (w 0x1e2a379c1150de5 0xd1238cc4f10c7a 0xd8c1e7801d0042 0x15456a487186ce)) (q (w 0x120c49983fb12af 0x143407c80ff0276 0x330c490855c9393 0x34222aec7810f3a) (w 0xc5c27f86b90c7a 0x1e7611e80f70ca6 0x248623f843b1a11 0x3fc09781390681)))) (q (q (q (w 0x104c1e4434181f2 0x13241f68c99081a 0x8fc316817102ea 0x8fe18b84f90f2a) (w 0x141a089f101c9 0x225c1c98843113e 0x1e743368317047e 0x8f407b8579000a)) (q (w 0x8fe4ad8cb481cb 0x3943728005112e 0x25b422f87cc8727 0x13c21d818308e6) (w 0x2724309847f028a 0x3dc405884f0682 0x194c28680f901fe 0xd0449043c989fe))) (q (q (w 0x13fc28680f70af2 0x11cc6c6896c88bf 0x1f8421d83fb15aa 0x27c423f84831266) (w 0x20bc27f86530a1a 0x27dc2ae854a87f7 0xfec09781391a5e 0x256c1e4845f110a)) (q (w 0x3dc2bc80050d36 0x143407c80ff0d82 0x57c3d743c9862e 0x13340b881750146) (w 0x1f540f2860b0a8a 0x120c499804f00b6 0xd044e485e113e2 0xc5c4ad88430b52))))) (q (q (q (q (w 0xe4c28683c9113e 0x1b0407b8579000a 0x396072823d01fe 0x256c0028ac51141) (w 0x1baa072c0e5062e 0x8fc42d4171825e 0x26e2072c0e5000a 0xd0627f86910892)) (q (w 0x3960728649136d 0x11fc240850b12ad 0x32642808c388727 0x2c5436c852f0a6e) (w 0x1445288190b62 0x2022072c0e5047e 0x190415243c989f6 0xf2627483c887f7))) (q (q (w 0x42222fc44308fd 0x42600586ed0e1a 0x14072823f0fe9 0x1604222847e847f) (w 0x47411f41098212 0x15764d18d6c89f7 0x13ec48d84ff17d1 0x36a27dc23f000a)) (q (w 0x72c6a745818172 0x184e3348b788bc3 0x194c274844908d5 0x44608887ba8c5b) (w 0x602017c02f0341 0x2f463581791342 0x37603380dc8dd7 0x1c362ba8ccd08e5)))) (q (w 0x230a3cec4a51351 0x1794618492198da 0x74c1c0859e92af 0x6540fa43818bf6) (w 0x10ac2a941f5832e 0x312a2fdc49f0aa7 0x95b85f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(3,66527433515093),(5,548888),(6,1153045214430691535),(7,69827377356839),(8,178126185865220),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(23,1315075283132653581),(24,33551713361930227492012084),(25,6235476935654773530676),(32,120958896783493),(34,8117454704924431646864),(36,7342691439533838475398),(41,3837386691973973352455),(59,846776246755074196),(61,972878684850626695),(64,972878685924434055),(67,136904298635433),(70,9150346227178059522133),(73,17114603689),(80,14610330271413866733609),(88,61662079786373210780573828),(96,837764099563708551),(100,4169432591649823129647),(104,12705632504723724075085321948379955346221151714693491529515014),(108,65893984233292621925122181),(110,7674638247921714298889),(114,9335092931777203462169),(116,120960977109132),(117,17114833049),(126,628947897455209185316324098214),(131,1040433780048076953),(132,28412966872728175315566596),(133,25389877416323669033009156),(136,7859002108065866612848),(140,990895282383364229),(145,120960574726297),(152,1153060608398819533),(164,16510509240),(168,7969952807728494739589),(173,8302030241950336450612),(183,16778748082),(184,391835709717291015),(189,122055791108238),(194,76473118397796776538341508),(196,1139548159443583138),(197,27112816739),(198,17114833134),(199,26643054691),(200,140203303690415),(208,1315075283132653572),(209,17114833116),(215,77077581330112742876848290),(219,810742502202318980),(223,32038674249289998237229062),(224,1324114368627269638),(226,123707407409287),(235,1035923583082487942),(237,563017029469773901),(238,3837206520499544596488),(246,7305671841799350550630),(247,9371774744694419914878),(248,17114603740),(249,4169432579004164341805),(250,17114144931),(256,27381252195),(257,1135026966690889852),(258,4685909895568966672416),(261,4612122914324513988628),(263,1806001728584532012),(267,1139548161054703836),(270,391835709247488007),(271,102266259734690),(286,9335092931777203462164),(287,1139537711398584407),(294,1035947774888738918),(298,134155922120837),(305,1108012517094375590),(308,68723436593188),(312,15503655084),(322,139100905914530),(328,1126003273486254227),(330,103915996954786),(331,140754603163870),(332,9298258019017209512132),(338,1139544861714432205),(340,846777897163456660),(343,1148555360442638431),(345,123709890871443),(347,1507494),(350,32989308690452),(351,69827377741886),(354,1148517422460141730),(355,73753182904654541010378920),(356,3837242549296160636935),(360,76170886807767536089759877),(366,8744801638765108428936),(367,2056358),(369,508960090381033489),(371,9482734436713164488866),(374,6788973838407178182750),(375,12685000866),(376,88253540411943916274876420),(378,15503655081),(383,9335043388884110295188),(385,92367097782377),(387,15089819494548301324294),(388,2150175607069896720337864199553028),(389,15101165767),(390,1098979476296319149),(396,4685909891720541315093),(397,88253540411941717050294276),(398,140754468642997),(399,9335169515514951745656),(401,21341651007),(402,134153036538020),(412,139103321792674),(413,80273342496835),(414,1139538264241578153),(416,139103120875733),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,124804368744580),(423,113809185407112),(424,178126521466949),(425,262474421489161483201370275844),(426,178125984538628),(439,1468220762757849094),(440,1468229558850871302),(448,9076838540037728886919),(450,1035945575865442438),(452,549493036447842323),(453,563017030140862524),(457,252569087675446006927650267140),(468,1044953874766020741),(471,1153022671824634001),(472,14899536007),(473,1148555360443547855),(475,14429864102),(477,15053020595190753755202),(479,923326993851793540),(481,12349284485),(482,932334193106534532),(484,9335047913926496256052),(485,986377388634980484),(486,563003284902903825),(487,119860593524899),(495,77380587606836832189563025),(498,1153060606586691772),(500,113260906021007),(509,1139544861714309325),(510,38387453479846891496267846),(512,1153058410180968663),(513,1139547611433074872),(519,7859123705255805616180),(524,1071978770998018193),(529,17181941936),(531,1139547059461750880),(552,9445881522749001482414),(554,103907406004244),(559,51683154124822),(562,30830043577577798159613956),(566,990910679573102740),(570,9261364524272049627284),(579,122060287959238),(582,15101255887),(588,140204511707358),(597,140754468946125),(603,131407076376730),(604,52232909922324),(623,102266460979345),(637,9335092949921024442455),(651,981896880765149317),(675,1148554259388268664),(679,3837138962656239230993),(681,9445746397716005191887),(686,628941247698825739692493832327),(688,16913375373),(690,139104932864213),(691,1153060609539637429),(693,3837386660635610390535),(696,129757942939812),(699,1071984270166614182),(701,270245118056177705),(704,936828446482432135),(713,120960776315013),(718,1071984270166769830),(728,1148557008704086178),(734,67793163366038864226610669230240669762),(739,12617908377),(740,3911115110478942609412),(741,508963938873499696),(742,468430992672546863),(745,752161617890566214),(747,136900472274968),(748,1639378441399271468),(752,15503532185),(753,138554371571884),(762,13503521126143398363182),(765,9445746397716005167311),(766,139654017630414),(767,139654017630382),(768,131407076245678),(769,139654017433774),(777,140754603188431),(790,1139531116745236676),(796,131407076245681),(807,309519165997544756919495245870),(825,238708374114467845),(826,140754200461528),(828,342312608973602825),(830,1261663),(831,12950091770787864870978),(835,972891881875234825),(838,8043748802220791185540),(844,1144052860663316666),(846,846778996876394641),(847,1013432525530955888),(853,572024230469156911),(857,37480722203630075017445420),(859,68726724976693),(861,1153060608667254972),(863,382838957635182617),(865,16980304085),(872,140754603065566),(873,2039989),(875,17114833121),(877,9408961008055076266200),(885,76775054650741063498735752),(886,1751936540138848260),(887,1769950938648330244),(888,1787965337157812228),(889,120960574783635),(890,1751958533056086060),(891,1823994134176776196),(892,3318039),(893,1842008532686258180),(894,1121526065158439108),(895,140749837713553),(896,3252489),(897,68726725247027),(898,3285261),(899,1153061707239063714),(900,3837314625581896466439),(902,40546241079721792454115694835104317608),(903,5704802357),(904,468430992672219143),(906,2875671),(907,1139534413132218513),(908,139105067081941),(909,3350807),(912,3318043),(913,3350811),(915,15503892517),(917,831924723608170158328480210953),(918,990904630581239956),(920,3219749),(921,3252517),(923,140202833363097),(924,990909028627521669),(925,508963937866588197),(926,3252519),(927,102266461036706),(929,3350823),(930,1769972931565568044),(931,74961075454353280875823120),(932,1783483730447679532),(933,14499618272979467206722),(934,1819512527466643500),(935,1842030525603495980),(938,123709689569415),(939,14794766178158820032578),(940,4686026999605779816518),(941,810740300024455220),(942,1044962121438535813),(944,3350845),(945,9076843046387410321519),(949,3350847),(950,136900741767330),(952,3252549),(953,3285317),(954,3318085),(955,1040433780048076967),(956,3187015),(958,3252551),(959,551275048751903001356574278560723528859654),(961,14942340130748496445506),(962,14765711573),(963,14610298737421724516418),(964,14295441555),(965,123709823819986),(966,2804215871770080878596),(967,14496768136),(969,16980385945),(970,16980476129),(971,102266125434927),(972,382835106928304134),(973,3318109),(974,1139527817807634585),(975,16912310364),(976,1116972980930379896),(977,1112492474403037332),(978,3318111),(979,307043285734533586578026545200),(981,80273342496875),(982,756685010740740136),(983,954843394345042004),(984,1134987379439861884),(986,1143994578694602878),(989,80273342496880),(991,963850593599782998),(992,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(996,16711950505),(997,9371594577066535952409),(1001,1384583),(1007,1153045214564941969),(1012,140204511797470),(1016,118761685950662),(1017,810728206269186100),(1023,16510787768),(1028,981897982156111924),(1030,15053034108739421585474),(1032,37783101318059662709923844),(1034,2150098844208105591415719610859524),(1035,18777536203173855027162887571324141584),(1037,1099005315826131108),(1039,127008023134361),(1041,129757941899301),(1043,139102651064468),(1045,2150098844208105591415721020260358),(1046,37480722203628425615786028),(1048,1153061707843043503),(1050,15503909033),(1052,140203236073607),(1056,1117012568181407864),(1062,20771378196846996932004104412875571244),(1068,1044962122311188646),(1074,1148521821177716898),(1080,119861063303365),(1082,1035926878865449012),(1084,7969961822626411520132),(1086,103915861745684),(1087,554003234286264358),(1088,4169432557562009690129),(1089,9408970012502665863330),(1091,4169459613796068098093),(1093,47834460618772),(1095,7231862348606625349765),(1097,923334690366128264),(1102,98967322140813),(1110,468412297619251205),(1117,4685981958661636603942),(1123,981897982156013608),(1129,1012666085185398941849200246788),(1131,4612194982365254754352),(1133,4612235519711716900941),(1135,17181253794),(1142,463924093772251215),(1143,1139548160517644476),(1144,51682885672982),(1145,7181500496),(1146,69825297276990),(1147,1148541614803321040),(1148,134152566751385),(1149,1148536666665402575),(1150,25692699171557777468342276),(1151,51682885394454),(1152,17181409433),(1153,1153060607929073880),(1154,1148539965267435730),(1155,141303955292256),(1156,977380083239649332),(1157,119307280253012),(1158,756688308402987032),(1159,1148557009576755388),(1160,477416199010238508),(1161,76775866388575340004229286),(1162,101715094208552),(1163,73753182877616450571665549),(1164,140202833838296),(1165,119307280056404),(1166,4464621033075656753200),(1167,119307280056406),(1168,1139533865322266720),(1169,109407715909714),(1170,17114267826),(1171,1099008066618687657),(1172,12415467544),(1173,9076843046387410722982),(1174,14429913266),(1175,9150242661430939549736),(1176,9224412471734738190498),(1177,572017632124526614),(1178,70125667413868634723508306),(1179,8560329672983143260247),(1180,9003024536647971258573),(1181,9445881522748867313852),(1182,37783101322570959925256240),(1183,122060287959175),(1184,12148039804),(1185,563000534983155748),(1186,8264952076524132671509),(1187,140204511641822),(1188,977380085454536756),(1189,990910679573176468),(1190,77682819061747089103626436),(1191,42041906573270440252408935167459459104),(1192,136905640345652),(1193,1121515065813467188),(1194,139653480300713),(1195,140754602811503),(1196,262470492037476332793191841836),(1197,103913848479794),(1198,572019281996046430),(1199,9002970478057333629075),(1200,144296839149656700434263349706304727998468),(1201,2150158273491163044391430960373764),(1202,16510288019),(1203,1153061707238965410),(1204,3252503),(1205,135256373395622),(1207,118761551667348),(1208,1108004270019068039),(1209,1098999269854716114),(1210,1148553160346550451),(1211,12349464745),(1212,1108004270018969779),(1213,9003074081740289450157),(1214,69825498669118),(1215,14161477798),(1216,140200082030758),(1217,73753035303663857338130524),(1218,3136216737647807332357),(1219,1148554810553467064),(1220,15503605929),(1221,1148555360443613406),(1222,14429913251),(1223,810731503327289365),(1224,2150158270771006118243477641109550),(1225,118761551708308),(1226,15839076485),(1227,69827377725500),(1228,9003056067342652514500),(1229,136905708208312),(1230,1157562007659987028),(1231,14496768133),(1233,1144037465017344142),(1234,127558517170340),(1235,45633759518740),(1237,149741855825782718108185127149784916967428),(1238,9298258019016202879172),(1239,2150190453584585897409895756611588),(1240,9335043388883439091857),(1241,76171071437359852419358856),(1242,77380587606836830444322832),(1244,1126021967399051474),(1245,16980336855),(1246,279808000370424893023302664236),(1247,76473634987712128721838227),(1248,12617949353),(1249,810746348211044404),(1250,4575269945379467411500),(1251,9224471042172615540923),(1253,414379000178581529),(1254,103916198240418),(1255,122057469034658),(1256,69827377856604),(1257,382851601616109593),(1258,17181311037),(1259,572010485164728400),(1260,5132066198221377699002591504400552),(1261,1148555905367113890),(1262,1121515615501844520),(1263,382845004546236437),(1264,508960090515308561),(1265,563000534983155732),(1266,414377898519330836),(1267,32040297760945562395926534),(1268,1153024871049322663),(1269,32040297616812779986280454),(1270,1818811),(1271,572010484829167686),(1272,436871705521209361),(1273,1144051206965936180),(1274,563017029805252677),(1276,140754468282530),(1277,1148541612387016866),(1278,120958897053836),(1279,815243901531111464),(1280,414377898519330841),(1281,67623992074260),(1282,563009333223923732),(1283,792729751416569992),(1284,68725651431484),(1285,563003285440069692),(1286,16577273989),(1287,140202498285778),(1288,382843355278901268),(1289,382835108740366361),(1290,15503605935),(1291,4612122915425703338009),(1292,2089141),(1293,1139538264241578148),(1294,108307600261140),(1295,69825297104947),(1296,1818771),(1297,122602056810528),(1298,563003286044188704),(1299,9371909852130196578344),(1300,140754602959001),(1301,123709823836368),(1302,16980222097),(1303,47834460635158),(1304,84122639843412),(1305,9224480056518695886995),(1306,1044959372659425413),(1307,9408979022453182972082),(1308,1745043),(1309,563017031214342189),(1310,441403896880578610),(1311,16711491746),(1312,563003285440167968),(1313,2039961),(1314,127008694296791),(1315,1099005867595505828),(1316,8560262142083107954821),(1317,140754200232120),(1318,1121531563521802424),(1319,495453140528291910),(1320,4058752127208035762198),(1321,144128933447737351),(1322,727940178934488086356751859717),(1323,572024230469492830),(1325,1153052908595773584),(1326,210474592093057209478716489734),(1327,140202431144134),(1328,1108004270018969747),(1329,118761685827731),(1330,140204511600855),(1331,797199263834374224),(1332,1153058410180960440),(1333,140204511772897),(1334,127558516908165),(1335,139654017376430),(1336,314470321470415540720478142508),(1337,134702254981172),(1339,572025878461669447),(1340,16711876792),(1341,74961886890405146164863070),(1342,1153045214430691533),(1343,9445872510600199028881),(1344,69827377872990),(1345,1153045214162247888),(1346,1153045214162190541),(1347,118759605084293),(1348,972894630654935133),(1349,1153059509826420911),(1350,1071953480082833553),(1351,127005942497455),(1352,1139548161054613692),(1353,137451571470514),(1354,9076843046387409870919),(1355,2535563671855448907461402672087084),(1356,1099002567047020653),(1357,1035944471051493460),(1358,9076843046387410083975),(1359,15100879010),(1360,123615875086315979421130761),(1361,140204713017564),(1362,32039670540121858879045636),(1363,103366442426513),(1364,9003029029250066129060),(1365,140754603122926),(1366,1143993478645424169),(1367,122057334734993),(1368,114361021636743),(1369,1108016912322150575),(1370,9445881522744840306863),(1371,15503655093),(1372,8560329700476370092167),(1373,1507367),(1374,4686017992406793510960),(1375,74959009166787955059736629),(1376,14899675311),(1377,17181376687),(1378,9335092949921562001576),(1379,42041784819391696973237511897744130128),(1380,684626311486185496),(1381,1134986279256465449),(1382,954842291477291049),(1383,792725353370058887),(1384,4575269946479180365861),(1385,1099008066618826916),(1387,4685981960860726591535),(1388,69827377872958),(1389,123709689569413),(1390,1130537662727880868),(1391,9445872506202152796324),(1392,1010193228122421062065371955266),(1393,752191854459879465),(1394,17114267817),(1395,936845489248239625),(1396,123314603042287727034376258),(1397,137451571470517),(1398,62129588469808),(1399,828758000290513051),(1400,14429888659),(1401,2056376),(1402,3173137230899041058820),(1403,423386199231766547),(1404,2015413),(1405,1761461),(1406,572019280922157135),(1407,53332421550148),(1408,572010485097603104),(1409,17114833111),(1410,617050326775963684),(1411,7969930302377627287687),(1412,1117015317564457080),(1413,3837206520499544596516),(1414,1144034165945630846),(1415,8228184702364379390092),(1416,936845489248239749),(1417,114361021636741),(1418,17114833118),(1419,121501739794452),(1420,1067415241476603984),(1421,572019282063188035),(1422,12617949360),(1423,1433769),(1424,508960089911697440),(1425,62129588469840),(1426,16912310332),(1427,4058752127208035393543),(1428,222108798410810),(1429,112711754195077),(1430,8389484636),(1431,1148544912465641617),(1432,118761685901510),(1433,68725651243067),(1434,9150521906049252991096),(1435,4169432591651031081001),(1436,69827176046639),(1437,9335065929974743187652),(1438,120956212314173),(1439,68726725271643),(1440,12433582936723997425730),(1441,134153036538004),(1442,135254830145749),(1443,1818843),(1444,436895898602676244),(1445,382828510462550021),(1446,3837386691975785865248),(1447,238718270792957957),(1448,16980025508),(1449,16711360660),(1450,168797668150216573936684183442075429158916),(1451,140754200461544),(1452,9445872500154838778018),(1453,8523702366),(1454,141295700902000),(1455,134702322122836),(1456,15973802199),(1457,572024229395554336),(1458,135255433822383),(1459,15503909077),(1460,69826370846779),(1461,8154397726069541183630),(1462,140204713083100),(1463,981902380337037398),(1464,1148553160883462366),(1465,122060287959250),(1466,118761551470739),(1467,118761685926023),(1468,1153061709319946447),(1469,1153024871183433873),(1470,1745077),(1471,136901546942600),(1472,936845489248256133),(1473,122408425186410819356295234),(1474,119688342092277903713206338),(1475,1004420928631717972),(1476,1121515067759722629),(1477,436871705521192977),(1478,101167217803412),(1479,119860593524848),(1480,1044953874564259973),(1481,68726725247067),(1482,9076770979996205965510),(1483,1108004270019068111),(1484,972890232742617221),(1485,8523395679932774629508),(1486,139654017458350),(1487,9002970478057132277924),(1488,2072825),(1489,1468220762757849127),(1490,200665972908036),(1491,4132561606656395673604),(1492,468430992672694351),(1493,8744801644812892143752),(1494,1153045214564909263),(1495,140752589619407),(1496,572025879736934494),(1497,9187451443338951557268),(1498,6198795139782940852264),(1500,70125372275003635812999190),(1501,936843841323016328),(1502,9335092956520309489832),(1503,131404995559591),(1504,1892533),(1505,11745312913),(1506,382835107800752147),(1507,8560221604188903317640),(1508,14899863697),(1509,140204444418232),(1510,4169450606599229276177),(1511,7785255666367503343748),(1512,8560127020898335375496),(1513,1121515615501484056),(1514,572019281996005438),(1515,118761685311583),(1516,851279296895164548),(1517,135805256892580),(1518,103366442459281),(1519,92367097765991),(1520,1008898683628757088),(1521,136905037242564),(1522,141304223744096),(1523,9371981909726180876393),(1525,9335047913926496157736),(1526,123709823844559),(1527,1859768),(1528,414377900465627161),(1529,1040440926202380420),(1530,77380661434358717813817517),(1531,1153058410315284664),(1532,77380587606832983898865809),(1533,16711868600),(1534,9150625483892880081016),(1535,563003286044188752),(1536,1384614),(1537,9371761233342493351976),(1538,508963937866604583),(1539,123709823819924),(1540,9445872506202488479932),(1541,9003002018649834406021),(1542,1153060609606975708),(1543,1153058410315284696),(1544,140754468405429),(1545,1148545463832297679),(1546,69825498636355),(1547,117108257226888),(1548,16510288035),(1549,4169459613797343174701),(1550,32040297801484556246286402),(1551,1153061708313141455),(1552,1139534415213011140),(1553,8560239617486827618436),(1554,140754468831452),(1555,101165338624135),(1556,140754468946140),(1557,9076843046387410583687),(1558,1035920281392980070),(1559,140754603065569),(1561,8560253137630484283478),(1562,129757943079076),(1563,1035926878462746676),(1565,1121499673456427156),(1566,2515298598550982996049172416266306),(1567,136903694426260),(1568,140754200477912),(1569,1144006672785547369),(1570,1008872844031746144),(1571,8302007727800557535380),(1572,15503892644),(1573,81917643235378),(1574,139102651064525),(1575,508960090515251217),(1576,127005942497449),(1577,92369916469353),(1578,7969952820925654245509),(1579,15101255815),(1580,118759605084295),(1581,15101239444),(1582,1013431976714764493),(1583,572025879736934462),(1584,1153061707440685264),(1585,9003002018649833898131),(1586,69826371084375),(1587,118761551200403),(1588,29139474219027),(1589,113811265822856),(1590,17114833109),(1591,140754602827983),(1592,1013431976714739920),(1593,423386199231766535),(1594,1139538264241610925),(1595,6308945987),(1596,123153825849411),(1597,121502545084448),(1598,1139534964834541732),(1599,1108007568822436055),(1600,990910679573217476),(1601,118761551495321),(1603,139102718173331),(1604,15503605926),(1605,15503335559),(1608,17114218662),(1609,1148553160883421350),(1610,77078097798373173780824134),(1611,1010196855158174857030877593632),(1612,981901280825409620),(1615,1013431976714739793),(1616,2576128491667288936085707345477676),(1617,887308094182588581),(1618,88859885128367218314510342),(1619,15503769769),(1620,1116976830227726456),(1621,981897982155882520),(1622,8117540287062857785477),(1623,1360025),(1624,113259966496911),(1625,121510330744944),(1627,11769500150070453567554),(1628,101165338624145),(1629,9003029034199143522468),(1631,563000534513369133),(1632,16040902799),(1634,1022438075987951764),(1635,139102448910423),(1636,101166412406932),(1637,53332622811168),(1639,1135008822265348120),(1641,12876304794493026664514),(1643,77078245480485820719317014),(1644,2515281262251981731508037960171586),(1647,135252481081510),(1649,1139538264241643693),(1650,14430150804),(1652,127557644738724),(1654,9445881522748867125436),(1655,9408947493956988100806),(1656,1004372544080191591),(1657,4686036006804967399511),(1658,572025879535558743),(1659,563003285574426644),(1661,1108009218291196114),(1662,1112523263144820949),(1663,14295908505),(1665,9261364524271848161428),(1666,140750106206361),(1667,436900847075663889),(1668,120960574963860),(1669,19948751844240868136501252),(1670,163426221028544491710826299398),(1671,468400752277233669),(1672,572017632325853246),(1673,1008926177124515936),(1674,262470492037476332790507159556),(1676,495453140528029734),(1677,122060287959187),(1678,1728665),(1679,262472305979671137239970709570),(1680,4686022496006420889679),(1681,8560329705974398263431),(1682,119687567288493311217205314),(1684,120960574496901),(1685,124807187751066),(1686,262472305868950137102397882384),(1687,15089828501747556081668),(1688,17614238568165740802326436309092384812),(1689,15973802153),(1690,563003285440184340),(1691,972894629849669779),(1692,572025878663061566),(1694,14496768148),(1697,118759605084307),(1699,382835107062530056),(1700,1108007568553951385),(1702,108308070047764),(1708,120960574963733),(1709,626471413061253009550160543838),(1710,36574175502955781263065105),(1711,123707407409288),(1712,2150190453584401461496005454520324),(1713,4169459613798484017169),(1714,2576128492272046993798198600974340),(1716,123709555400851),(1717,1044949476047913093),(1718,891803995416363143),(1721,68726725238869),(1722,8275485590897981956027835883208736),(1725,8486470664935945076903),(1727,90713736257586),(1729,69827377856572),(1730,563003286044237904),(1731,14899929301),(1732,4612122914325990383641),(1736,572024229798355023),(1737,7181320242),(1739,382843355748802585),(1741,342311506039324676),(1742,508966138500735047),(1746,17114218649),(1747,828761299429081140),(1749,4612176961917619044372),(1755,1432214508881559613),(1757,140754602959014),(1767,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x744b6c3cf0691 0x321c2c9863d0956 0x268627888711676 0x11bc0a6844b179d) (w 0x26a608e84a51a52 0x20f24dbc35d0e19 0x248c1d149c9863a 0x1e7425280950876)) (q (w 0x27de1668ac29247 0xcd413089570c21 0x2de4332884917be 0x24ec48785cf17d6) (w 0x243e329884f10aa 0x24ee18b865319d9 0x23945568bcd0fcd 0x1aec2e783df12af))) (q (q (w 0x310c32984ff1076 0x243e18b890f1276 0x24ee25280950755 0x2f5452b82f30641) (w 0x129411e884894b3 0x34242358a5701ee 0x133435c863d0d02 0xd7432982930a92)) (q (w 0x8f642789c90a1a 0x18f41ae84a508d5 0x152426689c98d72 0x2e2c4da4a758ca6) (w 0x1ae431e8d0901ee 0x14343298549099a 0x1eea4dac801105e 0x19b408b82b903aa)))) (q (q (q (w 0x143453a89b4955b 0x8f64878317047a 0xf7a4dac6531391 0x272632987db104a) (w 0x26d44e4831d047d 0x133435c868114ae 0x194c11e854913c2 0x8f618b890f0a1a)) (q (w 0x20040c18bf90fc1 0x26d6329882f1202 0x20940c183df0fb5 0x1ae43408a570ff6) (w 0x1434329823f09fe 0xe061c0801c9393 0x26d4480831d1391 0x8f611e8317121e))) (q (q (w 0x1eb41d18377118d 0x34a404a89230c5a 0x106c1ae84a50f12 0x243e2a4854b099a) (w 0x26da491c23d1241 0x173c35a863b0c7a 0xcd24dac653157a 0x13ec45b89b504c2)) (q (w 0x8f445e86bb0bba 0x13fc18e8923062e 0x5561968154847b 0xc765898ab10f59) (w 0x138227dc4330a2d 0xcb407044e199a6 0x1a7203dc07b0172 0x85434e4923851a))))) (q (q (q (q (w 0x26de0398d2e936b 0x2372339c0730ce5 0x92c52c49c996b6 0x61253ac8bb17aa) (w 0x2ac61ae81231a52 0x295c4248b7d047d 0x1f3466c890f0d12 0x8144f085490a96)) (q (w 0x212c41f80050d36 0x11dc36c8a2710aa 0x332c29d823d109e 0x8f423b86d9144e) (w 0x9442fa490f8a76 0x1644f345f58d8a 0x2e024f3c47d08fe 0xe14208812102aa))) (q (q (w 0x25403d83a30f6a 0x1f9c1ae84a50f12 0xd7449d407b8db2 0x1b6403d87e70b5a) (w 0x55636c88dc80f7 0x24ee0bc816109bd 0x1ed4061807f01c2 0x28b439c86f3161a)) (q (w 0x1b6441d87e7062e 0x109466c84b115ab 0x1a6c5ae8155083a 0x106c2668c77000a) (w 0x1d9433986ee8963 0x15f431382810642 0x2df456288671192 0xc5c4d48801025a)))) (q (q (q (w 0x1641288653105e 0x19ce08e846c8afb 0xe924d4c35d094a 0x31242d6819b160a) (w 0x1cc0f24ac586ba 0x2b143fd8d2f0382 0xdc43a087811352 0x15f452b860b0efe)) (q (w 0x11fc128836900b2 0x1a244be8c6508fa 0x2d6c1028cd90886 0x152c266841b0962) (w 0x1434d8c770a92 0x70629d823d121e 0x153420d842500f5 0x11dc09b800b09c2))) (q (q (w 0x2d74283850b000a 0x1ee28681550d36 0xb8c2a6841b15a9 0x224427f834109c2) (w 0x1434d86d9100e 0x141c285850d0a0a 0x14345ae815500f6 0x14ec11e869b0382)) (q (w 0x1ed41bb841880f7 0xd0428b86f3161a 0x141436c8957062e 0x183c13085e50a1a) (w 0x153426683dd0c32 0x332c2868b5d0842 0x8f434d807b07a2 0x2ac203dc90f0a76)))))) (q (q (q (q (q (w 0xd742b1856d0d62 0x7062d08653185a 0x2d0c14382c31559 0x158c11f831114da) (w 0x16a42d38c2d0382 0x194c487807b0b42 0x9c203dc53b047a 0x231a102c2cd136a)) (q (w 0x2c321b8c433085a 0x29d223fc433085a 0x179c4768c65196e 0x129427f86728963) (w 0x187425844e186ba 0x2b1a258c50d14ae 0x14342f384b10842 0x9d4635801c8a2f))) (q (q (w 0x194c23989b10892 0x137c567457d89fe 0x268c6b6816502c2 0x1fc05c857d02f2) (w 0x1bcc51687bb02cb 0x13fc18b87e10e72 0x11dc400882f0306 0xd7429d823d0db2)) (q (w 0x28b40b287b48ce7 0xc5c3f387390de6 0x20ec403818309fe 0x14ec11e86d908ee) (w 0x6e42ae416586ba 0x4a411f88491176 0x1eb403f80b90afa 0x1f343798a2d0e72)))) (q (q (q (w 0x202c3f68183062e 0x15761ae853b08ee 0xdf40e986370b35 0x4a43e182ff08e6) (w 0x16b411f81b50362 0x1fec37985631892 0x74e1ae86530fd6 0x1fc2be80f701a1)) (q (w 0x1ce437987c1009e 0x20943ed8861145a 0x272463b835d047e 0x2df418b81d30306) (w 0x194c2ae83170a2e 0x19cc0b289c918ee 0x138429d823d0db2 0x17fa068c4ff00f6))) (q (q (w 0xe9420c82750b5a 0x2fc03f837701c2 0x28b439c8b0d0f6a 0xd043f386f308fe) (w 0x201c0c184ff062e 0xd7406885050a1a 0x1ec29d823d0db2 0xe041a4407b89c2)) (q (w 0x11cc17f86370892 0x29b435886f30252 0x15b4152831119c6 0x30b41ae8563047e) (w 0x8f43298bdf0382 0x1ec62985a10a76 0xda423d8bb880f7 0x5962f38c6481a3))))) (q (q (q (q (w 0xeaa088c1210221 0xd7425280990b72 0x3fc07c86fa8383 0x16e41ae83a483a7) (w 0x188423c858485ff 0x11e62dc89a48703 0x1e241ae8bf3074d 0x64c3ae84a50132)) (q (w 0x168c400447f9892 0xfec3ce45178ff6 0xe9c2028385003a 0x129404c81c10c5a) (w 0xd220e0c35d0ca6 0x7ac16043fb8032 0x7ae321863517de 0xadc23c81e9065d))) (q (q (w 0x1ec18b82cb17de 0x19146ac82a080f7 0x6ac11f455d84fe 0x1c3223fcc4908fe) (w 0x1324689457d92f6 0x4860908c228ce7 0x2682021c043036d 0x1b941ae862d001a)) (q (w 0x211c3a0c49f09e2 0x13843fc477f80f6 0x1cac0f344e180f6 0x20b43a5822b0f22) (w 0x2af430b83d715fa 0x5e2395c5e718ca 0x2e463581810ce6 0x28b439c87c500fe)))) (q (q (q (w 0x1ec13083170de6 0x2f94395826d0fb2 0x1ec45c88770d36 0x1e462248a0e8ce7) (w 0x1ec45e86730479 0x1dfc27084ff17be 0xeac02f83a089c3 0x31f45ec86bc8757)) (q (w 0xe8c1bb801d0bb6 0x48c3f980830eaa 0xd7431686531a52 0x112c320863d093e) (w 0x1382091c4f10f16 0x3412644e18e82 0x194c37286b50bb6 0x18f424f835d0c5a))) (q (q (w 0x138445b84f10f16 0xdb4241424d80f6 0x111457b44e1825e 0x1dfe58d88848ce7) (w 0x7023cec07b1241 0x11dc3fc81c18b72 0x702487c24d00f6 0x32aa0e0c24d08ee)) (q (w 0x18b432082a517da 0x127c1ae85b90f16 0x243c0e084f10ca6 0x174c60041c1849a) (w 0x7ac2b8490f88f6 0x1f620f5c5b90ada 0xbfc06880970196 0x173c55e860f0836))))))) (q (q (q (q (q (q (w 0x243c528836903d6 0x179c176835d0b72 0x22f432982cb0f3a 0x1d0403d8c4500f6) (w 0x72065c24d0382 0x18b43208349054a 0x1e2c5f68593190e 0x194c24f835d0b72)) (q (w 0x22dc2788825049a 0xb02065c0cb00f6 0x1ac411e40d183aa 0x8fc5de81c19562) (w 0x158c329835d0ada 0x7ae06585ad08fe 0xd742b681230381 0x16b423f85630ca6))) (q (q (w 0x48e0f582930196 0x2a74689837d178d 0x18dc22584490692 0x7040948d088383) (w 0x1fe435888810fb2 0x8f44238be1117a 0x11fc0cd819300f6 0x194c1ae856d054a)) (q (w 0x7ac0da85630b5a 0x1ee09180cb1892 0xd243aa837d0741 0x301c3c5862d022e) (w 0x6d403d84f1093e 0xd742d6819303d6 0x121203dc0cb1892 0xc0a065c521092e)))) (q (q (q (w 0x18f40654117906a 0x226a091c66f14ca 0x1e7c26684d70f0a 0x16c419a41c191b2) (w 0x48c45c81c102aa 0x2bb4130882906f2 0x22ac46e88d1022e 0x16cc2cd4117918a)) (q (w 0xb3c4c3412386f2 0x237424d81558c96 0x45c46a41eb9156 0x23c0a8411783d6) (w 0x7ae2d188d082a3 0x17040f58abb0b0d 0x261a0f5c1170b86 0x2374337849b0ffe))) (q (q (w 0x7ae45581eb11aa 0x237458181c11155 0xda406541c19156 0x212c31e85a70b0a) (w 0xb3c1658a6511aa 0x22e433785c30b82 0x237445581eb0382 0x52424440cb822e)) (q (w 0x19142828d48822f 0x27240a4c66f0576 0x1ea20e0c2cd0d82 0xed428a83210ed6) (w 0x7ae1dc8209041a 0x2722104c64519f5 0x17042e286c703d6 0x7ae065853b0d82))))) (q (q (q (q (w 0xa1c45582c31259 0xe3405280e2841b 0x1eac26f821f0722 0xa3c146848f0912) (w 0x29633788290c8a 0xb040eb860316c1 0x2fc05c80bd014a 0x212c5c587dd0302)) (q (w 0x19bc5a2889b0206 0x218c36089c90a0a 0x83416580a58ffa 0x32c0e081eb1172) (w 0xda42c6423d9156 0x6e40e5848f118a 0x8f449682b70c8a 0x170433785c3014a))) (q (q (w 0x1b0410689c90a0a 0x7ac45c80cb0382 0xb3c15d40a59156 0x7064d384588197) (w 0x121a0f5c2cf17f5 0x484235420d8a0a 0x26f44d5412188da 0x9362948706847b)) (q (w 0xe3631486350531 0x29721dac4e50aad 0x2d9410f43b98c4a 0x216c002885c88ff) (w 0x16c6314896a8b1b 0x1eba2e1c51b052d 0x30a22e2c07b000a 0x1396372869109ca)))) (q (q (q (w 0x1b9432884f91819 0x1d061618c108d63 0x228444f85a70e55 0xccc19a82cf04c2) (w 0x210c44d886f0d36 0x229444c831713f2 0x1d0411f87190fea 0x1ac434786e50a76)) (q (w 0x1ec2b288328d63 0x2a422b2c6b11032 0x9f44f482b90c66 0xc4437281b10662) (w 0xb0c38b8b51050e 0x1a6c5af869b1282 0x18ce1b984848363 0xc5c1f2800d079d))) (q (q (w 0x20642488c2109e2 0x10a006c6e5103a 0xfbc35d8adf062a 0x1b9421883590bb6) (w 0xf9628f85528087 0x125c37280431932 0x6c444a84e509f2 0x147c24445538aca)) (q (w 0x19bc22384911342 0x149c27885fa8923 0x18f42be45fb8dca 0x176c35a8c090c76) (w 0x12442fd887116de 0x6c4328855309e2 0x6c62b284e50dca 0x1594272800d0671)))))) (q (q (q (q (q (w 0x21fc363400d8362 0x13e418b8b588363 0x1b940068005103a 0x147c24b8632801b) (w 0x346c1d483488673 0x10ac1b98339127e 0x124628f866f092e 0x176c27283cf16b1)) (q (w 0x139637283170f2a 0x147c2ac8405091d 0xc5c35c863d09ca 0x1944006866f0dca) (w 0x13d4021400d89f2 0x125c28f8bac8087 0x363c9800c89cb 0x13d65b780051931))) (q (q (w 0x15cc5ed86410909 0xed227cc03d0ca2 0x148c48143b58a32 0x1b2a28fc6e5092e) (w 0x1e422a9c50f0bda 0x9c0a0456589d6 0xfc0fb4027828a 0x15ea2bec1ad0ae6)) (q (w 0x13441dd457b85fa 0x1440158aa48bf7 0x5040a3845d08b2 0xd1c1a484848c67) (w 0x1d3c3dc85d88d63 0x1ae64de860e8d6b 0x2a0238bc2ef0665 0xfc4d947198a0a)))) (q (q (q (w 0x1403d88968e57 0x6540cc859a8e83 0x207433583790f23 0x14c429588088f27) (w 0x217403d858c8a63 0x1e761ee8d1e8f2b 0x1e4a33fc67f0a29 0x176c2ba47938b5a)) (q (w 0x19440cc819306b2 0x1ee629983ce8f3f 0x33ba419c4f718b9 0x6043338411082e) (w 0x20d622084588823 0xf3a3dcc52d0f71 0x156c27184ef0856 0x13bc53e49038aae))) (q (q (w 0x240c292851b079e 0x65465749038dbe 0x64c52347eb8fd6 0x84c2b785e30332) (w 0x203a487c1990326 0x13644ac86b7173e 0x65c35386a505f2 0x248641488130326)) (q (w 0xdcc3dc866f0909 0x1efc2238493189a 0x6c00f80170b8a 0xf3c27487848f73) (w 0x17143df8c4d0f72 0x6c00f80170f42 0x17144dd87be8f73 0x250600d801f002e))))) (q (q (q (q (w 0x1e043c383071691 0xf3c1f8836f0efa 0x1a242c2805b0f3e 0x1b1445d861b0c3a) (w 0x6c2e288291026 0x168c3f58017003e 0x30f2183c9410bce 0x8c21281831642)) (q (w 0x1e7c1e783730832 0x204c00d8017003e 0x1414284850f0d36 0x17fc2f38941060e) (w 0x17143df82191076 0x15e400d801f002e 0x1612183c5a30fd6 0xc1a1e7c5871746))) (q (q (w 0x5c2e287bf1606 0x2092183c01b003e 0x1ee440c83070f26 0x7c00b87a10b8a) (w 0x13445c943078036 0x10ec47688d30776 0x178c1e883eb1a12 0x20743e085750b9e)) (q (w 0x3394624865706ba 0x40c07f80f90f5e 0x6c00b801f0426 0x20a440981990326) (w 0xac220cc0f7106e 0x64c0cb8659061e 0x1fac20c880f0563 0x1a9220cc30701ee)))) (q (q (q (w 0x117430e834d1532 0x6640c984d708b2 0x1ebc09482b08bff 0xc1c41b86590bfe) (w 0x106400d801f002e 0x2744648883a8563 0xa7a2ffc195032e 0x2482350c61f0d42)) (q (w 0x183c308841d04ca 0x13443508a3b137a 0x178c1e886b70bfe 0x1eb42d085750b9e) (w 0x11e44d2835d0f82 0x64c1098c490cae 0xc1c41b88130332 0x5c15887f30832))) (q (q (w 0x172a109c01b003e 0x1dc43d685450142 0xd542d085b9083a 0xd3401b85710b92) (w 0x279422c845d087e 0x278c17d88290326 0x135c50285d10b9e 0xac43f982131032)) (q (w 0x6c00f80170832 0x243a109c307106e 0x1efa158c5b50c96 0x269440c80050802) (w 0x64c00d8017003e 0xc1e2da86490332 0x84e10982b10dc6 0xc1a200c4f30aad)))))))) (q (q (q (q (q (q (q (w 0x84c41082b10dc2 0xc1e2d0890e8563 0x64c18786590649 0x110c2888c72864b) (w 0x40c07c84dd0dee 0x1e4220cc79b01fe 0xc1c412862901fa 0x6640ca85a10b46)) (q (w 0x5c15887a10432 0x2b4a07ec01b003e 0x64c35385cf0cae 0x20dc41d86830332) (w 0x171407e80070f5e 0x7c00b82b10f42 0x65c64441938036 0x24720ccc825032a))) (q (q (w 0x14146508b39193e 0x6642f38bb111b6 0x64c17e82fb09e6 0x1a0c07e80070f5e) (w 0x208441488131076 0x20dc19287f30426 0x5c15887a10b8a 0x240a07ec01b003e)) (q (w 0x3f41098821093e 0x66636f8c608327 0x206400381f518a5 0xac43d080fd0326) (w 0x3f600f80170036 0x64e27984470f15 0x173c2b08b3d0d4d 0x3f41db87be83eb)))) (q (q (q (w 0x7c00d8197032a 0xd1c2474017802e 0x7e00b801b8692 0x123a07ec49d0915) (w 0xd1c07e41958a6a 0xa6207ec0170692 0x195451b41978b42 0x13343544213850e)) (q (w 0xd241a381948433 0x122a158c0170cce 0x5c1a483470936 0x188422b43078cc2) (w 0x1bda192c3db079e 0x180a1edc0fb0202 0x13762cd859704b6 0xf141a3834b0b5a))) (q (q (w 0x17fe33786c1002e 0x125c3d887190909 0x5c1a483470a3e 0x17fc3e085e70cde) (w 0x1e1c3be83ce8cab 0x5c337801a8dc3 0x2ba4135891c8037 0x1d943b587ad0e8a)) (q (w 0xcec3d58a591802 0xbcc52b86890bce 0x22ec52b81b90496 0x1954689801b0a0a) (w 0xefc1e283cb0b46 0xbce2ff87c1002e 0xf1417983071081 0xbce00b83cb077e))))) (q (q (q (q (w 0x65a183c0bd05dd 0x8a469841978cb2 0x11642f78a13053e 0x23d43658a1f0d16) (w 0x40c00d85050d92 0x2bec3f9833b0f56 0x1954689897d0aa6 0x5c1e583bf078a)) (q (w 0x3f4655401b85e6 0xefc1e283cb0036 0x23ba00dc66f002e 0x74413882850bba) (w 0x1794323859f056a 0x2f5436586810f82 0xafc3d886530d92 0xd241a3834b0a0a))) (q (q (w 0xbcc337801b0f5e 0x6e337801f002e 0x6e00d82b10f69 0x264a00fc8830665) (w 0x2a2207ec7af1462 0x1c07e42b181ee 0x6c5b783490b52 0x5c1e583bf078a)) (q (w 0x16d4325829881fb 0x1e2a179c841056b 0x16a400387af09e6 0xd141a582b50f42) (w 0xf1400d8b6f0692 0x1a6c00b83cb077e 0x2cec25088408b3f 0x167c3d885c509ea)))) (q (q (q (w 0x6c5b78349068a 0x5c1e583bf078a 0x128c27a82b48943 0x109413686188b3f) (w 0xd2c34d82b48bbb 0x17fe00b8345077e 0x17fc3d885b50309 0x76414983450696)) (q (w 0x129407e45ff802e 0x1e842d480070f5e 0xf1400d8b6f0bfe 0x3f600b83cb077e) (w 0x1ebc1a483451901 0x6c5b785a9000e 0x5c1e583bf078a 0x14146978ae08cab))) (q (q (w 0x844300817d19ae 0x66c0cf85750bc6 0x1a0430e86850cd2 0x1c0c35287b50542) (w 0xcec3d5834b13a2 0x2dbc2e287b1068a 0xf2c1df83c50036 0x32443da4719802e)) (q (w 0x84413f81d70962 0x15d40cd81b70542 0x1f0438c85cf0ba2 0x11a40b382990b5a) (w 0xcec3d5834b01ee 0x1c3d787b103b2 0x13341a282930b8a 0x16a407e87c30caa)))))) (q (q (q (q (q (w 0x6c5b785ff0f42 0xefc1e284a11a26 0xd244c980170796 0x6c5b780070f5e) (w 0x5c1e583bf078a 0x8462ff87a10b52 0x16b43a48b370f81 0x3e438482990de2)) (q (w 0xa8430d861d01fe 0x118438186a5197e 0xcec3d5834b099a 0x1f0c00387af068a) (w 0x16a435b821101fa 0x6c5b785c50f62 0x5c1e583bf078a 0xd2468485ff0f42))) (q (q (w 0x6c5b780070f5e 0xf2c2ff87a10b52 0xcee00b83bf078a 0x8d417180e30045) (w 0xe641cf85e30ac2 0x34244d28575099a 0xd141a5819b0cae 0x128468985c50692)) (q (w 0x6c5b780070f5e 0x5c1e583bf078a 0x1f0c2ff87a10b52 0x38a230c21101fa) (w 0x8e41178399073e 0x195c2ba8299036e 0x220419d80230b9e 0xa4c1a2834b08c2)))) (q (q (q (w 0x1c3d785c503b2 0x1e842d4801b16de 0x84407e87c30bfe 0x5c1df83c50796) (w 0x1c345dd85748677 0x158411a80e288c3 0xe641cf84610bc6 0x118c5c580230532)) (q (w 0x84419d80f708ce 0x1c3d780fd0f86 0x17fc3d085c50b52 0xd2c0ec84a11a26) (w 0x6c5b78349068a 0x5c1df83c50796 0x17143d040238526 0x16e423582990946))) (q (q (w 0xd241a2834b0cae 0xf141e5801b16de 0x8c3d68017077e 0xe9c04b843881fb) (w 0xd142dc82118742 0x5c1df83c5068e 0x3f427980230f5a 0x17142dc829881fb)) (q (w 0x195c07e84a30f42 0x6c5b783450696 0x5c1df83c50796 0x7b207ec0230f5a) (w 0xad43d0808d0b46 0xd1c1a287ab0696 0x2dbc3d780230f5a 0xf2c00d80fd09ea))))) (q (q (q (q (w 0x8e00b83c5077e 0xd1c1a280870421 0x5c1df83c50b76 0xd2c2cf80230fe6) (w 0xf141e5801b068a 0xa62043c017077e 0x1eac01987af0cb6 0xd1401187f3032e)) (q (w 0x6c5b785c50696 0xf141e580870f42 0xce2dc8017077e 0x1ebc0118b7d0fe5) (w 0xf1400d8b6f000e 0xbcc00b83cb077e 0xf141e583450696 0x21e34d8017077e))) (q (q (w 0x2eca046c4a308d5 0x13d442084a30252 0xd1404387b10b8a 0xf2c00d8b6f0692) (w 0x1fcc00b83bf078a 0x84c26e401b8046 0x21043e082b50cbe 0x6c2d085a90b4a)) (q (w 0x8c3f980330f5a 0xd1c1a283cb0696 0x5c1a483bf078a 0x8e1178aa88037) (w 0xce32b8d7f0ae9 0xe92043c61d0901 0x266414c40fd8866 0xe920f6c3a1032f)))) (q (q (q (w 0x8ec1f181b7007a 0x2a02108c2990ada 0x1ed2109c5cb0bda 0x3e437742f3822a) (w 0xd1600c801a8677 0x1d540108347971e 0x1fc2c0434b8862 0xaa42b48bb2877f)) (q (w 0x10bc21a8b0c878b 0x10be26b88ea8797 0xf1632283c50cf5 0x153221ac83b0ed9) (w 0xf14156446189b2 0x21b4094864d0f46 0x27cc25188a511d2 0x2294474886d061e))) (q (q (w 0x18d41ae8298878b 0x19342da82cf0cf6 0x23aa233c4fd0d36 0x119e474846709fe) (w 0x308a025c04b1959 0x19344b985b506ba 0xa4c23384698096 0x119e47484a311d2)) (q (w 0x21c4250c4fd08d5 0x119c0d384348963 0xf1647488a5078a 0x10d615d828d043d) (w 0x124c2238b7705e5 0xbce4528ce5008e 0x122c25f840d10e1 0x119e33584471736))))))) (q (q (q (q (q (q (w 0x36627e84eb01b1 0x13d627e84eb0031 0x12c27784e30031 0x97612e86028097) (w 0x15864af81c90f69 0x31422b4c56310b1 0xb2c0e58bd1051a 0x13cc02284728b03)) (q (w 0x7a417386e90c6e 0xb2c46f832f04f6 0x250c40686a6808b 0x3fc24088d307f2) (w 0x187c312828311fe 0xcca0f4c29d0546 0xb9e165853b0dd2 0x5d411c86570089))) (q (q (w 0x11c08a81ee808b 0xb9c46184f3008a 0x22d403d86711076 0x20ec16589cd0596) (w 0x78c09d81e8808b 0x11fc2d081b9119e 0x173c31b856d0582 0x195c66286a708e6)) (q (w 0x133413f861f01ee 0x250c14e82a31946 0x20ec17c8237060a 0x1ec475886d1122) (w 0x1f2a0f4c8550336 0x1414203854901b6 0x58410f80c50302 0x13cc27e88c3161a)))) (q (q (q (w 0x5b40ba84c5099a 0x20ec0db803d008e 0x1ba419a41ef913a 0x1ec338817509e6) (w 0x310c4404237845e 0x14e211cc85511ca 0x37c26484070796 0x1f9c05c818102f2)) (q (w 0x11c08a87b50472 0x7a40f7822f046e 0x22d40cd8045113a 0x1d437587e6808b) (w 0xa541ae8471093e 0x9840338b1d054e 0x18dc0dc81e103c6 0x2adc57c82b717ce))) (q (q (w 0xb0c32d819b1076 0x1582023c855008a 0x6a44bb82b7052a 0x11432d82c3008e) (w 0xbcc1e288a51076 0x1e2404187b4808b 0x47460b4047807a 0x11440380470353)) (q (w 0x146463f4045914a 0x7a61b3888e808f 0xa8a0f7c4f318e1 0x62111c2250446) (w 0x1dda11bc68d06e6 0xcf409187f3137e 0x158c12a8d230cd6 0x16843ad8c370ca2))))) (q (q (q (q (w 0x101c1f088088247 0xd8c6234239897e 0xa9e52d86cc84ab 0x2022173c5ed152d) (w 0x1b8c60742f389da 0x2e143448a56867b 0xd8e3bd877d0e96 0x6e41b489790581)) (q (w 0x1b821b3c5870b0a 0xcf21e2cb21169a 0x163424d866112a2 0x122a19ec86b08a6) (w 0x31345a2852d046e 0x13fc04643cb888e 0x16d41ae89d90c82 0xcf442d895110d6))) (q (q (w 0xcf448489530cc6 0xdfc5ca433d8ce2 0x11fe07d8af486ff 0xc2a240c3a90fe5) (w 0x2d5a185c4871066 0x1b9c25fc64b0b6a 0xf961f288088a33 0x15bc2b983e70e55)) (q (w 0x74454643e7835a 0x43400d456185de 0x54c543814f0106 0x1b3431c8330829f) (w 0x21a436e824c8663 0x2ffc484424d901e 0x1f3c2828867084a 0x93442f86ff0e0e)))) (q (q (q (w 0xcf44078a73130e 0x21a416788690dba 0x153e136854e849b 0x32a2c6c2cf10d1) (w 0x163452640cb8cc6 0x21a432588690cc6 0x16ee1b183ce8b3f 0x1a722e2c16302fd)) (q (w 0xaec138828d0626 0x1fbc17187cf0cc6 0xcf44a4890909ae 0x21a4407858d10ce) (w 0x2ec4430458d8b3e 0x126c42e850d0b1a 0x21a419e859f10ce 0x217a126c24d10da))) (q (q (w 0x936434824d0a32 0x2a022c6c64b14d1 0x2a5423e459f8bca 0x131c32345ff9502) (w 0x11c2079c0f30912 0x111c079846f08ce 0x3ce2b1866b0cae 0x3ca233c183028d)) (q (w 0xe0c3f84015802a 0x1fcc2758c0a81e7 0x111c407801501e6 0x12c440440158cae) (w 0xdfc32b8447002a 0x56249866b088e 0x123a079c5311209 0x1274243437f8cde)))))) (q (q (q (q (q (w 0x11e2238c1830fde 0x11c463d4479835a 0x10ac216885f0f9e 0x10143ca82390836) (w 0x1532179c3e105e6 0x12c642f84cd0836 0xb2c197830702fd 0x60c3e7880f04f6)) (q (w 0x140c26284b10fde 0x217c179823907c2 0x12745b944b18eb6 0x217440f8c36898f) (w 0x217c266841b13ae 0xf8428184c10962 0xbbc148453185e6 0x6b40e381070036))) (q (q (w 0xb840fe81fb034e 0x30dc41c809704f6 0x21b443384390eb6 0x130c26284b10a62) (w 0xf844078503078e 0x56a083c5a105e6 0x41c1f0815b8856 0x10ac5228808820f)) (q (w 0x195c2b18298838f 0x41c61b85a106ba 0x602083c2f307c2 0xf8440482918816) (w 0x260a205c4eb0472 0x31fc43686290c6a 0xe3c260849d01e6 0x13344078237070e)))) (q (q (q (w 0xbcc43583e10472 0x3ce11c849d090e 0x5f2179c4b70da9 0x1f3c2168809098a) (w 0xf8411c84cd05c6 0x3ce43380f30fde 0xf84079815b10bd 0x1c205885a81e7)) (q (w 0x3ce08380f310ba 0x1bc066802d028d 0x12542238484805b 0x3cc12640cd8cc2) (w 0xd7432082b481e7 0x140a083c4a31326 0xf841e38405019a 0x21a44dd879482b7))) (q (q (w 0x202211cc69b067a 0x1e5215ac52d0a66 0x1a6c19e88690246 0xe1e4dd88088247) (w 0x85a1c7c0350b91 0x21b21f0c0f30d22 0x2a8c202cc3d10ea 0x11c42a684d5099e)) (q (w 0x10ac5b087cf10be 0xfc42038409085a 0x203c42b8809046e 0x216c20d88670246) (w 0x21a43ca80f30f0a 0x85a205c69b067a 0x102c258c2a50c76 0xf86079865107c2))))) (q (q (q (q (w 0x13542678b6d0809 0x1f3c42f84710a9a 0x1024216842b16c2 0x202411b83f1080e) (w 0x1944091880f10ae 0x1e1442d841b10ce 0xcf4434879501e6 0x2d8443a44058d36)) (q (w 0x8e4202440b8bca 0xf921f0c3e107c6 0x125c37283b50262 0x1a6c19e88690f2a) (w 0xf963338b788263 0x1f3a202cb191849 0x203c202842514fe 0x48c098885f10ce))) (q (q (w 0x21a43ca840b0ca2 0xf94436869b067a 0x1a6c19e88690f2a 0x2c845808c3c880b) (w 0x215c21282b508e2 0x1e5420588670246 0x11c634d833d10d2 0x21a43ca82b51791)) (q (w 0x11c43e7869b067a 0xfc420286d910da 0x1e1442d813110be 0x1a6c19e88690f2a) (w 0x1e544078809046e 0x4c634d833d10d2 0x101632885db0961 0x4c620282390261)))) (q (q (q (w 0x8dc1d0423989da 0xe862498c4d06ba 0xcf443484870f29 0x190c07a44058d36) (w 0x308c0c2815f02f6 0x22c04b807f0036 0x5ac0bf40f5872e 0x101405f80f501b6)) (q (w 0x8dc1f884710f9e 0xe8442d85011012 0x21a4433880f0f2a 0x116207ac69b067a) (w 0x1a240bdc457071e 0x1b14210841d0c3a 0x102c07a85050a8a 0x216c43384cd10c6))) (q (q (w 0x21a440787950742 0x21b207ac69b067a 0x1e5411c80f51606 0xf8434d833d10d2) (w 0x1b9454140f58262 0xf8407a885f092e 0x1a6c19e88690f2a 0xed4272880881eb)) (q (w 0x1e5424b86e50086 0x16e434d833d10d2 0x10842dd404381ea 0x4c63628ac70c36) (w 0x115c2a283d306c5 0x186c30e84cd079e 0xc5c10686c50262 0x48c23b886310ae))))))))) (q (q (q (q (q (q (q (q (w 0x3d42d688610ca2 0xfc4433804310be 0x21a43ca840b06e6 0x216a098c69b067a) (w 0x21a43ca81310d86 0xf92098c69b067a 0x1e54098886d0db2 0x4c634d833d10d2)) (q (w 0xcf44348b030f29 0x19bc1b3420d8d36 0x48c3ca8a570c36 0x8e634d833d10d2) (w 0x21a43ca83c90f09 0x5ea1b3c69b067a 0xf1461e86210a7a 0xf441c3417b9642))) (q (q (w 0x143c0bd8541187a 0xd9c42d82390a12 0x11dc43188570262 0x3d42d688610246) (w 0x102c433804310be 0x21a43ca820d10da 0xeda098c69b067a 0x22740eb85750c86)) (q (w 0x38407180bd0172 0x98413685cf0f9e 0x8e641e86170c1e 0x1b14284854102f5) (w 0x10741b183cf0c36 0xe7c42d82390842 0x4c42498399072a 0x217c106886d0816)))) (q (q (q (w 0x16b42dc88610086 0x11dc431885701ea 0x1a6c19e88690f2a 0x10e43386510246) (w 0x188424283690b09 0x96c2cd40f58876 0x19ac1bc85630b5a 0x2f3a091c5fd0c06)) (q (w 0x137c5894131811e 0x836051834e82f7 0x9c211ccb010789 0x13ec589436797ba) (w 0xd6c05683ee870f 0xe662fa86c8872f 0xbac35280311501 0xc634182bf132e))) (q (q (w 0xe862b185af1a45 0x3ce2ad80f30aad 0xed622581151a11 0x18a415a83570941) (w 0x124c1bd848b090e 0x13cc2c942b5888e 0x148436f80f2878b 0xad4093840e8793)) (q (w 0x13bc40442b599ca 0x1e0c3b48db687a7 0xf9627589b887c3 0x12623580490995) (w 0x37a074c4eb01d1 0xbbc4fe44058172 0x1b3a205c27509be 0x1934046440f8d2a))))) (q (q (q (q (w 0x11c6021886a811b 0xcea1e9c4e307a5 0x10cc1df433b81fe 0x18440dc8762890b) (w 0xfa40bc448b83ca 0x128614681610582 0xb02258c91707dd 0x121c32283690ba6)) (q (w 0x147410144b78912 0xf646cd420397da 0x21ba260c45b08b2 0x30aa261c88d00f6) (w 0x20ba262c66d06fa 0x6c3dd4017802e 0x19b41c18c2a8997 0x34633680d08707))) (q (q (w 0x44e08981250995 0x49642180051089 0x7542b1866d04c5 0x1c42e42638996) (w 0x22c2272c85b10d2 0x11aa277c8a1000a 0x1a6227dc44909d6 0x54210dca6f0436)) (q (w 0xf0429c4151894a 0xa2c00d43c1877a 0xaa432c81b5055a 0xafc1288a808553) (w 0x14e60b0817e8a63 0x30b22e9c40b01c5 0x1b6430945f597be 0x184e2d7875c8bfb)))) (q (q (q (w 0x24e2152c6510549 0x1a542e14639893e 0xf9622483e48b87 0x1ad2208c5370821) (w 0x128c23446478b7e 0x7a609381e888d3 0x71a32ac28d0575 0x101c0ad41c78862)) (q (w 0x196e00b896682b7 0x31a2148c4070521 0x195c090465f81f2 0xf865ad83e08243) (w 0x238a344c1151295 0x132a346c8530b52 0x357c04780831a86 0x233234cc2cd0952))) (q (q (w 0x19e451746b58b46 0x10f422c83d90286 0x1aac3a646799116 0x1b8600b8a9e8d9f) (w 0x23c400183f90b91 0x21aa33cca2f0cf2 0x17fa377c8050206 0x132c621815f0cfa)) (q (w 0x4b4260802503e2 0xf642698679025e 0x40c4458459099a 0x2f0433684c50eb6) (w 0x17d4346890d0ac6 0x1434c86e10606 0x7c600385a1087a 0xe3a181c6b511c5)))))) (q (q (q (q (q (w 0xe3e22b8459165a 0x1b7c2ac41db83b6 0x58c0af83468983 0x364c60e8626868f) (w 0x16b41b085728bff 0x158c2d6892a8cf3 0x2a4242467d8cd6 0x1ad608a8c62890b)) (q (w 0x1b8603981010285 0x1c26002807b1131 0x29da386c4b90cfd 0xfd454043f987f2) (w 0x1d841dd471987ee 0x214c03d88428e57 0x92c128858a8e97 0x12645df8c908ebb))) (q (q (w 0x127431e8645090e 0x2d1a3b0c535098e 0x241c33a47638a5e 0x19d632584a70a76) (w 0x138e22484e30f15 0x239a3b4c1830fc9 0x24d23b5c67503e2 0xac26a86f11a4a)) (q (w 0x1164096812f00ce 0x222c1a68141028e 0x168421e888d11b2 0x11dc2298137095e) (w 0x1dac46088e7000e 0xfcc2678b548edb 0x152c478854900b2 0x223446c847d1996)))) (q (q (q (w 0x4043b588c1087a 0x234c1c9814487e7 0x141c6ba843d1a5e 0x40407d83f30a16) (w 0x10f444688d90eda 0x160207dc76b1182 0x1684181868d012e 0x60c3f288e7000e)) (q (w 0x3ee3b588c101f6 0xc0c3468ccf05e9 0xfce07d88e7000e 0x3f22c0c50d1175) (w 0x58c17940fd86b2 0x2a2c13e42f38d2a 0xcdc1998231054e 0x1b743258bf68463))) (q (q (w 0xa9e1f982cf0cc6 0xcf61f986d30679 0x1a7234ac2f90d39 0x32c13f828d08aa) (w 0x1f941f982cf106e 0x23042868103189e 0x23ac471833d0ed6 0x4345a942a7854e)) (q (w 0xb3c2568a86867b 0xcf43d8445587e6 0xb3c2568c58867b 0x115419e44ad87e6) (w 0xa9c40284ad07e6 0xcf60cf86fa854f 0xfce226852d06fd 0x158c624835d0421))))) (q (q (q (q (w 0xb742b644558cae 0x127462c42dd86b2 0x1dae18a8bf4895b 0x1db60a089b7028d) (w 0x141c1dd8ae908c1 0xc2230cc970a16 0x14c23bbc50d09a2 0xabc30b47918a1a)) (q (w 0x14144f642af8a8a 0x1f3c21281830a96 0x158c32b82c68f27 0x98430885cf0b5a) (w 0x312457185988f37 0x19942ccc5ad0ac6 0x1e7e126867109ca 0x5c43b68d0f0df5))) (q (q (w 0x19cc30c854315d2 0x1ddc286864f0062 0x1e7c43685ef0bda 0x1d6c272879b0bca) (w 0xba43c9827b107a 0x2174338885710c6 0x984126879510d6 0x343c08540318fde)) (q (w 0x1c5c5812f025a 0x20f43ad87cf13e2 0x1fbc018873f09be 0x93442e8857101e) (w 0x19c4126403184c2 0x9360e7821e8217 0x288a250c2c10942 0x1904244477789ae)))) (q (q (q (w 0xef41e385028f27 0x2342348ce88a07 0xe643038d82811b 0x14343418cf507c2) (w 0x1e0c3de84d909a2 0x215c431854b16c6 0x134428686830af2 0x4dc11f886b09b2)) (q (w 0xcd21ccc50d0a92 0x203c01886e90ac2 0x179429d84770216 0x21b411f886b19ea) (w 0xe640c187cf10ce 0x308a1ccc86d026e 0xa641de86390096 0x158c624835d0b5a))) (q (q (w 0x1fca234c49f0cae 0x138c262821b1466 0x158c6998613194e 0x11a42d9866d0cae) (w 0xe6442f81f110b6 0x4dc0858869047e 0xa3c2be87f28733 0xe844c482570c62)) (q (w 0x158c69989550b5e 0xe861cc885d0396 0x78c11780dd0f9d 0x66c44e8ca31102) (w 0x99454b40dd907a 0x1a94308822105d6 0xef42e785e31b06 0x886341869b07e2))))))) (q (q (q (q (q (q (w 0x219c14c80dd0add 0x37608588690eb6 0x88406e862f06fd 0x215c431869b15b2) (w 0x216c3ad8867107a 0xef40858869056a 0x2e7420b841308e2 0x7442ca858f0c06)) (q (w 0xe842f285630372 0x19f4436839910ba 0x21745b0839910ba 0x298c24040dd8732) (w 0x207a0e3c497038e 0x1fbc08584e51a3a 0x21a40ec875b01ba 0x5443f942218216))) (q (q (w 0x2bcc51982b703aa 0x158c06e87ef0cda 0x1fbc16682210cae 0x178441e415181ba) (w 0x37606e87ef02a2 0x72c06e828f1921 0x88641c80dc82a3 0x2440fb82351329)) (q (w 0x54411087f3034a 0x32420a8c5b30396 0x5440e585b3035e 0x324a0a8c0dd101e) (w 0x2c443e741a58a6a 0xf8c4408031036e 0x66c44e885f0476 0x3124234856d0532)))) (q (q (q (w 0x158c3ca883d06ba 0x1fbc272865710ce 0xc60a8810b10d2 0x195c4388cbb1011) (w 0x1d6c2d68030835f 0xc60a8810b10d2 0x7de10f89db138d 0x4842b683eb0531)) (q (w 0x139432b84a506ba 0x42c43487950eb6 0xc42b181510b5a 0x4860d981ae8063) (w 0x22c07e83f31011 0x304c3f782e30f9e 0x71c42f80dd0ac6 0x5461bc80130b5a))) (q (q (w 0x207c24e862f03d9 0x5442d6856306f2 0xd840e3885f09ae 0xde443588670b5a) (w 0x5442d80130086 0x113c13140158062 0x19b429a8379091e 0x56018801501ba)) (q (w 0x33d2018c0b90fe5 0x127c1e240dd90ea 0x19a429a8b4482a3 0x71e3348c94835f) (w 0x13642a283d70d49 0x8be68e84c68443 0x18fc0eb82cb1259 0x8d6337898b034a))))) (q (q (q (q (w 0x179c1c786210471 0x2f411a886d0a12 0xb8c1fa87cf0172 0x216c26b8a411642) (w 0x215c431885d056a 0x21a42d1804310d6 0x5466088610216 0x75a11ac17710ce)) (q (w 0x369c03082590596 0x19a44c5863f05be 0x98e0bb801510da 0x98c06e82351761) (w 0x10c435801510c2 0x1ddc0be423590ce 0x10c43582b510b6 0x1f3c51c803084c7))) (q (q (w 0x152c37d8425004a 0x5f428284e10ce6 0x98c42e84e508c2 0x21ac42b8863046a) (w 0x21a443385a30086 0xc600a88610216 0x2024054840b01bd 0x109429785370f9e)) (q (w 0x152c266886d0836 0x203c28285491762 0x10c435801510c2 0xc6018818110ce) (w 0x237c55388650dd1 0x10c085880f0596 0x1394090821e846b 0x6942978643051a)))) (q (q (q (w 0x203c33484991922 0x299a090c2df0216 0x2ec42f383350a82 0x21ac29d886d0dd2) (w 0x21a443385a30086 0x69600a88610216 0x69464881211385 0x2f405f82ef03ae)) (q (w 0x168c4078cc10172 0x54430810b10d2 0xc40c187cf046a 0x37a090c8670a76) (w 0x14dc40484330152 0x14142648bb110da 0x4840c081791276 0x203c01881830f9e))) (q (q (w 0x10c435801510c2 0x12940a7403190ce 0x18fc4a3853509ca 0x21a443385a31b4a) (w 0xb3400a88610216 0x2172090c0310fde 0x21b406e8bb10292 0xc43f782cd0242)) (q (w 0x2184021886b10ce 0x1bfc1184031802a 0xf22021c6df13f6 0x217c22984e5092e) (w 0x21a400a8c370062 0x10c447b40dd8216 0x3cc292880907a6 0x37442d849f0dbe)))))) (q (q (q (q (q (w 0xc442f86df0b86 0x20241e98c5c81bb 0x10ac0f740f3893e 0x2ec428284e301e6) (w 0x218443380dd10da 0x217c006886b002a 0x125c25b40f38062 0x141407984e50cde)) (q (w 0x37443688751762 0x217c006886b10c2 0x5461b88670062 0xd5200ac10b10d2) (w 0x16b422a4031806a 0x3762d683a8806b 0x52079c2950029 0xf644fa410b8622))) (q (q (w 0x526332840e8243 0x53e177840b140d 0xbba0d2c0d71275 0x902118c1691786) (w 0x14e426f42358336 0x24fc04586b08483 0x10dc24b8a630746 0x52131c66b06f2)) (q (w 0x1d6452b42959782 0x22cc15388a2856b 0xe6636980148623 0x292a1d0c6611881) (w 0x33dc15343c9859e 0xfce08183d3800a 0x126c25188af113e 0xf2645e88010792)))) (q (q (q (w 0x132a083c96f020d 0xe32207c127022a 0x266c1ae808d09fa 0x128c37182930b6a) (w 0x14641e482cf113e 0x1f821c6c3991486 0x28940c180cb1246 0x5c5fd88af0a1a)) (q (w 0x40c26b89e305f2 0x22f440082cf071a 0x1b8c47186dd11ca 0xe6452185190792) (w 0xf2617e8a70871b 0xe361c68017147d 0x210a105c1030415 0x10de4238845142e))) (q (q (w 0x2cca22ac07b198d 0x127c200446985f6 0x11c61f88b8e8803 0x1206333852b18fd) (w 0x602263c4850fc1 0x384216801d0a5a 0x1fc05c84851276 0x6d4045888e8993)) (q (w 0x5c26484cb06c2 0x276c17b44e595e2 0xa3c26542f7843e 0x132c65985928a4b) (w 0x132c147892c8a73 0x12b624e84ad150e 0x129462c81111a79 0x28343ff83e68223))))) (q (q (q (q (w 0x33243e9810d0996 0x1c2d0845517de 0x12b44578111113e 0x149415d43e791c2) (w 0x19b40ea83c30a97 0x227c00383e70bea 0x12b445782b70222 0x17d400343e791c2)) (q (w 0xaec457866d0ac3 0x33dc07d457d925a 0x1f8207dc8e108aa 0x40c5c5829f0d2a) (w 0x9fc42788bd002e 0x54470857d051a 0x2384400857d050e 0x1ba4561457d87ce))) (q (q (w 0x2d9c0d783cb1af6 0xadc00b866f0926 0x1ba456187168b1f 0x16564708455002e) (w 0x49c5c584c70995 0x2e3c1ab847301ee 0x11ce29785371966 0x17dc177836707d1)) (q (w 0x126456081811316 0x18c4322828f08e6 0x165433489250c7e 0x15f444f858f115e) (w 0xadc45e8801002e 0xf2a1b3c3e7109e 0xc5437443cb8926 0x10d413b832f066e)))) (q (q (q (w 0x2b942ca88af0cde 0xc561b38b1f002e 0x3ee400898f01f5 0x11740cf8121174d) (w 0x187465f86a513ca 0xd9e69a84d70c4a 0x2e3c11b853306fd 0x5c21d89bb145a)) (q (w 0x1724516847087cf 0x26ec3f0847191a2 0x1b146e78b2888e7 0x14fc15186f90d92) (w 0x1b845a5819f026a 0x22bc23980030002 0x11ce26784d51716 0x187c509819f08e1))) (q (q (w 0x135426789bb08e6 0x23941f3845908b6 0x1f841b388e31606 0x213c400898f1716) (w 0xb3445782cb002a 0xe3445e83150586 0x2e5c51c853886cf 0x227c249844716ee)) (q (w 0xd9e457866f06ce 0x2e3a1f3c1271a11 0x2e4242817902c6 0x1f846ac8b8a88e3) (w 0x227c659884f08e2 0x11cc1f384ca88e7 0x20046598a390596 0xb0c1b380fb113e)))))))) (q (q (q (q (q (q (w 0xe3445e8315059a 0x22c051814e87cf 0x60436683c088e7 0xca4177825904b6) (w 0x132c23887e08933 0x131e07b81271716 0x2b4057824d0995 0x126454984c702ea)) (q (w 0x191422482c1171e 0x32cc1f386370c7a 0x11dc165884f002e 0x3ec44f88011472) (w 0xc5416682c306ce 0x2c2057c38d117a 0x14dc37483350466 0x5c26580c30302))) (q (q (w 0x110c25e40b1877a 0xeec28284d10d0a 0xf340628d2f0302 0x1f8410f818313e2) (w 0x2c401287390156 0x234400b815702c2 0x22f422a88e3110a 0x5e2058c3f111c2)) (q (w 0x2b3a119c17d082a 0xddc03f8d6d0816 0x49c5c584cb0fc2 0x5c058817501ee) (w 0x258a058c233117a 0x132c4f884d1004a 0x73c3f082210d52 0x239412f80df0d06)))) (q (q (q (w 0x141429b8413080e 0xbbc19380c50302 0x234400b816905f2 0x238c165884f110a) (w 0xfc4166880108aa 0x39c18441698466 0xf345c581710a92 0x1f82073c18313e2)) (q (w 0x5c01280e702f6 0x341a073c88511a2 0xefc0c087e10a0a 0xa4407384cb0186) (w 0x5a405884cd02d6 0xb2c427823302c2 0x200422a88e31472 0xb0c07d889f11c2))) (q (q (w 0xd9c05788bd059a 0x52057c38d062a 0x54444f40b18586 0x1282073c8e103e2) (w 0x191432084b10bbe 0x1e2c5c787550c6e 0x5c271865706ba 0xa0c1c440fb89e6)) (q (w 0x132c23880fa82d3 0x13cc0ec8a3917da 0x3ee0f8889f093e 0x176031805d0745) (w 0x138c1ae8755056e 0x127c1618b750996 0x39c07d81f1113e 0x18e45c7406391c2))))) (q (q (q (q (w 0x111c19c84e30cae 0x35cc1e440e78cde 0x173c5408d830d6e 0x20cc27b83970a0a) (w 0x239421883d1110a 0x10c424b84f711ee 0x238c4648afb002a 0x37207dc89f001a)) (q (w 0x125c21880fb06f2 0x11c2468b8e81bb 0x39c337849701ba 0x3ee24b8d6881bb) (w 0x2be402e898f1439 0x2ddc322843b076e 0x2e3c21880fb0996 0x227c06e848d008e))) (q (q (w 0x22bc24b866f01ce 0x152a023c13700c6 0x125c337887906f6 0x3c44c940638596) (w 0x1a7c0be40dd8896 0x18e424f80dd0466 0xa3c15d86290896 0xb2c15b81c90996)) (q (w 0x18c45781f1113e 0x11e444f4063909e 0x3761658bef03e2 0x125c3378523022d) (w 0x18c16580dd115e 0x11e4708047109e 0x22bc0f88111113d 0x2002031c2cd095a)))) (q (q (q (w 0x23840578063008e 0x7c43fb4047871a 0x7c445240638fea 0x127c12a40af916a) (w 0x39e57d801481bb 0xa8a078cb7d0029 0xbf46c180fb8456 0x45e18c8cf68223)) (q (w 0x22a20bdc237091d 0x1d04453424d8e12 0x97e33783ca84ab 0xa4614f80f91a19) (w 0x9c2065c28f0195 0x192c5f182990bbe 0x163437185ab0ac6 0x32c2654309859e))) (q (q (w 0x158c262830906c2 0x146c0a440cb8b56 0x1ce4379801a8293 0x164c35a801a8613) (w 0xc5637d84608037 0xc6627685011931 0xc9e045807f0f69 0x11aa19cc50708bd)) (q (w 0xd9e3268447092a 0x307a1bbca3b1099 0xdd459743898bee 0xe5e54e8ab8871b) (w 0xd165c7801d0689 0xfea1dfcadb0751 0xf26218842b0eaa 0xd1200cc01912d9)))))) (q (q (q (w 0xace27b82b309ce 0x3612010c0210689 0x7400c43458a0e 0x762f6864e8033) (w 0x821e5c49b1089 0x26f21e6c4ed0a02 0xf46308861907aa 0xf221eac4f30d69)) (q (w 0x1b6c42a43c98896 0x2a446343e7908e 0x194c024846e87f7 0x52024c69109d2) (w 0xacc2ab4415861e 0x115637384a7175e 0x147446384311509 0x1b9c2538baf08aa))) (q (q (w 0x212467983ca88ab 0x213c22a88470196 0x11be2668c2488bf 0xf2c25180051085) (w 0x1b4222fc45f10a6 0x7c19b44718a0a 0x1c1a00fc6dd05ca 0x117c42a86dd0a0a)) (q (w 0x10dc00a42e59016 0x1fb4172847985b6 0x141423887e9003e 0x215436e84551016) (w 0x214c23b845308be 0xfc9dd000a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16979255381),(3,66527433515093),(5,548888),(6,2072801),(7,69827377356839),(8,178126185865220),(10,1474612),(11,163),(12,981900731069595794),(13,9003002018649833783409),(14,2576175538829833561149505236582446),(15,9187455922191848890408),(16,14631420108),(17,1099002567047127213),(19,17593863946245),(22,2951623180726640427013),(23,1315075283132653581),(24,178125984538645),(25,71334962244958914821398578),(26,9298199461774813986984),(32,120958896783493),(33,1148553160010694818),(34,139649050722388),(35,112),(36,5131999341297973902823682334802054),(37,8302007727800624390277),(41,3837386691973973352455),(46,972891881876021383),(49,8301998720047989596184),(59,846776246755074196),(61,139102516093015),(64,972878685924434055),(67,67625804152854),(70,75264192551169896522088616),(73,17114603689),(80,14610330271413866733609),(82,876630),(87,9371959417022582866041),(88,1515572),(96,837764099563708551),(100,4169432591649823129647),(101,2040039),(102,1121518367436087494),(104,15503605895),(108,66801010639396920578080901),(110,123709353992340),(114,9335092931777203462169),(115,1761332),(116,120410818642060),(117,17114833049),(120,1744948),(121,103915527094324),(122,609133602681357481412095959123),(125,490925348289355796),(126,1044947826780545160),(131,1135044009792282772),(132,28412966872728175315566596),(133,16980090932),(136,572025875709927444),(137,12147925126),(139,4686035998007800537113),(140,990895282383364229),(144,68727664648261),(145,139654017507534),(146,1139528367697362984),(152,950348592085876873),(164,1153061707843379419),(167,8117418661831949516936),(168,15101239429),(170,17114800344),(173,76171514123198172359172303),(178,572019281995980887),(180,549493036447866899),(183,16778748082),(184,391835709717291015),(189,74357129242571351646634146),(194,76473118397796776538341508),(196,1139548159443583138),(197,27112816739),(198,17114833134),(199,26643054691),(200,140203303690415),(201,15101255893),(202,1148553159339819206),(203,9298258019017209553092),(204,140202833838288),(208,1315075283132653572),(209,17114833116),(210,97317651882125),(212,14295441544),(215,17114521813),(216,4685968447862754230310),(219,810742502202318980),(223,32038674249289998237229062),(224,414377898989232148),(226,123707407409287),(227,9408839333890665234502),(233,15089733919008555704326),(235,1035923583082487942),(237,309521885453449596278091169870),(238,3837206520499544596488),(244,959356890315292805),(245,2040023),(246,76171329691788981128708292),(247,123709958037712),(248,123703179010133),(249,4169432579004164341805),(250,9298226487217513013370),(251,631423173033954123608208277666),(256,27381252195),(257,76170628674978484984578172),(258,1040434878888485009),(260,1108009218291196083),(261,4612122914324513988633),(262,113809185374341),(263,1806001728584532012),(264,5111771404985428570199157386838181),(265,4686036006805034360880),(267,1139548161054703836),(268,121504424476732),(269,9372081034555299676359),(270,391835709247488007),(271,102266259734690),(272,563017030140936269),(273,29140346839060),(279,14899929241),(280,103914721648781),(281,1695898),(282,8707709976289488240677),(283,981902929958592674),(284,1416251146015577968656245512340924378250756128),(286,10323037394719604420295150453715546521963369480196),(287,1139537711398584407),(288,999896434928132238),(294,1139537163924217958),(298,1139533865389334624),(302,139654017433743),(303,139102651064482),(305,69823768117495332068409489),(308,68723436593188),(312,15503655084),(322,139100905914530),(328,163426221028544491710826356742),(330,1892404),(331,140754603163870),(332,9298258019017209512132),(338,139103792021709),(339,138546787311701),(340,6936804533561963102321),(343,5172633493303925987132044978290736),(344,972894630654484501),(345,15101305038),(346,4685981958661636603974),(347,1507494),(350,32989308690452),(351,69827377741886),(354,1148517422460141730),(355,73753182904654541010378920),(356,3837242549296160636935),(360,76170886807767536089759877),(366,9003056067342384021640),(367,2056358),(369,508960090381033489),(371,172884213875458018691234231915361341915180),(374,6788973838407178182750),(375,12685000866),(376,88253540411943916274876420),(377,1148553160346550491),(378,15503655081),(379,77075957777940727406543002),(383,959381083128144008),(385,1135033558257049705),(387,103914721648783),(388,8117526762516657520753),(389,123709958062295),(390,1098979476296319149),(392,138552828133500),(394,20771479608897131142536888386639151108),(396,1139532215988371540),(397,88253540411941717050294276),(398,7674638260566366494760),(399,9335169515514951745656),(401,21341651007),(402,54168272163194087940543309825207550029),(403,1143994579432841342),(408,633902378359595182179011231928),(412,53332421566486),(413,14499438108649850052614),(414,123615100264526885496700934),(416,139103120875733),(418,563003285842878544),(419,113263389139078),(420,950348591616016516),(421,123709689569486),(423,113809185407112),(424,178126521466949),(425,262474421489161483201370275844),(426,178125984538628),(433,6632662411320140293001569326694466),(435,1121517267924459716),(439,1468220762757849094),(440,981899629007347752),(443,170161456479584663999728471862468642512942),(447,122060220809414),(448,4058752127208572772435),(449,1044962122311327879),(450,1035945575865442438),(451,119858579775621),(452,1153061707843379407),(453,563017030140862524),(454,140203236384913),(455,37782326469237425478156364),(457,252569087675446006927650267140),(459,74357498236005668710121607),(460,2039860),(464,140754200232151),(468,1044953874766020741),(469,1044953874766004359),(471,1153022671824634001),(472,14899536007),(473,1148555360443547855),(474,14765695123),(475,14429864102),(476,25692108907273717746401286),(477,15053020595190753755202),(479,8560302679978654875781),(480,1144037465621446861),(481,12349284485),(482,123709555384453),(484,8302016735000215036066),(485,1121515615501860904),(486,16980353230),(487,98531513050719486512644174),(488,18777536198221792527885992874081648684),(489,53332153114644),(490,1099002018633785491),(493,14942245541958624911366),(495,77380587606836832189563025),(496,314474552378742799696000467005),(498,137453853434069),(499,616567892599377989367598153768),(500,113260906021007),(505,436896998315434009),(508,69827377619015),(509,8043708250029311500328),(510,38387453479846891496267846),(512,140752589668565),(513,1139547611433074872),(514,936845489248239751),(517,990889235673391244),(519,14295408774),(520,17114521807),(522,1548340),(524,67294743390343628106073905321132367893),(529,17181941936),(531,1139547059461750880),(535,9372080965826292457557),(538,1107986675081248930),(539,554661822953375906528936394777),(552,9445881522749001482414),(554,136904298528808),(559,1121515615502196776),(560,1010196855158174857030407831584),(562,30830043577577798159613956),(563,436862909092601864),(564,68725651234869),(566,990910679573102740),(567,140754468831325),(569,990895832743157893),(570,9261364524272049627284),(572,5050874653132219388054232503746585),(575,212951378865835038518750003204),(576,140202431152343),(578,13758505095),(579,122060287959238),(581,40878466961410816907434943013626126344),(582,15101255887),(584,1044958823038181538),(597,140754468946125),(598,14429913241),(600,4949492319301976595413297863753896),(603,74357129233564145680187495),(604,52232909922324),(607,2097401),(608,1148541614937571536),(609,558512880086581315),(610,127558852821127),(612,118208372809863),(613,9798992004),(622,76775866388575340004491462),(623,102266460979345),(624,463922444504342535),(625,15101288661),(626,118209647902865),(631,1139547059529613432),(634,121510330744965),(636,5132024101005453984140754181759109),(637,1098998720098902212),(641,1135030266232471759),(651,1035911485299957784),(652,2040033),(655,16980386007),(658,12013584516),(664,69827377741871),(675,1148554259388268664),(679,4169432557562143907857),(681,572019281593229374),(686,990909028022788132),(688,1035920281392832597),(690,17114554581),(691,1153060609539637429),(692,127558852591782),(693,3837386660635610390535),(696,129757942939812),(699,1071984270166614182),(701,562979093835259945),(704,38387564205356127261220902),(713,120960776315013),(716,74357719596927398881656873),(718,1071984270166769830),(719,131400163369054),(728,16443179174),(733,1416251146015577968656245512340924377781076034),(734,67793163366038864226610669230240669762),(737,140754602959067),(738,14899961998),(739,12617908377),(740,3911115110478942609412),(741,508963938873499696),(742,468430992672546863),(745,8117504230224869556360),(747,136900472274968),(748,1639378441399271468),(750,4169450606599229218833),(753,138554371571884),(762,126455112474729),(765,1010196854899879905402200621122),(766,17114833103),(767,302088200514816231442559287346),(768,131407076245678),(769,139654017433774),(790,1139531116745236676),(793,262471096758649569834780794900),(803,4575283464424686731308),(807,309519165997544756919495245870),(810,16510312632),(813,140754602934444),(815,29139474259987),(825,51682885181459),(826,16711950460),(828,1099005317839356037),(830,15503909030),(831,262472306053458114634320543810),(835,972891881875234825),(836,990910679573176467),(838,1134999473396588649),(844,1843353),(846,846778996876394641),(848,563017579627978772),(853,572024230469156911),(857,37480722203630075017445420),(858,1098999269854716051),(859,68726724976693),(860,18777536198221792417160497933645725740),(861,1153060608667254972),(863,382838957635182617),(865,16980304085),(871,1000293939638874545616090251308),(875,17114833121),(880,382828509992763397),(885,76775054650741063498735752),(886,1751936540138848260),(887,9297969744653746610197),(888,1787965337157812228),(890,1751958533056086060),(891,1823994134176776196),(892,3318039),(893,1842008532686258180),(894,1121526065158439108),(895,140749837713553),(896,3252489),(897,68726725247027),(898,3285261),(899,1153061707239063714),(902,2150173131189781296628164591108116),(903,5704802357),(904,468430992672219143),(906,2875671),(908,69827377635407),(909,3350807),(912,3318043),(913,3350811),(915,15503892517),(917,11695713173775615361090),(918,990904630581239956),(920,3219749),(921,3252517),(923,140202833363097),(924,990909028627521669),(925,508963937866588197),(926,3252519),(927,102266461036706),(928,1139533859148005463),(929,3350823),(930,1769972931565568044),(931,74961075454353280875823120),(932,1783483730447679532),(933,6198664521646495924264),(934,1819512527466643500),(935,1842030525603495980),(939,14794766178158820032578),(942,468430990793498671),(944,140202162323609),(945,2089179),(948,9297807599672186118169),(949,9445881522748866887853),(950,123615875086324776118198292),(952,3252549),(953,3285317),(954,3318085),(956,3187015),(958,3252551),(959,69825968529475),(961,14942340130748496445506),(962,14765711573),(963,14610298737421724516418),(964,14295441555),(965,123709823819986),(966,2804215871770080878596),(967,14496768136),(968,572025878663061551),(969,1108010317802832087),(971,102266125434927),(972,382835106928304134),(974,269902968640626434002379194434),(976,1116972980930379896),(978,3318111),(979,307043285734533586578026545200),(982,756685010740740136),(991,963850593599782998),(992,1035908187637710950),(994,1008886589873487968),(996,16711950505),(1001,1384583),(1007,1153045214564941969),(1030,15053034108739421585474),(1032,37783101318059662709923844),(1034,2150098844208105591415719610859524),(1035,18777536203173855027162887571324141584),(1037,1099005315826131108),(1041,129757941899301),(1043,139102651064468),(1045,2150098844208105591415721020260358),(1046,37480722203628425615786028),(1048,1153061707843043503),(1049,123709958062285),(1050,50583239294995),(1056,1117012568181407864),(1086,103915861745684),(1087,554003234286264358),(1088,4169432557562009690129),(1091,4169459613796068098093),(1097,923334690366128264),(1102,98967322140813),(1110,468412297619251205),(1117,4685981958661636603942),(1123,981897982156013608),(1129,1012666085185398941849200246788),(1131,4612194982365254754352),(1133,4612235519711716900941),(1144,51682885672982),(1145,7181500496),(1147,1148541614803321040),(1148,134152566751385),(1149,1148536666665402575),(1150,25692699171557777468342276),(1151,51682885394454),(1152,17181409433),(1157,119307280253012),(1160,477416199010238508),(1161,76775866388575340004229286),(1162,101715094208552),(1164,140202833838296),(1165,119307280056404),(1166,4464621033075656753200),(1167,119307280056406),(1170,17114267826),(1171,1099008066618687657),(1172,12415467544),(1174,14429913266),(1175,9150242661430939549736),(1176,9224412471734738190498),(1177,572017632124526614),(1179,8560329672983143260247),(1181,97317651882126),(1182,37783101322570959925256240),(1185,563000534983155748),(1186,8264952076524132671509),(1187,140204511641822),(1190,77682819061747089103626436),(1191,42041906573270440252408935167459459104),(1194,139653480300713),(1196,262470492037476332793191841836),(1197,103913848479794),(1198,572019281996046430),(1200,144296839149656700434263349706304727998468),(1202,16510288019),(1204,3252503),(1207,118761551667348),(1208,1108004270019068039),(1210,1148553160346550451),(1214,69825498669118),(1215,14161477798),(1216,140200082030758),(1218,3136216737647807332357),(1222,14429913251),(1224,2150158270771006118243477641109550),(1225,118761551708308),(1227,69827377725500),(1230,1157562007659987028),(1231,14496768133),(1234,127558517170340),(1236,14765695129),(1237,149741855825782718108185127149784916967428),(1238,9298258019016202879172),(1239,2150190453584585897409895756611588),(1241,76171071437359852419358856),(1245,16980336855),(1246,279808000370424893023302664236),(1248,12617949353),(1250,4575269945379467411500),(1253,414379000178581529),(1255,122057469034658),(1256,69827377856604),(1257,382851601616109593),(1258,17181311037),(1259,572010485164728400),(1261,1148555905367113890),(1262,1121515615501844520),(1263,382845004546236437),(1264,508960090515308561),(1265,563000534983155732),(1267,262474119405294048980687765580),(1269,32040297616812779986280454),(1270,1818811),(1271,572010484829167686),(1272,436871705521209361),(1275,17181302937),(1279,815243901531111464),(1280,414377898519330841),(1281,67623992074260),(1282,563009333223923732),(1284,68725651431484),(1285,563003285440069692),(1288,382843355278901268),(1289,382835108740366361),(1290,15503605935),(1291,4612122915425703338009),(1292,2089141),(1293,1139538264241578148),(1296,1818771),(1299,9371909852130196578344),(1300,140754602959001),(1301,123709823836368),(1302,16980222097),(1304,84122639843412),(1305,9224480056518695886995),(1306,1044959372659425413),(1308,1745043),(1309,563017031214342189),(1310,441403896880578610),(1313,2039961),(1314,127008694296791),(1316,8560262142083107954821),(1319,495453140528291910),(1320,4058752127208035762198),(1321,144128933447737351),(1322,727940178934488086356751859717),(1323,572024230469492830),(1327,140202431144134),(1328,1108004270018969747),(1329,118761685827731),(1333,140204511772897),(1340,16711876792),(1341,74961886890405146164863070),(1344,69827377872990),(1347,118759605084293),(1351,127005942497455),(1357,1035944471051493460),(1360,123615875086315979421130761),(1363,103366442426513),(1365,140754603122926),(1367,122057334734993),(1369,1108016912322150575),(1370,9445881522744840306863),(1371,15503655093),(1374,4686017992406793510960),(1375,74959009166787955059736629),(1376,14899675311),(1380,684626311486185496),(1381,1134986279256465449),(1382,954842291477291049),(1384,4575269946479180365861),(1387,4685981960860726591535),(1388,69827377872958),(1390,1130537662727880868),(1393,752191854459879465),(1395,936845489248239625),(1396,123314603042287727034376258),(1397,137451571470517),(1398,62129588469808),(1399,828758000290513051),(1402,3173137230899041058820),(1404,2015413),(1405,1761461),(1406,572019280922157135),(1407,53332421550148),(1411,7969930302377627287687),(1412,1117015317564457080),(1413,3837206520499544596516),(1415,8228184702364379390092),(1417,114361021636741),(1418,17114833118),(1419,121501739794452),(1421,572019282063188035),(1423,1433769),(1424,508960089911697440),(1425,62129588469840),(1426,16912310332),(1427,4058752127208035393543),(1429,112711754195077),(1430,8389484636),(1432,118761685901510),(1434,9150521906049252991096),(1435,4169432591651031081001),(1436,69827176046639),(1439,68726725271643),(1440,12433582936723997425730),(1442,135254830145749),(1445,382828510462550021),(1447,238718270792957957),(1453,8523702366),(1456,15973802199),(1459,15503909077),(1460,69826370846779),(1461,8154397726069541183630),(1462,140204713083100),(1463,981902380337037398),(1464,1148553160883462366),(1467,118761685926023),(1468,1153061709319946447),(1469,1153024871183433873),(1470,1745077),(1471,136901546942600),(1473,122408425186410819356295234),(1474,119688342092277903713206338),(1475,1004420928631717972),(1476,1121515067759722629),(1477,436871705521192977),(1478,101167217803412),(1480,1044953874564259973),(1483,1108004270019068111),(1484,972890232742617221),(1485,8523395679932774629508),(1488,2072825),(1490,200665972908036),(1492,468430992672694351),(1493,8744801644812892143752),(1496,572025879736934494),(1498,6198795139782940852264),(1504,1892533),(1506,382835107800752147),(1508,14899863697),(1509,140204444418232),(1510,4169450606599229276177),(1513,1121515615501484056),(1514,572019281996005438),(1515,118761685311583),(1516,851279296895164548),(1526,123709823844559),(1527,1859768),(1528,414377900465627161),(1533,16711868600),(1534,9150625483892880081016),(1535,563003286044188752),(1537,9371761233342493351976),(1538,508963937866604583),(1539,123709823819924),(1545,1148545463832297679),(1546,69825498636355),(1548,16510288035),(1549,4169459613797343174701),(1555,101165338624135),(1559,140754603065569),(1561,8560253137630484283478),(1562,129757943079076),(1565,1121499673456427156),(1567,136903694426260),(1568,140754200477912),(1570,1008872844031746144),(1572,15503892644),(1573,81917643235378),(1574,139102651064525),(1575,508960090515251217),(1578,7969952820925654245509),(1579,15101255815),(1580,118759605084295),(1581,15101239444),(1583,572025879736934462),(1586,69826371084375),(1587,118761551200403),(1589,113811265822856),(1590,17114833109),(1591,140754602827983),(1594,1139538264241610925),(1595,6308945987),(1596,123153825849411),(1601,118761551495321),(1605,15503335559),(1608,17114218662),(1618,88859885128367218314510342),(1620,1116976830227726456),(1623,1360025),(1624,113259966496911),(1628,101165338624145),(1632,16040902799),(1634,1022438075987951764),(1637,53332622811168),(1647,135252481081510),(1650,14430150804),(1656,1004372544080191591),(1657,4686036006804967399511),(1658,572025879535558743),(1661,1108009218291196114),(1662,1112523263144820949),(1663,14295908505),(1665,9261364524271848161428),(1666,140750106206361),(1668,120960574963860),(1669,19948751844240868136501252),(1672,572017632325853246),(1673,1008926177124515936),(1674,262470492037476332790507159556),(1676,495453140528029734),(1677,122060287959187),(1678,1728665),(1680,4686022496006420889679),(1682,119687567288493311217205314),(1684,120960574496901),(1685,124807187751066),(1686,262472305868950137102397882384),(1687,15089828501747556081668),(1689,15973802153),(1690,563003285440184340),(1691,972894629849669779),(1692,572025878663061566),(1694,14496768148),(1699,382835107062530056),(1702,108308070047764),(1709,626471413061253009550160543838),(1710,36574175502955781263065105),(1712,2150190453584401461496005454520324),(1713,4169459613798484017169),(1714,2576128492272046993798198600974340),(1717,1044949476047913093),(1729,69827377856572),(1731,14899929301),(1732,4612122914325990383641),(1736,572024229798355023),(1739,382843355748802585),(1741,342311506039324676),(1742,508966138500735047),(1746,17114218649),(1749,4612176961917619044372),(1757,140754602959014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613086 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4c23b845308f1 0x11544ee800510a6 0xebc0c187cc85cb 0x202c21b80150a92) (w 0x2f4c1728477108e 0x1442984d7003e 0x215436e8455108e 0xf2c4ee845308be)) (q (w 0xb3c32a869c803f 0x202c10582f90cc6 0xb963e68455108e 0x1a721d7c30f15d5) (w 0x5416d880b061e 0x27fc05c893a886f 0x10dc1448c3b065e 0xb9400a82db061e))) (q (q (w 0x211c40581830f9a 0x289a144c5d708aa 0x2f2a16dc54917f6 0xa2416d42e5803e) (w 0xb9422a884709ae 0x7c0aa4289859e 0x5fc1208b6a82ab 0x1fb408e8c3e85b7)) (q (w 0x7c22a88470306 0x2ec2172c2891086 0x213c0658849144e 0x14cc16d443790aa) (w 0x1f3405f843702b6 0x13f427582e5118e 0x1a6c22a88471016 0x56e0aa82891086)))) (q (q (q (w 0x210a083c69b020d 0x295a16dc28906ba 0xb6c1b382e5944e 0x115442380cb1092) (w 0x1a0c1448843109e 0x56e0ad815510aa 0x141451382370199 0x133427e84eb0a92)) (q (w 0x5540ad88471016 0x33622a82891086 0x213c06582e51091 0x56e42a8455108e) (w 0x56c330844712e1 0x41c09387ad0d06 0x55406686b510aa 0x7c14488430c9a))) (q (q (w 0x214c37183a0819b 0x492083c01f019a 0x33f4620415598da 0x1b8c27f88530c92) (w 0x214c0838125003e 0x124c344401f819a 0x14d451040cd89fa 0x56e17187cc820f)) (q (w 0x231c3d6815f0465 0x5344b7899f0106 0x76a0a6c11d094a 0xb43f641db887a) (w 0x2e406187cd1962 0x943d681810166 0x211403d8124805b 0xcd40d2840a8513))))) (q (q (q (q (w 0x2f411880de834b 0x8c640582ef0656 0x24ec06f853707f5 0x8c418480b90302) (w 0x11ba118c5651016 0x1b6429588c70bb6 0x21442fe8b150512 0x102c18e4289803e)) (q (w 0x28e446383710152 0x135c421880b0aca 0xb6e266828910a6 0x1f3462789a90fd9) (w 0x213c26b884305b6 0x133414488530a0a 0x313c3e642db8a6e 0x6043d687ed0172))) (q (q (w 0x213c2b28a39029a 0x214c26b884305b6 0x3e407742e58512 0x1bec69784450506) (w 0xb43f68157009e 0x28e40a6817d0f5a 0x14f429f84610aca 0x54425883f05ca)) (q (w 0x2d14422884f16fa 0x19a426b884305b6 0x174a016c28910a6 0x1f341b881578146) (w 0x19c07c86fb00d2 0x34bc2b281450282 0x212c41f853f08c2 0x34a43f680251016)))) (q (q (q (w 0x1a626b8843099a 0x15941b8808b02ad 0x1fb40348c4f0f9a 0x2d14422802d1a52) (w 0x19a4405884f05b6 0x135c4218b7d002a 0xb6266828910a6 0x298c0668481046d)) (q (w 0x124c5bb85930f5a 0x1fb2034c80b088e 0x5421d8d1d1b12 0x19a41bd81951432) (w 0x33408387ac819b 0xaa20abc0691086 0x11c18789ff0586 0x12745434195802a))) (q (q (w 0x56a144c7ed1252 0xd6c05683ef0866 0x5f4208884f068e 0x40c50285cf0a6a) (w 0x55c00981950512 0x4e01680691086 0xb8c026808b0f99 0x1eb41ad8a010336)) (q (w 0x5ac4278015068e 0x140c3f680cd02ce 0x5f457d81071086 0x14ec0d787610a6a) (w 0x286400a404d8d36 0xb4026801280d3 0x14ac25588c68027 0x1b6434785fd162a)))))) (q (q (q (q (q (w 0x2ed2009c01310a6 0x36940a583c3051e 0x285c3f68929009b 0x21141e980f700d2) (w 0x4e009815510a6 0x1fb4494811d0099 0xeca026c0131086 0x14dc5e440ad8a6e)) (q (w 0x37c18381a4819b 0x202c054840b0462 0x231a06fc43309fa 0xb8c3e680df019a) (w 0x210c0268565109e 0x4e42a802d0026 0x156c48c8c6f0565 0x210a016c5290dbe))) (q (q (w 0x125c42281f1093e 0x21540098847005a 0x340a009c01f10a2 0x7c4421402d8c56) (w 0x37e1b98b30809b 0x25bc46384491325 0x53208ec4a5023a 0x12da08ec11d078e)) (q (w 0x17d452b85e70a0a 0x213c3378b671092 0x53600f88510026 0x22c2c9820d09e9) (w 0x212451c8c8b0f5a 0x289c6278bb10f9a 0x1a0c42786c1029a 0x536009811d0fda)))) (q (q (q (w 0x174c06d80bf09e9 0x49c05180e906e2 0x28e464587ad0116 0x313c5d887cd1092) (w 0x1fb40a68493144e 0x213c360880b023a 0x28e43d6411d8026 0xd41ba804a829b)) (q (w 0x127c34d8bc11892 0xd2025c11d108e 0x1a6c0a68af906fa 0x155201ac04b0cda) (w 0x138c24f878b0792 0x295c28284f30097 0x213c40580351092 0x47442380130d06))) (q (q (w 0x1d2c3c28844806b 0x114c00f8851006a 0xd601a885309fe 0x202c0bd844f0f59) (w 0x1f340818466823b 0x1274033808b0fda 0xd841d48847074a 0x2f0400a811d0922)) (q (w 0x10241de83c70706 0x2d842b181230826 0x16842fa83790cd6 0x210c00986c11016) (w 0x53600f8851006a 0x51c60181030029 0x22c3e68183189e 0x4c42786c100ce))))) (q (q (q (q (w 0x1fb46b580351086 0x47442383a9093a 0xf1c24884130812 0x13742cb8383077a) (w 0x19bc00986c11016 0xe3a08ec56306f2 0x21120aac4d711b6 0x18ca0abc843000e)) (q (w 0x134428415b8206 0x52026c4a7093e 0x46c00a41298252 0x59e2e886ac8237) (w 0x2b720b5c28b0029 0x236c1dd417b8c56 0x17bc59c8616832b 0xbec1408290834b))) (q (q (w 0x226a0d7c6831476 0x52106c8d900f6 0x168c176423185b2 0x8ae1158abc8513) (w 0x52145c8f90029 0xab400a42918556 0x4ae149812a8557 0x52156c6590029)) (q (w 0x47c00a410f821e 0xb0e16b8014823f 0x52143c2870029 0x6d400a41ab8356) (w 0x6de14981b6836b 0x5216bc9ff0029 0xa4c4a242d9971a 0xb9655b801485b7)))) (q (q (q (w 0x52162c2c50029 0xa4c16343079382 0x6161498184858f 0x392187c5670029) (w 0xa4c11f40e58526 0x1de03b8014847f 0x2f62108c2930421 0xa4c44e431d8526)) (q (w 0xd6e14986ee8657 0x521b3c2930961 0xaa400a41138226 0x236149808c8553) (w 0x52149c4e50029 0xebc00a430d861a 0xdc64e9845a802b 0x2262015c02b0052))) (q (q (w 0x34f21c1c8a10196 0x2a1c0e287bf021a 0xe862b18678871f 0x206c2b185ad030a) (w 0x31c2a88080875f 0x584119817902fa 0xcbc553873f04e6 0x61a040cd0505c2)) (q (w 0x22b440840c79102 0x4144c282a28467 0x21142d482128767 0x2a0404084b90a2a) (w 0xcbc3a6826104a2 0xc44455853b05d6 0x22bc05782cd001a 0xbe444a881d0e6e))))))) (q (q (q (q (q (q (w 0x20417d86ce8103 0x22bc3d486830766 0x1cdc38d86f9015e 0x207445587f70266) (w 0x4001800d0622 0x4d2040c895020a 0xffc25c85150e2a 0x11a099c2bf15b2)) (q (w 0x67c0f383c78b52 0x24c19a884504c2 0xac1d982f90dbe 0x1cb21e4c895020a) (w 0x58c5b7812b09ee 0x5f44e783f102be 0x2a0428284b90a2a 0x1d143d4824304a2))) (q (q (w 0x4cc09a87130e36 0xbe417d83c9015e 0x2074455853b0766 0xc012800d0622) (w 0x4dc44a81050002 0x134c5a040818102 0x4f403a815b0852 0x7940dc8dba8267)) (q (w 0x21cc455853b0266 0x179430886170ba2 0x4ce36f8895185e 0x1f5c054835907dd) (w 0x185c2e7841b083e 0x16b4163415b8c22 0x1864454863b0b9e 0xfdc2f48aab0d9a)))) (q (q (q (w 0x2dbc159815b0bca 0x170c130813307e2 0x21142d486690dbe 0x4ce00683110126) (w 0x324438881d11151 0x90c13f8623102a 0xcd417c82ef053e 0x207445585a90266)) (q (w 0x1b7c081808110e6 0x11c44a8093108a 0x365c33f83e08267 0x56e26984db0b92) (w 0x117422c843f1021 0x56e081815b13a2 0x173c1f780a90fad 0x84c690835904da))) (q (q (w 0x2bba163c6830b52 0xb1c42282cb163e 0x5f40b18b6f0862 0x17b41598a810a0a) (w 0x34188881d07e2 0x14ec0ad42b3808e 0xc4444a88731156 0xacc0238081001a)) (q (w 0x8a040c133015e 0xc4c19782bb0c62 0x8e2b1866d04e2 0x2046a3806d1055) (w 0xbe443988ab0206 0x207444a82ef0486 0x56e48f838e8267 0x67415142b38a76))))) (q (q (q (q (w 0xacc3fb81030266 0xbbc17c8b1f108a 0x4ca159c81d112a 0x40c4f186a11476) (w 0xb3416587f7108a 0xc4444a82f90566 0x2046a34133801a 0xa8c1dc819d00da)) (q (w 0x22540818873053e 0x136c35188168567 0x187409042c789a6 0x116422e84411b36) (w 0x77c5e286f08627 0x1d418982c70142 0x2046a386e100da 0x16a415982fb05fa))) (q (q (w 0xc4443988ab0a76 0x20644a8103001a 0x19fc19782610425 0x179c5d888db0972) (w 0x1a0c4aa88a90b46 0xb2c0498b1f015e 0x14ec0818081108a 0xc4444a88731156)) (q (w 0x56a040c133001a 0x2043fb8093859a 0x98457140818a76 0xadc2fa8291108a) (w 0xa541568307065e 0x2b0407980b1050e 0xb944548bb10a0a 0xc4440e8069015e)))) (q (q (q (w 0x11c04080b1001a 0x13ac27e80208103 0x4ce07f8b4e81e7 0x2cfc1758b391321) (w 0x2b646c18d210c22 0x56e34188db1502 0x22a2049c093114d 0x1e82109c383000a)) (q (w 0xd2a148c07f18aa 0x2acc30042b38856 0x26f40cf89aa858f 0x106c212874685cb) (w 0x111c24988fa860f 0x1bc466587868627 0x1d021a5c0ff0272 0x64c4594359801a))) (q (q (w 0x225a1c7c8a31182 0x3441088a704be 0x2bf4359425f871e 0x130c63286110c2e) (w 0xc0a1c7c04704be 0xd641c7868d12aa 0xa9a12fc6c104be 0xbd418142a7800a)) (q (w 0x24b217ac68d0596 0x148c33782cb0412 0xc442918cfa8413 0x116c1a6826286b3) (w 0x7940eb80750fca 0xedc402835b00c2 0xd64322843b1a3a 0x60417a820910a6)))))) (q (q (q (q (q (w 0x20dc33780e70a46 0x82622983111182 0x1bb2131c49d0f1d 0xb6c036845b0882) (w 0x1dd41aa82630ff2 0xf5c2ec87b30f6e 0x184430b8067033e 0x11c2d481e503c2)) (q (w 0x21dc453884701ce 0xcba131c2a7001a 0x19bc165843504ee 0x3441088a7050a) (w 0x97c10482a704c6 0x7fc123824b04a2 0x48c5b042098486 0x94636c876a848f))) (q (q (w 0x22c212fc9bd10fd 0x309c3df42639486 0x10540b58077036a 0xa2e156811b0516) (w 0x6a217ac61f0d4d 0x4c63c480170262 0x2c1a064c2650191 0x4c467f41a9885a)) (q (w 0xd663b488048263 0x1ec3fb81830fad 0x112400c435b86b2 0xdf41d240198896) (w 0xee631a8b70871f 0x23a42d6868314f5 0x14143d088f70756 0x7bc1e284f307aa)))) (q (q (q (w 0x127c470835d0cae 0x239c45f84e30566 0x45463343c5884e 0x6a603f81a8822b) (w 0x90420682910745 0xa4621680bf166a 0x11ac00d84850031 0x5c08a829101e6)) (q (w 0x1f8c470835d0cae 0x4c440183c50306 0xa462f38932822b 0xf26010816302f1) (w 0x60c3f180b9090a 0xf560988803078a 0xf8626584730611 0xf54216893b1669))) (q (q (w 0x238400b83e10172 0x200c1e281830fc6 0xcac07843d58262 0x584695857502da) (w 0x137c13d85e3060a 0x13fc2168b3504f2 0xf54079846309fa 0x1f8c1ae8657002e)) (q (w 0x4c440183c50306 0x132a08aca39022a 0x22c03f83059472 0x4c40a388028657) (w 0xf5603380f7022a 0x141429389e1117d 0x2384061818107c3 0x4541f088e08187))))) (q (q (q (q (w 0x14344f043e18fc6 0x1f8c08a88e111d2 0xee21f7cce51162 0x16e40bf8299082e) (w 0x195c3d0809b02be 0x26e1de813106ba 0x9b406980b30301 0x31b404d809110a2)) (q (w 0x7bc45f842507de 0x45447080c307c2 0xf5419587e300ce 0x264c27f89ac8137) (w 0x26c1cd839d08da 0xd7432b83bd07aa 0x21418e84148137 0xf41f687a102ea))) (q (q (w 0xe7c00c89a50ada 0x195c2368d09198a 0x26c07983b506ba 0xa9410889a48033) (w 0x23a2061c35d0cae 0x7bc47b85051762 0x176c47385dd117e 0xe7c46583670b9e)) (q (w 0x30c2d085ad073a 0x21402f835d0cae 0xcac3f188e10f42 0x3cc1da8127125e) (w 0x17e00c81290136 0x13ec1cf81850531 0xd7432b805f0042 0x49c3d080850252)))) (q (q (q (w 0x26c07983b50032 0x1e2c5c588be80bf 0x49c497805f0c82 0x3cc1da801901ee) (w 0x200c19587e30136 0x5c40e940198262 0x904183405f8eda 0x153428287e3017e)) (q (w 0x5c079854905c6 0x6408a81311006 0x26e26683c511c2 0x30e0ba8a1505dd) (w 0x30a094c05f08c1 0x132c0938d090c8a 0xb741f6837d076a 0x158c2d682990ada))) (q (q (w 0x641ae8657002e 0x222409440c38136 0x2384473811511aa 0xf1404d87851162) (w 0x3c409888511006 0xdac527847c82ff 0xbfa0c2c50b0bd2 0x26cc1de83e3070a)) (q (w 0x2fbc49342118b72 0xd7432b82cb0422 0x30c04d87850032 0x26e0bf87d302fe) (w 0x1e82013c0270629 0x26c27f83b50fa6 0x1cc0a340c3804a 0x3fc08a80c310a2)))))))) (q (q (q (q (q (q (q (w 0x30e098880301e2 0x1f8c2f3826d0c2d 0x106c21688cb10a2 0xe8c2d085ad0b72) (w 0xc4c1b988e9074e 0xd743c28493063e 0x45604d801911c2 0x6220bfc50d0521)) (q (w 0xd040c08021018a 0x295c6ad86810bb6 0xc5c474850d0bce 0x238432b84ff18da) (w 0x39446583c5002e 0x4c4401809b01e2 0x10e2062c1151162 0x214420382cb154e))) (q (q (w 0xa142d085a5074a 0xc841b482430b9a 0x186c30e868b08fa 0xf042f38a571a22) (w 0x2384458853b11d2 0x1bc43b38c6d0a0a 0xd7400b84e10ce6 0xf1406180191112)) (q (w 0x26c07880e51196 0x45445881311006 0x295a00cc0c50a0a 0x7c42840c38a26) (w 0x3961b1836e818b 0x179c3078d9d0842 0x173c10b41158b46 0x16c0068847022a)))) (q (q (q (w 0x22ec52b82b50d02 0x212c00f88510b46 0x16c0df4115907e 0x214c32881148313) (w 0xd44218bb1054e 0x49208ac013109e 0x49601a85ad023a 0x214c009859f16c1)) (q (w 0x181436241bf824a 0x7c442384d713a2 0x1a0c0df884502ae 0x4c427812510a6) (w 0xd442180cb10a2 0x45608a8849024b 0x280208ec5ad0239 0xdc20abc1031b56))) (q (q (w 0x15b42b7834d0336 0x301443f41bf8206 0x5f2108c5e7034a 0xfc462b8833068e) (w 0x19fc08a8505092e 0x135c26d84b3108e 0x11dc08a883f1096 0x1fb210bc0351086)) (q (w 0x1884073822f17e2 0x90601a88430b9a 0x1414148c66f096d 0x1d345c18847092e) (w 0x236c62f82eb0482 0x141441f884b0bce 0x274434186a9045a 0x212408a8217109e))))) (q (q (q (q (w 0x1dec1e74217823a 0x2da436387450c36 0x2ce4122887e85bb 0xb7417589c485ff) (w 0x183c11283f505fe 0x179c23b884b157a 0x135412089c4860f 0xbac284850f105a)) (q (w 0x1a0437286c7108e 0x173c11686bd0d76 0xbe442785e7060e 0x454282883f1096) (w 0x47442480351086 0x90610b88530ca2 0x191c3bd880d0649 0x1fb2183c7450e9e))) (q (q (w 0x210c073822f0d7e 0x28ac423422f806a 0x9bc20d84250627 0xc1c3a98abd0c1e) (w 0x141441f822f0e8a 0x11dc01a88430bce 0x8bc32343079096 0xc1c1d683f50c1e)) (q (w 0x172a117c5e70a0a 0x1162183c3f51836 0x1dc431084570062 0x179c29e8b850b76) (w 0x247420d83130063 0x20fc42585d5044e 0x210c2f3830708ee 0x10840184227806a)))) (q (q (q (w 0x183c20d8a2b108e 0x20fc4258307044e 0x179c01a884308ee 0x12ec10486c6844f) (w 0x2af41eb882d0062 0x8bc10882ff07ea 0x20fc42585e7044e 0x213c01a884308ee)) (q (w 0x47442481150482 0xc608e85f5042e 0xf2c08a85050f25 0xc4428866108ee) (w 0x4542828488823b 0x214433084770796 0x13e40f642178062 0xd842da864b1712))) (q (q (w 0x8dc01e8baa83db 0xd8437e81ed0ae6 0x113c2268bd70692 0xf2c2da811d042e) (w 0x202c01888510c96 0x4c23b81150a0a 0x211c28680128063 0xc4422811503e2)) (q (w 0xc606280351086 0xf6337844f091d 0x202c26482d70525 0x133442782e30f9a) (w 0x1de41e740c58062 0x212439785e71b22 0x18841a683af0342 0x66c11480370c3a)))))) (q (q (q (q (q (w 0x280422c845d0382 0xc426680c50206 0xd44218013109e 0xde3288845029a) (w 0x179c30e8cf101e9 0x127406f83cc818b 0x211401880370fda 0x14243108154806f)) (q (w 0x179c5d88d910b76 0x48c2e88b611092 0x214c281868313a2 0x212c422814d006e) (w 0x14ec01884cd107e 0x210c00986c1109e 0x4942b04037806a 0x4c42880370a1a))) (q (q (w 0x4e01a8843003e 0x1a0c0658a571091 0x192c02685b507ce 0x4c42381f110a2) (w 0x7e01a8843054e 0xc426681db054d 0x144c28882a70d06 0x1342da83e7003e)) (q (w 0x210c0f888510c96 0x213c0098847006a 0x13dc27388c6803f 0x123400988470062) (w 0x4c423801f108a 0x7e2f382388027 0x23200ac6930029 0x1f2418785b506ba)))) (q (q (q (w 0x13c403d849f11d2 0x1b9445a8005114a 0xb8400940318a3e 0x17c428983fc806b) (w 0x34cc00940378e32 0x1f1c5648d62809b 0x135c502408d9002 0x239c26b838281bf)) (q (w 0x22d207ac5790196 0x1f5a08ac8a5000a 0x4a002c7d5000a 0x17f41e6411d8356) (w 0x8c414541258346 0x5560fe8012829b 0x1de08f81b500ed 0x43c0b582ad0555))) (q (q (w 0x8c461384ca821f 0x1de03b8231021e 0x2282087c5a9000d 0x105403b411f8032) (w 0x5ae2d3800680ef 0x1da0d1c5a3000d 0x1b7446140778236 0x16dc009411b8dce)) (q (w 0x6d60fc80128357 0x344a0edc2eb16d1 0x8da0f6c5330a5a 0xdec2238c4d0092) (w 0x7e610486aa8093 0xc620fec4b90a29 0xa9c106421789fe 0x84e1268212841b))))) (q (q (q (q (w 0xc320f6c52303d9 0x169459b4227855a 0x8be60c84348453 0xeba025c0170095) (w 0x169406442318ca2 0x36605180d88193 0x7211cc24905fd 0x14bc179401d8bde)) (q (w 0xde1b580368483 0xaa08bc117054d 0x1a6c0fa402b8202 0x7d613b80128203) (w 0x4a124c2730025 0x16bc009427384f6 0x9ee2dc801284ef 0x4a145c2d30025))) (q (q (w 0xb0c00942938596 0x25e04b80128557 0x4a04cc0990025 0x1f400940898112) (w 0x216042801280fb 0x4a0e1c1c30025 0x72c00941cd839a 0x69e0d380128397)) (q (w 0x4a0d6c1ad0025 0x72400940918122 0x4e0fd80128393 0x6da0ebc1d903ad) (w 0x76413e41b783b2 0x15b411d81b683b3 0x72c2cd41b78ae6 0xa4c15b41fb8cda)))) (q (q (q (w 0x70c177423b8396 0x263415b832f04fb 0x195c2ba42ad8526 0xb2e08889108587) (w 0x3fc0a180290541 0xb5e31288fc85a7 0xb8622d83d906a9 0x2caa175c2730559)) (q (w 0x7541f484cb09be 0x10440c0810713da 0xf6c41a86f6820f 0x14f40d2895885e7) (w 0xbfe34184d90a1e 0xc1e0658a430ff5 0xb460d6836105a1 0xc360e582931301))) (q (q (w 0x75a187c5231129 0x72415b43138172 0xc6666282c2862b 0xc76402807b0fe9) (w 0x10241cb83a90995 0x2d842d685630246 0x50a091c3790cd6 0x164a18fc05500b2)) (q (w 0x339444b432189ea 0x71a192c0f70206 0x16720e3c57f0b06 0x32ba0e6c37d039a) (w 0x6b451a432b8392 0x19ea1a0c2770ac6 0x1f121a3c28b0356 0x198c041808f12ca))))))) (q (q (q (q (q (q (w 0x70c10f408385aa 0xd26492828d056e 0x57c0b080c10995 0x2dfa060c17d0302) (w 0x225a041c2d50106 0x20c45f80070262 0xd9e04c878e85ab 0x311416a43699236)) (q (w 0xb62041c083117e 0xd415b411d823a 0xb6645b82d58396 0xa3c3e281b30741) (w 0xadc0ea82710c62 0x19b415d8083116e 0x20e1668083116e 0xaf215dc28f1b49))) (q (q (w 0xcf41dd42bd85f6 0xcf632785d104d2 0x15a21b5c66919bd 0x20521b8c1cb04ee) (w 0xd1a004c00901f2 0xd1e32686630946 0x5ea1b9c50d09c1 0xd962ef81b306ca)) (q (w 0x5261c481490041 0x1002189c0bd0625 0x14d44a3437b8a52 0x20e04188a68707) (w 0x820f9c22503e5 0x28f21c4c4110ec6 0x2ec0104397896a 0x2ee20280e10152)))) (q (q (q (w 0x1a3c2fe83170661 0x25d449640e18db2 0x7d412482c48737 0x5c1558415065e) (w 0xb1600688048557 0x1ae2021c2930085 0xe7626884d90d46 0xd9a1cfc2b31455)) (q (w 0x33401043a38952 0x72451843a78ec6 0x26401a814b056e 0x72613d82d08297) (w 0xea626b8a091a69 0x1b34124825b0025 0x96e36c868f08a2 0xeb645b81a3114d))) (q (q (w 0x6240d3836b0f2d 0x161c2c285710372 0x48435289bd0b9e 0xd3430e8621087e) (w 0x117469a82fb05fa 0xcba090c4d70752 0x9f400941a784e6 0xa4c1398097034e)) (q (w 0x19a429a839a812f 0x21f455a41a78526 0x1a3c2fe84510662 0x48213ec6690db2) (w 0x132c18882d101ee 0x26415d832b04b6 0x1c3c1498669002e 0x22a44558047075a))))) (q (q (q (q (w 0x96e13d81a7000e 0x40c090827d0621 0x5c13d825b0fee 0x11c1d6870f0526) (w 0x69c00388a91156 0x5540fa83488243 0xaec19587c1035a 0x26614980170132)) (q (w 0x22a404c83f30a2d 0xeb409085a10b46 0x20204cc1a7008e 0x69c04c812183e2) (w 0x3f41c440998556 0x504550814681fb 0x34bc529802684b7 0x118412d80ff01f2))) (q (q (w 0x22540a587f50306 0x25c45187d5034e 0x21bc44d801701c2 0x19a404c8897008e) (w 0x10a013c27b0526 0x5c01380438cd2 0x20c3fc40278556 0x3860e5867c8133)) (q (w 0x52e186864303f5 0x25fc321825103ed 0x72c18688310b62 0x4a0d3c6d90526) (w 0x132c0fb809103ea 0xa3c2bb837d0bf2 0x52c2d8897f0c86 0x9dc14981cb061a)))) (q (q (q (w 0x37a009c027002e 0xb8c3eb414b8206 0x10e00b804283ef 0x7ee150882308b9) (w 0x132c01e83911a35 0xb92128c08b00fe 0x9f62e88621087e 0xfa205ec0bd03ad)) (q (w 0x10440c082df0626 0x14d400982ab8706 0x137c17c85c685a3 0x32e413f828d1896) (w 0xb9616680171b4a 0x1f5c1368425055d 0x16a46d282e50c7e 0x9f2172c6690026))) (q (q (w 0xaf469a883505fa 0x40c105814b1402 0xc4426b82e50fee 0x16a4387812505a2) (w 0x9f6009810f014a 0xaaa186c2cd0959 0x43c13e88a90a6a 0xeb213ec0470026)) (q (w 0x9f613e88bd05a2 0x9f400985210555 0xec412c81d685a3 0x9664a382df0302) (w 0x9f6168812104f9 0xedc2fb81070041 0x297c31e86450daa 0x5c29a837906fe)))))) (q (q (q (q (q (w 0xe22168c27d0cca 0xa92083c67d020e 0x2b401085630b5a 0x1a3c13e86650ec6) (w 0x229c26b82e4854b 0xa941888013021e 0x16b40fd42a585a2 0x52c69a85cf0c4a)) (q (w 0x40c092831109ae 0x9f445382a50fee 0x4841688013021e 0x2bfa090c04705a2) (w 0x8b441685d9174a 0x7ee48e8611083a 0x37c22e860d0465 0x34d421f85a909ae))) (q (q (w 0x44c15440df883a 0x484034422d882a 0x2e1c08382aa8243 0x4c09080170d82) (w 0x48407588a2820f 0x1414084829e81d7 0xabc351806b00e2 0x10945e681e50302)) (q (w 0x16a43ea8acd1962 0x22540098897113e 0x6e413f8137020e 0x369431f80ad195e) (w 0x1a72035c1210cd2 0xa340358cb912b6 0x3ac1668da504fe 0x95c211406b802e)))) (q (q (q (w 0x6342fe86d90c02 0x41c44a806b047e 0x2f40bc40718242 0x132c147815f1922) (w 0x8424283851732 0x2b63348241019a 0xbdc0f2827915cd 0x324450a81b905de)) (q (w 0x16a400b828f02be 0x2f60098121113e 0x164426f828d1921 0x10cc5c88b991626) (w 0xfac11a81e281d7 0x38c0b982f700ce 0x285413081b905de 0xa3c0af80bd1922))) (q (q (w 0x2a421980eb0996 0x16a400b87630042 0xe346458121113e 0x1f540098107015a) (w 0x1c445181290306 0x19c403587f5095e 0x225c44f886f1136 0x41c09088950026)) (q (w 0x228c36b806780d2 0x1b7c51440698242 0x1ae09087f500ce 0xa5c3ef86810431) (w 0x1a603386df00d2 0x1a434b82f916f5 0x19c36f8017052e 0x5ec1ca856e80d3))))) (q (q (q (q (w 0x106c2e7819b0ab6 0x1f5430b86111102 0x18ac31d80690bca 0x1b7c2948a6b185e) (w 0x227c03385a90cd2 0x1ae03580130242 0x1ac566852900d1 0x4e09080670026)) (q (w 0x132a033c17702d9 0x4a034c07d0112 0x6b40aa406b9b0e 0x1aa038c09104f6) (w 0x924117406b8a6a 0x76c4e2407d83ea 0xa7c56882a0815b 0x28c05380c0817b))) (q (q (w 0x26c45040a7802e 0xde453181228183 0x41e0af812a81d7 0x185a084c2eb06b1) (w 0x10bc452412184ce 0x2c245e488408247 0x4ae3f18a2d1376 0x1ce40518089029d)) (q (w 0x17bc1734089802e 0x5d41948022829f 0x8ba011c03b007e 0x38c13a8279065a) (w 0xee05185590046 0xa4c337807d0559 0xbec17e8748807f 0x2fc079840a80fb)))) (q (q (q (w 0x35e00b893b01ae 0x22840818b8b0255 0x200c01f8019117e 0xedc5b081d681c7) (w 0xa3405f80b90c06 0xcd426f893b04ea 0x1ba410582f9002e 0x2e2c3f180e311ce)) (q (w 0x6445f88a10206 0x3f205fc803007e 0xaac12883790b5a 0x2e2c3f180bf0a6a) (w 0x200c00c88a10206 0x132a05fc03f117e 0x28e45bb8b970642 0x38e24984470cde))) (q (q (w 0x87a07ec0910391 0x5c4ed412b802e 0x5b600b82ee82ab 0x137a0bbc0170509) (w 0x5c11b4179802e 0x63600b869c82f7 0x1c1a0d6c0170dfd 0x5c4e741b9802e)) (q (w 0x76e00b8aae8393 0xf7a10cc0171261 0x5c102421f802e 0x8ce00b8b9a840b) (w 0x174a11ac0170815 0x5c49d4237802e 0x12600b80488483 0x69a04bc017012d))))))))) (q (q (q (q (q (q (q (q (w 0x148c1854017802e 0xc3405f81a7892e 0x6ec11c81e4817f 0x2fe0f580be84af) (w 0x7ae2f38cf10521 0x62a12fc9af04bd 0x64277418b8832 0x9d605f826791ce)) (q (w 0x72213ec68306ed 0x5b4197827f83ea 0xa4c2828ac10526 0xa464748bb1050b) (w 0x10f446a828513cd 0x22c434d809b1142 0x144c5404285817e 0x136c14282a58bda))) (q (q (w 0x2fc458809b1142 0xa4447088e90d36 0x47a142c8e104ea 0xa1613a828509a6) (w 0x92454780710a49 0x9dc2b184c51226 0xf42038c66d0396 0x9f410381ff04ca)) (q (w 0x67c37842918b4a 0x1a8c14f82a30506 0x1e1c081821d0522 0x30c148c4db09a6) (w 0x2354444809b1142 0x1a0c34d80bf1162 0xaa647088cb11d2 0x8c1f483750749)))) (q (q (q (w 0xd8405585590076 0x57c0b187a10566 0x19b40c081c902fa 0x8e2b185ad098a) (w 0x244a01dc1610255 0x19b42b185ad0046 0x193c14086268047 0x1414011824304fa)) (q (w 0x23a434184cd11c2 0x22fc05f88b1087a 0x134c3c3818f01ea 0x228426d888911aa) (w 0x279c2bc869b0136 0x22c421e857911aa 0x228426984db017e 0x22c4152869b0136))) (q (q (w 0xaa447088e9017e 0x8e4018275050a 0x20aa04dc69b0135 0x272c45040ab843a) (w 0x2fc45888030136 0x9d2011c2750046 0x14c4488409b8136 0x11d207ac511057e)) (q (w 0x285c06041618c56 0x30605f88b111ce 0x63e01186df0801 0x1b7c26084310291) (w 0x40c21e8b170046 0x2fc458818f1142 0x30445f85291006 0x232c11f80231006))))) (q (q (q (q (w 0xc22060c0bf1162 0xd940db41499916 0xaca0aac62b02aa 0x30bc0cc8cc10b8a) (w 0x135c45f86df0a52 0x1334133809b1142 0x8c05f80c10af2 0x26c450843d157e)) (q (w 0xcba011c0bf1162 0x60c529409b82da 0x63e0a883048183 0xcdc199824902d9) (w 0x7260fa812a8333 0x99e48089f702d9 0x278c08285c91415 0x59c285850709ae))) (q (q (w 0x2fc45888e111aa 0x22c408f88f109ae 0x242c6414105817e 0x41413a411f9142) (w 0x23c69b87a0820b 0x196a047c15318b2 0x8a0a9c279065a 0x1ba41334167859a)) (q (w 0x47e26b811e84cf 0x23a413a86830d52 0x23a13cc1670046 0x239c15384ef1216) (w 0x1e6422c408f9162 0x47c1e184cb009e 0x64450843d0046 0x23c15d80bf1162)))) (q (q (q (w 0x59c0828023017e 0x27b40c6408f84f2 0xcbc124827e820b 0x47e01182f9122a) (w 0xe9c05381531125 0x2ff2053c105012a 0xaec12c82b70786 0x1434474811f059a)) (q (w 0x8c05f88b10a0a 0x14ec1334105811e 0x9d434d8023023f 0x645ff88a082a7) (w 0x23842128275020a 0x36c65480668033 0x151c0548433090a 0x643f18095014e))) (q (q (w 0x23c17c802302a6 0x19e36f837a8033 0x6445f86990045 0x8e52188068033) (w 0xa2c1a384031145 0x1fd2047c6630356 0x104c16340959486 0x18ac3188aab052e)) (q (w 0x32c4ce80a78cee 0x98c3fb40db8cc6 0x54e28c8018820b 0x820b3cba11165) (w 0x23a0d4c62d0352 0x2fc00c8167054e 0x128c1678a78811f 0xb3c17642598032)))))) (q (q (q (q (q (w 0x32c10985a50a1a 0x2db45bc821684c7 0x1b8c13181150cba 0x96445188970c92) (w 0x640b382a7011e 0x82047c047017e 0x19d400c4167885a 0x7d4117408f811e)) (q (w 0x132a04dcac10136 0x36210bca39062a 0x1a6139808900d2 0x85a044c089042d) (w 0x132a034ca3900d2 0x6e2048c091010a 0x4bc37840d98dba 0x1a9438180870266))) (q (q (w 0x14fc23487490c9e 0x230a043c5070252 0x7da097c8a507e6 0x23c0d584d7012e) (w 0x6405f8259112a 0x198c32a818c812f 0x2e2c10587d705f2 0x225408182cf012e)) (q (w 0x23c00c80bf114e 0x19cc1a9409784b2 0x22620dcc4d90a7e 0x16d406d41f799e6) (w 0x32c16781f7114a 0x964047801907e6 0x141404d40db812e 0x22dc5d886630516)))) (q (q (q (w 0x46c053409b8196 0xa2c331809b1186 0x116204dc0cb0356 0x10f434180c30522) (w 0x29c08d84be814f 0x22e444b82db0136 0x25c06d88b710ee 0x23c00c80cb026e)) (q (w 0x141406c409784b2 0x6b43e384250a8a 0x135c52186dd059e 0x96404a8cf30046) (w 0xc1c04780bf020a 0x2fc04b80990032 0x71a00cc153008e 0x89444340238a0a))) (q (q (w 0x17b428786c4811f 0x25e32280d0812b 0x26613281dd0d55 0x1f6c034c29300d1) (w 0x29e12688cc8137 0x2fe15e82b108d1 0x11b42358097081d 0x103c31880d0812f)) (q (w 0x22ca04bc46d012e 0x1cec15140c398da 0x1c3c43740cb83e6 0x88c11582a281a3) (w 0x3445140d98032 0x16140c4858681b7 0xa7c3118281020b 0x34459411b815a))))) (q (q (q (q (w 0x36604780d8826f 0x54e17e8a031475 0x3620d5c0ad1055 0x295437840d98bce) (w 0x9240e441c78e7a 0xa4c15c832f051a 0x4443ae89108393 0xa7a0eec2bd18be)) (q (w 0x1ac45441f385ea 0x1ac45941f7919e 0x72c49b420b91d6 0x6423b80a7044b) (w 0x92601f88a88457 0x1a0c59c800f03c9 0x170467a88b8801f 0x1adc3ce8468849b))) (q (q (w 0x229c03588c284b3 0x1e942f881fc84c7 0x24443a68ad9057e 0x22ac03588dc83fb) (w 0x21cc035889084eb 0x9f63a088c084f3 0x3ee17e80fb03e5 0x1c4213fc2231389)) (q (w 0xa16415829f0c46 0x1862145c13505a5 0x1440a3429195d2 0x4dc45342978282) (w 0xaa606d8896826f 0x4d2090c4250241 0xc0414f42ab8006 0x25f43c1861f0ebe)))) (q (q (q (w 0x81e10385530d56 0x1c040a3829700f1 0x230a03ccb850a82 0x82c09b806b0062) (w 0xa2e001828a8063 0xab61a083b50995 0xabe457806b11c9 0x21cc3878b6710dd)) (q (w 0x187c05e42b190f6 0x1c614980708573 0xaee2b184c50559 0x192163ca330995) (w 0x2441be81cd04ba 0x13cc51c818f17da 0x8ac13e849f0396 0x29c13b83110d82))) (q (q (w 0x3ca032c01908ee 0x9dc2b182bb1826 0x40c4138898839b 0x66c619422b81ee) (w 0xaee360807084bb 0x8fc15d80171169 0x5e00c803f014e 0xc4403281cd11d5)) (q (w 0xfc05380171166 0x14cc5e440178032 0x8d4587825080cb 0x10cc054823702e6) (w 0x26ec03283cd0042 0x22dc5c587db062e 0x361158017001a 0x6020b3c43302cd))))))) (q (q (q (q (q (q (w 0x2d8412384170a66 0xaee00c806b0457 0x133c18080950e55 0x3615d800c859f) (w 0x197c039806d08c9 0x9ac2d481e703c2 0x7fe0ce81ff0032 0x3600682bb1199)) (q (w 0x60c136842501a9 0x13fc0a440d580ea 0x22545c587d7062e 0x5d404e80d48577) (w 0x13fc04ec1490fae 0x225415d80f7062e 0x29c11f8047026e 0x35600b800d0032))) (q (q (w 0x132c357828f0431 0xe840df8a1b043e 0x66c2b186510b5a 0xb3a0a4cc8b062e) (w 0xa8c30f828107b2 0x40c1508a011422 0x13346a68230837f 0x1f5c0df819b0292)) (q (w 0x7fc06a81031716 0x21cc00b8137008e 0x34053823f1156 0x49445a40d58032) (w 0x3405380d5047e 0x3cc11b40d58032 0x22c074834f02ce 0x28e420784cb0146)))) (q (q (q (w 0x313c3f280a39916 0x29c28688e30622 0x35400c800d1166 0x8410183e481d3) (w 0x7541ab82df0293 0x127c0c78bed012e 0x9f4053831109e6 0x6400688b301d2)) (q (w 0x142c406409781aa 0x313c1718bcd00be 0x22343f283591596 0x16a400680d51166) (w 0x29c05180170032 0x6400680d50622 0x9f200bc0d511c6 0x22cc188801700ce))) (q (q (w 0x25c4758019001a 0x36408d400d81aa 0x5e2f380190b46 0xd8c3ae831f06dd) (w 0x844210841d040e 0x642d180d9002e 0x30c45a405f814a 0x984016894e812f)) (q (w 0xd6c197835f084a 0xc5c04482170fae 0x168c02f80f709fe 0x194c4398019008e) (w 0x25c01f800d0526 0x17c023402d807e 0x4c44a81150206 0x6401f8873005a))))) (q (q (q (q (w 0xa4c144402d801a 0x4c08a850d008e 0x34016847700f6 0x31ac1e4402d8032) (w 0x121403f80b901ae 0x9b46ae405f8612 0x13fc18b805f0fae 0x1b0c45a80470bce)) (q (w 0x64006807b024a 0x2c4c0834089805a 0x2a40ba823502e6 0x59c03283cd0042) (w 0x3572032c9bb062e 0x179c03287d5159a 0x64006802d0112 0x77c0fd829e812f))) (q (q (w 0x7c59081470c46 0x40c2f380190b4e 0x10840fd401f833e 0x169c05682650422) (w 0x14fc52b40a98bce 0x2a414f81c10c3e 0x6fc0cf801f803e 0x25c054c10301b2)) (q (w 0x29400c80d10b4e 0x34016808908ee 0x2a444a4097808e 0x2a600c80d10b4e) (w 0xd2c52b81bb0571 0x6140b28d110ce6 0x14341b9858102fe 0x6406885a70152)))) (q (q (q (w 0x83405240a98bce 0x2e2c03287e68187 0x4c04b88a50206 0x25e00c802d0112) (w 0x25c08a80a9008d 0xb404480130186 0x452016c00d0032 0x12424340898026)) (q (w 0x126626849303da 0x40c16b831b1425 0x2a62d18046812f 0x3b417040d58032) (w 0x1cd4376877505e6 0xac08180970e5e 0x40c0a08147052e 0x2ea41eb870c812f))) (q (q (w 0x84456b86cb0c36 0x5c11c820903f2 0x11dc00c80470bce 0x124154810301aa) (w 0x36a06ac477014a 0x95409b81f100f6 0x35438782a881b7 0x12600c80db0092)) (q (w 0x24443ba801105b9 0x21fc0fc40118e9a 0x95c0d540d58376 0x3642f3800100e6) (w 0x365a074c0190b4e 0x6406180ad0022 0x179c2d380d48023 0x2b435f801081ab)))))) (q (q (q (q (q (w 0x179c06c80e901aa 0x169c0618103008e 0x11dc02486c30552 0x9fa008c01901b6) (w 0xecc12b81e70502 0x169c039819f0266 0x6c2061c0190206 0x169c2f981bb0412)) (q (w 0x169c3bf801081ab 0x11dc01880190092 0x2292008c01901b6 0xc603588c30326) (w 0x46006802d0021 0xb600880e31145 0x1a2c2e680d90311 0x2f5415a895d0696))) (q (q (w 0x5fc0c2816514ae 0x15e402383030b02 0x19cc1b988d9111a 0xb445980190a1a) (w 0x2f2024c00d0022 0x3a406c81bb1ac2 0x169c286858117aa 0x223446c88e30032)) (q (w 0x6140b2834a817b 0x1434339837302fe 0x1242d380bd11c6 0x2364446802d1166) (w 0xb600c800d0022 0x114c1888109012d 0x126008888d005a 0x40c06c801f037d)))) (q (q (q (w 0x6408b80c30b4e 0x12444688d911c6 0x7e008800d005a 0x544016c293042d) (w 0x6aa05ec8c10093 0x522061c5e701b2 0x30c07b80dd02c2 0x179c59384f317da)) (q (w 0x35424f88d9008e 0x2f444685790606 0x6446081931166 0x4400f800d1146) (w 0x8243d386ca817b 0x31400b84590472 0x19bc02385a30bce 0x125c08188d9111a))) (q (q (w 0x6446084530622 0x1b41428142802f 0x179c06c80c3015a 0x642d38103008e) (w 0x5c06a888d11b2 0x3400c801f017a 0x49c07e40178022 0x4c056c02d003f)) (q (w 0x4400c801711d6 0x30e03388c0817b 0x31602f80cd01e5 0x2364446882b05f2) (w 0x11f2066c0190026 0x1cc2c186f11a4a 0x784210808f0c4a 0x197c15182a103ce))))) (q (q (q (q (w 0x3340ce82230196 0x15e418188d9111a 0x645c587e5043a 0xd740cd82c2811f) (w 0x18442af81e10b9e 0x6ec2f5822904ca 0x4c1818047011e 0x34a047c0190af2)) (q (w 0x1d40c1826d084a 0x132c03f80ba8197 0x59c0bc807f9626 0x2dc17480cb0fca) (w 0xcec37b870b0e9a 0x3e407f88d9111a 0x66c04581e8816f 0x5c42b584cb06b2))) (q (q (w 0x22e2bc8303009e 0x1e1c2a683dd0c31 0x4fc09d833915d2 0x2dc0ce826b03ce) (w 0x1bc40e988d9030a 0x2de44680ff01f2 0x99412981210169 0x61405b81bb0bd6)) (q (w 0x1c2c3b28323008e 0x159451c808b0676 0x4c181888d011e 0x3405e88eb0af2) (w 0x4400c80170416 0x5c47580130186 0x662006c0190022 0x4633886e90526)))) (q (q (q (w 0x64360853b0d36 0xbfc4e84017801a 0x2b6415f897d003a 0x5044b482aa8117) (w 0x15045c28079052e 0x69446d8a810242 0x1a0c04589110bde 0x1e60528111057a)) (q (w 0x62047c03f1129 0xaf416540118022 0x2de0e68012816b 0x5c0fb80e1116a) (w 0x3040e940bb8032 0x60c2308d2f04b6 0xb401280470136 0xfcc462887b1132))) (q (q (w 0x11414981b48137 0x72c51c8091039a 0x2ec04d827707e6 0x2292022c00d002e) (w 0xfcc02280918026 0x5e00c80170176 0x1e2022c27b1869 0x11c00c85a31636)) (q (w 0x51203cc00d002e 0x1d742a0805900aa 0x68413489110422 0x2e0c5c287350de2) (w 0x295c51d8b1b11b6 0x642d185e718be 0x3fc07c80470d06 0x3400b80a500f2)))))))) (q (q (q (q (q (q (w 0x166081808e80ab 0x22d4009801f042d 0x154149869b007e 0x265a00fc019001a) (w 0x1bc41dd807d09a2 0x88405a80ff03a6 0x1e442868673057e 0xdcc60a8d91049a)) (q (w 0x24f202ac53b0d06 0x11ec2c38549048a 0x188c3a78ca50bd6 0xa415182a105fa) (w 0x51c14b87431a5e 0xaf42d184610282 0x13642fd40298032 0x12f4339815880f3))) (q (q (w 0x1f628384430d0a 0x1e403e864f0521 0x1bd4390875104de 0xa7a04dc74f0e9a) (w 0x150c1ce8c051a32 0x17ac00c82bd0b46 0x50c0778d0a8177 0x161c23d862305a6)) (q (w 0x15041c08c050b16 0x168c2f58b270306 0x9401640bd8032 0x57405e86730de2) (w 0x2443ab87870e3e 0x17ac593818507e6 0x112012c0190b46 0x27c1a880390336)))) (q (q (q (w 0x1bc42e787050ee6 0x4f4352871f0e3a 0xce4342807d0ce6 0x15404880250a0e) (w 0x2ec2f58b2707e6 0x61415e81830136 0x9600c80290b46 0x942e884210c1d)) (q (w 0x168c0c2809b0bd6 0xa40c18019057a 0x54c0068017003e 0x18840294025801a) (w 0x74c469814506da 0x642d184611a5e 0x120a014c0f901fe 0xe619c853f0372))) (q (q (w 0x29440e985bd06a5 0x3e407f85a3164e 0x6401481390672 0x193c17e86ac80a7) (w 0x11a402985eb0136 0x60c09c83390072 0x3401280ff0052 0x5c00f85a3030a)) (q (w 0x8c2c440258032 0xd0c4488c770b0a 0x642d18025067e 0x3400b801f00aa) (w 0x7d401d4023808e 0xb419781c30082 0x133417c86690392 0x2cb459288dd0526))))) (q (q (q (q (w 0x154048869b0046 0x5c00f801907e6 0x2d9c12e4017801a 0x92432f808f04ee) (w 0x1f5a00fc2b115ea 0x9240478b6700d2 0x14404b801f00de 0x7e1588141028e)) (q (w 0x24445380671169 0xefc11940238062 0x125c1bc8523004b 0x4c46188b5148a) (w 0x7dc13b802308a6 0x1a6c02480108053 0x5c00c80290d82 0xbc0ab4011801a))) (q (q (w 0x145438c8615019e 0x61c540824f0972 0x1ca459c85ef0d56 0x25a439887450f52) (w 0x50c09a87130e36 0x1a0c00180010056 0x132000c2bd01f6 0x2d41f882430c06)) (q (w 0x136c56c8a810cfe 0x3ec36084d3029e 0xac400c8029057a 0x17443c640038492) (w 0xc4e88a0108ba 0x3ec008808f0002 0x6400b8029001a 0x2262000c047003e)))) (q (q (q (w 0x225a001c8a90326 0x4645b88a716ce 0xde424b830f0049 0x225200fc193148a) (w 0xc13b801f18b6 0x3dc08180170022 0xa2c0d040018002 0x1e0415087310e36)) (q (w 0x17341b786230ef6 0x77405a83f9063e 0x642d18c5f01f6 0x4c01f88b48007) (w 0x64001802308a6 0x64c1924003808e 0x4402488a68023 0x3400b800300b2))) (q (q (w 0x1c445b40018002 0x11411d88988007 0xa8c6c185cf0336 0x72c33681c88023) (w 0x4402482f91132 0x1b04001801903e2 0x22dc05b88c28023 0x124048401f8032)) (q (w 0x64008801f03e2 0xe36080028023 0xc62d80711131 0x4408180f70d82) (w 0xe00680170002 0xc0488c5b003d 0x4408180f70032 0xe00680170002)))))) (q (q (q (q (w 0x11ec31182d305e1 0x74c3a781dd0b9a 0x1e1c1dd81af0e66 0x28ec3bf88db164e) (w 0x317c0b285e71762 0x6401b86830b46 0x1a6c0564011808e 0x440d18091003f)) (q (w 0x400180470032 0x168c4624001801a 0xe7c20d8a4511e6 0x40c50284cd1456) (w 0x22ac0c9889b008e 0x12a001c5bf0032 0x2cb45ad84cd0a0a 0x226c03388dd0023))) (q (q (w 0x445c800303e2 0x600b800d0032 0x2392001c1d30329 0x640f8809100ce) (w 0x295c2d688a8802f 0x7bc00d85050756 0x138c32b82b309e6 0x127c341804706ba)) (q (w 0x172a012c193001a 0x7f446d870d04ca 0x1c3c34185e71762 0x16a405282bd01f6) (w 0x69c04040298032 0x162a012c019004a 0x22a403688db01ca 0x28c00785ef0496)))) (q (q (w 0x25404587d71222 0x1a0c43988a71716 0x16a415e80fb014a 0x17fa015c019008e) (w 0xdbc14180ed03ba 0x15043be86f10282 0x2a0446d8509170a 0x17bc0d2807300da)) (w 0x2940458911001e 0x2542d482bd01f6 0x16c0190d06 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,83566440808473),(1,11419342040930698299877086232065697254308841693190),(2,1139528367697166352),(3,66527433515093),(4,2150098844208105591415719946510340),(5,548888),(6,83571205644313),(7,4686036001853406519304),(8,1013427022670569579),(9,17114497145),(10,16980074548),(11,1013379192907817013),(12,983093),(13,9003002018649833783409),(14,314474553079813667132507963450),(15,14295212072),(16,14631420108),(17,567520079945318484),(18,8301719450137418702873),(19,1148544363044741160),(20,21104030014091578201664167769801039892),(21,37222724845033670641195441118100267028),(22,21104030014089764443909774766309056532),(25,71334962244958914821398578),(26,12416393256),(28,20771337624602265566587144133400510468),(30,122060220711059),(31,1761320),(33,17114603560),(35,112),(38,15973802024),(41,170159961037237224491823232519542745014293),(46,972891881876021383),(47,990909028627521649),(49,8301998720047989596184),(50,9335020891775352053813),(51,17114603733),(53,17114521721),(59,1253428),(60,123315045764145496264917058),(61,139102516093015),(62,698235964667900163703804739609),(63,981899079788413073),(64,1013427578130604118),(65,123159664861280),(66,9195020328),(67,766332336755203908679526040898670439923364960672009101330),(68,1139528367697019001),(69,21104030014092485191226313072179626028),(70,45944494303102277114994712),(72,116556689252436),(73,117658012614742),(74,572024230469443663),(76,38387896287282397079478280),(78,314457465145794299889830301776409555968025),(80,14610330271413866733609),(82,876630),(83,1035945570361876582),(84,8121032807),(85,17614035677211874039828804271960432660),(87,9371959417022582866041),(88,1515572),(90,38388006936199102359519252),(93,170159960895238071322096002404987577835540),(95,7969952814323684827189),(98,1148535015585489009),(99,713087618620138287054299865113),(100,508963388110790697),(101,4169401032363879833614),(104,14227628085),(107,14295638161),(110,123709353992340),(111,309521583996789467814209855508),(113,1761493),(115,1761332),(117,139653480644823),(120,1744948),(122,38388006936214497804107820),(125,68723033874452),(128,1067474067898998906),(130,2231327531125884027896671372673064),(133,16980090932),(135,544997683157966889),(137,10000318516),(140,990895282383364229),(142,101165002293288),(143,1144052860461457505),(145,9372081013107238641757),(148,20771479608897131142536899933054959641),(149,12483674284),(151,76775054641706370546966553),(152,1745049),(153,238718270792998917),(155,117656066457686),(165,4612172460519162552345),(166,117658012532788),(170,5172635964956933608320044716433449),(173,314474553079809162984198832194),(178,572019281995980887),(179,14631444625),(180,549493036447866899),(181,544992185599828009),(182,1548462),(183,16778748082),(184,391835709717291015),(187,16980091054),(188,12483698833),(189,119861197504711),(194,4169432591650964299855),(197,172880392060979260476567370917728229728277),(198,103366576767121),(200,140203303690415),(203,9298258019017209553092),(209,544997684231725141),(210,4686022496006152257583),(211,1843415),(212,76472528043444021796937863),(214,17181376657),(219,73753035303663857673084969),(225,11745419304),(226,123707407409287),(227,8052374135007928126508332841238534),(230,140203236433960),(235,1035923583015108649),(236,797232803100098601),(237,14899576977),(245,65289926931165901010829415),(248,123703179010133),(249,563009331076177940),(251,1035897191648772182),(256,27381252195),(258,127006210728081),(263,1806001728584532012),(265,1139537163924963430),(269,9372081034555299676359),(270,391835709247488007),(274,8560329651540653170728),(275,101167016550452),(276,508963389318750249),(277,17047544023),(278,101164063268916),(279,135252279673004),(286,10323037394719604420295150453715546521963369480196),(288,11879456910),(291,139653480636622),(294,1008876143908839511),(296,122060220276873),(300,2535563672762327766641307019599925),(303,11236553973382038791632477689626639633586535415812),(305,1008875593884500054),(307,1144052860462039193),(308,68723436593188),(312,15503655084),(313,11879456808),(314,69277353599062),(315,15638257704),(316,69277353427011),(317,1908776),(323,1466420),(324,6788973842805828673630),(329,1515560),(330,1892404),(332,9298258019017209512132),(338,572025879736803407),(339,8322211925),(340,116556554829908),(342,1040452474496925736),(343,69277353640022),(345,15101280465),(347,1507494),(350,68723436593172),(354,123705259687960),(355,75566940623001156706156676),(356,3837242549296160636935),(362,15503401000),(364,1008890436016406568),(374,6788973838407178182750),(390,1761433),(392,138552828133500),(394,12349136936),(396,8707854111820072910996),(398,5608368711287790272536),(403,1143994579432841342),(412,53332421566486),(414,1393950400650893811371717242802259910490996742),(416,127007888285736),(418,563003285842878544),(426,178125984538628),(435,14496768040),(436,84119082663976),(440,15503769640),(451,119858579775621),(453,563017030140862524),(455,8560329696077518274695),(457,252569087675446006927650267140),(459,53882311630898),(460,2039860),(465,15100747816),(472,14899536007),(474,14765695123),(477,15053020595190753755202),(483,8121032745),(489,53332153114644),(522,1548340),(564,68725651234869),(575,212951378865835038518750003204),(581,40878466961410816907434943013626126344),(610,127558852821127),(613,9798992004),(625,15101288661),(651,1035911485299957784),(664,69827377741871),(679,4169432557562143907857),(686,990909028022788132),(690,17114554581),(696,129757942939812),(701,562979093835259945),(716,74357719596927398881656873),(742,468430992672546863),(790,1139531116745236676),(807,309519165997544756919495245870),(815,29139474259987),(825,51682885181459),(830,15503909030),(835,972891881875234825),(853,572024230469156911),(859,68726724976693),(885,76775054650741063498735752),(888,1787965337157812228),(890,1751958533056086060),(891,1823994134176776196),(893,1842008532686258180),(913,3350811),(915,15503892517),(932,1783483730447679532),(934,1819512527466643500),(935,1842030525603495980),(942,468430990793498671),(963,14610298737421724516418),(965,123709823819986),(968,572025878663061551),(991,963850593599782998),(1087,554003234286264358),(1088,4169432557562009690129),(1131,4612194982365254754352),(1133,4612235519711716900941),(1144,51682885672982),(1151,51682885394454),(1160,477416199010238508),(1165,119307280056404),(1179,8560329672983143260247),(1185,563000534983155748),(1190,77682819061747089103626436),(1200,144296839149656700434263349706304727998468),(1227,69827377725500),(1239,2150190453584585897409895756611588),(1246,279808000370424893023302664236),(1256,69827377856604),(1258,17181311037),(1259,572010485164728400),(1263,382845004546236437),(1265,563000534983155732),(1269,32040297616812779986280454),(1271,572010484829167686),(1272,436871705521209361),(1280,414377898519330841),(1304,84122639843412),(1308,1745043),(1309,563017031214342189),(1316,8560262142083107954821),(1323,572024230469492830),(1328,1108004270018969747),(1344,69827377872990),(1357,1035944471051493460),(1376,14899675311),(1380,684626311486185496),(1388,69827377872958),(1396,123314603042287727034376258),(1398,62129588469808),(1413,3837206520499544596516),(1421,572019282063188035),(1425,62129588469840),(1430,8389484636),(1445,382828510462550021),(1456,15973802199),(1477,436871705521192977),(1496,572025879736934494),(1510,4169450606599229276177),(1527,1859768),(1539,123709823819924),(1572,15503892644),(1574,139102651064525),(1578,7969952820925654245509),(1583,572025879736934462),(1594,1139538264241610925),(1595,6308945987),(1596,123153825849411),(1628,101165338624145),(1634,1022438075987951764),(1650,14430150804),(1657,4686036006804967399511),(1658,572025879535558743),(1674,262470492037476332790507159556),(1686,262472305868950137102397882384),(1692,572025878663061566),(1694,14496768148),(1712,2150190453584401461496005454520324),(1714,2576128492272046993798198600974340),(1717,1044949476047913093),(1729,69827377856572),(1731,14899929301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613086 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x22a015c0e30055 0x173c18c402f9222 0x9a435b84cd0336 0x236c6b2403188d2) (w 0x3c2f7806d1502 0x229c1ae8031005e 0x28ec2d480a510e6 0x11c67286830032)) (q (w 0xac07b80ff01f2 0xa411588b6801f 0x229c44b8103008e 0xe1a014c00f0d82) (w 0x32c0f287d504c2 0x13c03681bd0996 0x1bc40af81630166 0x14243c3817d0302))) (q (q (w 0x2a6c5d888db0a0a 0x3e444a822b1132 0x254016810301fe 0x29401480470b52) (w 0x3c06886830d82 0x64012800d0002 0x1bdc03981c6801f 0x1d2462f820102d2)) (q (w 0x16a405a874d0e9e 0x1a0c51d821d057a 0x236c69640258032 0x17bc0d2851300ea) (w 0x3d401285310132 0x6451d85a9057a 0x2c2c35540258d06 0x2744327829b04ca)))) (q (q (q (w 0x133407a83f1132e 0x138c60380310042 0x9407b80dd06ba 0x1a0c02385a91476) (w 0x6da010c53b0032 0x31242b185ad1492 0x16a458d887b0053 0x138c32b88850566)) (q (w 0x8424f801906ba 0x9b424540118022 0x19b42b185ad030e 0x2a6c00e806d02e2) (w 0x1d2456c87250de2 0x14ec07a89110dea 0x762d481f11136 0x17440b2818b072d))) (q (q (w 0xa0423486b704b2 0x6415281f10a76 0x1b446d8d148043 0x3d400e80990bde) (w 0x9407f80f90042 0x7c444d80d10a76 0xa943418a3b0b52 0x4600c8011008e)) (q (w 0x360c0b8829b018d 0x1d2432787250de2 0x1a0c51d85a90dea 0x3e407f8019054a) (w 0x17bc0368002803b 0xe07a801d0132 0x340008011001d 0xd7401880028023))))) (q (q (q (q (w 0xa943418a3b0b52 0x93407b810f112e 0x934012801918f2 0xb22001cc79008e) (w 0xce4241833d0c12 0x19cc09c813f0d6e 0x143469c80b5005e 0xc094879119ea)) (q (w 0x1a0c51d85a9049a 0x6463c8047054a 0x4006800f0022 0x4c0d380ae8007) (w 0x14ec001802308a6 0xabc00c400f8032 0x312411e81f68023 0x174426886230506))) (q (q (w 0x278c14f819b033e 0xa8c07d82bd03e6 0x642d4827904ea 0x6440b6809c803b) (w 0xca010cce50b5a 0x21fc2c381010c46 0x840fb89af137a 0x133426c84d1198a)) (q (w 0xd742d4827904ea 0x8600c8ce5116a 0x66c624825f03ed 0x1ab44a186850ba2) (w 0x9e413a80210d52 0x3dc01880f901fe 0x641ae85a9003a 0x15ec30f8a3a803b)))) (q (q (q (w 0x1f5a00ec01d0043 0x8e07188b5018a 0x8a012c2f91716 0xbe4012829b1102) (w 0x6400885a9003a 0x1bd406481f6803b 0x15c406f876f0b5a 0x66c0cf834d06aa)) (q (w 0x11a422e85cf0ba2 0x48c081814b1402 0x8400e8013114a 0x9d400782630022) (w 0x4006869b0032 0xc00b800f8006 0x191402e82c08023 0x13cc3c5801b0c6e))) (q (q (w 0xd7427186570566 0x3c0f88091093e 0x4600880190006 0x5e00c8013025d) (w 0x2407b8031135d 0x22dc6b081bb053e 0x7940cd819f1892 0x16a403a826d1102)) (q (w 0xd7443b80190042 0x6e0b3807e8013 0x5e434b828d02dd 0x762b28a390036) (w 0x22da004c0090fb2 0xa6c624814312c2 0x22040f2819b033e 0x743ec807504da)))))) (q (q (q (q (q (w 0x21dc461800905f6 0x6401085a9002e 0x1bac0b683348013 0x1f9c51c832701ae) (w 0x224437481290306 0x2423b869b0ce2 0x23fa011c019002e 0xa744a181390a7e)) (q (w 0x182435640258546 0x2ac09c80530072 0x940cf802104ca 0x2ec055402b8252) (w 0xb6094802113c6 0x17a017c9af03c9 0x133412187db02da 0x844f180ab005a))) (q (q (w 0xba016c1290306 0x67c01085a90056 0xae00c8129004a 0xac017c01d0fb5) (w 0x3dc07c813f0062 0x31241ae8183005a 0x8c09480250336 0x4400b80470012)) (q (w 0x34000800f0006 0x60405980ca804b 0x31dc00e85050fa2 0x5c00480250057) (w 0x3c00880470046 0x9600680010006 0x1c7c352807d0c9d 0x8a43a7820f00f2)))) (q (q (q (w 0x614010861f0c46 0x792016c0190b52 0x4b437889af0142 0x6410e85a90286) (w 0xeec57488d68067 0x57422280ee806f 0xce401b87230df6 0xa8401981df027a)) (q (w 0xb60c2802d0266 0x16c241850b010d 0x78c13289af13d6 0xa6c09c813f03ce) (w 0x282019c0ff01f2 0x642d481e7038e 0x1cc09e8392806f 0x197c1508625006e))) (q (q (w 0x31240174037843a 0xb40c180370336 0x4a401085a9043a 0x16a409480330032) (w 0x9401082fb0046 0x5c02380190012 0x400780030022 0x24011802b001a)) (q (w 0x3c0018011002e 0x260068001008e 0xed43ee85650035 0x2bb4266842504c2) (w 0x22e459688dd1646 0x4400b800d0012 0x11c2d48003001e 0x2004000c0010032))))) (q (q (q (q (w 0x401f87f68007 0x131410d82c68013 0xdc41a084e30cae 0x19b413b8563009a) (w 0x11dc031807b0d82 0x3600080190012 0x11dc00c81cd00c5 0x3440380010012)) (q (w 0x1734082400d8002 0x195c2b680bf0abe 0x56c2e7827b06ba 0x317c34185e71476) (w 0x127c40087fd0016 0x7c418e847700c6 0x400685170ff6 0x201a006c0190012))) (q (q (w 0x1fe4000800d0086 0x2141c7400d8002 0xa640cb83eb055a 0x158c1ae86570ada) (w 0x201a007c2770d36 0x9dc0078013044a 0x64004800d0002 0x68c00f87f4801b)) (q (w 0x200400c800d0ff6 0xc72006c0010012 0x24006800f854e 0x1fea004c0190002) (w 0x16a434180eb03d6 0x403588070012 0x125c00182c50032 0xa2006c0010ff2)))) (q (q (q (w 0x138c159865706ba 0x340318009093e 0x4600087f90032 0x244404c86870eb9) (w 0x16a43fe868318be 0x2fc27182b30042 0x1fdc007880106ba 0x34031849f0012)) (q (w 0x443fd87f90032 0x19c40340118002 0x343fc80630022 0x132a006c0190002) (w 0x23401e82511ad6 0x179420481d50826 0x16b45b0867d048e 0x4035800d06f2))) (q (q (w 0x2400c80030b52 0xe2c0bc89d48023 0x361c0ed87f5042a 0x295c2f38505011a) (w 0x1a6c37480110ff6 0x16a4341853b0ce2 0x201c00680090006 0x5e000801900d6)) (q (w 0x29840b38c550995 0xd7431681a902f6 0x2340328493189a 0x3400887fb0bce) (w 0xc2d4806b100e 0x201433780090032 0x43fb8001002e 0x166430589d68023))))))) (q (q (q (q (q (q (w 0x33d43a785e500f2 0x1ff400582a50f22 0x1c9c1348021001a 0xc2d4810f0fea) (w 0x4008800f0012 0x15740b740178032 0x6cc1f581550256 0x64414c856d036e)) (q (w 0x158c1ae86571892 0x1c9c00b88070b5a 0x43c3fa869b0cda 0x4400780090006) (w 0xc200bc0190002 0xd7400782bd01ee 0xc008810f0fea 0x6e00080090032))) (q (q (w 0x2f342f583450c9d 0x2b243e3808d084a 0x743fa400b8016 0x2c6798807021e) (w 0x5c3fd81850036 0xc2d48011001e 0x640008009001a 0x2001c3a30003)) (q (w 0xb64000400986ce 0x4c400040038006 0x3616a80008017 0x14341e989df11e1) (w 0x68c472400f93de 0x2c01388a5119e 0x2262008c019001a 0x2c0068003001e)))) (q (q (q (w 0xa2402340038022 0x6400080350a1a 0xda2001c0030022 0x4001808303e2) (w 0x19c413340038032 0x20400c80010d36 0xc0058019004e 0x1094002400f801a)) (q (w 0xcbc13082730c2e 0x70c45781770bce 0x22a401388b5056e 0x41888035026e) (w 0x2c001800d001e 0xc45480a90032 0x22001c00d0032 0xe0008003093a))) (q (q (w 0x2252004c30d0001 0x75a006c0090016 0x6040bb80b9040a 0xb3415b80031582) (w 0x16b463a400f8002 0x84c1978bef04e2 0x109413686170bce 0x6404180030112)) (q (w 0xc5c00082cd115e 0x24459800d08a6 0x1efc0868cb88023 0x46200bc0090002) (w 0x131400b8361129a 0x158c32880010b5a 0x3c28282ec802f 0x140d68017014e))))) (q (q (q (q (w 0x22bc00c80890022 0x114c18b8001059a 0x1600488b3001a 0x3422980810031) (w 0x99a002c0050012 0x64338800b0026 0x16002869b0002 0x4002853b0125)) (q (w 0x2c44f40058012 0x3600c8005000e 0x5dc1178c75065d 0x19b42d6893703a2) (w 0x3417682130ac6 0xaa42868001059a 0x2c4518013114a 0x2400c8005000e))) (q (q (w 0x4c338811e801b 0x1a6c00080190016 0x28c469e400b801a 0x20c166891b038a) (w 0x1c000800b0012 0xc1e38019000a 0xe07880018032 0x16000814d0fed)) (q (w 0x11fa003c0010029 0x2e2c4f88b4b00ae 0x2c2004c1830a9e 0x4143400b8002) (w 0x3e000810a801b 0x39a008c0010731 0x420a40158002 0x660008294802f)))) (q (q (q (w 0x44a00dc001044d 0x403b401d8002 0x86000811c803f 0x1fd2000c0010459) (w 0x2282011c003003e 0xc5400e40258122 0x23a200ec2930042 0x7400c88cf02d6)) (q (w 0x200a010c003004a 0x7400c87fb02d6 0x1200fc023003e 0x2252002c01f002a) (w 0x63200fc003002a 0x6b4374800f000e 0x229c02380090fae 0x21cc45480810b4e))) (q (q (w 0x64001800b002a 0x1600f8005003a 0x12003c0151161 0x1600180070026) (w 0x2c00083b1056d 0x169c02382ed0a0a 0x7400580191132 0x1400180130042)) (q (w 0xc08780468007 0x762001c005003a 0xadc0e780610482 0x7400b8001065e) (w 0x2384005800d0036 0x110006 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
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
  intro h15 h28 h44 h58 h59 h64 h75 h78 h79 h91 h96 h100 h114 h120 h188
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3936 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1045 21),(R u37 Z1974 37),(R Z2855 u120 120)⟩,⟨⟨Z175,Z4093,Z175,Z175⟩,(R u57 Z1242 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3105⟩,⟨Z474,(R (R Z1524 u14 14) u32 32),(R u78 Z2375 78),Z3353⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95),Z1810,Z2610,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,Z2025,(R u57 Z2926 57)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4121,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2261,Z3168⟩,⟨Z500,(R (R (R Z1574 u15 15) u27 27) u32 32),Z2414,Z3447⟩,⟨(R Z906 u50 50),(R u100 Z1865 100),Z2647,Z3753⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4021,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z343 79),Z4139,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R u91 (R Z1393 u75 75) 91) u95 95),(R u101 Z2307 101),Z3211⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),Z2444,Z3505⟩,⟨(R Z962 u27 27),(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2155,(R u121 Z3028 121)⟩,⟨⟨(R Z404 u80 80),(R Z4162 u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1437 96),(R Z2354 u14 14),Z3302⟩,⟨(R u79 (R u78 Z647 78) 79),(R u114 (R u100 Z1754 100) 114),(R Z2511 u50 50),Z3604⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1933 101),Z2799,(R Z3914 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3981,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1052 21),(R u101 Z1987 101),Z2863⟩,⟨⟨Z179,Z4097,Z179,Z179⟩,(R u121 Z1268 121),(R Z2219 u75 75),(R u57 Z3117 57)⟩,⟨(R Z481 u14 14),Z1533,Z2385,Z3382⟩,⟨Z830,(R u100 Z1846 100),(R (R Z2618 u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4007,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),(R Z2033 u36 36),(R u121 Z2930 121)⟩,⟨⟨(R u78 Z288 78),Z4126,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1335,(R u100 Z2267 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z504 78),(R u96 Z1645 96),(R u79 Z2418 79),Z3471⟩,⟨Z923,(R u100 Z1869 100),Z2665,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),(R u121 Z2096 121),(R u121 Z2973 121)⟩,⟨⟨Z353,(R Z4150 u120 120),Z353,Z353⟩,(R u91 Z1424 91),(R u101 Z2317 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z605,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u91 Z970 91),(R u101 Z1896 101),(R u101 (R u85 Z2742 85) 101),Z3898⟩⟩,⟨⟨⟨Z146,Z4047,Z146,Z146⟩,Z1194,Z2162,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u1 Z411 1),Z4166,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1447,Z2361,(R Z3311 u120 120)⟩,⟨(R u78 Z705 78),Z1765,(R u114 Z2583 114),Z3611⟩,⟨Z1016,(R u101 Z1938 101),Z2812,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R u101 Z1997 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u100 Z183 100),Z4101,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 Z1280 121),Z2250,(R u121 Z3137 121)⟩,⟨Z489,(R u96 Z1539 96),Z2394,Z3417⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1853 100),Z2630,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4011,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1104 85),(R u100 Z2048 100),(R u121 Z2934 121)⟩,⟨⟨(R Z296 u69 69),Z4130,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1339,Z2276,Z3198⟩,⟨(R (R Z533 u15 15) u27 27),(R u96 (R Z1654 u95 95) 96),Z2425,Z3489⟩,⟨(R u114 Z927 114),(R u37 Z1878 37),(R u100 Z2681 100),Z3774⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4031,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1144 21),Z2112,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z377 u136 136),(R Z4154 u120 120),(R Z377 u136 136),(R Z377 u136 136)⟩,(R u91 Z1428 91),Z2332,(R Z3261 u95 95)⟩,⟨(R Z615 u75 75),(R (R Z1733 u36 36) u50 50),Z2467,Z3545⟩,⟨(R u91 Z980 91),Z1905,Z2767,Z3904⟩⟩,⟨⟨⟨Z153,Z4082,Z153,Z153⟩,(R Z1206 u32 32),Z2167,Z3052⟩,⟨(R u65 Z437 65),(R u21 Z1458 21),Z2367,Z3321⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1788 u36 36),(R u114 Z2590 114),Z3635⟩,⟨Z1023,Z1958,Z2823,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3996,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1065 85),Z2009,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u100 Z187 100),Z4117,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1296,Z2256,Z3155⟩,⟨(R u78 Z496 78),(R u78 Z1543 78),Z2409,Z3428⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1861 100),Z2642,Z3746⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4015,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1108 85),(R Z2061 u120 120),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z331 79),Z4135,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R u91 Z1389 91) u95 95),(R u37 Z2287 37),Z3207⟩,⟨Z566,(R u96 (R Z1658 u80 80) 96),Z2429,Z3498⟩,⟨Z936,(R u37 Z1885 37),(R u114 (R u100 Z2689 100) 114),Z3817⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4037,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R Z400 u80 80),Z4158,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1432 96),Z2343,(R u96 Z3294 96)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u114 (R u100 Z1750 100) 114),(R Z2485 u80 80),Z3598⟩,⟨Z989,(R u37 Z1910 37),(R Z2778 u50 50),Z3909⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4086,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u96 Z1222 96),Z2181,Z3101⟩,⟨Z462,Z1500,(R u78 Z2371 78),Z3326⟩,⟨(R (R (R u79 (R Z771 u75 75) 79) u80 80) u95 95),(R u100 Z1799 100),Z2594,Z3642⟩,⟨Z1039,(R u37 Z1969 37),Z2850,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3937,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1046 21),(R Z1983 u167 167),(R Z2856 u120 120)⟩,⟨⟨(R u100 Z176 100),Z4094,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z475,(R u96 Z1527 96),Z2376,Z3359⟩,⟨Z795,Z1811,Z2613,Z3661⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4003,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),Z2026,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z284 78),Z4122,(R u78 Z284 78),(R u78 Z284 78)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2263 100),Z3178⟩,⟨Z501,(R (R (R Z1576 u15 15) u27 27) u32 32),(R u79 Z2415 79),Z3449⟩,⟨(R Z908 u50 50),(R u100 Z1866 100),Z2652,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z344 79),Z4140,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u96 (R u91 Z1421 91) 96),(R u101 Z2310 101),Z3231⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2450,Z3506⟩,⟨(R u91 Z967 91),(R u101 Z1892 101),(R u37 (R u21 Z2719 21) 37),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,Z2156,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z405 u80 80),(R Z4163 u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1438 96),Z2356,(R u96 Z3303 96)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u114 Z1755 114),(R u121 (R u114 Z2516 114) 121),Z3606⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1934 101),(R Z2803 u120 120),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3982,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1053 21),(R u101 Z1988 101),Z2869⟩,⟨⟨(R u100 Z180 100),Z4098,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 Z1271 121),(R Z2220 u75 75),(R u57 Z3118 57)⟩,⟨(R Z484 u14 14),(R u78 Z1536 78),Z2387,Z3384⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1847 100),(R (R Z2619 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),(R u100 Z2042 100),(R u121 Z2931 121)⟩,⟨⟨(R u78 Z290 78),Z4127,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1336,Z2268,(R (R Z3183 u58 58) u190 190)⟩,⟨Z509,(R u96 Z1647 96),Z2420,Z3473⟩,⟨(R u114 Z924 114),(R u100 Z1870 100),(R u114 Z2675 114),Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),(R u121 Z2100 121),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z373,Z4151,Z373,Z373⟩,(R u96 (R u91 Z1425 91) 96),Z2325,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z612 u75 75) u80 80),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u91 Z971 91),(R u101 Z1898 101),(R u101 (R u85 Z2745 85) 101),Z3899⟩⟩,⟨⟨⟨Z147,Z4048,Z147,Z147⟩,Z1195,Z2164,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1449 21),(R u78 Z2362 78),Z3317⟩,⟨(R u78 Z706 78),Z1782,(R u114 Z2586 114),Z3612⟩,⟨Z1017,(R u101 Z1939 101),Z2813,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1061 85),(R u101 Z1998 101),(R Z2882 u184 184)⟩,⟨⟨Z184,Z4102,Z184,Z184⟩,Z1288,(R u100 Z2251 100),(R u121 Z3138 121)⟩,⟨(R u78 Z491 78),(R u96 (R u78 Z1540 78) 96),Z2399,Z3424⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1855 100),Z2636,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4012,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1105 85),(R u100 Z2050 100),(R u121 Z2935 121)⟩,⟨⟨Z300,Z4131,Z300,Z300⟩,Z1340,(R u37 Z2278 37),Z3199⟩,⟨(R Z536 u27 27),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u79 Z2426 79),Z3491⟩,⟨(R u114 Z928 114),(R u37 Z1879 37),(R u100 Z2683 100),Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1154 u151 151),Z2117,(R u121 Z2978 121)⟩,⟨⟨(R Z378 u136 136),(R Z4155 u120 120),(R Z378 u136 136),(R Z378 u136 136)⟩,(R u91 Z1429 91),Z2335,(R Z3262 u95 95)⟩,⟨(R (R Z616 u75 75) u80 80),(R Z1734 u36 36),Z2482,Z3546⟩,⟨Z981,(R u37 Z1906 37),Z2768,Z3905⟩⟩,⟨⟨⟨Z155,Z4083,Z155,Z155⟩,(R u96 Z1213 96),Z2168,Z3091⟩,⟨(R u65 Z440 65),(R u21 Z1462 21),(R u78 Z2368 78),Z3322⟩,⟨(R (R u78 Z721 78) u80 80),(R u100 Z1796 100),(R u114 Z2591 114),Z3637⟩,⟨Z1028,(R u37 Z1959 37),Z2824,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1066 85),Z2011,(R u57 Z2923 57)⟩,⟨⟨Z188,Z4118,Z188,Z188⟩,Z1305,(R u100 Z2257 100),Z3158⟩,⟨(R u78 Z497 78),Z1544,Z2411,Z3430⟩,⟨Z883,(R u100 Z1862 100),Z2644,Z3747⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),Z2064,(R u121 Z2939 121)⟩,⟨⟨Z333,Z4136,Z333,Z333⟩,(R (R u91 (R Z1390 u75 75) 91) u95 95),(R u37 Z2290 37),Z3208⟩,⟨Z567,Z1659,Z2435,Z3500⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),(R u100 Z2693 100),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4039,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨⟨(R Z401 u80 80),Z4159,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1433 96),Z2346,Z3296⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1751 100),(R Z2486 u80 80),Z3601⟩,⟨Z990,(R u37 Z1911 37),(R u114 Z2796 114),Z3911⟩⟩,⟨⟨⟨Z172,Z4089,Z172,Z172⟩,(R u96 Z1225 96),Z2188,Z3102⟩,⟨Z463,Z1507,Z2372,Z3327⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u100 Z1800 100),Z2600,Z3644⟩,⟨Z1040,(R u37 Z1970 37),Z2851,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3938,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1049 21),(R u101 Z1985 101),Z2860⟩,⟨⟨(R u100 Z177 100),(R Z4095 u120 120),(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1256 u27 27),Z2217,(R u57 Z3111 57)⟩,⟨Z479,(R u96 (R u78 Z1529 78) 96),Z2382,Z3376⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z1817,(R (R Z2615 u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨Z35,Z4004,Z35,Z35⟩,(R u21 Z1078 21),Z2031,(R u57 Z2928 57)⟩,⟨⟨Z285,Z4123,Z285,Z285⟩,Z1328,(R u100 Z2264 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z502 78),(R (R (R Z1578 u15 15) u27 27) u32 32),Z2416,Z3469⟩,⟨Z921,(R u100 Z1867 100),Z2654,Z3755⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z346 79),Z4148,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u91 Z1422 91),(R u101 Z2311 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3517⟩,⟨Z968,(R u101 Z1894 101),(R u37 (R u21 Z2720 21) 37),Z3872⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4045,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1189,Z2158,(R u121 Z3036 121)⟩,⟨⟨Z406,(R Z4164 u120 120),Z406,Z406⟩,(R u96 Z1439 96),Z2358,(R u96 Z3306 96)⟩,⟨(R u78 Z702 78),(R u114 Z1757 114),(R u114 Z2579 114),Z3608⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1936 101),Z2806,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3983,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1057 21),(R u101 Z1995 101),Z2875⟩,⟨⟨Z181,Z4099,Z181,Z181⟩,(R u121 (R u91 Z1274 91) 121),(R Z2221 u75 75),Z3129⟩,⟨(R u78 Z486 78),(R u96 Z1537 96),Z2388,Z3412⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1849 100),(R (R Z2620 u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4009 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1085 21),(R u100 Z2044 100),(R u121 Z2932 121)⟩,⟨⟨(R u78 Z291 78),Z4128,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1337,(R u100 Z2269 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z516,(R u96 Z1650 96),(R u79 Z2421 79),Z3475⟩,⟨(R u114 Z925 114),(R u37 Z1873 37),(R u114 (R u100 Z2676 100) 114),Z3769⟩⟩,⟨⟨⟨Z87,Z4029,Z87,Z87⟩,(R u21 Z1142 21),(R u121 Z2102 121),(R u121 Z2975 121)⟩,⟨⟨(R Z375 u136 136),Z4152,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u96 (R u91 Z1426 91) 96),Z2329,(R Z3259 u95 95)⟩,⟨(R (R Z613 u75 75) u80 80),Z1712,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3524⟩,⟨Z972,(R u101 Z1901 101),(R u101 (R u85 Z2746 85) 101),Z3900⟩⟩,⟨⟨⟨Z149,Z4049,Z149,Z149⟩,Z1201,Z2165,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),(R u78 Z2365 78),Z3318⟩,⟨(R (R u78 Z718 78) u80 80),Z1785,(R u114 Z2588 114),Z3613⟩,⟨Z1021,(R u101 Z1941 101),Z2814,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),(R u101 Z1999 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u100 Z185 100),Z4114,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1293,Z2252,(R u121 Z3143 121)⟩,⟨(R u78 Z492 78),(R u96 Z1541 96),(R Z2404 u15 15),Z3425⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1858 100),Z2639,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4013,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1106 85),Z2052,(R u121 Z2936 121)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4132,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u91 Z1369 91),(R u37 Z2281 37),Z3205⟩,⟨(R (R Z538 u15 15) u27 27),(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u79 Z2427 79),Z3495⟩,⟨(R u114 Z929 114),(R u37 Z1880 37),(R u114 (R u100 Z2687 100) 114),Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),Z2135,(R u121 Z2979 121)⟩,⟨⟨(R Z379 u136 136),Z4156,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u91 Z1430 91),Z2340,(R Z3263 u95 95)⟩,⟨(R Z617 u80 80),(R (R Z1735 u36 36) u50 50),(R Z2483 u80 80),Z3550⟩,⟨(R u91 Z982 91),(R u37 Z1907 37),Z2769,Z3907⟩⟩,⟨⟨⟨Z158,Z4084,Z158,Z158⟩,(R u96 Z1216 96),Z2169,Z3099⟩,⟨(R Z455 u75 75),(R Z1470 u157 157),Z2369,Z3323⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1797 100),(R u114 Z2592 114),Z3639⟩,⟨Z1037,(R u37 Z1960 37),Z2829,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1068 85),Z2019,(R u57 Z2924 57)⟩,⟨⟨Z247,Z4119,Z247,Z247⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2258 100),Z3166⟩,⟨(R u78 Z498 78),(R u78 Z1545 78),(R u79 Z2412 79),Z3445⟩,⟨Z894,(R u100 Z1863 100),Z2645,Z3749⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z334 79),(R Z4137 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u91 (R Z1391 u75 75) 91),(R Z2299 u173 173),Z3209⟩,⟨Z570,(R u37 (R u1 Z1666 1) 37),Z2437,Z3501⟩,⟨Z946,(R u101 Z1889 101),Z2700,Z3824⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨⟨Z402,Z4160,Z402,Z402⟩,Z1434,(R Z2351 u14 14),(R u96 Z3297 96)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u114 (R u100 Z1752 100) 114),(R Z2487 u80 80),Z3602⟩,⟨Z995,(R u37 Z1913 37),(R u114 Z2797 114),Z3912⟩⟩,⟨⟨⟨Z173,Z4090,Z173,Z173⟩,(R Z1231 u120 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3103⟩,⟨Z469,Z1518,(R u78 Z2373 78),Z3328⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95),(R u100 Z1801 100),Z2606,Z3645⟩,⟨Z1041,(R u37 Z1971 37),(R Z2853 u120 120),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3939,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1050 21),(R u101 Z1986 101),Z2862⟩,⟨⟨Z178,(R Z4096 u120 120),Z178,Z178⟩,(R u121 (R u91 Z1265 91) 121),(R Z2218 u75 75),(R u57 Z3112 57)⟩,⟨(R Z480 u14 14),(R u96 Z1530 96),Z2383,Z3380⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u100 Z1845 100),(R (R Z2616 u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),(R Z2032 u36 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u78 Z287 78),Z4124,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1331,(R u100 Z2266 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z503 78),(R u96 Z1643 96),(R u79 Z2417 79),Z3470⟩,⟨(R u114 Z922 114),(R u100 Z1868 100),Z2656,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨⟨(R Z349 u69 69),Z4149,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1423 91),(R u101 Z2316 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R (R Z2457 u44 44) u176 176),Z3519⟩,⟨Z969,(R u101 Z1895 101),(R u101 (R u85 Z2736 85) 101),Z3895⟩⟩,⟨⟨⟨Z141,(R Z4046 u120 120),Z141,Z141⟩,Z1192,Z2159,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z408 1),Z4165,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1440,(R u78 Z2359 78),(R u96 Z3309 96)⟩,⟨(R u78 Z704 78),(R u114 Z1758 114),(R u114 Z2580 114),Z3609⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1937 101),Z2811,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3984,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u100 Z182 100),Z4100,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u121 (R u91 Z1277 91) 121),(R Z2222 u75 75),(R u121 Z3132 121)⟩,⟨Z488,(R u96 (R u78 Z1538 78) 96),Z2390,Z3415⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1850 100),Z2627,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4010 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1103 85),Z2046,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z293 78),(R Z4129 u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1338,Z2272,Z3186⟩,⟨Z521,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u79 Z2424 79),Z3488⟩,⟨Z926,(R u37 Z1875 37),(R u114 Z2677 114),Z3773⟩⟩,⟨⟨⟨Z88,(R Z4030 u120 120),Z88,Z88⟩,(R u21 Z1143 21),(R u121 Z2106 121),(R u121 Z2976 121)⟩,⟨⟨(R Z376 u136 136),Z4153,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u96 (R u91 Z1427 91) 96),Z2330,(R Z3260 u95 95)⟩,⟨(R (R Z614 u75 75) u80 80),Z1730,Z2462,Z3525⟩,⟨(R u91 Z979 91),(R u101 (R Z1904 u69 69) 101),Z2753,Z3901⟩⟩,⟨⟨⟨Z152,Z4081,Z152,Z152⟩,(R Z1203 u32 32),Z2166,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R Z429 u137 137),(R u21 Z1456 21),Z2366,Z3319⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1787 u36 36),(R u114 Z2589 114),Z3632⟩,⟨Z1022,Z1957,Z2815,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3995,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1064 85),(R u101 Z2000 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u100 Z186 100),Z4115,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1294,(R u100 Z2254 100),(R u121 Z3144 121)⟩,⟨Z495,(R u96 (R u78 Z1542 78) 96),(R Z2406 u15 15),Z3427⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1859 100),Z2641,Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4014,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),(R u100 Z2055 100),(R u121 Z2937 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4134,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R u91 (R Z1388 u75 75) 91) u95 95),(R u37 Z2284 37),Z3206⟩,⟨Z565,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u79 Z2428 79),Z3496⟩,⟨Z930,(R u37 Z1882 37),(R u114 Z2688 114),Z3816⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z382,Z4157,Z382,Z382⟩,(R u96 Z1431 96),Z2341,Z3293⟩,⟨Z618,(R u100 Z1749 100),(R Z2484 u80 80),Z3560⟩,⟨Z985,(R u37 Z1908 37),(R Z2776 u50 50),Z3908⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4085,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u96 Z1219 96),Z2170,Z3100⟩,⟨Z459,(R Z1496 u95 95),(R u78 Z2370 78),Z3325⟩,⟨(R u79 Z765 79),(R u100 Z1798 100),(R u114 Z2593 114),Z3641⟩,⟨Z1038,(R u37 Z1961 37),Z2849,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2021,(R u57 Z2925 57)⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R Z4120 u120 120),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2260 100),Z3167⟩,⟨Z499,(R u78 Z1546 78),Z2413,Z3446⟩,⟨Z897,(R u100 Z1864 100),Z2646,Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z335 79),Z4138,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R u91 (R Z1392 u75 75) 91) u95 95),(R u101 Z2304 101),Z3210⟩,⟨Z576,(R u37 (R u1 Z1672 1) 37),Z2439,Z3503⟩,⟨(R Z957 u27 27),(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1180 u95 95),Z2154,(R u121 Z3027 121)⟩,⟨⟨(R Z403 u80 80),Z4161,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1435,(R Z2353 u14 14),(R u96 Z3300 96)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z1753 100),Z2488,Z3603⟩,⟨Z1001,(R u101 Z1932 101),(R u114 Z2798 114),Z3913⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4092,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1235,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3104⟩,⟨Z473,(R (R Z1521 u14 14) u32 32),(R u78 Z2374 78),Z3351⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),Z1808,Z2607,Z3649⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),(R Z2854 u120 120),Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
