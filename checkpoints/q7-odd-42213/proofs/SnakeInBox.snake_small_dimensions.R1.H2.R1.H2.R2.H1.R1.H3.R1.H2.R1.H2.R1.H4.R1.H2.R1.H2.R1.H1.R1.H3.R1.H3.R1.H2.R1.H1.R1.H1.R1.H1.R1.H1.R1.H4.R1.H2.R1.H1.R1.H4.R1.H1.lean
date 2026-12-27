import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s2612076 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879702695) (lf 6107619411) (lf 141304291885280)) (node (lf 113811198713999) (lf 12819161239) (lf 68725718556749) (lf 3244363)) (node (lf 1253401) (lf 17114341567) (lf 129757540286628) (lf 126455917625396)) (node (lf 56628003282983) (lf 1044953874094915720) (lf 2056439) (lf 56628003282983))) (node (node (lf 10000343173) (lf 26941055115281) (lf 117112149942421) (lf 3244303)) (node (lf 7674638256168252833928) (lf 106115288604825) (lf 6510338139) (lf 3342691)) (node (lf 7969822190145161576584) (lf 106115691421857) (lf 9076843046387410583718) (lf 138552827412566)) (node (lf 26940786647049) (lf 7315497029) (lf 2023639) (lf 26940786647049))) (node (node (lf 4765048839) (lf 1466419) (lf 9076798001593970114710) (lf 3227943)) (node (lf 46730922074117) (lf 1548349) (lf 123710025162959) (lf 126453501706256)) (node (lf 4362346521) (lf 14295867589) (lf 16980484301) (lf 4362346521)) (node (lf 1433773) (lf 5436465223) (lf 68726792364093) (lf 1433773))) (node (node (lf 84122371432583) (lf 32988906012692) (lf 6241869851) (lf 3277117)) (node (lf 1237015) (lf 139101174472877) (lf 53332488618016) (lf 1753174)) (node (lf 1351717) (lf 14430101703) (lf 139654017630414) (lf 1351717)) (node (lf 12684992677) (lf 6510223439) (lf 69827176546398) (lf 12684992677)))) (node (node (node (lf 1106053) (lf 12819226791) (lf 14295916691) (lf 3162371)) (node (lf 26940249612297) (lf 1107986675349635222) (lf 123709890978005) (lf 3178833)) (node (lf 17593863946260) (lf 1144019871287689390) (lf 61029808365639) (lf 117660629778496)) (node (lf 11745435815) (lf 745549) (lf 2056419) (lf 11745435815))) (node (node (lf 11074117765) (lf 35737416572945) (lf 990909030104334484) (lf 3293461)) (node (lf 10134659219) (lf 8254890043) (lf 69825498701903) (lf 3285391)) (node (lf 14631002258) (lf 106115557105825) (lf 860263) (lf 139653010145376)) (node (lf 468400752277372936) (lf 14027432133) (lf 8389615675) (lf 468400752277372936))) (node (node (lf 13355835527) (lf 1482931) (lf 15101272279) (lf 3195179)) (node (lf 99516071190675) (lf 35738221977645) (lf 140202699579599) (lf 98966247473176)) (node (lf 6510092321) (lf 14295801989) (lf 138554371571884) (lf 6510092321)) (node (lf 1417261) (lf 7449731143) (lf 563017030879117372) (lf 1417261))) (node (node (lf 84122371432581) (lf 99517816152213) (lf 16846135515) (lf 3350935)) (node (lf 5838675991) (lf 1564735) (lf 123709890961569) (lf 2080894)) (node (lf 1315079681447600132) (lf 14430036103) (lf 7449747505) (lf 1315079681447600132)) (node (lf 15906218125) (lf 15101206735) (lf 141304358756543) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 8781505959783715618958) (lf 981902380739747986) (lf 3252619)) (node (lf 2951695233922430500872) (lf 12416622761) (lf 139103322218709) (lf 3178845)) (node (lf 119307280507029) (lf 35738356162593) (lf 495453140528414758) (lf 139650862661696)) (node (lf 127004935774343) (lf 1794253) (lf 1859763) (lf 127004935774343))) (node (node (lf 7231862348606289805445) (lf 91880723694654925561987088) (lf 51682885648406) (lf 3326241)) (node (lf 14161207443) (lf 4501284810151336230938) (lf 6376087639) (lf 3277179)) (node (lf 4228128791) (lf 9445602264933595545776) (lf 1908967) (lf 4228128791)) (node (lf 8560081976655523119240) (lf 14832738501) (lf 17114833147) (lf 8560081976655523119240))) (node (node (lf 7305658333200028598407) (lf 1466515) (lf 123709622493337) (lf 3326251)) (node (lf 117108257235077) (lf 11658630518499585720364) (lf 1843297) (lf 123155503644696)) (node (lf 53330676293649) (lf 13758931077) (lf 7449927727) (lf 53330676293649)) (node (lf 4094009381) (lf 14966989007) (lf 141304224653501) (lf 4094009381))) (node (node (lf 92919001391241) (lf 846777897163571348) (lf 9224371956933029675162) (lf 3293509)) (node (lf 10268893331) (lf 69823350956079) (lf 9445746397715736690848) (lf 117659019165736)) (node (lf 99517145063557) (lf 127008023044231) (lf 59380607877168) (lf 99517145063557)) (node (lf 4228259887) (lf 14027432081) (lf 9445881521099733975230) (lf 4228259887)))) (node (node (node (lf 2483200005) (lf 3288719401) (lf 50583239802900) (lf 3350935)) (node (lf 7674566190327676371080) (lf 12416524441) (lf 1135030266232520908) (lf 3162467)) (node (lf 6789122479188201341064) (lf 35738289143840) (lf 127008828350631) (lf 138552693194836)) (node (lf 1035923583082487942) (lf 5436448837) (lf 17114783959) (lf 1035923583082487942))) (node (node (lf 4764803079) (lf 97318390276241) (lf 8191327264458147414166) (lf 3309861)) (node (lf 29138736029715) (lf 16845889723) (lf 8523604055) (lf 1179664)) (node (lf 279240770828025870) (lf 9445602263833815416992) (lf 1941613) (lf 279240770828025870)) (node (lf 385069) (lf 14832738445) (lf 17114816699) (lf 385069))) (node (node (lf 22541666164741) (lf 33538661834773) (lf 1794139) (lf 3309875)) (node (lf 954846693886673028) (lf 139101174472891) (lf 53332555735073) (lf 1376296)) (node (lf 123708011454617) (lf 56630151012359) (lf 69826438291503) (lf 123708011454617)) (node (lf 11879686309) (lf 13893165199) (lf 1153060609606779068) (lf 11879686309))) (node (node (lf 1207006484530044932) (lf 12819308711) (lf 68725718605909) (lf 3293511)) (node (lf 14429659287) (lf 11732696719620923932718) (lf 1892579) (lf 139649252048936)) (node (lf 11611185285) (lf 15637979273) (lf 811091) (lf 11611185285)) (node (lf 3154436111) (lf 1728595) (lf 141304359002337) (lf 3154436111))))) (node (node (node (node (lf 155653) (lf 12819243183) (lf 5839151123) (lf 141304291885248)) (node (lf 113261375774854) (lf 855785096216887446) (lf 12839366271999406669900) (lf 3260747)) (node (lf 18143619768341) (lf 140200686117039) (lf 129757942939812) (lf 138550545711156)) (node (lf 56627600613383) (lf 1044953874766020744) (lf 2023651) (lf 56627600613383))) (node (node (lf 11074084997) (lf 3288703017) (lf 990910679573217476) (lf 3293455)) (node (lf 1543675923) (lf 4228358203) (lf 53332690001999) (lf 3195245)) (node (lf 7969822190145161560200) (lf 141300197744829) (lf 9076870068535266164902) (lf 139652339056726)) (node (lf 57727112224777) (lf 5167947789) (lf 2056315) (lf 57727112224777))) (node (node (lf 10134560903) (lf 3959857203) (lf 123709622509781) (lf 3309863)) (node (lf 46732801155093) (lf 35738222026805) (lf 140202833862871) (lf 139647641436176)) (node (lf 6509830169) (lf 1679557) (lf 16980484269) (lf 6509830169)) (node (lf 1532077) (lf 6376005711) (lf 68727664902236) (lf 1532077))) (node (node (lf 92919001325703) (lf 29140413874196) (lf 6376087635) (lf 3309885)) (node (lf 1677910035) (lf 139100905971885) (lf 123710025212065) (lf 1835104)) (node (lf 29140078370853) (lf 15503843527) (lf 131407076245678) (lf 29140078370853)) (node (lf 11611185293) (lf 6510223437) (lf 69827176546366) (lf 11611185293)))) (node (node (node (lf 1204357) (lf 11745419407) (lf 14698602707) (lf 3187075)) (node (lf 44532435656713) (lf 1107989974287171734) (lf 139103322218715) (lf 3211601)) (node (lf 13745371906056) (lf 1581121) (lf 56631493189671) (lf 123158187999296)) (node (lf 127005338443943) (lf 745551) (lf 2056403) (lf 127005338443943))) (node (node (lf 11074183301) (lf 4362477609) (lf 990910679573102740) (lf 3244315)) (node (lf 14161191059) (lf 4228341811) (lf 6510338127) (lf 3252619)) (node (lf 14631256219) (lf 141300197728433) (lf 7047274537) (lf 138553901154406)) (node (lf 468400752277356552) (lf 14832771277) (lf 8523833435) (lf 468400752277356552))) (node (node (lf 11208417415) (lf 12550840499) (lf 123709622509721) (lf 3244331)) (node (lf 117108257235091) (lf 68723839311925) (lf 1008928926708973774) (lf 105563317338136)) (node (lf 35736342700049) (lf 1613957) (lf 1957999) (lf 35736342700049)) (node (lf 3288703013) (lf 5302181903) (lf 68726725247036) (lf 3288703013))) (node (node (lf 92919001325701) (lf 103916265447589) (lf 14967070931) (lf 3178821)) (node (lf 47830433718279) (lf 4362592315) (lf 9445746397716005191888) (lf 98967321215016)) (node (lf 99517413531813) (lf 15503777927) (lf 60480388137040) (lf 99517413531813)) (node (lf 8707709976289488437388) (lf 14027448465) (lf 140204578824383) (lf 8707709976289488437388)))) (node (node (node (lf 1409359877) (lf 1450033) (lf 1744981) (lf 3260675)) (node (lf 2951695242168969052172) (lf 12416622745) (lf 139103322218701) (lf 3277149)) (node (lf 88520954912905) (lf 35738221944865) (lf 468430992672604198) (lf 117661971955796)) (node (lf 15503581351) (lf 1794255) (lf 1728691) (lf 15503581351))) (node (node (lf 1105927) (lf 106114751783081) (lf 47834259308566) (lf 3178789)) (node (lf 14161240211) (lf 12819341499) (lf 8523604059) (lf 3309947)) (node (lf 6375612439) (lf 9445602264933595545760) (lf 15638257833) (lf 6375612439)) (node (lf 8560118005452542083208) (lf 15906480325) (lf 16980599003) (lf 8560118005452542083208))) (node (node (lf 1122313) (lf 12550824083) (lf 14564368537) (lf 3178801)) (node (lf 117110136316053) (lf 11658900736126696767532) (lf 53332690051153) (lf 126454038577176)) (node (lf 10625756967207516176400) (lf 14295801989) (lf 8523735119) (lf 10625756967207516176400)) (node (lf 7315234853) (lf 16040730831) (lf 139104127525053) (lf 7315234853))) (node (node (lf 10268844169) (lf 828761849185206420) (lf 1810525) (lf 3342661)) (node (lf 118207768879251) (lf 8523358271) (lf 9445746396616225063072) (lf 123156577386536)) (node (lf 12148088997) (lf 1035945575865442438) (lf 1007715) (lf 12148088997)) (node (lf 3288719375) (lf 123709085556881) (lf 9445881521099197104318) (lf 3288719375)))) (node (node (node (lf 4630683653) (lf 35737416622097) (lf 46734747664404) (lf 3178761)) (node (lf 7674638247921714299016) (lf 106115288703145) (lf 1826911) (lf 3195235)) (node (lf 7969714099905612644488) (lf 35738289045536) (lf 131407143297191) (lf 139652204838996)) (node (lf 1384489) (lf 6241787981) (lf 2089207) (lf 1384489))) (node (node (lf 4764852231) (lf 106114751766673) (lf 9076798002144061571222) (lf 3326245)) (node (lf 46730922074131) (lf 12550824091) (lf 8523604047) (lf 92368640737296)) (node (lf 423372451980984334) (lf 1613893) (lf 8389501005) (lf 423372451980984334)) (node (lf 483373) (lf 15906480269) (lf 1144052860663316666) (lf 483373))) (node (node (lf 22541666230281) (lf 29140480991253) (lf 6376104027) (lf 3178813)) (node (lf 954862087250813074) (lf 139100906021045) (lf 53332622934096) (lf 1474612)) (node (lf 123708011454609) (lf 56630687883271) (lf 140203773452495) (lf 123708011454609)) (node (lf 12685025453) (lf 16040845519) (lf 1139548160517701820) (lf 12685025453))) (node (node (lf 112161729912964) (lf 12819308695) (lf 53332555767885) (lf 3342663)) (node (lf 14429642899) (lf 12953575611) (lf 129757943185604) (lf 105565196386356)) (node (lf 12148056197) (lf 1044953874766020804) (lf 811059) (lf 12148056197)) (node (lf 7449468967) (lf 5839167571) (lf 141304359002305) (lf 7449468967))))) (node (node (node (node (lf 155655) (lf 11879702671) (lf 14430150867) (lf 141304291655872)) (node (lf 26939175854089) (lf 1107989974287270054) (lf 12839492374438441861196) (lf 3293515)) (node (lf 13745439023113) (lf 17114325179) (lf 1892455) (lf 139650057355316)) (node (lf 1324083581899038726) (lf 1044953874766004360) (lf 2023635) (lf 1324083581899038726))) (node (node (lf 13221568645) (lf 35737416605713) (lf 990910679573217428) (lf 3178773)) (node (lf 3422724115) (lf 4094124083) (lf 69825498701911) (lf 3309933)) (node (lf 1270064576834265106) (lf 106115691323553) (lf 9076870067985174806694) (lf 126458870415456)) (node (lf 468400752277372964) (lf 7315628109) (lf 8523849851) (lf 468400752277372964))) (node (node (lf 11208302727) (lf 3557187603) (lf 14564384981) (lf 3326247)) (node (lf 46732801122309) (lf 68723839311931) (lf 140202833862863) (lf 1245208)) (node (lf 4362346513) (lf 13758931077) (lf 15906480301) (lf 4362346513)) (node (lf 1532079) (lf 7449747535) (lf 68727664902204) (lf 1532079))) (node (node (lf 10268778631) (lf 32988905898004) (lf 4501428942933745877018) (lf 3326269)) (node (lf 47830433718291) (lf 864795044787683500) (lf 123710025179297) (lf 1884262)) (node (lf 29139809902597) (lf 13893165191) (lf 139654017433774) (lf 29139809902597)) (node (lf 15906218149) (lf 6510223377) (lf 69827176415294) (lf 15906218149)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 14430134419) (lf 3195139)) (node (lf 44533509398537) (lf 1107989973884518550) (lf 139103053766869) (lf 3244369)) (node (lf 17593863946248) (lf 35738356260913) (lf 61029808136231) (lf 126456722931776)) (node (lf 11342766215) (lf 181425459019852) (lf 2056371) (lf 11342766215))) (node (node (lf 13221666949) (lf 3288670225) (lf 1761367) (lf 3326235)) (node (lf 10403111059) (lf 8254906427) (lf 8523620447) (lf 3187075)) (node (lf 6375612443) (lf 141300197695665) (lf 7047274537) (lf 139653412798566)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 8523833403) (lf 6789194545579406164104))) (node (node (lf 13355901063) (lf 12148170899) (lf 14564384921) (lf 3260715)) (node (lf 117110136283283) (lf 68723839311917) (lf 1144037465621479630) (lf 116558433779736)) (node (lf 53328528744465) (lf 14295867589) (lf 8523735143) (lf 53328528744465)) (node (lf 4094042157) (lf 7449862223) (lf 139105067180253) (lf 4094042157))) (node (node (lf 10268778629) (lf 101716973625493) (lf 16846151899) (lf 3227973)) (node (lf 5838659603) (lf 69823350956091) (lf 8302034753247350751392) (lf 105564391079976)) (node (lf 95119098552453) (lf 127008023109831) (lf 60480388137008) (lf 95119098552453)) (node (lf 1433647) (lf 123709085573265) (lf 9445881521099734106334) (lf 1433647)))) (node (node (node (lf 2483101701) (lf 35737416622121) (lf 51132995510293) (lf 3293443)) (node (lf 114910844690577) (lf 12953526441) (lf 139103053717709) (lf 3342685)) (node (lf 101715631349909) (lf 292768064666468384) (lf 495453140528185382) (lf 123159530176596)) (node (lf 127005338427527) (lf 14631420108) (lf 1126035161941164210) (lf 127005338427527))) (node (node (lf 1543577607) (lf 106114751783057) (lf 51682885550102) (lf 3227941)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 69825364418639) (lf 3342715)) (node (lf 6375858209) (lf 9445602264933595480224) (lf 15638257833) (lf 6375858209)) (node (lf 8560118009301034123400) (lf 13758931085) (lf 16980598971) (lf 8560118009301034123400))) (node (node (lf 13745036271623) (lf 1482805) (lf 15101272217) (lf 3211569)) (node (lf 117110136283269) (lf 11658900734477227950124) (lf 53332690051105) (lf 138548666662936)) (node (lf 106113677861009) (lf 1630279) (lf 8523735087) (lf 106113677861009)) (node (lf 7315365933) (lf 14966972615) (lf 1153060609606910172) (lf 7315365933))) (node (node (lf 11342585993) (lf 846776247694688404) (lf 53332555817045) (lf 3211591)) (node (lf 10268893319) (lf 8523341883) (lf 1859683) (lf 126455112319016)) (node (lf 11342749829) (lf 14027382981) (lf 1007699) (lf 11342749829)) (node (lf 7449485359) (lf 15101206673) (lf 9445881518900173848766) (lf 7449485359)))) (node (node (node (lf 4630814725) (lf 4362477615) (lf 50583239688212) (lf 3227913)) (node (lf 7674638256168252850316) (lf 106115288703129) (lf 53332690034775) (lf 3228003)) (node (lf 7969822190145161576596) (lf 35738154827808) (lf 9076870068535266394310) (lf 123159664394326)) (node (lf 26940786663461) (lf 7315529805) (lf 16577781975) (lf 26940786663461))) (node (node (lf 2617434119) (lf 864788446912544936) (lf 9076770979996205891734) (lf 3162407)) (node (lf 46732801122323) (lf 16845856923) (lf 123710025195735) (lf 105562780467216)) (node (lf 1318945) (lf 46734412128261) (lf 8389500973) (lf 1318945)) (node (lf 483375) (lf 8707854109071898083468) (lf 2072701) (lf 483375))) (node (node (lf 9739988966106397196292) (lf 33538661720085) (lf 6241869907) (lf 3195197)) (node (lf 954862087049461892) (lf 106115557138605) (lf 53332622934048) (lf 1572928)) (node (lf 123156108083344) (lf 1468220762757849094) (lf 140203773452463) (lf 123156108083344)) (node (lf 11879686285) (lf 16040714383) (lf 1153060608667254972) (lf 11879686285))) (node (node (lf 3154255887) (lf 12416508055) (lf 68725987057749) (lf 3162443)) (node (lf 14429642887) (lf 140200686117051) (lf 129757943185572) (lf 116560312827956)) (node (lf 810742502202318980) (lf 972891882010476680) (lf 679987) (lf 810742502202318980)) (node (lf 7449600047) (lf 6107603027) (lf 141304358772929) (lf 7449600047))))) (node (node (node (node (lf 141838207991812) (lf 16040468655) (lf 14698586323) (lf 141304157438144)) (node (lf 44531361898505) (lf 1107989974287270038) (lf 12839492372788973043788) (lf 3342667)) (node (lf 18143619751945) (lf 17114325167) (lf 61029942616135) (lf 116561118134336)) (node (lf 1324114368627269638) (lf 647245) (lf 2023603) (lf 1324114368627269638))) (node (node (lf 10000375941) (lf 4362477613) (lf 972894631594852500) (lf 3277077)) (node (lf 3422740499) (lf 4094124059) (lf 6510338135) (lf 3342701)) (node (lf 12483518610) (lf 141300197744817) (lf 1908841) (lf 138553498501216)) (node (lf 468396903785332744) (lf 6241755149) (lf 8389615707) (lf 468396903785332744))) (node (node (lf 13355786375) (lf 1378133375302656018) (lf 119311441764505) (lf 3162411)) (node (lf 10182836929063844724740) (lf 68723570860085) (lf 140202699612375) (lf 92369177608216)) (node (lf 6509830161) (lf 1745093) (lf 139104127393965) (lf 6509830161)) (node (lf 12483674284) (lf 6375989319) (lf 68727664771132) (lf 12483674284))) (node (node (lf 11342520455) (lf 103915996995749) (lf 14967087323) (lf 3244351)) (node (lf 1677910023) (lf 1135011022429913260) (lf 141302345490593) (lf 2064508)) (node (lf 1315075283132653572) (lf 15503909063) (lf 7449976913) (lf 1315075283132653572)) (node (lf 15906349229) (lf 12396644407632502292496) (lf 69826371108926) (lf 15906349229)))) (node (node (node (lf 9798992004) (lf 16040583343) (lf 14698569875) (lf 3227907)) (node (lf 44533509529617) (lf 12953526453) (lf 123709890928845) (lf 3342673)) (node (lf 17593863929864) (lf 35738356260897) (lf 495453140528414790) (lf 138551351017536)) (node (lf 15503532199) (lf 1695949) (lf 1859795) (lf 15503532199))) (node (node (lf 13221798021) (lf 4362477585) (lf 51682885648454) (lf 3244321)) (node (lf 12013723795) (lf 8254873627) (lf 69825364451415) (lf 3219847)) (node (lf 2214780943) (lf 7121298999747529801888) (lf 860201) (lf 139654889193596)) (node (lf 8560118009301034123428) (lf 14027432077) (lf 13946306041455445753914) (lf 8560118009301034123428))) (node (node (lf 13356032135) (lf 1532083) (lf 15101272277) (lf 3309867)) (node (lf 99516071190661) (lf 68723570810925) (lf 1144036915530088654) (lf 117657945423896)) (node (lf 53330676293657) (lf 117111747289221) (lf 7449927759) (lf 53330676293657)) (node (lf 7315267629) (lf 14027448519) (lf 141304224653533) (lf 7315267629))) (node (node (lf 11342520453) (lf 846777897163571364) (lf 14698569883) (lf 3260741)) (node (lf 5838659591) (lf 4362592303) (lf 9445746397716005191840) (lf 116559507521576)) (node (lf 11611218085) (lf 127007486173319) (lf 60480119504944) (lf 11611218085)) (node (lf 3288719399) (lf 15101206733) (lf 9445881521099734106302) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 26941189333009) (lf 50583239802948) (lf 3326211)) (node (lf 6493974569610265067656) (lf 12953526425) (lf 1008927827197329612) (lf 3318163)) (node (lf 101715094446217) (lf 35738289143856) (lf 128108608413863) (lf 126458065109076)) (node (lf 15503515783) (lf 1679437) (lf 17114783975) (lf 15503515783))) (node (node (lf 2617319431) (lf 106114751766697) (lf 9076798002144061571270) (lf 3260709)) (node (lf 1220629) (lf 16845873339) (lf 6376054863) (lf 83572547584016)) (node (lf 4228079639) (lf 9445602264933327044768) (lf 1908905) (lf 4228079639)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 17114816731) (lf 8560118009301034107016))) (node (node (lf 22541666164743) (lf 33538661834789) (lf 1008925627905638552) (lf 3227955)) (node (lf 810731505810817156) (lf 106115557187765) (lf 53332689952801) (lf 139648178307096)) (node (lf 123705863905425) (lf 56630687948871) (lf 69826438291535) (lf 123705863905425)) (node (lf 3984766962290204639244) (lf 16040714439) (lf 1153060609606910140) (lf 3984766962290204639244))) (node (node (lf 11342651529) (lf 846777897163456660) (lf 68725987057755) (lf 3227975)) (node (lf 118207768879239) (lf 8523341871) (lf 23757373539) (lf 138549740404776)) (node (lf 12148121765) (lf 14564253893) (lf 1007667) (lf 12148121765)) (node (lf 4228243495) (lf 1008921229322190992) (lf 9408965512754617893054) (lf 4228243495)))) (node (node (node (lf 9463472261) (lf 35737416605737) (lf 121510330785941) (lf 3244301)) (node (lf 7674638256168252850312) (lf 101716973658265) (lf 69825498701915) (lf 3309923)) (node (lf 7969822186296669536392) (lf 106115691421873) (lf 9076870068535266394278) (lf 126458199326806)) (node (lf 22542605918217) (lf 6241755205) (lf 2023655) (lf 22542605918217))) (node (node (lf 4764917767) (lf 797232803100295312) (lf 9076798002144061472918) (lf 3211559)) (node (lf 29138736029701) (lf 9224227824150620029082) (lf 140202833862875) (lf 116557896908816)) (node (lf 2214797329) (lf 178125984538628) (lf 1639378441399271468) (lf 2214797329)) (node (lf 163831125229612) (lf 1695823) (lf 68727731888189) (lf 163831125229612))) (node (node (lf 9740061023700435124228) (lf 32988906012708) (lf 8255152219) (lf 3244349)) (node (lf 954862087250813060) (lf 139101174472885) (lf 53332622835744) (lf 1736788)) (node (lf 123158188531856) (lf 1468229558850871302) (lf 131407143362735) (lf 123158188531856)) (node (lf 15906250925) (lf 1712209) (lf 2089087) (lf 15906250925))) (node (node (lf 9961593105863934074886) (lf 12819259543) (lf 68725987057741) (lf 3195211)) (node (lf 963853893275631750) (lf 12953575599) (lf 127558517031076) (lf 123157382692916)) (node (lf 1368103) (lf 1044949476048404616) (lf 67076786634802) (lf 1368103)) (node (lf 4058562945784431820814) (lf 5704933395) (lf 141304224555201) (lf 4058562945784431820814))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc61ab84a3085d 0xa0e14185870515 0x1792145c249050d 0xfec21847338b4a) (w 0x170c2ba84168e6b 0xbf418181c68e6f 0x1ce62ba85e485fb 0x10da39dc4a70869)) (q (w 0x147a39ec5990992 0x178a39fc5870b22 0x162c2f647418a9a 0x15f421847438b0a) (w 0x1d1e2d885d48e8b 0x10ea3a4c3fb0831 0x161421f474b8b32 0x13041b084398872))) (q (q (w 0x3541a48426887f 0x1cee074873a8e9b 0x1d3e14f829d0dd9 0x1d462d885fb0bb1) (w 0x17623a9c0d30849 0xb7c3a847558b62 0x1d662fe84ee8eaf 0x1423adc5290add)) (q (w 0x14dc376405186d2 0x1d7e22987068ebb 0x1bb23b0c53709f5 0x1b2a3b1c2970532) (w 0x1d963b186c7052a 0x10f23b3c3670a41 0x15d42f0476986ce 0x108a3b6c42f0ed7)))) (q (q (q (w 0x1154385476f8682 0x1dce2d885d68ee3 0x9c23aac5f90ea9 0x8dc0e347758b0e) (w 0x1de622a86e28eef 0x1d3c37d82a10dd5 0x1c14069871a8e9f 0x193c34b86848ef7)) (q (w 0x17623bec1bf071a 0x1864328477f85be 0x166c1434651837e 0x1e0e0c682828f03) (w 0xc6a3c2c5b5038d 0xa64375478785d2 0xa6436c47898526 0x1e360ec81c68f17))) (q (q (w 0x148a3c7c251001d 0x62414145238b3e 0xc1618281c68f23 0x1e4e37f81590df5) (w 0x106a273c4e70bb1 0x16ac2f2479587f6 0x16142c982888f2f 0x1e6e2d984708f33)) (q (w 0x106a3cec59b0511 0x193c0df479f8afa 0x14d40c881b48c9f 0xdac3c782888f43) (w 0xe523d1c18f0b3e 0x13cc1ea84670762 0x168414447a589e2 0x3d4078800e8f4f))))) (q (q (q (q (w 0x1eae1a384268f53 0x4823d6c0730235 0xd1c27f47af80e6 0x1ece2be82608f63) (w 0x10ba3dac22b0639 0x52426e47b7894e 0x1eee179831a8f73 0x16c42f647bd8292)) (q (w 0x1f06355860e8f7f 0x15223e1c0070c96 0x1f1627d84ff03ca 0x15240ef81e5036d) (w 0xb6c17181c68f8f 0x1c3e086808f93 0x92413947c1871a 0x1f36252842e8f97))) (q (q (w 0x13ea3e7c4ad09bd 0x150427e47d18a82 0x185e30c86168fa7 0x165230cc24d0169) (w 0x19ac19f47d5849e 0xe3433e87d78c16 0xba42d185e48fb3 0x1f7612781c68fb7)) (q (w 0x171a3efc5a50b85 0x16e40e347e18b4a 0x1f8e29e85c48b73 0x1a3f2c3e509bd) (w 0x140a307c6110c1e 0xcc2308c53902c2 0x10623f3c2090402 0x4223f4c2630afa)))) (q (q (q (w 0xe842e147eb81c2 0x64c3ee82868fdb 0x1fc6124826e8fdf 0x6fa0c5c18b038d) (w 0x15dc13047c38f86 0x192e32581be8fe7 0x1fd620c85750b85 0x71a340c6810719)) (q (w 0x15d42e347f785ae 0x98a3fdc4170ff3 0x78413847fd8f3e 0x200606182628fff) (w 0x1f3a401c0c30db5 0x150c27e47cf8286 0x201e19d841a900b 0x1a404c5770bc9))) (q (q (w 0x1822305c60b0c12 0x10d2304c0070fae 0x50c08647d781c2 0x20362d885ee9017) (w 0xc62407c0e90211 0x129c391481185e6 0x20561a984fe9027 0x137a40bc0bf021d)) (q (w 0x15dc2e34819894e 0xd1c211481b84c2 0x10241288594903b 0x20860c786ec903f) (w 0x1652411c4050875 0x171215dc2bd0576 0x48a15ec53d059e 0xb743fb482580ee)))))) (q (q (q (q (q (w 0x209e0bd82728fef 0x432414c5750835 0xbcc2f2482b8282 0x15e4287482d8972) (w 0x1782418c433105f 0x70c18448338a9a 0x2407f48358382 0x15740e348378016)) (q (w 0x20ee26084369073 0x20f620584bd086d 0x168407d840d0879 0xce40ec8276907f) (w 0xc0426185f09083 0x13c14448438b42 0xf5c2b24845809a 0x155c2ac877c908f))) (q (q (w 0x212627c851e8aaf 0x482425c2090331 0x2114425484d808a 0x3e421e8289050e) (w 0x213e2b9850e9097 0x124c428c3ef09e5 0x80407a819890a7 0x149242ac285050e)) (q (w 0x145c144485786aa 0x3841444517887a 0x484010811c90b3 0x21760c9828490b7) (w 0x17fc2ec849101b1 0x218617d81c690bf 0x218e2cd83010509 0x1472432c4e90875)))) (q (q (q (w 0x17f442148678a96 0x21a629c85009087 0x1cca435c54d0e2d 0x80c3c6486d8972) (w 0x21be02385208f1b 0x1cd2438c0d3084d 0x164413748738972 0x21de2cb852090eb)) (q (w 0x1a43cc59104e5 0x130c21c46178c2e 0x21f60ef850090f7 0xc2243fc1970511) (w 0xc1c18243098566 0x22061068284860b 0x166c2d883070bde 0xa2c10482889107))) (q (q (w 0x167c42e48858492 0x221e2cf828a90bb 0xc2614588850611 0x9ca442c36b0705) (w 0x130c3a547ff8ffe 0x5fc17482828e97 0x222e2a6856c9113 0xa2a446c2010505)) (q (w 0xc24138488f860a 0x166c44743098492 0xc042cd828a911f 0x92444187c89123) (w 0x225624884249127 0x225e17082d9038d 0xb9a433c35510cd 0x2032173c1c1038a))))) (q (q (q (q (w 0x17ba44cc897040e 0x223419b489b8b1a 0x1694416488d85fe 0x227e1aa837c913b) (w 0x1402450c53b0fb1 0x22962ea88a38b12 0x17ce2f985810be9 0x224221fc449087d)) (q (w 0x19c3d045f5851e 0x1fbe2cf87ee8f43 0x1a195c32b1131 0x183400346158c2a) (w 0x1e30980068c1b 0x6fa309c647037d 0x19340df46478c92 0x192632b8246837f))) (q (q (w 0xe32123c659048d 0x19fc1c6464d8cfa 0x1966341838c8caf 0xe3233ec6850719) (w 0x1a7427b438d8d0e 0x1a0e35084f68cff 0x13da342c69b09ed 0x1a6427b46878d3e)) (q (w 0x1a6635885ae89ef 0x16ba34dc6b50b5d 0x1ab431e45af8d66 0x184e35686128c7b) (w 0x13da326c6ad0c99 0x1abc32e44f78d5a 0x1a7635786a28cbb 0x191a306c6af0c19)))) (q (q (q (w 0x1abc32b46478d5e 0x1a1635786848caf 0x18d230ec6ab0c39 0x1aac32046358d56) (w 0x19b6355866c8c83 0x192233bc6ab0ced 0x1aac33f46498d56 0x18de35486368cff)) (q (w 0x1a337c6a90cdd 0x1aa40df40078d52 0x19663548658837f 0x18a2311c6970c45) (w 0x1a5c33846298d2e 0x19e634b86788ce3 0x19f230ac6970c29 0x19a431d467d8d2e))) (q (q (w 0x18b6334862c8c77 0x1992322c6690c89 0x19a431846658cd2 0x19a63f782828c63) (w 0x212a18fc31f0655 0x15ec131432b8b42 0x1a7e43485ca8d2f 0x1f0a350c2cb0dcd)) (q (w 0x1482351c2450486 0x1aae0c786a98b3e 0x1ab625f84c50729 0x9ca357c1e70bb1) (w 0x1e02358c173049a 0x34400746b3860a 0x153438046b58196 0x212e117831a8fdf))))))) (q (q (q (q (q (q (w 0x1b6a448c0f5001d 0x16c0d548998596 0xc0c19b48a7845a 0x2182181c897063e) (w 0xce419982350476 0x218617f8336863f 0x22a618f8897046a 0x9ba181c3030665)) (q (w 0xff43e048ab8056 0x1e7c13048ad87fe 0x17640ef87848f3f 0x60c3e147858bba) (w 0x16c42f848af8302 0x22ce2a5856c9163 0x8ee11d8235038d 0xe323cbc49f0f2d))) (q (q (w 0x137245ac3e107c6 0x1a9429f48b78942 0xff420c48b98cfa 0x1fae09e87ea9177) (w 0x137245ec475082d 0x69245fc475093e 0x166445848c1830e 0x231623a88b69187)) (q (w 0x231e05d80e30211 0x6aa464c28f0fe1 0x16d42ec48cb80a6 0x6fe0df8660919b) (w 0x12543b742d585aa 0x23462fd88b0919f 0x143a469c4730831 0xa3c14348d58a9a)))) (q (q (q (w 0x23661f184e091af 0x43246dc2f50bc9 0x15aa46ec05701ce 0x196c16848df8a9a) (w 0x172c2e182a90c26 0x238e2d485c691c3 0x178a472c5990bed 0x179a473c1f103ea)) (q (w 0x1dca474c1f103ea 0xa3c13848eb8bf6 0x111421d48ed8492 0x3ec00748ef880a) (w 0x7342e548f181fa 0x23d616288e291e7 0x43a47bc03f0a25 0x143a47cc0590182))) (q (q (w 0x1b9a47dc3c7079a 0xb7c47648fd85be 0x23de01e88f691ff 0x1fc2480c1250275) (w 0x121a481c28f05be 0x196430786930176 0x16b42f249058d02 0xd9c28e490785da)) (q (w 0x242e29c85d49213 0x12a426f83c50bc1 0x235e12488d6921b 0xc62017c02f001d) (w 0x2402487c2c505d6 0x73c479490183e6 0x24462d088d691e7 0x178a489c2ef0635))))) (q (q (q (q (w 0xe7439b49158b5a 0xb343e147378732 0x85410f864e922f 0x246e2c485f69233) (w 0x16841b480fd0879 0x247e0bf81a6923b 0xe0a490c3550871 0x23e4307492386ce)) (q (w 0x1a0246ec8dd118e 0x22f224fc4a9093e 0x11f426e48bd87fa 0x249e06a800e924b) (w 0x1d32494c3610729 0xd9c21c474d880a 0x249e06689269257 0x24b61c1802506f5))) (q (q (w 0x9c2497c0cd084d 0x83c2b148ab9156 0x230e46187bf1263 0x10e2499c4690b75) (w 0x178249ac36901fa 0x86c48949378b4a 0x23ee47d84de9227 0x1a9249cc04106b9)) (q (w 0x143a352c33f0ce2 0x23ec49dc3c50782 0x24f625584de91f7 0x171249fc1890509) (w 0x12241ca49418596 0x7c03d4943891e 0xa0a04ec09d013e 0xee403d494581c2)))) (q (q (q (w 0x26404f81dd004e 0x27e032800e80f7 0x17f417e82dd1081 0x21062cd880c83bb) (w 0x10aa273c4e309cd 0x166c18149478922 0x167c43f43038602 0x21be022886e90ff)) (q (w 0x25261448045023d 0x175a4a5c0f90875 0x150c2ee494d8a86 0xc0e2fd8302929f) (w 0x179a4a8c5fb1019 0xbcc25689538a9a 0x474021812292ab 0x25661ef837e92af))) (q (q (w 0x136a4adc58309fd 0x52440c495d894e 0x220610788809033 0x10aa4afc0d5104d) (w 0x226c4314961868e 0x3a44dc1930aba 0xa1c14280a90096 0x25962a985e092c7)) (q (w 0x16e24b3c4050845 0xc142f985f11102 0x2076227881c92d3 0x21ca4b5c44f12c1) (w 0x12442ee487381d2 0x22a60ad88a892db 0x13724b7c0b70ffd 0xc724b8c477093a)))))) (q (q (q (q (q (w 0x178a4b9c2cd11e6 0x118c20c49758b4a 0xb4212446388b6 0x51c3f249778846) (w 0x1d4e228875292f3 0x165c2ad83630a39 0x24224bdc4f906c7 0x13142f9497d8b3a)) (q (w 0x26061a5837c92ff 0x5f24c1c59d0879 0x16743b4498583ca 0x5cc14d82768ed3) (w 0x16c417085d6930f 0xec421349898a86 0x50c26e43b1884a 0x2636114831a9317))) (q (q (w 0x10ea4c7c48f0855 0x13aa4c8c437009a 0x17c24c9c3df0936 0x261a2f6c5ed1262) (w 0xdac1c0493185be 0x13e40c88876932b 0x2dc3d5487786d6 0x26662a68974932f)) (q (w 0x25824cdc1410631 0x7a42a4496181a6 0x267e20487aa933b 0x1e6a4d0c4f909fd) (w 0x17fc3bf479b897a 0x12fc2db84709347 0xf441e985f288e3 0x26464c8800e934b)))) (q (q (q (w 0xdf24d3c58b0ba9 0xb343f149a980da 0x26ae115856e8fc7 0xdf23b4c40d0ed1) (w 0x3dc21c806507a2 0x26be25384dc935b 0x259a4b0c45312c1 0x102c21d4967868e)) (q (w 0x13fc4c284fa9363 0x63c0d949858b1e 0x267e065899e9367 0x3d44dac0650241) (w 0x252607a8948936f 0xa0a4dcc22b062d 0x124421149bb8602 0x26fe2fc8746937b))) (q (q (w 0x63c14449c18922 0x271606982729387 0x96012802d023d 0x982411c5a11045) (w 0x32413949c78482 0x1dc09049c982e6 0x78e0f1817c9397 0x273614881730f95)) (q (w 0x273e06480cf001d 0x9ba4e8c2070ac9 0x1dda125c1730496 0x167c14247778466) (w 0x27561fd843293a7 0x1aaa3eac59f0fa9 0x31430b49d789f2 0x11f43fd49d9817a))))) (q (q (q (q (w 0x122c205879a93b7 0xfa41f783948f37 0x2106182884093bb 0x17540f382b3038d) (w 0x7c0d649df8bb2 0x1a8c130401f8052 0x278616785c68d47 0xfec4f1c0e90861)) (q (w 0x3e4225843893cb 0x275e29989d693cf 0xd7a3b7c48f0edd 0x1ce421849e98782) (w 0x140a4f5c4b905e6 0x25bc20c49ed8676 0x1d36222874c92df 0x240a4f7c4c313cd))) (q (q (w 0x80c0d749f182e6 0x27ae07489ea93e7 0x27d60c680ad01fd 0x21224fbc3470851) (w 0x50c08448498326 0x1dae3b5843093f3 0x1eaa4fdc1771009 0x176a4fec405088a)) (q (w 0xc7423985390582 0xf940a884e10ae2 0x13e448449ff845e 0x152c24d85f29213) (w 0x280e23e87489403 0xb5e14d82d70495 0x15aa502c4530f55 0x50c4d74a078a96)))) (q (q (q (w 0x282e12782849413 0x2092506c35513ad 0x283e14c882588aa 0x236208cc0770231) (w 0x19bc3304a1188f6 0x46a330c2d3067e 0xf442794a1380ee 0x121e1cd848689e7)) (q (w 0x24341e085750f99 0x21262cf8848921b 0x28562cd830112a1 0x22523b4c0f30ed1) (w 0x47244ac4050886 0xedc2a44a17852e 0x26761dd899c9433 0x259a4c4c5fb1311))) (q (q (w 0x114c4cf4967888a 0x1da62268768933f 0x244a4e4c29f1391 0x16644614913828a) (w 0x226e2cf889a9187 0x145a454c5ff1151 0x166c4b445178b3e 0x36c00580de92d3)) (q (w 0x36e12689c88017 0x1cda06fc3071135 0x5ac48147378902 0x11d423d838c9137) (w 0x60c02b81a69393 0x286e2fc87be8307 0x287620180e50865 0x287e2d8859b0b29)))))))) (q (q (q (q (q (q (q (w 0x6ca510c0e50861 0x372511c063031a 0x1092512c00d0012 0x1096493842906ee) (w 0x289e1c68479082d 0x28a624087ed082d 0x105c2e3801b122d 0x189406349178832)) (q (w 0x72c0b44a2b8c16 0x11440ac8122945b 0x26764ce8030945f 0x1ae2409c4ad1025) (w 0x13cc2774a31828e 0x7bc0fd856e89e7 0x25962ba89649467 0x15ac2b781cf1171))) (q (q (w 0x12c0278438946b 0x10c0238438946f 0x16741b3883c808f 0x16ac25785e0907b) (w 0x3a425c876a9473 0x3a425884309477 0x28fe33d835e947b 0x1df2469c8d309d9)) (q (w 0xe52520c4af096a 0x10a21f6c3f307da 0x3a441543f38b1e 0x137c1cd84dc9057) (w 0x291623384ca9487 0x6d24cdc2f31335 0x1b52523c063031a 0x19643494a498532)))) (q (q (q (w 0x14c44844487890e 0xbcc0a483189213 0x293603f813a9497 0x63c527c5330a3d) (w 0x182c30d4a5189f2 0x240252ac05f14a7 0x1854307864f0c56 0x192c32081849203)) (q (w 0x295e25a85e6830b 0x1a6452cc4a50bcd 0xf6c1ca46998afe 0x17ec4a888b108ce) (w 0xb7c4758757076e 0x262417e4a5b8b36 0x10ea52dca5b14bb 0x297e20685a101f6))) (q (q (w 0x3a434c59110d1 0x1e840da8a6180de 0x16342ea47a18a6a 0x16442c38a4e94c7) (w 0x28dc0238050949f 0xa5c143404781ee 0x1462c9858501f2 0x120a411c0f91045)) (q (w 0x15aa241c64d0d22 0x1a462a985e10786 0x28de0e081c505c9 0x1fc2532c0e70c1d) (w 0x11343d64a678522 0x29a60518a2a8f5b 0x29ae251849d0d01 0xa0c35981890fb9))))) (q (q (q (q (w 0x33c149882694db 0x29c618285f694df 0x10aa4e1c59f1385 0xd240688a7388a6) (w 0x278e25c89e294eb 0x106253bc59f14a1 0x19dc1af4a7988fa 0x3e41444a7b8d02)) (q (w 0x484054812294fb 0x2a0609f810c94ff 0x28ea541c0c30215 0x248428a4a858a9a) (w 0x2a1e00d87d89243 0x28ba544c53d0ef9 0x2a2e0368a2f81a2 0x27b2546c0d10245))) (q (q (w 0x16c0d449ed82c2 0x28fe30b8a3e951f 0x1f5e14683550fad 0x2542548c59f0a4a) (w 0x12c42649518b2e 0x2a4e07c8120909b 0x25da54ac1410f75 0x10ea4bbc491080a)) (q (w 0x7f43be4a978f32 0xb0c16486509533 0x2a760b281aa9537 0xc72529ca5300b9) (w 0x3e41414a9f83a2 0x2a8e45781a49543 0x1df24a2c2e91289 0x16942e24aa58aa2)))) (q (q (q (w 0x2aa61658a4a954f 0x1442555c16104c9 0xfe420c419d833a 0x2abe015817c955b) (w 0x69a558c24304bd 0x30c3cf4ab38a1a 0x2ade1768914956b 0x2ae61e08965085d)) (q (w 0x1a02484c59d1211 0xfd42764abb91ba 0x259e239896689db 0x2af62d3845b0b85) (w 0x137426f84771169 0x2b064b384dc957f 0x2b0e07280eb0c2d 0x2b162d482c70b89))) (q (q (w 0x1df2563c2910515 0x16944194ac9839a 0x2b3619d87949597 0x15aa30ec61d0c95) (w 0x2732567c39b074a 0xe6c2b84ad1816e 0x2b56174831895a7 0x15aa56bc0b7101d)) (q (w 0x2b6629d85c30736 0xbb617882ed0c9d 0x28a2427c84f0e81 0x8bc3dd4adb87f6) (w 0x2b7e1e4838c95bb 0x26e2570c1330631 0x8ac3de4ae38596 0x2b9e2b9851095cb)))))) (q (q (q (q (q (w 0x1df2574c54d1066 0x14c428e4aeb878a 0x7542b84aed8b3e 0x2bc622689ca95df) (w 0x42a579c3c90add 0x6a257ac05701d6 0xd7c01c8af78082 0xf341e1856e95f3)) (q (w 0x2bf60a5884a95f7 0x10bc57fc03f14d1 0x203a580c3fb0e6a 0x27a45794b038282) (w 0xfc30b867b15f2 0x2bce1fd8735085e 0x5a257cc5f91161 0x6a40d28107153e))) (q (q (w 0x185c1ad8432820f 0xbb452b4a9f9586 0x2c1619f87d90ce2 0x91c15582a5062d) (w 0x19cc19f8a26854b 0x10bc1e48936944f 0x1a4c2424b07896a 0xe2c24246598cb2)) (q (w 0x10cc02b8af69613 0x171a57bcac30c2e 0x1a02585c4790b4e 0x290c26e83c108ea) (w 0x2c361fd84df085e 0x1b72587c2df0db9 0x91a588c6e90bea 0x7bc0c342478556)))) (q (q (q (w 0x362155c1a70356 0x2c4e47f89030056 0x10cc58ac041034d 0x178258bc0eb00ae) (w 0x61a58cc5db0b46 0x28b40b481a90372 0x19141554b1b8556 0x14341e4838d163b)) (q (w 0x2c860728608963f 0x42c1e380590fb1 0x118c1cf80e90866 0x27941fd84190836) (w 0x105c1cc84e09647 0x28b458b4b259392 0x2bde31d8af70c2e 0xbac18c82a70271))) (q (q (w 0x1fe10a891900fe 0xa8c28585af0afd 0xc7418d8107054a 0x185451f863900fe) (w 0x237402b805b0c42 0x120436e81411056 0x2ec57b8433071a 0x12e41fd82550182)) (q (w 0x279421983c708b6 0x16be1fd8b2301d2 0x1a6a503ca070bed 0x142c457857f12e6) (w 0xc6c08382a50546 0x16c51e807f063a 0x2bdc0a088dd0c42 0x15c51f86150c72))))) (q (q (q (q (w 0x2ec06083fb0866 0x12e436e882b04aa 0x10cc1e38b230b5e 0x1fe4f283fb01d2) (w 0x1204083c8fd11d9 0x28f412a8af7071a 0x2ec06080b707f6 0x69c51681a8854b)) (q (w 0x86447988e08b5f 0xc2c12a81070ae2 0x19cc19f83990742 0xfec20b825515ee) (w 0x10cc1e380b7054a 0x1fc1fd80c10176 0x1fe4f28b2301d2 0x1f62152c0170c11))) (q (q (w 0x10cc08583c7002e 0x23b600b810e91c3 0xe7c39a846311c1 0x2bde1fd84190836) (w 0x1fc36c4b1781d2 0x2c8e592838c80ff 0xb4a592c5c104c9 0x14342f341bf837e)) (q (w 0x2ca628682aa964f 0x2cae49b83c90ef9 0x2382596c3570ef9 0xe7c2318af51642) (w 0x27941fd84190836 0xaaa590c07f1006 0x191c1e6863f0a1e 0x69c0d581ef0efa)))) (q (q (q (w 0x23e4099810a965f 0x279459080c100b2 0x28d43228b289643 0x2b7a594c1a7071a) (w 0xbb42f285e708be 0x7f45954adf8c2a 0x2c5a595c9370e66 0x2c843758b318186)) (q (w 0x17d436b407f80fe 0xd7c284857e9667 0x2cd61c5845f1472 0x5c00e822b0355) (w 0x6942868186966f 0x2cee07686089673 0x12fc1ca4b3d807e 0x1cd459b8b3c967f))) (q (q (w 0x106420d839f085e 0xba446b4b4187f6 0x268c2c085a30bca 0x745598a7a9687) (w 0x24dc1e487d9002e 0x3845a186d508f2 0x10bc01f839f08e6 0x2ccc364873507f6)) (q (w 0x1b243688b410d96 0x106420d873501c2 0xe7c59d4b3387f6 0x10bc39a8b3b807e) (w 0x2c9c3864b4187f6 0xa0c14482e90b3e 0x1bec0bf82930492 0x2d0e1fd842f01c2))))))) (q (q (q (q (q (q (w 0x19240c38b351659 0x19e4323863f0c96 0x2d0c483821f1232 0x740d581a703de) (w 0xe7c5a08003002e 0x1cd41fd842f007e 0x1e76149879c8c93 0x69c2858b1d0d05)) (q (w 0x2c7658886fa8d07 0x38458e8b371675 0x10bc20c841b0c92 0x1fc599873507f6) (w 0x18ec28585ae8c93 0x29c22f86730afe 0xe7c30487d9067e 0x8b41f34b2d807e))) (q (q (w 0x1a240d58b29166b 0x69c2868a390c9a 0xfc1cf8b2d003a 0xfec21783570e6a) (w 0x15fc2848a388d13 0xa943ec80a708be 0xe7c1ab8689002e 0x1cd41fd842f007e)) (q (w 0x18f431d8b1a8d13 0x18f619f866b0ce6 0xf24111853f0ad5 0x1a7433c835f13d2) (w 0x6ac155863f0c86 0xfc1cf863d003a 0x1a7607682a48c7b 0xfc1cf86890c7a)))) (q (q (q (w 0x18f639a83fb085e 0x1ca439785811345 0xa7412485f50512 0x268e14b89ba8d13) (w 0x182a344c6890e0a 0x74516863301da 0x1a7401f81a9034e 0x11cc070868902fe)) (q (w 0x10bc31e803f073e 0xd7a31ec73507f6 0x1f6433b801d1566 0xfc49b83c90d02) (w 0x1a2639a83fb085e 0x1b6c34ec30b1621 0xe7c07086891377 0x1a2631e84790e6a))) (q (q (w 0x1f641e489371375 0x18f423c8689002e 0x38403f8b330c92 0x10bc20c841b073e) (w 0x2b7a31ec73507f6 0xc4452b46498c2e 0x1df41e083c909be 0x1df2188c907042a)) (q (w 0xc42344c3570302 0xe7c23a87bd043e 0xc4636e83fb085e 0x1f623dec0e11639) (w 0x28b623a839f166e 0x28b452bc3c11031 0xfec21783110f7a 0xf2453d43118e6a))))) (q (q (q (q (w 0x1b5452d86d68f7b 0xc041434ab38d92 0x2cf42174adf852e 0xf242868a7a9623) (w 0x5fc14182e90bce 0x2c4400b801d034e 0xfc36280e1053a 0x1a72588c6db085e)) (q (w 0x2c4436d873501c2 0xfec39a807f0622 0x106c31e8475073e 0x254a188c3fb0832) (w 0x148231ecae91112 0x1f6c199469d832e 0xbfc0e347db8bb2 0x2c46143888985f6))) (q (q (w 0x2c6e00980190355 0x2c9a58ec2930da9 0x192c32082ab05e6 0x2c6c0d38215043e) (w 0x29a401f80130032 0xc4403f86dd120e 0x1cd41fd842f007e 0x4c00c891e964f)) (q (w 0x3841248b010f3a 0x247e38886cb0e6a 0x2c04594c22b1635 0x1fc593891f165b) (w 0x2c7c49b4b338622 0x2dc083848108f2 0x4c00c81a7007e 0x10bc12a83111602)))) (q (q (q (w 0x2ccc03f873507f6 0x115408e4b1f84aa 0x2cee10b864a9667 0x105c217801b15fd) (w 0xc4403f83fb0e6a 0x2c7e58f825515ff 0x2cf60b182c904c9 0x9940d5830d1011)) (q (w 0x2d0600b801d04c6 0xb240d281fb0c95 0xbcc18b85e704ba 0x2f430786151232) (w 0x2d0432441fb818a 0x192620d8b3d073e 0x2d060b181cd04c9 0x192a46dc5ad11b5))) (q (q (w 0xe325a1cb4111d2 0x179c2f283c90b56 0x58c15281aa968b 0x2d0c5a282f70c96) (w 0x106420d839f11b6 0x10bc01f86170c1e 0x19625a1c73507f6 0x17942f385ab0792)) (q (w 0xbb4338833e968f 0x3b45a14b49968e 0x20cc1554b4b8e6a 0x7340f7864b0c82) (w 0x6ac0d385770486 0x59400b826304ca 0x10bc01f841b1696 0x179a5a6c73507f6)))))) (q (q (q (q (q (w 0x2d3e32582f70aaa 0x192c12f82f71011 0x2ce25a8c65f05a6 0x121259cc1b90446) (w 0x2d4459c8a39159e 0x1b7448381fa959f 0x1cd41fd842f007e 0x2cca593cb27169a)) (q (w 0x1b240708b33852e 0x1bfc3c98735016e 0x2c7c03f83110d92 0x1b1258fcb270616) (w 0xa5c5884b3980fe 0x150c2ec85810b1a 0x2d3616085ff0bba 0x3845a1824504c2))) (q (q (w 0xfec20c84730e6a 0x5945a6826496a3 0x11cc39a80e116a2 0x28fa5a6c3fb0832) (w 0xe1c1cc83a111be 0x19cc05e80c5067e 0x236c5a748df93b2 0x2f4062860f02c6)) (q (w 0x1cd41fd842f007e 0x10bc01f88de969f 0x2b3a46fc73507f6 0x2d3c46f841711b6) (w 0x1a54307830b0b7a 0x314306863f13b2 0x1cd41fd842f007e 0x2c9c59c8b4d017a)))) (q (q (q (w 0x1c3a46fc6e3163e 0x106c1cf842f1692 0x2caa567c3fb0832 0x9845678479058e) (w 0x5940b18b43048a 0x106420d839f085e 0xb3c5954acf87f6 0x90c324870f08f2)) (q (w 0x2b3c1318265048a 0xe7c39a842f007e 0x2b3e1fd84190836 0xaac286893705a5) (w 0x192c30986410cb6 0x6ac12181ef1682 0x5c1318265034e 0x1cd4217803f02ca))) (q (q (w 0x2d2c593c3fb0836 0x1192567cacf0616 0x4dc1e4868108f2 0x169439989371452) (w 0x236c0fd870f026f 0xfc06280bd0c1e 0x1b540ac8b3283f7 0x183c0fd81370e4e)) (q (w 0x2b3c05b80c5017a 0xfec217803f01c2 0x1fc46f8b1f0e6a 0x7ee47f86c8826f) (w 0x178412383c90cf9 0xaaa123c5771012 0x69c32586890c82 0xf0409884de88cb))))) (q (q (q (q (w 0x88c2324689968a 0x22f4474847b11b6 0x6c00c8b1b082e 0x10bc01f8b010026) (w 0x1fc188873507f6 0x1cc43ec4809826e 0x16b415185e491bf 0x11ec23a8a7a959f)) (q (w 0xf245828660963f 0x98446f8acf163e 0x5940b18b43048a 0x106c39a842f007e) (w 0x106423e847b08ea 0x2c9c5a1466187f6 0x198413182450c92 0xfec217803f0832))) (q (q (w 0x1a244e446498e6a 0xe645a2466188f6 0x105c26e84db0262 0xfc32489d90cc2) (w 0x202439a83fb085e 0x41c3814137826e 0xe7c0b286088c93 0x6aa404c03f0d13)) (q (w 0x192c48c891314a6 0x244e01f860f0c2a 0x188c1c584611499 0x8a4186831308ca) (w 0x69c0d581ef1232 0x9941218913002e 0xe7c59e880904c6 0x166c56f4229807e)))) (q (q (q (w 0x106c1cf8608861b 0x10bc01f83138832 0xb4a1c5c73507f6 0x184c232865b08f2) (w 0x69c0d58b4103de 0x994121838b002e 0xe7c114868904c6 0x10bc01f84190836)) (q (w 0xcfa1c5c73507f6 0xe7c24286930cde 0x19ac1ab84f68c47 0x16fc2bf833f0fb2) (w 0xe2a311c39f0c46 0x1fc188873501da 0x294c0a283148717 0x246432581a905de))) (q (q (w 0xc5645786150c1e 0x192a32dc59b0519 0x14fa111c2230432 0x11e43404689874a) (w 0xc1432d46938902 0x8861108b3a9013 0x96448c81d70629 0x293218ac6150486)) (q (w 0x294c0d34adf82a6 0x183c325822103de 0x2ac61638ab0960b 0x192a58fca530555) (w 0x1b22593c2eb05de 0xc142fa8283052e 0x247e48f86fa9657 0xa4c124889304e1))))))))) (q (q (q (q (q (q (q (q (w 0x2c261c38b089667 0x5142bf82590639 0x6ac0d28a530a16 0xb0c12182b09677) (w 0x2cec10f8919164e 0x1854307845f08c2 0xb0c48c8aa2843f 0xe9418a825f0592)) (q (w 0x185410f8485074e 0x26e210fcb09147e 0x2a8e0b1825d164e 0x1a5430783fb043e) (w 0x28c01f80c513b2 0xf041e489aa843f 0xb2c5858481071a 0x87e01f89d9043e))) (q (q (w 0x2a8e051860f1545 0x97c16482c31225 0xe8c51f8aa3062a 0x31430483870742) (w 0x87c20b803f0146 0x7e409d421f87f6 0x7c409d431583ee 0x244e18a81a503e6)) (q (w 0x293648982f91499 0x7cc0f881530275 0x2cd42b541f38442 0x117c2bf85090ada) (w 0x2c2451f84850a7e 0x4c40494aa3807e 0x6a4529807d03fe 0x15fc28481f300fb)))) (q (q (q (w 0x1a6c457864b024a 0xfc307862f0c56 0x54c097809083e7 0xab41168ade8123) (w 0x4be0de857f055e 0x15c409785090ad5 0xe941cd812f83e6 0x96c5518389074e)) (q (w 0x1884353868f02c6 0x2c2451f860f0c5e 0x7ce051803f0d2a 0x7fe4578b050349) (w 0x15ba347c08b0add 0x1434347813b010e 0x21e0d581a514a6 0x1a3e11081531499))) (q (q (w 0x7fc0dc82f9010e 0x18bc31086670486 0x4ea043ca3f0c1e 0x22404282210546) (w 0x1a0c2858a53034a 0x1184043825f0afe 0x28fc307848508be 0x1a3c0eb40879612)) (q (w 0x90c12c812503fe 0x18bc31586210cce 0x142c0d241d78c1e 0xb4c34d81cd0afe) (w 0x224042813a85f3 0x1a0c2858a53034a 0xaa415182a70afe 0x75c12f82f9010b))))) (q (q (q (q (w 0x21c1c483a7074a 0x1a545848a3f03e6 0xfc051860f0cbe 0x67c0488314810f) (w 0x1f6307862f00fa 0x8840f881531201 0x16a4092864b00fa 0x58c12d80790afe)) (q (w 0x183c317862b0c3e 0x88457940798146 0x18fc1558a530c1e 0xfec217803f0c1a) (w 0x1a1c03c8ab10e6a 0x1a4c1e083c906ae 0x2764043848108f2 0x28c06286150c1e))) (q (q (w 0xfec217821f007e 0x172c09740798e6a 0x18840b1825b04ba 0xfc51f860f0c5e) (w 0xb3c17c407d8146 0x214307865f03fe 0x28fc03e81d704be 0xe241cc83a10746)) (q (w 0x1e420b8609070e 0x28c01f80c513b2 0x1cd41fd842f043e 0x1e61c5813700fe) (w 0x1f61c5807f1659 0xe842b8408580f2 0x247a044c399010f 0xe2c09b807f1376)))) (q (q (q (w 0x21403c873501c2 0x1b5444b875080f3 0x2461d085ca810b 0xb0c18784f70d31) (w 0x98426f866b0cde 0x1cc41e083c9067e 0x8a45168003048a 0x11d439a83fb085e)) (q (w 0x2a72097c41508f6 0x1a1a0cfc609054a 0xb4c154857f11be 0x19cc33881630cca) (w 0x91419f826104c6 0x7bc23241d78006 0x2d0413181a70486 0x1824152819f02ca))) (q (q (w 0xfc20a812f03ae 0x11d439a83fb085e 0x244c0c3412f88f6 0x90c12d8125034a) (w 0xabc156813a833f 0x4ee0cf857f0d36 0x61c12d81bd0d31 0x51c52981a90356)) (q (w 0x18ac003813b0262 0x28c306863f0c1e 0x1cc41e483cb0d0e 0x10bc01f80a30c2a) (w 0x96c1108b1e800f 0x183431f860f0486 0x6ec344856a8277 0x1a9c09d857f0d36)))))) (q (q (q (q (q (w 0x1c05186150d0e 0x272439883c10792 0x4bc20d80c513b2 0xfec217803f08ea) (w 0xe6426d40078e6a 0x105c05180c50c12 0x10bc01f80070832 0x4dc03c873507f6)) (q (w 0xe64513400780fe 0x136c06289d90782 0x1c23e8419082e 0xfec39a842f007e) (w 0x1f603e800780f2 0x2caa097c7570dd1 0x192409787051312 0x640d3817f0dba))) (q (q (w 0x1cd458080e10026 0x1c18880b700fe 0x1e423e847300fa 0x1c57f4079826e) (w 0xe458a400780f2 0x276403cc0ef0866 0xfec25b84b1071a 0x15c4269865880fb)) (q (w 0x118c59e839f1172 0x8ac57d84190836 0x2bec04487d8825f 0x2b4a09bc4b1018a) (w 0x105c09dc659074a 0x2bec1fd84b1026e 0x140401481e2833f 0x2bec22d813a8377)))) (q (q (q (w 0x22d4043838c8277 0x15c41d088b8810f 0x58c12e831d09ae 0x2bec04389d900f2) (w 0x12741fd812f0456 0xc7412e8078810f 0x105c4e484d513b2 0x4bc1158afb010e)) (q (w 0x8ac097819f07f6 0x2342043c00707f6 0x1ca2097c59b0602 0xc0436e419f8bfe) (w 0x126c374859b1162 0x17ec2fc870a83af 0x78c0cf871083c7 0x129c37381d7033f))) (q (q (w 0x1c25c8087000e 0x75e25b838c810f 0x185a0f1c2450c2e 0x10cc25b838d01da) (w 0x11f40f182610c46 0x106c23184190902 0x19b411141e387f6 0xd401e81a9067e)) (q (w 0x90c3ec83c70866 0xcfc338868683e7 0x10cc1e6803d0a2a 0x16fc31187d90afe) (w 0x11f40f181f304c2 0x106c23184190902 0x119459741e387f6 0x15ec12182cf03de))))) (q (q (q (q (w 0x98c13281a70356 0x78c0008165002e 0x106420d84630902 0xe8403e41a787f6) (w 0x9642bb84150b92 0x120403e41e384b6 0x96c0f1841700fb 0x17c20f1c1a707f6)) (q (w 0x172a0f9c59b0602 0x4cc049421f84ba 0x69402e843303f2 0x7fc58282ab06be) (w 0x97c16382cf0c9e 0x182c30d8615043e 0xe841d1860d0c7e 0x19ec19f83870732))) (q (q (w 0x2f406289d90ce6 0x69c20a83fb03c6 0x7e606287d88127 0x13dc2bf85a90445) (w 0x145419f866b0cda 0x10cc01a803d0352 0x3140fc83c7079a 0x974585809107f6)) (q (w 0x78c20a809300f2 0x1c04381a707f6 0x27640eb407980fe 0xc5c09a831c8123) (w 0x54c09c40938456 0x1df4092821703e2 0x6a433f857f0b52 0xe4020835b0076)))) (q (q (q (w 0x18c431680ef0866 0x11f41fd8693071a 0x24c25b848108b6 0x1f40b1825d0122) (w 0x1e420b845b0902 0x1fc0d380bd03c6 0xee1fd8087000e 0xe7c23184a70cb1)) (q (w 0x12dc1fd84190836 0x8ac09d4079800e 0x1ffc3d4888e80fb 0x2c741248087904e) (w 0x24638186d50e5e 0x4e625884b7150d 0x105c044c22b0112 0x7ca03ec3fb00fa))) (q (q (w 0x4ee38286fb0b62 0x23fc3658b330e21 0x24403e819f0276 0x1fc25c80b70936) (w 0x129c03c803b000e 0x157450d4079800e 0x6c51f407d8b2e 0x5640ee833280ff)) (q (w 0x150c0be4091853a 0x23cc0e888c08277 0x197432282d10372 0x10cc1af86750cf6) (w 0x129c003415394d2 0xd42d741a78336 0x31a01ec433007a 0x1042d786390c52))))))) (q (q (q (q (q (q (w 0x1407784330072 0x16a40a985ca81df 0x29433a86850afe 0x29a4219807f06be) (w 0x12dc09c83a101de 0x1c1fd84150036 0x66c590803b00f2 0x18dc1e3803c80ff)) (q (w 0x31c31286270c9a 0x10ca002c0050002 0xaaa01eca6914f6 0x190401e80130032) (w 0x120400284b70d26 0x1e403f841708b6 0x1c590803b07f6 0x81c3fb403d8336))) (q (q (w 0xa740ac8091066e 0x564371407f8bfa 0x77403f85f28123 0x1b142fe809100ff) (w 0x1b7414786e90dc6 0xcdc2c68854818f 0xa5c2cd830103e6 0x1bec3c987050bfa)) (q (w 0x12e406386ff0d92 0x1c24d803b1642 0xf428280b70336 0x324448403d834e) (w 0x31c36289bb019e 0x126c01d8b210db6 0x280c36e819b000e 0x12e40cd8079007a)))) (q (q (q (w 0x1a01ec19b000e 0x66c01e84170112 0x142c343408987f6 0x24640b4857f034a) (w 0x24c16282cd0b7e 0xf1c349867d0c6a 0x28ac53480a50866 0xf4590803b07f6)) (q (w 0x12040cd800708b6 0x116c24080051652 0xec00383fb0112 0x1601e819b1642) (w 0x118c20d84b70fb1 0x1420c8481000e 0x106a003c19b07f6 0xfec01e8005166e))) (q (q (w 0x160cd8079000e 0x25a40b582dd1191 0x1062003c29b0492 0xb7417e403b8186) (w 0xcca01ec3370672 0x8cc11b87f705fa 0x28443ec403d807a 0x9cc43485ca80f3)) (q (w 0xa6c4c381730582 0x24e47e89868113 0xfec20b833b0111 0x2dc04980b71672) (w 0xbf2044c7491672 0x24e1998339046e 0x224052c8030d89 0x1436c40898e92))))) (q (q (q (q (w 0x163429c8a06818f 0x9cc28083230b0e 0xf40b9898710f2 0x6c03c813d09ae) (w 0x128c24e84170676 0xa8405b849b07f6 0x17f40ac807e807b 0x105c19d869e80f3)) (q (w 0x5cc4c388790582 0x1e41fd803d0e4e 0xf624d82a1016e 0xb042e385a303e5) (w 0x1c0c37f85fd0126 0xcba03cc2a10936 0x84c2e582c10602 0xfec20b81371142))) (q (q (w 0x1fe25884b7018a 0xa8403f88250e4d 0xf4253809100f2 0xf604480c7016e) (w 0x129c39481591049 0x31c15080b7007a 0xf636e87490112 0x2dc36289311005)) (q (w 0x2ce401e83fb0832 0xbf43bb833680f3 0x17ec04982e105b2 0x22605b874880ff) (w 0x31c150809100fd 0xf603c803d094e 0xce419982fb0eed 0x225c3bb886080f3)))) (q (q (q (w 0x1ba2049c07905b2 0x1d741c0403d807a 0x4de0ba81b281df 0xa1201ec03d0db9) (w 0x71c12782bf13ea 0x172a09cc59b14da 0xe421941538596 0x15dc12f41a78c2e)) (q (w 0xa4c1488b3883af 0x3a40d3882a83bb 0x26820d3c3fb0176 0x115450941e38a66) (w 0xb0c164864e83f3 0x2dc4e68b3883ff 0x21c37c42178e92 0x9243a480b7000a))) (q (q (w 0x1d2405b89cd03ba 0x30c37f4087842e 0x75c2e342178da2 0xe8444c85ca843f) (w 0x21c25b84b1150e 0xf43a483fb082e 0x22604489cc810f 0xe52043c0870dcd)) (q (w 0x156c4ef82218926 0x165c50d88b10aba 0xe52111c5f90b62 0x25bc4b442298a82) (w 0xfec37c86f30bf2 0x2240ee8249000a 0x226043849b094e 0x22e212cc0a50e91)))))) (q (q (q (q (q (w 0x212c35c425b8732 0x1b62153c13d02ae 0x22c417482a7141e 0x1d2405b86e30bf2) (w 0x142cd84a704b2 0x224043803d0936 0x5cc533403d8dd2 0x2c0c06081a6810f)) (q (w 0x69e25386e28113 0x275212cc0b71605 0x17f400342a981c2 0xe3404486dc800f) (w 0x116c25b80070d8a 0xf40d380c70902 0x6343ce40078936 0x33c00780f50113))) (q (q (w 0x31c00389cd0192 0x224c3aa40078492 0x7760ee86e70bf2 0xaae03b8455023d) (w 0x11cc0d3800703b9 0x277a003c6db007a 0x17e40eec5f1060e 0xbac3be42ad8b62)) (q (w 0xc7418c821b044a 0x3d43c1421b8596 0xabe23e86e2844b 0x1a168c9d70e49) (w 0x1b7217cc6c51662 0x1dc44e5431182b2 0xb9c11b85b88647 0xc0403c81f3066e)))) (q (q (q (w 0x9542de86dd0bfa 0x1b6424d8763000e 0x69c17c8311000a 0x1b9c09786dc85cf) (w 0x86a173c49b05ce 0xba4425421b8902 0x86c37385f91162 0x55c35c84b70b36)) (q (w 0xe1e22d849b027a 0x13b210dc1450435 0x20921c4c6bb08aa 0x86c1c48299016e) (w 0x126c239845b096e 0xfd44694389800a 0xe2410d87790d72 0x116c24d83fb096e))) (q (q (w 0x1b9a10dc38709a2 0xb9c2cd821b055a 0x1c01e84730936 0x1bb2003c2f9034e) (w 0x1ba201ec6f7025e 0x38439a4007800e 0x86e55986ca834f 0xcc411982370271)) (q (w 0x279436241398602 0x462173c007055b 0x1d2405b84dd027a 0x20341ed84ca85f3) (w 0xc1453643879162 0x38417c80c68713 0x40400287650e6a 0x137c1f286b88717))))) (q (q (q (q (w 0x1fc1d0c13d02aa 0x1b6408087650dce 0xe2c23e86dd000a 0xbe21c5c00705ce) (w 0xc4a17cc73501c2 0xe6430443a3803a 0x136c20b80a30036 0xfec217803f0e92)) (q (w 0x5ac533401b8e6a 0x1b6436d888f05c6 0x1407087890dce 0xb9c00d847d0e6a) (w 0x5443f243a7800e 0xc542a8851082a3 0x90c164877d024a 0x74131869704ca))) (q (q (w 0x29ec31689d90836 0x2c341e088b50c1e 0xfc0a4881901da 0x11d439a83fb085e) (w 0xe2c1d3801b08f6 0x3a4365401b800e 0xc5607486c8824b 0x1b621c5c0e90da1)) (q (w 0x2221d3c0050556 0x324067800f0492 0x143c486d9074e 0x1b6c39a86e301c2) (w 0x226003801b05ce 0x99420d82450745 0x90400e8262874f 0xba459387810c1e)))) (q (q (q (w 0x106c1d182628797 0xf3600d86e28747 0x270a20bc2550149 0x8dc19b445f84a2) (w 0xe2419185fd0602 0x1d8c18886d9034e 0xf3400d8007000a 0x55c35c401b85ce)) (q (w 0x72459382a68623 0x1b640fc878b0712 0x183c05b80e1000a 0x10bc05e803f018a) (w 0x6c003873507f6 0x7e604483cd05ce 0xe240e483cb054d 0x384002878b01da))) (q (q (w 0x1436c83fb0836 0xa6409042a7807e 0x384191c07708aa 0x1cd421782a7018e) (w 0x7e41e682e7000e 0x1e044801b07f6 0x1ba200dc47d05f1 0x15442b74007800e)) (q (w 0x14dc4ac88188113 0x270c2c886aa83f3 0x12e400342a78a6a 0x1b2c0fd86d485cf) (w 0x6243fb877483f7 0x2dc14d8283158e 0x1cd4070873305d2 0x27940fd43cb800e)))))))) (q (q (q (q (q (q (q (w 0x31c17383cb016e 0x15fc2848a7a83f7 0xf2401f80ed048e 0x11e41fd842f0bc2) (w 0x16943a487350902 0x27c436a40ed800e 0x7ec07680c713ca 0xafc0e341fb85ce)) (q (w 0x7ec43986ca8797 0x21cc36441fb800e 0x6da0fdc00703f6 0x5cc16b85370eee) (w 0x24400d8106879b 0x226c44482248037 0x3b41d0800f0e4e 0x6c05b80c9019e))) (q (q (w 0x143a780c702b2 0xf3200dc2e703f6 0x324067800f00c6 0x6c39a80e10232) (w 0x7ec002874f05ce 0x6e36d86dd018e 0x178a048c455136d 0x14cc0d940ed8aaa)) (q (w 0x273406341078322 0xf244a98a7a8233 0x20b417985ab0bce 0x1cd41fd842f007e) (w 0x1d2420d839f000e 0xfec1738119016e 0x105448b41198036 0x29c12340a38146)))) (q (q (q (w 0x11e453d85090afe 0xbc41e480a30e92 0x1694399893715b6 0xfec217803f120e) (w 0x28e003801b0e6a 0x167c4eb884714a1 0x1c044aa86fe814f 0x1bac3c482a70556)) (q (w 0x10bc1aa80e1000a 0x1c39a841b016e 0x46400d82e707f6 0x7ee4f586c88323) (w 0x1c00d81190322 0xaac17c86fe8323 0x1437580b7082a 0x28d2123c73501c2))) (q (q (w 0x1fbc1be8a3907be 0xbe6153807708aa 0xe7c17c81f90dfd 0x1c041ab82470e92) (w 0x3843c48077054e 0x28c19d873506aa 0x1c00d83fb085e 0x64408c80050dd6)) (q (w 0x1c00d81fb05ce 0x74c12f401b8232 0x4662aa856c8147 0x1a4c33b8acb06bd) (w 0x10bc01f89370792 0x3143e1419187f6 0x10644f08acf017a 0xfc0fe81910fc2))))) (q (q (q (q (w 0x1ccc39a842f126e 0x6c00383fb0b4a 0x2dc155419185ce 0xfec39a80e10836) (w 0x1b8a0fcc29905ce 0x31401f86170cc2 0x1cd420d842f017a 0xb9c00d800707f6)) (q (w 0x29420d41f983f2 0x7e400d825507f6 0xe7c1798b4683f3 0x7ee1fd842f09a2) (w 0x5643b8807701dd 0x10bc1aa81fb0646 0x141fd873501c2 0xcec0c882e7000e))) (q (q (w 0x992002c4d103f2 0xc4c087801d061e 0x10541fd80e5054a 0x1cd2077c03f073e) (w 0xab20fdc2e7024a 0xa9a002c00505ce 0x155c2f342478f46 0xb2452542ab85da)) (q (w 0xe7c32c867d0556 0xa9c37242ab86ae 0x10bc31e83550532 0x1c1fd873501c2) (w 0x2d1a156c29905ce 0x3be1cf86d101de 0x11d41558a5714f5 0xfc1cf890701de)))) (q (q (q (w 0x3be39a83fb085e 0xcdc19788970c01 0x4f417482130f22 0xf2426f85e70ade) (w 0xa5431e8a7b0782 0x3bc1c5847503f6 0x3841cf81910bbe 0x1cd41fd842f007e)) (q (w 0x7e400282ad0036 0x1d22002c00705ce 0xab400d8005082e 0x7440b34005818e) (w 0x211c28f400784c2 0x2674281401b8a42 0xa0c1078846818f 0x63c15389c3149e))) (q (q (w 0xfbc1a2837c81df 0x2407a80d88323 0x5bc40240d98152 0x21d440281c683f3) (w 0x6dc10087c90496 0xecc2a441fb8366 0x7ea109c4ff09fa 0x7b40e341fb82e6)) (q (w 0x92e29d8a8883db 0x15b2153c6b1001d 0xe52155c571078a 0x87408c42ad86ca) (w 0xbe61aa842e85cf 0xf3c1b9430f8702 0x140a191c381070a 0xcbe29b81750696)))))) (q (q (q (q (q (w 0xd160ba834b133a 0x1ee200ec01d0f3d 0x2114007438b894e 0xd1603783448743) (w 0xf1624084790ef9 0xc9e3bb83271415 0xa22230c60f164d 0xd5c3e0446581e2)) (q (w 0x20e439f448586b6 0x21da258c9d3049e 0xb240b344cb8a6e 0x254a269c26104c6) (w 0x7440df44d785e6 0x16c409c44ed8546 0x122c4ef4139852a 0x16c4458822300fa))) (q (q (w 0x10c4070863c80fb 0x13de52e85f08447 0x16c42f783db1161 0x142e1f089048a13) (w 0x4ee27d813b09fd 0x15fe1a5817b09fd 0x1d922c3c52f0d8d 0x142c385a98336)) (q (w 0x222411983308b5f 0x274a2dfc5df014e 0x62c3d0888904a2 0x16bc2df82d90eee) (w 0x161c29384f903f2 0x1dca2d7c0050da6 0x21444b84670452 0x22c44a885090aba)))) (q (q (q (w 0x1b5c2cb898905fa 0x2162de86d30b5e 0x13fa17ec52f0db1 0x122d7c33b1556) (w 0x5d43d445bf85fa 0x149c03b80ef1366 0x1e22e4c2a10bbe 0x17242df407982b2)) (q (w 0x6d22e4c005010a 0xb640c580770eee 0x14bc37a460185c2 0x17262e486e48c17) (w 0xe52306c52f0df1 0x2974458850908ce 0x165c3a88773076e 0x15744a8461f8c1a))) (q (q (w 0x1834310ca5d112e 0x119c1c3461f8c3e 0x165c52e87511162 0x10b426886e90c47) (w 0xa8403c87288c4b 0x1fc0ac862280f3 0x10b431280790542 0x1fe2ae851e80f3)) (q (w 0x187c150860100f1 0x2142e486e50a4e 0x14bc3754079800a 0x172611980a6810b) (w 0x7e43bb818b035d 0x180627c82d702e6 0x1e822d4c5a90b7d 0x22241428327015e))))) (q (q (q (q (w 0x187e2cf818f01de 0x188e1a5817503c5 0x7e42fd85a90c3d 0x1403c852709f2) (w 0x158a03cc6e50b7e 0x14a40024207840e 0x1dca03cc0790b53 0x1fac3c8461f8a82)) (q (w 0x91418946258126 0x11d43de85e08c4f 0x10642bb87cd067a 0xfec3ca83a30626) (w 0xcf629780048627 0x3ac07280110c11 0x106439a813b073e 0x30c27c87950676))) (q (q (w 0x149c1fd86eb0c16 0x23b43044629800a 0x182607580e50f2a 0x15fc4fd888912c5) (w 0x167c14788ff0492 0x18ae293860b09f2 0xa6c29386010e59 0x16f401e86f88c03)) (q (w 0x21cc4f2849b067a 0x1724198403d80f2 0x172609c82950e5a 0x4e417f80a70e59) (w 0x40421685290b92 0xf403c8873000a 0x17262948600807b 0x1bd43ca84f90b5d)))) (q (q (q (w 0x1429386eb0a52 0xa5444486248b5f 0xb8416088970b5e 0xf419e82df1006) (w 0x1294314403d80f2 0xcf400286f30a52 0x3c12882848b5f 0x167c0c782ff06d6)) (q (w 0x1c0431180a713ae 0x30c300c529052a 0x141c18982d08c4b 0xd541d185770bc2) (w 0x1cd421780eb01ca 0x1c92168c00507f6 0xa5429480e101de 0xb4425284af11c2))) (q (q (w 0xfec3ca8419073e 0x143128601000a 0x17ec2ff80790b5e 0x14a431542d1807a) (w 0xc4e00282d1010e 0xa5407780e115ed 0x172439687050186 0x1403c860d0a52)) (q (w 0xc4a01ec03d0bf6 0xf601e82d105be 0x165c0e3818b00fd 0x1fe1a187d080f3) (w 0x94c2ca840f072a 0x944154828c8317 0xd541b5820f001e 0x275c53b80a70b3e))))))) (q (q (q (q (q (q (w 0x1c3431185df1042 0x1429786ed0a52 0x1e40c5800e84a7 0x16c42cb84cb06c6) (w 0x188c0fc82530e22 0x14a4376870d09f2 0xf400285270a5e 0x62e2b1880c807b)) (q (w 0x28404c82050479 0x94e02b810c847b 0xb920c5c5090315 0x142459f42d18566) (w 0xe8e17985e68627 0x2122207c21d03fd 0x153c55244af8aba 0x2cc23784108b5f))) (q (q (w 0x93c3ea82bf0167 0x1726224883c88df 0x29ba223c4471045 0x110c4bb46018492) (w 0x89614c82248c47 0x11a312c2991445 0xa645234047889a 0x18ae2008a3c8c53)) (q (w 0x29c2316c5291115 0x168454b462f8b36 0xf3614d83cc8c63 0xc9a049c2950125) (w 0x17ec09c4327865a 0x1f62cb807c8273 0xa92196c3c31571 0xa5c18142a58072)))) (q (q (q (w 0x1f62fc807c8c6f 0xa3231fc4b909ad 0x15b2322c5810b1a 0x594131464983aa) (w 0x19663d481208c9b 0x201428083790696 0x1e342a185d70b12 0xce419982fb1112)) (q (w 0x219c2f34333852e 0xde657387408673 0x19422a3c5470729 0xa1a32ec227043a) (w 0x19a232fc5830b22 0x148410783550552 0x149c2cf81931092 0x10ba154c4f9000a))) (q (q (w 0xce617984b90672 0xe22330c36b001d 0xba42f346678532 0x148c2c8854b051a) (w 0x10c41aa80e10a42 0x19a6252859f0f9a 0x10ba1c5c4730715 0x23340e345078a0e)) (q (w 0x16242ec466b8f92 0x164412780788cdb 0x1e60c7830513a6 0x1eda337c20f014d) (w 0x16fc4eb835507f6 0x2bdc0a786088ce7 0xfec20c839f0da6 0x1433985290f2a))))) (q (q (q (q (w 0x2c5c3684609807a 0x30c36946098c12 0x85c29486730e02 0x1b92304c0050c12) (w 0x1a0e002867f8a52 0x1a0a342c5290e01 0x1e405346738ce6 0x7e400285270552)) (q (w 0xa64002852709f2 0x14a439240798b7e 0x1430480790ce6 0x1d54337828c814f) (w 0x99413182c10482 0xcec23981e302c2 0x29dc1fd87950832 0x2754070818f0b3e))) (q (q (w 0x78e2df89d706aa 0x30c03e83390dad 0x29c002852703c6 0x10bc24d859f09f2) (w 0x275c1aa803d00f2 0x275418a83fb0b7e 0x16fc4eb807906aa 0xa1201ec0050cfe)) (q (w 0x174c335818913e6 0x5cc281895b0ba2 0x21c17182910492 0x16fc29383fb100e) (w 0xf45688005007a 0x1174217403d8b7e 0x1e633c867d13d2 0x251a03ec037030d)))) (q (q (q (w 0x1ec4227813b0056 0x29e27c8531068e 0x78e24684950729 0x1b5a0fcc3010a11) (w 0xaa624d84a5025e 0x1e1218ac6210ea1 0x1d1a19ac335046a 0x22d219cc5b10d5e)) (q (w 0x28fc3e684010c2e 0x117625284df07c2 0x137a24ac143101d 0x90414645d1921a) (w 0x1ce41e48a988c13 0x10c421a876b0802 0x19ce25289071486 0x98444481930c11))) (q (q (w 0x167c16082e1112e 0x14e42b38b188c13 0x125624a86c48cf3 0xc6a343c0a70e15) (w 0xbb4207c319081e 0xf458187068d13 0x10cc1e38a3e8d1f 0x1a4e2be82450e8a)) (q (w 0x12543478b030d0d 0x14741bb87a48d0f 0x13fc29c856d0a96 0x68427c853109fa) (w 0x98c1fa81610346 0x16c02c86930d7e 0x203c09e80e90216 0x1bbc38a8af50bfe)))))) (q (q (q (q (q (w 0x167c01e85050dfa 0x13e429887b08347 0x1a4c131816107eb 0x2bd4282810b00b2) (w 0x68c37986ff01d2 0x2222347c4950d0e 0x29c34746938a86 0x68e34384950346)) (q (w 0x68c36680a70da1 0x6c20d1c03d092a 0x80c0e341b193a2 0x175c0f281ae892b) (w 0xa0c2c683251112 0x24c0c782951386 0x1a3e11382ec8d0f 0x205234ac4731411))) (q (q (w 0x1f5a34bc4f902ea 0xba42a585230e7e 0x19a42ba87390bc2 0x1b7a334c59f094a) (w 0xf5c0d846998922 0x1cfc13186ab02c2 0x6c60c782410b22 0x9440d8886f14c1)) (q (w 0x29da0d8c59f0b22 0x2c0c36e42418cde 0xc64347831c8cdf 0x38430486868d1f) (w 0x1826049813d0212 0x17fc049813d101d 0x6c442c810a8d0f 0x17ec19381b500a6)))) (q (q (q (w 0xa540c7859f0c12 0xc9e31081388363 0x6c437f86690e09 0x14cc1938687031e) (w 0x6c60d1842d0cde 0x1a2434781b903fd 0x2074204800e8373 0x275c1b585350d2e)) (q (w 0x6c401e86cd0922 0x14cc33441ff8346 0x90c1304327831e 0x132c40f800e8c13) (w 0x14d42cf84f90d2e 0x1b3419386d70b62 0x68c0ff86d1007a 0x16444e941a38362))) (q (q (w 0xd542a582e90a4a 0x10c421a876b0e72 0x215c21741b18b3e 0x7fe2f387390a96) (w 0x2074215840901ad 0xc9e1a3844f0922 0xb2413281cb0639 0x19a6117831c8997)) (q (w 0x29dc1aa854b0ed9 0x2dc4b5466f93ae 0x19be25c866e8d0f 0x1c2a344c34d0729) (w 0x19be33780a713d6 0xf433789eb0e0d 0xf2401c8a7a8cdf 0x18ac51d810d1486))))) (q (q (q (w 0x141407481430e76 0x28fa337c66f094a 0x1dac1e4868f8072 0x2e405f8105086a) (w 0x12e40d84105894a 0xf260c7829501d2 0x19bc1e480a70dc5 0x3ac081845c8793)) (q (w 0x41440580b9017e 0x1b7c0d183c90a0a 0x3ac1294105807a 0x41608286da84a7) (w 0x2dc371849112d5 0xf2601e86df0346 0x1a3a22ec3e1147d 0x19be21884330946))) (q (q (w 0x43426f803908b9 0x14140a184a70e76 0xf2405c80bf01d2 0xe428543c98346) (w 0x282408684df1486 0x50c253873b0c56 0x101c4fb445d81d2 0x142e29a897b072a)) (q (w 0xd042a083f309f5 0x1fa1a0c5350a16 0x124434343f38b1e 0xf240d1803d0dfa) (w 0xa17 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6980034645),(3,88253540411941717050294276),(5,116560313385109),(13,76775866388575340004229286),(14,3136216737647807332357),(15,6789194545579405975685),(18,7969880750134456926341),(23,108312969494662),(29,414377900465627161),(30,16979255381),(35,999917325045055623),(40,968389931314954393),(60,8214628457660128986473914811645958),(61,66800826099900788803485832),(62,1324114368627269641),(63,139103792021709),(66,98967321649204),(67,12617949353),(68,468430991464464431),(72,1013411081966788743),(73,1153060605781156000),(78,62871669684270893737582734),(79,84122438541444),(81,490925348289396781),(82,98966247743509),(83,9335092956520309489832),(89,117661972979867),(99,76170886807767536089759877),(108,116558367203463),(109,99517144965267),(111,9445881510650816430255),(118,69827176153135),(119,1144041311294529686),(130,76473081297118853446950937),(131,8523224517304988532871),(140,572016533283668015),(146,864774697177841687),(151,140204712902849),(155,8560118005452541853829),(156,77078356016810342667853976),(157,76473118397796776538341508),(168,53332622712849),(169,563009333223759925),(193,3837386660635610390535),(194,2140029502325107515398),(197,77380661434359820144066734),(200,8302007723402040770693),(206,33249297426094274868748325),(207,1157564200911634496),(209,9335092931777203462164),(211,83019436843093),(216,69822255232231323395088406),(220,1819524072808554528),(221,8707881124070914588813),(223,4575080794195117850668),(235,67623992074276),(238,77380661434362020241326300),(241,139103053717710),(246,12483657775),(249,1153061709118423233),(252,9445881522749001294017),(253,9335097437577800917128),(255,609136323133165828765366542398),(259,131407076245681),(265,1135034664614199460),(267,8264952076524132671509),(269,5608377720134768689176),(271,563000534983155748),(272,1139534415615705294),(273,55615273643698656666902610),(274,104464947290247),(276,139104127500494),(285,106115355779217),(286,515041091128496350622567727240),(288,139653480439977),(291,1040432680334966916),(293,4612176960270029504558),(297,391835709717291015),(300,81919455272985),(301,37480722203630075017469996),(321,104465954029718),(325,1107989974287294614),(338,342312608973602825),(339,6789217063576334811268),(340,76471679218438223237406744),(341,59380607868976),(342,119860459266183),(343,123153691680853),(349,1108009767241474203),(350,68727664451629),(360,864796144500637868),(362,4575067281746565644332),(363,106115422920873),(371,572016533283807279),(374,1819524072808636460),(380,109407715909714),(382,1376361),(385,1148557006153908384),(386,17114325164),(388,76775866208405513366061204),(390,1148524019798188182),(391,70125667413868634723508306),(392,123705863905296),(393,633902378470275643873630453950),(394,1148557008704340161),(399,9445602263833815285905),(401,70126184012817578937352326),(403,9335065928323260678276),(405,569517707998579925212902785177),(406,69824827498575),(407,15839076485),(409,77380587480721199216197785),(410,633901772789642017670159401105),(412,1153061709319733421),(414,5839167529),(416,77078356093386381417848980),(418,138549807710341),(433,1148545463832297679),(444,4685968447862754230310),(451,633902378470275643323539177662),(452,1148519071593341078),(453,121502545141825),(454,224306412503116),(464,9076694401757962453124),(465,69826371108929),(467,25692699203084076452052998),(472,972894631594926228),(482,37782363340203724858834988),(484,76473081297118850762317849),(485,75564874335436931207626906),(486,106115020169352),(502,123709689569425),(505,139103791898829),(506,15503892644),(519,1819489987746766880),(523,83568588398613),(530,8117526774614909689990),(540,999917878962077846),(543,123709488226454),(547,122060220833945),(558,4575229427274257440772),(559,1040432680334966931),(560,2398360480549229871108),(561,52232909922324),(562,9076626844464211763347),(567,619039843447665090482360778939),(568,9408852908469007302810),(577,3542193746401240399948),(578,31133160660864922755940356),(579,37480131907821365780660300),(586,105015844151468),(591,1783495277937418316),(599,140203303690415),(600,77077581330118790996132006),(613,292763115857379348),(617,88253983147315782721110020),(619,69825901346881),(627,9335178524913900683425),(630,4575080795294830805029),(633,9445746396616225054880),(635,77380661434362020241326273),(643,4095650118955552137298),(644,9445881522749001294014),(645,76473081499796231519133721),(651,576949881743031782161312530582),(657,1071984270166769830),(675,1139541012484047021),(683,38387490413869084560539692),(703,127558516908165),(707,92369178140696),(724,6912925781),(727,4095641104608263618604),(732,140204578291884),(735,11275001941),(740,127008694296791),(744,4685909895568966672416),(758,77380661420849021262217422),(761,1153061708313116862),(762,140200686035094),(768,12147957893),(772,32989308690452),(773,126455112343654),(774,139649252049001),(775,218254266122244),(776,127556503052325),(777,213858904293420),(778,222652312633348),(779,224851335888900),(780,7748447747163028619411),(782,145689183371308),(783,1153061709319610556),(784,1148557008704118973),(785,1139534415213011077),(786,1044928033289609351),(787,25692699171557777468342276),(788,1044931881915850887),(789,6107619353),(790,69826236964912),(791,1148555359906676908),(792,8191327264456402321558),(794,3252517),(795,1148557006153711769),(797,3350821),(798,6789077428895189098590),(799,69825901289537),(800,3252519),(802,138001461330070),(803,216057927548972),(804,495453137709432877),(805,217707194990636),(806,238718270792957957),(807,222105241501740),(808,224854020571180),(811,216060075294796),(812,7969822190145161461892),(813,1148522370530853014),(814,224854490431537),(815,124807321944214),(816,127006948868228),(818,3350845),(819,1148512474322116758),(820,35738154696721),(821,9445872497403442348204),(822,1153060608063275196),(823,252569087675446006927650267140),(824,3318085),(825,38386973832963680612122646),(827,3252551),(828,76472675504764283752530001),(830,222657145061452),(831,1884265),(832,217709342736460),(833,15435751509),(834,126455917649972),(836,119861063303365),(840,572024230133956687),(841,139104127295679),(842,121502545141785),(843,1044962121438535813),(844,139103322218580),(846,9076843046387410583687),(848,138542827675701),(849,18135842856281024290144260),(850,200665972908036),(852,1044962122311188646),(854,140202833862860),(857,1148519071996018838),(858,117108257235078),(920,463924093772251215),(921,69827377741886),(922,51682885672982),(923,68725181653069),(925,53332152991769),(926,9408812373322977894598),(927,1071984270166614182),(928,69827176489022),(929,1153061708313116883),(930,51682885394454),(931,1153061709319864540),(933,9408852906269715611798),(934,118211795656837),(937,8302025742199402438809),(938,1148557008301686972),(939,1148557007965921461),(940,77077323035185857238147232),(941,60480052396080),(942,128105990062120),(943,977386682524008512),(944,129757540286633),(946,101709120864280),(947,9076843046387410722982),(948,127008022667411),(949,572017632124526614),(951,1013428677710069965),(953,1153061709319864508),(955,106115355779241),(957,9371635122109512581172),(958,3320765255823988736044),(959,9445872513898734166197),(960,1148522370933604502),(963,105007722922016),(964,101715093651496),(965,12416393256),(966,105015844151461),(967,12013584516),(968,855785096015585430),(970,47834460618772),(971,69825498669118),(972,116010826121366),(973,1139534415481462938),(975,382843355748802580),(979,968375086901149846),(980,10268893316),(981,118761551708308),(982,7932820611758193541265),(983,7969822190145161576593),(984,127558517170340),(985,45633759518740),(986,35738154770464),(989,69823350833184),(991,9445881522749001547998),(994,1135034664614461636),(995,76171071437359852419358856),(996,139100905971886),(997,101167217803412),(998,572010484829143110),(999,69825498578969),(1001,1139538264241840292),(1002,1126026915603955899),(1004,405366852517666820),(1005,5192923322692747399744547535708254),(1006,12013912236),(1007,69827377856604),(1008,69827377725500),(1009,68727664549933),(1010,53332622442513),(1011,9445602263833815408807),(1012,414377898519330836),(1014,563017029805252677),(1016,103366442524836),(1017,67623992074260),(1018,563009333223923732),(1019,106115557138606),(1020,68725651431484),(1021,563000536661000252),(1022,382843355278901268),(1023,828761849185280148),(1024,382835108740366361),(1028,1148515773058433174),(1030,9445881522749001547966),(1031,47830903496724),(1032,69823350931488),(1033,139652338819167),(1034,1044959372659425413),(1035,238708374114467845),(1037,563000534983155732),(1038,123709823819986),(1042,8301863588420205617300),(1043,828761849185075333),(1044,67625669918740),(1045,47833118089224),(1047,495453140528291910),(1048,4058752127208035762198),(1049,69827176489054),(1050,139650863194285),(1051,117657945956485),(1053,74357239914028594649227462),(1055,118761685827731),(1056,1153061709319880876),(1057,1148555359034204353),(1058,1107994922089595015),(1059,139654017376430),(1060,130857454854319),(1062,7969822193993922060423),(1063,4685968447862754295870),(1064,9445746396616225038496),(1065,9445872500154570481824),(1069,7969822190145161576581),(1070,1040435979876712623),(1071,5132068667752713950691749931401348),(1073,1148524020201046182),(1074,609134509597110200597730304150),(1077,1035944471051493460),(1078,69827377684542),(1079,9076843046387410083975),(1080,7969952822025031950489),(1085,9408852906269715513494),(1086,1017921279804940452),(1087,1040432680938946695),(1088,1108016912322150575),(1089,9445881522744840306863),(1090,8560329700476370092167),(1091,1040435979876737174),(1092,12953575596),(1094,9445602261634188050582),(1097,9445881522745175900341),(1098,1139534415213011092),(1099,139101174472878),(1101,1139516820744937641),(1102,69827377684545),(1103,972891881875767367),(1105,138004548583588),(1106,9445872506202152796324),(1107,468396903651024913),(1108,1139534413736378513),(1109,846777897163571333),(1110,3136320334185749331972),(1113,131398888128560),(1114,224306882363473),(1115,53332488708128),(1116,4575283472122610548780),(1117,50583642480660),(1118,53332421550148),(1119,572010485097603104),(1121,77380661434351023514378446),(1122,53332421550112),(1123,46731391868947),(1124,106115490029732),(1125,617050326775963684),(1127,1139529467276443853),(1130,572014334193713222),(1131,1107991623957389462),(1132,53332488593440),(1133,8523595835),(1134,1787975784061992985),(1137,68725651243067),(1138,9408965508355497582782),(1139,69827176046639),(1140,69825296998447),(1141,1148557009039663292),(1143,1108007568553975958),(1144,14429642884),(1146,68725651284027),(1147,468430992672219143),(1148,382828510462550021),(1149,3837386691975785865248),(1151,139101174407316),(1153,139101174407332),(1154,2515249074903823188992562502352900),(1155,69825297129531),(1156,15973802199),(1157,1153060609606778989),(1158,4685909891720273322016),(1159,68723839295520),(1160,968380035508904086),(1162,69826370846779),(1165,9408947493957323702462),(1166,118761685926023),(1168,549710667369743584149977751590),(1169,8560329700476840444040),(1170,563003286044188704),(1171,117110136283270),(1172,119861197504711),(1173,1040453574210543766),(1174,1044953874766020741),(1175,7969952822025031950483),(1177,1144052860663341242),(1178,122060287959175),(1179,69827377872990),(1180,1468220762757849127),(1181,468430992672694351),(1182,53331683303456),(1183,9076653869361316356265),(1184,563017030878896181),(1185,123709890928846),(1186,101166210342935),(1188,74356907728499735010640007),(1189,9076798002144061571225),(1190,1153060609606516909),(1191,1153060607593250989),(1193,69825901346878),(1195,7969822190145161560199),(1197,135805256892580),(1198,53332488675408),(1199,959367887847833733),(1200,120960574726297),(1202,69825297277007),(1203,14430150749),(1204,9445881505702410076332),(1205,123709823819924),(1206,9445872506202488479932),(1208,563003285842878496),(1209,563000535318634528),(1210,69827377872958),(1212,6510329873),(1214,1071984270166999255),(1215,9445881514501254799550),(1216,972891882009985157),(1217,8523368657784919343254),(1218,8560239617486827618436),(1221,53332622934041),(1222,292768063391268881),(1223,8302007727800557535380),(1224,74357129233564152391417988),(1225,9445746396616224137297),(1226,8560329700475564785799),(1227,118761551708181),(1228,69827377815614),(1229,69823350931481),(1231,14295441555),(1233,1148524018992881814),(1234,1153061706366836926),(1235,1153060608667254995),(1236,7969930297429825101957),(1237,495453138984640553),(1238,65289927291495658212761735),(1239,53332488675360),(1240,9076798003793396162710),(1242,7969822190145161576583),(1243,972878685320454279),(1244,35738289143849),(1246,9335065929974743187652),(1247,1148557009039925468),(1248,1148557009039925461),(1250,7859141737249454194841),(1251,98410317651988),(1254,12148088980),(1255,99516071190662),(1256,139654017433777),(1257,1040435979876712614),(1258,47834460635158),(1259,15503769769),(1261,563003285440069692),(1262,15101280465),(1265,69824827506713),(1267,1013431976379072665),(1269,69824827367449),(1270,129757941899301),(1271,1148541614467629209),(1272,139101174407337),(1275,120960574963860),(1276,53327991848980),(1277,1139538264241643693),(1278,14430150804),(1279,9335178458384990478353),(1280,1153061705090981983),(1281,563003285574426644),(1282,117112082473108),(1284,53332488675353),(1285,1107989974488645798),(1286,15503532103),(1288,53332018831392),(1290,140204713033921),(1291,7969862722541807911060),(1292,138554371711148),(1293,9408979023553500029150),(1294,47833453633555),(1295,1148557008368713906),(1296,423386199231766547),(1298,116560313360519),(1300,563017029335531597),(1303,68009936535594184767242373),(1304,9664471073),(1305,57179973738535),(1307,105565801316527),(1308,69826371084375),(1309,69826371051545),(1311,3763487110841554223108),(1312,38386900045993434027507756),(1313,53332622811168),(1314,1008928926910300366),(1316,1135008822265348120),(1322,1475820599486753849348),(1324,572017632325853246),(1325,140204712665269),(1326,140204712665279),(1327,122060287959187),(1329,1153060608667254963),(1330,1787942797505085444),(1333,1783478785128718412),(1337,990909029164458132),(1338,120960574496901),(1339,15973802153),(1340,563003285440184340),(1342,9076766459352000544921),(1343,7969822190145161552008),(1344,13745371881480),(1345,382835107062530056),(1346,69825901289497),(1349,8301994206005149507717),(1350,65289853400915678338285701),(1351,3837138962656239230993),(1352,589329282504707858800415850583),(1353,7969961814928219381896),(1354,69823350833177),(1357,1842007985816510510),(1359,123616465476733266517180420),(1360,968378385838686361),(1363,69827377856572),(1364,572025878662881333),(1366,116004651442196),(1367,810742502202318997),(1368,68723436593188),(1370,382843355748802585),(1371,69826370871355),(1373,27203967239144242183143449),(1374,68726725271643),(1375,1837537373954228256),(1376,968391024383344672),(1377,1842020078028251140),(1378,68726724976693),(1380,27203708975711765798461486),(1381,69827377815646),(1382,108307734503444),(1384,12148088853),(1386,105007723020320),(1387,81919455002649),(1388,563017031013433421),(1390,69823350702097),(1392,427877702889340951),(1393,562985691710398505),(1394,69825498456105),(1395,554003234286264358),(1396,572014334193680422),(1397,33551012273072582468943916),(1398,130857387704518),(1399,468418345805676589),(1400,7932928706946014584982),(1402,391835709247488007),(1404,9408979023552627589310),(1406,35738288857105),(1409,47833118089236),(1411,572025877991931983),(1413,68725584339004),(1415,139100905971776),(1416,9076667380160198443158),(1417,9335007370533055692946),(1418,3837242545447534395399),(1419,47834460266516),(1421,468400752277233669),(1425,123314012674413176684134432),(1426,4612176961917619044372),(1427,217707664891948),(1438,292763115857453076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612076,get4 s2612076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2141158b1b08b9 0x1bec1a085bd0dd6 0x1bf40d180b7062a 0x1bfc0828705007a) (w 0x1bfc34a83c90a16 0xb92082c3c90a16 0x41436241a3856a 0xa64078845e820b)) (q (w 0xd0614b812085cb 0xea61d483d30729 0x108a1e4c59b03f1 0xa1222ec48d080e) (w 0x9ba22fc5850b26 0x108a246c29b02d6 0x114c467450b8b16 0x8a425f812e8a6b))) (q (q (w 0x1d4c0d146879382 0x12443aa840708e2 0x11440ac84f28347 0x1d0c3a982d088e3) (w 0x114427583d3134a 0xdbc292468f898a 0x9ba0cac55f032a 0xa6c3bf81730b1a)) (q (w 0xfa4275426f85be 0x8a234ac44f0abf 0x26f234dc9c1098a 0x12443448229134e) (w 0x1a7e50486c48d13 0x27203ec07d0349 0xb6444b823b0102 0xbe41be408185c2)))) (q (q (q (w 0x14d4229807307f2 0xb6651c867c813b 0x1e4200803f0f99 0x72433982ed0efa) (w 0x1bd45488193038e 0x178441982e90a96 0x16342d185b50bca 0x24342ec866d05ce)) (q (w 0x137c52184730cf2 0x14220e4c90709ba 0xe54173c59b060a 0xf42de848708b2) (w 0x137c1f08a4309ba 0x1ba43a385410672 0xbe658786da85db 0x26ba176c4a705d9))) (q (q (w 0x1a7a176c2ed08e6 0x18dc2a5856b09b2 0x14e419c813d1082 0x1ba429786dd0e8e) (w 0xb8417381e289b3 0xbb426c86e90dba 0xf240f142e78db2 0xb9c36e85b10bb2)) (q (w 0x114c40786d685cf 0x162c2148423016e 0x137423983470bb2 0xb9c37442ed894e) (w 0x554040839485cf 0x18ac1a386c5013a 0x16f435c848708b2 0xf7c52184dd007a))))) (q (q (q (q (w 0x12943f284df121a 0x55414b83368103 0x28c43628889046a 0x8d644b82e10286) (w 0x20222cc5a31215 0x3a040c2e7046a 0x29d422e837d055a 0x276039899f013a)) (q (w 0x8d61a3803d0ebe 0x88e41985750445 0x108a040c0810db9 0x162c26cc34708a6) (w 0x2b5c4fb45098bb2 0x14242ec858b0da6 0xcc411d815c8ce7 0x19cc082828f0fb6))) (q (q (w 0x20cc2f282e90a12 0x11cc2ec85a30b6a 0x20417384a509ba 0xa5c18f8a308477) (w 0x142c2ec431f827a 0x53419a86c08a13 0x20cc2f286d305d2 0x53609e85d90b46)) (q (w 0x53419ac4730d3d 0xe52285c4a5020a 0x33406a800f032a 0x162c2d9866b13ee) (w 0x5342a185410b02 0x12942ee85d90cda 0xb9c040831f0a16 0x20418f83350476)))) (q (q (q (w 0xdf2040c6dd0476 0x114c04e40d5855a 0x1ed436c409d868e 0x2040a482c10102) (w 0x16c41c585d8829b 0x280426e41958df2 0x176429c84730ada 0xba417685b10ee6)) (q (w 0x6540a4822b0636 0x78a0cac14d0102 0x182c2ec84f906c6 0x149c30685290b62) (w 0x7220cac14d032a 0x2b9417e8149094a 0x206040814d032a 0x53641984590c59))) (q (q (w 0x121a040c0810dc5 0x137426f83e10c56 0x65601e85bd1486 0x16440b41c9829e) (w 0x258453a813a8477 0x274361413b868e 0x8d611a86bc813b 0x272156c5310709)) (q (w 0x1b5a04ec2350bf6 0x27409285fb01d2 0xf9424384010862 0x11cc01e85bd07c2) (w 0x14c4372409d87be 0xd1c229837b024b 0x584465837e846b 0xb9e1a383f50a62)))))) (q (q (q (q (q (w 0x2b0c0c380590351 0x19ec11a82e70da6 0x15a403c835f0c86 0x7f41aa803f1066) (w 0x1e5c51c842f0862 0x174424384010b56 0x137426f83df013a 0x20436c803d0b7a)) (q (w 0x290a03cc4a709a2 0x4ea03cc079094e 0xd1c27c84fb0b9e 0x1e204ec5270c16) (w 0xe5203cc6d90a5e 0x1cc1a0418787d6 0xfe421886b901c2 0x20ca11ac45309b2))) (q (q (w 0xd5437287cd0aea 0xfac1c2837d0a62 0x8d435c81e300e6 0x2612039c453068e) (w 0x29d426c8961024a 0x136c2b784730a9a 0xd1c03983e5045a 0x1ba403c86d9027a)) (q (w 0x129426880810bf6 0x134404085fb0dd2 0x50c36240738dba 0x1ce03c8073024b) (w 0x14a404e81430b0d 0x1e403984d10102 0x1e604f837c80e7 0x13641fc842f06aa)))) (q (q (q (w 0x137c23983df14ea 0x267c229834709ba 0x7243634235894e 0x1720e4c23500e6) (w 0x69400a81d10c3a 0xb9c369850d0352 0x15b40fe862b06aa 0x10c42178539007e)) (q (w 0xb0415184010bb6 0x8ac3da831b090e 0xf8430285b10392 0x290c23983df07ca) (w 0xf42de84dd09be 0x1cc18584d10102 0x29ca02ec4a7046a 0x52402e41c9868e))) (q (q (w 0x14a404e405d80e6 0x27602e84d10102 0x8d62ca826913ed 0x173c11a84070729) (w 0x41403f84fb06c6 0x16c427c859707ea 0x14a4302860b068e 0xc2c2688081013a)) (q (w 0x17602e852700e6 0x1ce1aa84f915d9 0xe1204ec54d1471 0xd1c22980770a6e) (w 0x61a134c3df046b 0x114c11a83f108ba 0x137a173c6b9068e 0xb9a134c05d04d2))))) (q (q (q (q (w 0x129c02e8269028e 0x6600c816684d3 0x59e05f80b90c2d 0x94441b80d713ed) (w 0x225c20388810712 0xe1c4068a4505c2 0x296c18083c90272 0x10b4097859b0bf6)) (q (w 0x4be365805d09a2 0x95408282230da5 0x4bc36b86cb0552 0x9a402e819b0eca) (w 0x1b2c4f886c8825f 0x4be097826900ba 0xd5429b834706fd 0x1d42438401085e))) (q (q (w 0x16c44ff83e10d6e 0x9a402e803d0b7a 0x137426f83df1486 0x153416c4139825e) (w 0x4e436b85d10372 0x95408286d31486 0x7ea09cc12f04d2 0x54435b80750a6e)) (q (w 0x17409c86c90522 0x524253812f04d2 0x129c0ca812f825e 0x54603383cc8273) (w 0x4e20cac5370f61 0xe02097c12f0286 0x1dc4cf83470cc2 0x1b4a09cc69708a6)))) (q (q (q (w 0xfcc29a41b98a52 0x11741c083cf072a 0xd1c2298077046a 0x9a629381b903f7) (w 0x4ba154c5290e19 0x5cc08242d98cfe 0xb64173c3f50272 0x17602e812f0a4e)) (q (w 0xe52097c3c90d0d 0xce42a0868f0346 0x68e24889c10eaa 0x261216cc2931389) (w 0x22c0d542ed81a2 0x7540e983e7063a 0xcb432b88b90d16 0x28e431689ab073a))) (q (q (w 0x5f2045c54d0456 0x9644b540298052 0xc7e02e86e284b3 0x15ba196ca85033d) (w 0x5362a6814d1326 0x4be09781a30d95 0x1c4436b84710729 0x15ec0ce814c8347)) (q (w 0xbe42a6826504c2 0x150409781a3033b 0x14a428485d50582 0x162c227834708ba) (w 0x12444b580b7103a 0x4bc2ff86dc825f 0x1a6c34a8394825f 0x1504227834708ba))))))) (q (q (q (q (q (q (w 0x124440e858b0baa 0x68c0ce86e88347 0x113c29485090582 0x12444b580b7068e) (w 0x4be02e812f065a 0x8ac0a681a30dd1 0x1b64097844f0a52 0x2aba0a6c31f0922)) (q (w 0x14e428085db03c2 0xd1c12a86e90c5a 0x1dec36b419d8456 0xf42de819d0116) (w 0x162c4b5852900ba 0x4bc248881d0b1e 0x4bc0a685f91606 0xc7c248896b016e))) (q (q (w 0x24fa045c6e50db2 0x164c2c288970642 0x3ac1ad8434825f 0x6762018a20829b) (w 0x174368853703f5 0xc4c2f8405d8116 0x27042fc85410b36 0x27042a183050b62)) (q (w 0x88a02ec05d0dd2 0x66c3b281a38972 0x1720f0c08b00ba 0x22c13481e10c7e) (w 0x7862ff826e80bb 0x65640e858f0329 0x5d40ca41fb82e6 0x12440808195864e)))) (q (q (q (w 0x1bea134c31f04aa 0x7840ca41fb83f6 0x1244080826903f6 0x22e045805d063e) (w 0x89c16480a30c59 0xc7c2488258832b 0x176372805d0116 0x1ed2045c2f1062d)) (q (w 0xd4c28041e18282 0x173c04041fb82f6 0x13ec08280a70276 0x14c417384f9068e) (w 0xdac1bd408180ba 0x1174066800f13ba 0xc7c248844f12d6 0xd1c298808102f6))) (q (q (w 0x194a02ec05d07ea 0xf5c2b140818c26 0x1914220820d0a36 0x166c2f885f30b16) (w 0x130c2248436814f 0x1684421858b0277 0x9664408562844f 0x179a134c52d0a1d)) (q (w 0xa0c31882e90936 0xb9e3d9841884df 0x250217cc0c30211 0xbb421143138a72) (w 0x17e446142ed8856 0x2b415a8126863f 0x122c40e40ad8bb2 0xf43704127880e))))) (q (q (q (q (w 0x2b42d0843a856b 0x16cc15a840b0f36 0x17438440ad8916 0x49c36f43278e0e) (w 0x39c30b40ad815a 0x1e42093c38d01c6 0x17436f432d852a 0xce62be83a6866b)) (q (w 0x2b21a0c04f0519 0x1b842ff84bd0892 0xd4c01e833486a7 0xdee25f81f286a7) (w 0x217a1c3c7770661 0xa1414185810152 0x2224198823f0fce 0x92416f85ff02ee))) (q (q (w 0x22a447f89030056 0xd8421b423f851e 0x229417080288713 0xd0c2a083bd0bba) (w 0x157a014c5ff07de 0xa41ca82e18982 0xd4c34c84490bfe 0xe2e19a823f0e26)) (q (w 0x1a242608a5f1321 0x168420284430c46 0xe2c2ff83530dc2 0x4bc40e4335866a) (w 0x17fc2488093052a 0x16d444483868717 0xe2c4b685d90a86 0x124419a82950bfe)))) (q (q (q (w 0x2c4c07d8b10866b 0x1b7a1c5c2491136 0xa541c54335866a 0xbec095438b8b42) (w 0x103407d8287016a 0x177205ac5a104a2 0x10fc21d84e30a8e 0x24c2d083530892)) (q (w 0x162c4a6412b8bfe 0xa1c58883210256 0xa542ff80930b42 0xc843c888968257) (w 0x21942ec42fb852a 0x16342c982fb09ce 0x17fc04985a10256 0x93c13f83868257))) (q (q (w 0xafc3bb427f852a 0xa542eb86930662 0x17fc13f83530252 0x5b400f81ea8253) (w 0xa044a785cd001e 0x16d43bb83311112 0x3f42ff82950252 0x4ac1a98295016a)) (q (w 0xf641eb8210803f 0x138c2748437072a 0xeb41ca40b58926 0x10dc2758129879e) (w 0x4ac26082288257 0x2d45318449016a 0x225c0978189050a 0x2c00f83210652)))))) (q (q (q (q (q (w 0xd4c2ff80930716 0xa542d083350826 0x24e2a68378803f 0xcd401e801f0dc1) (w 0x2d615a8334803f 0x4ae26084490711 0x297c097c92d001d 0x11241f48361126a)) (q (w 0xbdc07641eb8982 0xa624980288423 0xb8409584731559 0x29401483950892) (w 0x7c1a985ff047e 0x7e19a80b50b42 0x1b82014c05b1501 0xccc44b888d01f2))) (q (q (w 0x11540ac85ff052e 0x16e34c803d003e 0x214c02d84f30729 0x5641a985ff08aa) (w 0x163c292401f803e 0x286a02dc59d086e 0x166409d40b58b32 0x10f423584cc8277)) (q (w 0x154c2f342298872 0x4c084423f8952 0x130c57c427f821a 0x16c430242b58b32) (w 0xec215fc5dd0bb6 0x5c45642e18b26 0x43c20e8419006a 0x1438442fb8212)))) (q (q (q (w 0x1944353853e8643 0x15dc18985028653 0xb2c132826102c2 0x1894035800e8627) (w 0xb9414c818f0366 0xf402e871485cb 0xc9404a815e8667 0xc8c1128629136e)) (q (w 0x14dc1a38139046a 0xe5204ac0770532 0x13c209cc4c9098e 0xba457042258896) (w 0xc961d284828533 0x106205ac4c30169 0x2f605e833587fe 0x20c21a9c48f10a1))) (q (q (w 0xe1e2a68999128a 0x8962fe84c30449 0x143a040c0810461 0xc721c4c5111272) (w 0x2a520a5c22f0296 0xdc085438b8456 0xe9e244881c806f 0x18521d6c2cb1335)) (q (w 0x15921d8c0bb0182 0xf66290851d041a 0xfa634086770711 0x21f21f5c14305f1) (w 0x127426d43f183b2 0xffe0ac875887e7 0x2b2200c5750865 0x8c1bf40ad8bf2))))) (q (q (q (q (w 0xdfe06884268047 0xa3c2fa804b10c5 0x11fc270440b8492 0x109e3ee8b108847) (w 0x10c61eb83db0871 0x20ea04bc13d012d 0xc721b6c59d06da 0x1aa221dc1d5039e)) (q (w 0x1024497444389f2 0x117625e89b088b3 0x1e54293833b0625 0xd241bf446b800a) (w 0xe141f787c68693 0x992197c34b065e 0xdca1bfc1cd0396 0xab6004806d055a))) (q (q (w 0xc6a1f7c1451319 0x1cdc2704471964e 0x3cc21e448388fa 0xe3c1c98498887b) (w 0xd361a6898e897b 0x20ca266c5530789 0x195c24f84e38b56 0xfa224fc6750cee)) (q (w 0x35a1f4ca1111f6 0x81c19840098012 0x269427840d78bde 0xcc61168a8e840f) (w 0x252a0a3c14709c1 0x13a622684e78b42 0x1cf2279c3df12b9 0xf3e1e983cf0e86)))) (q (q (q (w 0xe8a284c54d109d 0x16640fc43a3895a 0x17ec2cc84f683f3 0x142e256898a89ef) (w 0x143a0fcc5fb03f1 0xfe42bc843706aa 0x14c410685208a37 0x15942ce836709f2)) (q (w 0x130c18f451d8ac2 0x27e036809e863f 0x260a1f4c8bf07d1 0x3ec144452586e2) (w 0x4da29ac5a104a2 0x34004413780de 0x150e2db85ec8013 0x15920eec5b103b9))) (q (q (w 0x10c0074547841e 0x12522afc0a90042 0xef20edc2b303b6 0x39c23041bb8376) (w 0x38c53240e781c6 0xbbc175861281c7 0x167c1b5869c877b 0x5dc50c842888c3)) (q (w 0xfd420480cd09f6 0x11842bf800f068e 0x22cc4be43f589f2 0x8ac29787950e42) (w 0x21c38780b70dee 0x14e40f388c904ea 0x5dc27f84fd0676 0xfd438c824909f2)))))))) (q (q (q (q (q (q (q (w 0x151c28f43f58a62 0x11bc1388279060a 0x1862214c2490b3e 0x9f6124827104fa) (w 0x64c424820f0519 0xacc214420f8b3e 0x167c354828d07ae 0x162c0e1824909f2)) (q (w 0x2c4055840d0812 0xacc13c82708853 0x9ac10942798492 0x13e4237888705b6) (w 0x1034204858b0386 0x10a428f426b8162 0x167c055826b04f2 0x16e400d426b89f2))) (q (q (w 0x13e4124826b0b2a 0x7160e181c50b3e 0x2a4443826d0425 0xadc15c81c504fa) (w 0x9ac2ca82bb0b6a 0x92427c859f0386 0xe4c1b185ba8387 0x170c15786de838b)) (q (w 0xf641bb837509d6 0x11a423685b70c06 0x16542d181c5072a 0x232406680ab07ea) (w 0xecc29c81e704ea 0x5dc4fd84ff09fa 0x13e42cf8193038e 0x151a0e2c1c30492)))) (q (q (q (w 0x2ac14685950bd6 0x1aa41eb82490152 0x167c27c81c50a3e 0x13f40f382748157) (w 0x16cc1ca421382ee 0x10d4391426b80fe 0x1c72136c813126e 0x9b4394870b113a)) (q (w 0x1c644ea872084db 0xdd41bb84eb04da 0xe4423684250f8a 0x9ac30185bb1266) (w 0x38407d80b10b2a 0x12bc440820f051e 0x152c0558213038e 0x1aa428f835507ae))) (q (q (w 0x167c00681c3038a 0x1592055c24909f2 0x147c026836f041e 0x9242cf81970d52) (w 0x15fc055800f09f2 0x15fc00740b189f2 0x167c28f81970387 0xf2a0e2c0ab09f2)) (q (w 0x157418280b30f92 0x27ec0588a1f0b62 0x2c60e2824909f2 0x1f1427e8461005d) (w 0x165420883910a92 0x92427c859f0b72 0x3a059c0b10156 0x84c27f802d08c2))))) (q (q (q (q (w 0x2ac12484f902ee 0x65c42386a884d7 0x2ac00781c509f2 0x1522059c26b0166) (w 0x5ec27f84fd06a2 0x9ac05884f90166 0x1aa402681c28163 0x13e40588193041e)) (q (w 0x3a058c0ab0492 0x2ce007817b102a 0x2ac27c851f032e 0x3a0e1c59f0162) (w 0x108427f41c582f6 0xc142ca81770426 0x83c14688470bd6 0x2cc0cb86a9009a))) (q (q (w 0x2c4055824909f2 0x1a72058c1c30b3e 0x1522059c59f06e2 0xd4413a84fd05b6) (w 0x13e4007802d005e 0xb40e284fe805b 0x14840c9826b038e 0x2cc05582490b3e)) (q (w 0x2c41b384f90162 0xa4c23283a0805b 0x2322017c2490c02 0x2ae44487f702ee) (w 0xc22058c0f510fd 0x2ce12487ff0d66 0x6ea016c5310059 0xee41dd83b5075e)))) (q (q (q (w 0x64e127878c82ef 0x172c0f8839d0ef9 0x25cc47a831d0632 0xc5c0e785c48387) (w 0x14a430541c5859a 0x83e2fd83c883e3 0xcb2056c4bf0159 0xb74246421385fe)) (q (w 0x9b6227876e84d7 0xdea112c1590449 0x103421e42798b6e 0xabe26483ce84fb) (w 0x121a055c2ff0155 0x114c04a42b38736 0xade037832e812b 0x28404c82050105))) (q (q (w 0x13456683808107 0x2dc0028527001e 0x48453f8123056e 0x149c01e80770542) (w 0x2660ac8455000a 0xbf2050c52f0ded 0xf3204cc0050132 0x544007420580ee)) (q (w 0x3414d82a682a3 0x14a4395400d82a2 0x9ac10981c68537 0x93400680a905ae) (w 0x1bc1e6400d82a2 0xa944ea400d801a 0xfec20c839f0216 0x104c00540a98f2a)))))) (q (q (q (q (q (w 0x1f62005c00d0132 0x2a439a8003078e 0x2a6074800393aa 0x54636a80c30e05) (w 0x118400780af13a5 0x13e4077818f0482 0x3c057886281df 0x91c0c780ef08c2)) (q (w 0x6e2057c29509f2 0x29429380af162e 0xd140028099001a 0x2a2005c00b007a) (w 0x1e5420c839f08f2 0x161c01680850186 0x26400581f10142 0x2e00283fb007a))) (q (q (w 0x149c0618acd0625 0x184410f400d800a 0xb2c19d841502a6 0x15fc083800e810b) (w 0x1b6c14f817301b6 0x26627c80770a4e 0x29634185bf000a 0x11ac05b878b1049)) (q (w 0x2c05286e70dba 0x2962df819b007a 0x26418886a10cd1 0x29409e86dd0cfe) (w 0x16fc01e800b000a 0xf4016829a8133 0x54458140a5800a 0xf436a870f014a)))) (q (q (q (w 0x11e405486ca814b 0x1e5420c846b073e 0xa6414640a987f6 0x10cc217825101c2) (w 0x167c2308355001e 0xb2c27c89d7031e 0x2dc06183450d96 0x1429383fb0152)) (q (w 0x2c2df8099014a 0x340dc40a9807a 0x29400280a90552 0x2752005c00b0132) (w 0xa006c5bf141a 0x1e5420c8463073e 0x1cd4006868515a2 0x2c2df83fb000a))) (q (q (w 0xb4364400381d2 0x2c04c80050372 0x141c49b40038006 0x361828a0a8017) (w 0x171a04cc47d0b8d 0xa12052c5a708b6 0x1c22054c28f1112 0x136a057c7070006)) (q (w 0x13fa06dc9370ace 0x1d9a083c5310696 0x54e2ce84f90a62 0x1c7c01e805d0e2d) (w 0x906165831c8427 0x1bba123c6650719 0x1452135c6f700ba 0x13c20fbc1f703fa))))) (q (q (q (q (w 0xeac27841fd855e 0x101c1d3429989de 0xa96226892a853f 0x11ec3078a6b061d) (w 0x3940758053002e 0xcec084810f0832 0x115c29383fb0f2a 0x1421684130202)) (q (w 0x2412072c0030e4e 0x137401f83c108ea 0x10bc52184df0e6a 0x304001872707f6) (w 0x2a7c337810c81d7 0x127459183fb1586 0x30405d80eb0946 0xc39383fb01ca))) (q (q (w 0x2ee00187270286 0x29240c7813701dd 0x14293829b0142 0xb9414d40e58176) (w 0x199a075c16f0a4e 0x1c9c25380eb034e 0x2ec36a80050006 0x28600280a101ca)) (q (w 0x126c21c83550a11 0x3dc22689b48177 0x3ae12487a681cb 0x112c079840d0e95) (w 0x3ce45a842281df 0x2afc251849d071a 0x4de1f281468203 0x11c20a3c1550f5d)))) (q (q (q (w 0x60428841a791ba 0xd3c215429b8aa2 0x9e62fe8278854f 0xaa60e385b90fa9) (w 0x138215bc5b10c0d 0x3a421a41c38386 0x67413f84848573 0x129c0a1873b01d2)) (q (w 0x14602884e88577 0x12cc09a84bb1575 0xb5e1c98542826b 0x15ac2b781cf0101) (w 0x137c0e68aea8103 0x23a43cb88db1486 0x52418d88110746 0x1fdc36d41cf85e6))) (q (q (w 0xb7e16f86da85b7 0x17c2172c39f0fd9 0xc7217ec5970b6e 0xb436d4309829e) (w 0xc3e292800e805b 0xb62153c48f054d 0x28438c42d98492 0x131c16b43178e42)) (q (w 0xcbe2528924865b 0x1e21a2c2c711c5 0x1e6226876906ce 0xd3e2cc84c71361) (w 0xf0401c82bb147d 0x25c439d84df1486 0x50c13f810d094e 0x120c25582fa8577))))))) (q (q (q (q (q (q (w 0x50c061847d124a 0x1da4206832a86c7 0x2bc442d800f04a2 0x39607c844d01ca) (w 0x1b6a195c1f10009 0x1141be428f851e 0x2a0c38d404f809e 0x30c3f4436f8dae)) (q (w 0x1c8c001871a86e3 0xdde29c89ec86eb 0xdee37080030dbd 0x11602280430505) (w 0x1c5a1a6c44f0699 0x36a1c8c71f0006 0x36e23e87df095a 0xe4e17a82f70ef9))) (q (q (w 0x1c721d1c47d0dbd 0x2143fd43338666 0xe9e0618a02810b 0xbf21d7c5771281) (w 0xebc13042fd897e 0xc3e478830e875f 0xc3c00781970f31 0xf450180a0832f)) (q (w 0x148c1d48382861f 0x21440d43838702 0x25fa042c47d0596 0x21bc44243a98ab6) (w 0xed64ee892c8767 0x10e021804b0705 0x12e383803d0e11 0xe0e2ad84c90f7d)))) (q (q (q (w 0xee624e847709b5 0x28e16780a30b89 0x15b42b8839b0b5d 0xb5e2cc82d68737) (w 0x132439e83d70f7d 0x128c26d43bb8b32 0x3a415d43c187c2 0x22ac36d42bb833a)) (q (w 0xf261b38226878f 0x4ac20289431039 0x26b21e5c4050b42 0x12b40e743cd86c2) (w 0x9ae002826a839f 0xbb215dc4a70575 0x254a176c453068e 0x93436d43cf8936))) (q (q (w 0x114406882a6849b 0xa9e56c838c81a3 0xf662aa88e70add 0x18b214ec29d0db5) (w 0x72c0eb41d383a6 0xb2421d831d1282 0x8942fe82ae8397 0x5ae0b586da83af)) (q (w 0x1b6a139c2730db5 0x9c436d428b8516 0xb7616e86da84e3 0x1b6a069c0d30db5) (w 0x9dc36d427584ea 0x37612a80dc84ef 0x1b6a064c0c90db5 0x33c36d40cd819a))))) (q (q (q (q (w 0x5c60b886da819f 0x1b6a148c2910db5 0x92436d42938526 0x99e13386da8493) (w 0x1b6a0b9c1730db5 0x9540be417b82f6 0xb8e17186da82fb 0x1b6a1fac7f10db5)) (q (w 0x1f2436d440990e2 0x105644986da8823 0x1b6a210c8270db5 0x244436d442391ae) (w 0x10a648186da884b 0x1b6a215c7570db5 0x273c36d4433924e 0x10f63a686da8877))) (q (q (w 0x1b6a22ac9cd0db5 0x95451244578f96 0x118e30086da88b7 0x85a232c255146d) (w 0x21c36d421784aa 0x11a62bf86da810f 0x1b6a168c25505a1 0x95408241fb83f6)) (q (w 0x116622c86da820b 0x1b6a205c40b0db5 0x9540a840ab8156 0x2ce05986da82a3) (w 0x6ea0bbc25502ed 0x95400441bb84aa 0xbe01786da8013 0x1b6a235c95f0db5)))) (q (q (q (w 0x3ac36d40a98152 0xb6616c86da81d7 0xbb2102c2050db5 0x15f4400425584aa) (w 0x5e00b80150836 0xe4a083c4f9020d 0x992176c4bb0966 0x1cca00ec0c5003a)) (q (w 0x1932062c1310266 0x17f41034131817e 0x2b22099c4c50602 0x15b455e82a311ce) (w 0x24dc4ba8aa70d22 0x17ca103c5a515b2 0xade2cb85f7056e 0xad418f827b087d))) (q (q (w 0xe4e224892284f7 0x13c44ee85c905ad 0x129457442d78986 0xd9c4d480788837) (w 0x16c14085f680f3 0x10dc2c584390ab6 0xa2a02dc3670b3a 0x124c49442818526)) (q (w 0x290c340428b8916 0x40e05f81030c1e 0x2422050c03d0141 0x130c0fe44378a3a) (w 0x8941d583fe83fb 0xdec38e42258986 0x9c21ffc41308fa 0x174c2a442718492)))))) (q (q (q (q (q (w 0x25240bd800e88db 0x114c4cf8a050b0a 0x9c406982d904ce 0x7a4018426781a6) (w 0x1f82018c1790a02 0x1bb437c826b0596 0x15ec46a41e98de2 0x58410f825f0e56)) (q (w 0x87e02e85490a02 0xbc41ce81950651 0x26ac55b857b0c5a 0x143c11589b90fc2) (w 0x87c38f87090a9a 0x17435086dc832b 0x1ba423981950dc2 0xd54293847303d2))) (q (q (w 0xc431781c9071e 0xf5435a800f0b1e 0xe1429883d706ca 0x27c11a834706fa) (w 0x114c2c58405133e 0x2a2c02e84bc832b 0x10140ca82970dc2 0xd9435a800f0392)) (q (w 0x267c04f845306fa 0x11b413a4195868e 0xc40ca817b03f6 0xd9435a800f0392) (w 0xdf42c78593071e 0xd1c4cf809f08a6 0x13c2c2802e8063 0x14c4202803106e6)))) (q (q (q (w 0x114c1a3837d070a 0x1b72017c99f013e 0x114c20f811f052e 0x654185815e832b) (w 0x14040be83f10136 0x107c24783b70236 0xdcc024804d055a 0xdf41c28531080a)) (q (w 0x5dc04f8453068e 0x101c0188395005e 0x26e11a858f133e 0xc6451883af0e4d) (w 0x133c30182990d42 0x4541748305047a 0xdcc0268845051a 0xa2208dc30b016e))) (q (q (w 0x21b4387415f822a 0xa5c17487110e12 0x57c090828d1012 0x10142c9858508a6) (w 0x14e42a285410236 0x5dc04d81c90376 0xdcc027804d005e 0xdf42988031072a)) (q (w 0x114c1a38235070a 0x101c2c785930b0a 0xbe4cf809f080a 0x2774018c3ab0931) (w 0x1a8a04dc407005e 0x58c0b2857b0536 0x22208dc26504c2 0xfcc12540898432))))) (q (q (q (q (w 0xe5c0c3415f8b82 0xee4116877d0d72 0x1cc4044815f0ae2 0x46c16382cf0dc2) (w 0x1b9436c83df07f2 0x14c401986e70dc6 0x95400780b70a4e 0x101404d8a750392)) (q (w 0x267c203802f13ba 0x1d8409483808067 0x163c22983470a6e 0xbc4cf809f080e) (w 0x26e02e86e0805f 0xbe0178033080a 0xbe017829304cd 0xeac1fb809b0979))) (q (q (w 0x2240af85708067 0x1ae41e083e5045a 0x206c16386e50db2 0x78c37086e30dce) (w 0x11cc019837d06ca 0x123c4ee80d48067 0x19426c8347053e 0xbc1a4899f001e)) (q (w 0x4f44d7408988a6 0xdf4024807a81ab 0x1b8437180d509e6 0x11cc05b84530066) (w 0x14c44ca403380ca 0x78c23380308093 0xda41e6843906fa 0xc6032845301ee)))) (q (q (q (w 0x25401881f10065 0x19402487ab0812 0x267c00780890062 0xbc26c84530692) (w 0x1244199402f868e 0xce02683408063 0xa0a024c5831235 0x1092026c0ab051e)) (q (w 0x334007407b91e2 0x111448e89fd087a 0x20bc2174095880a 0x336251854f06ae) (w 0x356252854d0ed5 0x236a07bc0e30219 0x1040c2411b895a 0x4a616186088083))) (q (q (w 0x17e42cc84c303b9 0x5de22584e682bf 0x61e0618b2506e1 0x15341ec8a3315cd) (w 0x12cc25d838c832b 0x15cc33a83888377 0x72648a85e30c8e 0x78e47381ef15cd)) (q (w 0x168420680fb0881 0x7be05b827483d3 0x8820f8c54d07d1 0xa8436c41fb8916) (w 0x62c23285d8843f 0xbc452042218b62 0x26645658ad9156e 0x8b62d287e30a9a))))))))) (q (q (q (q (q (q (q (q (w 0x1b6211aca770db1 0x11f43fa4087810e 0x9561d186e6847b 0x97e38d803d0e45) (w 0x1b6209dc3670275 0x6dc36c417382e6 0x99e055807a836f 0xb7c21583b711d5)) (q (w 0x324126827284d7 0x3e40558424849b 0x129c38a42718dc2 0x1b6419e86de84e7) (w 0x9d6017827108aa 0x2460ac829d0121 0x33c064840b001d 0x244007428d84ea))) (q (q (w 0x24613a80cf0192 0x88a14cc32b0e35 0xa640028715094a 0x34c14e852b051a) (w 0x244138850504ea 0x14b400240918db2 0x2461028090851b 0x9d405b830f0dc5)) (q (w 0x1b62102c2710006 0x924058406380c6 0xa7421d80910e2e 0x24613a80d3040a) (w 0x3a058c1b30db1 0xa5c55041b38ed2 0x9c61518914840b 0x6aa0ebc44b03ad)))) (q (q (q (w 0x504362407d80fa 0x5240a086d084eb 0x1144225837a8533 0x3c03486b8853b) (w 0x255c09180f1028a 0xdea034c13d023a 0x10ec06c884d01d6 0x4f414e806901a6)) (q (w 0x52437140698526 0xfd2034c27500d2 0xc1420a877303ca 0x1922069c5f9056a) (w 0x12842fb877d0a96 0xf841f184dd0936 0x22d449e40d989c2 0x5241648a9b0efa))) (q (q (w 0x107416081ee823b 0x1b72091c47d13b6 0x166419641ef8122 0xa861d380a0853b) (w 0xd4a156c32f0141 0x165c1c142d9889e 0x16e264805a85bf 0x89216bc44905ad)) (q (w 0x16c427b42258896 0x2a612480a885e3 0x1e214dc52b0535 0x7d40f14079889a) (w 0x65e478819683c7 0x5a0fac5290445 0x8dc36c40178182 0x8de11c86d88183))))) (q (q (q (q (w 0x1b620b6c16d0db1 0x8cc36c416b82d6 0x8e629986d88467 0x1b62187c5370db1) (w 0x1c436c4295852a 0x1d603a86d880e3 0x1b6203bc0770db1 0x19c36c406b80d6)) (q (w 0x5c60b886d880cf 0x1b62148c2910db1 0x63c36c41898312 0x5be0b786d8831f) (w 0x1b620bac1750db1 0x63436c406f80de 0x6be0d786d8831b 0x1b620d6c1ad0db1))) (q (q (w 0x66c0cc41b5836a 0x5f60cd817c8333 0x22da0cdc0ab0845 0x63c290432b88ee) (w 0xcbe0c6800e865b 0x44e0898115036d 0x70a08ac59f0659 0x70e27083c3014a)) (q (w 0x2fc085801504c5 0x2fe2be8626802b 0x6d2196c39f067d 0x1dc058433f80ee) (w 0x1e2c53e43418f16 0xcd430a43498b42 0x80c14143358762 0xd2c06342038312)))) (q (q (q (w 0x150415f40c782ea 0x63c14a8862857f 0x32e0658a1686a7 0x32a1abc06b145d) (w 0x11400740cb81e2 0x41410943658cb2 0x16440ff4369885a 0x384141828905d2)) (q (w 0x6c62cf818f0362 0x7fe32c8063001d 0x90c558801904c1 0x5b40d64019858e) (w 0xf4c1d9812e86e7 0x242429884f90a3a 0x42a097c3670b3a 0x66201fc039007e))) (q (q (w 0x94429a8781060e 0x1dc032800f0ed2 0x19607c811f00da 0x2dc06189fd0e29) (w 0x3d40c689a280db 0x1ee180807a81eb 0x9bc24d817f1241 0x254a08fc54d0c7a)) (q (w 0x2a3432c40bb8176 0xa1c104819884df 0x3ee12880fb0a6a 0xa0c14481930369) (w 0xa0c0c481c68327 0x8263598305049e 0xc32144c17308ad 0x1ac1b9430784a2)))))) (q (q (q (q (q (w 0x944154800f0182 0x3d40c785910b26 0x182210fc21f06a6 0x8e428f430d858e) (w 0xd4c0c7855d0b22 0xc1a10fc597043e 0x166c006430781e2 0x63c11c8442801b)) (q (w 0xdf60c980b086e7 0x6ba1c0c18d00ce 0x5321c1c28503b6 0x7e41ca414d894a) (w 0x2a20fcc33304d6 0x2a616e82db0312 0x11c04f8981001d 0x7c3834047881a))) (q (q (w 0xb7c0fd81dc813f 0x11a0eec4c30b32 0x7ec1ee83bb055e 0xa2c22484c3016a) (w 0x8941ca404782be 0xd4445141fb853a 0x1574154854502f2 0x16242c5839511e2)) (q (w 0x9e405383a90be6 0xe52053c30103e6 0xc1c099836501a2 0xc04228829702b2) (w 0xbf41ca40d184f2 0x139417041338752 0x30407f83370012 0x93c0e385f11086)))) (q (q (q (w 0x37c141858d04a2 0x165c14a818f06a6 0x26180813301a2 0x32c14b835703fd) (w 0x21a065c45102b2 0x12244ee40d18152 0x1ab422784f109de 0x163412c40df85b2)) (q (w 0xa5442185f306ce 0x16642618301044e 0x11041aa85128267 0x197c1a485e902fe) (w 0x16642c8858f09ea 0x287a0bcc0f90f16 0x3a0e3c251081a 0x6da035c06300d6))) (q (q (w 0xcba0efc1df03ca 0xfd20c9c19302da 0x32405941e582d6 0xfac36540b381e2) (w 0x3f407540c98e0e 0x792075c291031a 0x1c1a078c29105c6 0x19741c641e58642)) (q (w 0x896161811c83ff 0x1372127c1cd15dd 0x966165847d0386 0xdc411e83770839) (w 0x10c2135c47d0186 0x112c18f80b501f2 0xba43508318816b 0x164c0908781027a))))) (q (q (q (q (w 0x130c0bb878b01f2 0x1ae077806b0896 0xa1a077c78b1525 0x834102412195aa) (w 0x81650a83010ac6 0x342145c01f0da9 0xc3c08940d18b36 0x37435c802b046e)) (q (w 0x1940bc81c713fe 0x16c43c580f90412 0x3bc09e82590dce 0x892015c44d00ee) (w 0x231418d8319043a 0x2844015818b05d2 0x166412c86e70dca 0x113403b80ef027a))) (q (q (w 0x1e2c07c82090382 0x3a015c6dd0dc6 0xd0c1a5892904fa 0x11342cc816f0a06) (w 0xe04104834f03be 0xac293878b01f2 0xae22680770b32 0xc7206ec3e11279)) (q (w 0xbbc175811d03fe 0x284406e867d081e 0x5e614c811d918a 0x43c340801701c5) (w 0x50c46280dd1422 0x32636580c30192 0x29520bcc02b02f2 0x5c01a80e715fa)))) (q (q (q (w 0x43c08484cb118e 0x85c368829901cf 0xae01581790e16 0x39e0a080c301cd) (w 0xac03585f9008d 0x11cc20b8aac808f 0x166418f815f0256 0xd2c05b831280d7)) (q (w 0x3c187806f018e 0x39c36a893514be 0x11c03584490986 0xae36f86dd0056) (w 0x1c74023c1490239 0x214395411d800a 0x149c29487250426 0xac1bd802b023a))) (q (q (w 0x1c3429481e4810b 0xae36f802b010a 0xa141e381890821 0x3c4359830511e2) (w 0x2162cc82490522 0x192078c6e70056 0x11343c480eb0876 0x2dc17d86c4823b)) (q (w 0x25a4160816b04ee 0x138424d81c30786 0x92423e8a1109ba 0x47437180690522) (w 0xac07885bd0c0e 0x8dc3ae81b681e3 0x249424d896902d6 0x11f409b86bd00ea))))))) (q (q (q (q (q (q (w 0x924042870f0c0e 0x1b2c38581430522 0x21601580f1023a 0x21604280050dc1) (w 0x11a40f585630091 0xa140c484c3061e 0x12612485990522 0x21c02481db036d)) (q (w 0x5c40378291061e 0x130c0758a5f001e 0x17041cd40498892 0x12404240f188f2) (w 0x19fc042837b0056 0x11f43fc8a788057 0x21629482128093 0x6d2015c02b0dbd))) (q (q (w 0x62c2f78233041a 0x4762fd85b114ba 0x49a095c1430da9 0x50c17c80dd118a) (w 0x1c942d4871c826f 0x64c060811282bf 0x3e407280650412 0x166c03b8307089a)) (q (w 0x340f64113852a 0x140c0bf804102de 0x16bc29c85110a1e 0x15e41fe82e50b86) (w 0xb1c167833b0aea 0x11f4024841d14f2 0x43c00b8136801b 0x5720b5c1431422)))) (q (q (q (w 0x166c181811d00ea 0x1d61878113052a 0x140c29c823d0dcd 0x1fa40b0841d0676) (w 0x105c03a86e304aa 0x1d6015830f0226 0x35c44182c1138d 0x17ec2d8820f0316)) (q (w 0x4ca06bc3010b36 0x1d42fe822706c2 0x2dc00640758056 0x4740078317018e) (w 0x166c03b830701ea 0x1c7c015815f052a 0x44e1878075000a 0x30c00680d7062d))) (q (q (w 0xa5418781130d9e 0x1438f802b02be 0x304104400d80ea 0x31c0db83230222) (w 0x3d400781750696 0x31e14a8077060e 0x1c7c06382a10371 0x342938529010a)) (q (w 0xdec03a802b02be 0x1b7c01580d100ea 0xae2fc81dc801b 0x3403ac18f02a5) (w 0x31e02386e2810b 0x6d40ec83050961 0x8e403b878b0682 0x9ac36580d1831e))))) (q (q (q (q (w 0x31c385804b0e1e 0x35e0068239010a 0xed42068043001d 0x17241b3813b10f6) (w 0x34400640438892 0x8e4021837a81a3 0x6ba06bc0d7001a 0x3d615480c102da)) (q (w 0xc5430f84c7092d 0x4462fd862105e2 0x44e1a985910229 0xdac2ae80f5001d) (w 0x117c2c882510e7e 0xa540c783530226 0x3407ac2390602 0x8e402140d781ae))) (q (q (w 0x44e016800c8087 0x3441b440d781ae 0x35c04287130a0a 0x643284115801a) (w 0x4040e5821d0c76 0x66165814f0612 0xc5c00c80d10d99 0x1c1c0428713022a)) (q (w 0x3200cc0d70e2a 0x3fa042c019043e 0x94403a823908c2 0x63c1a982830b22) (w 0x2140068301052a 0x3402180198032 0x66089801906f6 0x4da021c299034d)))) (q (q (q (w 0x1b14042c14311f2 0x13241ca8397040a 0x1b742fd829d05e2 0xf43708019018e) (w 0x34606386dc807b 0x146068830100a1 0x3e414b81470d71 0x14424d8979089a)) (q (w 0x2844042405181a2 0x1b12042c12b0daa 0x14404280d186c6 0x1b8201ec019007a) (w 0xf400c8051867a 0x2d4373403d8dc6 0x8340cc40b5807a 0xce01985f70cb6))) (q (q (w 0xcc1748ae30db9 0x5dc07c858b0b26 0xf4261859913de 0x7ea019c019016a) (w 0xf401981d70bfa 0xba413a831a8067 0x2cf40d340b5856a 0x1b540a880d78282)) (q (w 0x2d600c822b016a 0xf405a806b0e1d 0x9d43da406b8066 0x1ac36e80b58596) (w 0x1b12035c0330032 0x146c27584730076 0x17cc2a5844913ba 0x14b426185990602)))))) (q (q (q (q (q (w 0x1ac01e85fd053a 0xce37280190066 0xf201dc2cb03c1 0xc7a019c03306f6) (w 0xca01ec5f903fa 0x18da035c0f9054a 0x25e436e86b902aa 0x188430f40ff8936)) (q (w 0x3fc2ef819f0e16 0x13242638395018e 0x1ae373803300d6 0x39207fc0f90549) (w 0x4f436e80e5852e 0x31c371847d09ba 0xcc03580ff0936 0x183c1a2864a80d7))) (q (q (w 0x44406440bd817a 0x640198047010a 0x1b8c03580d100d6 0xcc1b389ee808f) (w 0xac019406b808e 0x8ac06b4085808e 0x31c1e4870e818f 0xcc04286d502a2)) (q (w 0x2160358019008e 0x21403580b50031 0x1b742fe80a680d7 0x1ac02384c30066) (w 0x13e4298807e8067 0xcf401986e0808f 0x1e1c3c040338032 0x924149806901f2)))) (q (q (q (w 0x7bc01980190456 0xbbc16a406b8066 0x23942a5856d03aa 0x1ed418d82e90546) (w 0x1ac297822b0532 0x1fe2d880330032 0xc2c26e8473057d 0xf9a042c7b50582)) (q (w 0x75434688a70556 0x10c46e824f03a2 0xa643da822b0da2 0xa641cb80850a5e) (w 0x1ac03f849b0272 0x1a9445e40438032 0xf840ea88b90a7e 0x2aea03fc75b0ada))) (q (q (w 0x1fc2a78085918a 0x53c18488f91422 0x10c39386d50e56 0x1ac00c852f0456) (w 0x284406e8084814f 0x86c0a18019010b 0xcc03585df016b 0xa740fc40c9814e)) (q (w 0x3462ef870b033e 0x34206bc1430109 0x32601980a70192 0x86c06480850e4d) (w 0x6403585df014e 0x1c9c035812b0066 0xbbc06c40a78192 0x11cc18d82e90546))))) (q (q (q (q (w 0x152c2b685390bb6 0xc6c16082e9056e 0xc2c05385990f6a 0x16c400c852f0456) (w 0x177c05a806b0532 0x4e205ac06b0066 0x11e05380b5008e 0x11c02181110e15)) (q (w 0x4ac0424043814e 0x1ac02187270daa 0xbbc12540438032 0x17c42d185c3118a) (w 0x1384174849b0786 0x8ac2cc831b09ba 0x181c0a4847d11ea 0x10c2de80190616))) (q (q (w 0x24d4067800e808f 0x1134149806514be 0x21436540658066 0x5ec3ec8122810b) (w 0x92403d8011118a 0x11f427083e307c2 0x11c0328125010a 0x4600c80330086)) (q (w 0x126c26e81ef0249 0x11f401980470022 0xf2008c6e30086 0xb34593402b8056) (w 0x23743da803d8636 0x10e36e822b0282 0xac2fe86c50dce 0x4400c844905ae)))) (q (q (q (w 0x9ec069402b80d6 0x19603586c4808f 0xc6c17482b50dcd 0x11c387406b8456) (w 0x44015813d00d6 0x19402180190066 0x64447840438032 0xe54070810d00a6)) (q (w 0xd9c2e4805b0872 0xac09e84c30086 0xae00880650892 0x1ec4b482dd078d) (w 0x17f4261828f0492 0x46008802b0066 0x142015c03d0639 0x4636f80190022))) (q (q (w 0x183c30b80f30d01 0x43408480570172 0x6619580dd0476 0x62019c47f11b1) (w 0x8ec06e832b024e 0x15b200cc1430066 0x1f425b850d0496 0x5a40ce8a1d034a)) (q (w 0x9fc31a86410c1e 0x3a4315802b05de 0x8ac18d82530a5e 0x1a43da82c5059a) (w 0xf607c82808057 0x384362899713f1 0xf2c22386e3080a 0x44222859911de)))))))) (q (q (q (q (q (q (q (w 0xc3c0ba81b68087 0xbc008404780de 0x126c56040518d8a 0x1440a180110086) (w 0x10e02184c30dc6 0x6fa028c16f036d 0x13b4131405384e2 0x20fc097405b84c2)) (q (w 0x1554266406586ce 0xb1c167864a80d7 0x941e8807880f7 0x3e40cb82a50452) (w 0x1da41b3859d089a 0x1461878050804b 0x6a203cc15901c9 0x106203ec18103c6))) (q (q (w 0x11c3c740858af2 0x6c17f823310ba 0x63c11c84f908c2 0x15c58a401b8b3e) (w 0x17f406f404786be 0x55c038826e814f 0x1bc033800e80e3 0x1be0e6864880cf)) (q (w 0x2d62a984a90bc1 0x1b9a05cc2130e55 0x10c04d40c98136 0x33e00f87088137) (w 0x236c17a812d0561 0x3462d282c70486 0x34e1bf81d304c9 0x144204fc09f0e31)))) (q (q (q (w 0x15ec121850f0082 0x1c82020c05304c2 0x1bc06940cf819e 0xb3c3f982bc80df) (w 0x1be2a6806e81a7 0x42a004c5fd0011 0x1df2062c10f018a 0x24dc2a9806b1176)) (q (w 0x1ae18686510376 0x36639680430e3d 0x37e39780430e41 0x39656283250689) (w 0x3ce38880430e11 0x3fe38e80430e51 0x392080c2bb0e49 0xb1c46d80a50976))) (q (q (w 0x3961bf81be814b 0x23c046881701ed 0xca42b5856d0462 0x23632386550c96) (w 0x43a03ac0750e39 0x1c7201ac109006a 0x27c38a408f819e 0x198c1698260819f)) (q (w 0x3b43cb867d0aee 0x1ca2076c1bd047e 0x37c0478043003e 0x1ba402186e081bf) (w 0x42e061816a81ef 0x6a02dc57700b5 0x32418b4111852a 0x2e408286e08227))))) (q (q (q (q (w 0x4564b3850a820b 0x11d416980b5048d 0xd2c0118106816b 0xf4c1ed81e9001e) (w 0x2424298843708c2 0x1b941b3804309f2 0x41e06b871a8047 0x2d208ec0430dd1)) (q (w 0x9942bb8243073e 0x30c13183710ffa 0x44c0118104816b 0x45437440238046) (w 0x102089c043020b 0x1062a6852900de 0x127c0fb803f06b9 0x6541f183e101da))) (q (q (w 0x3b6294806f0082 0x1f3c06e84e30565 0x4560a1850b095a 0x3b601180ed0186) (w 0x44c076810b0e35 0x7d2076c6e10086 0x4412f84a5052a 0x10b4050805d064e)) (q (w 0x412076c02301da 0x45439141058136 0x104c02e809b020a 0x454011409b8046) (w 0x68403f8260820b 0x7c4508810f0af6 0x594061854d0a5a 0x6541f1807e8217)))) (q (q (q (w 0x153429680530432 0x15dc26a883280a7 0x42c029826105ce 0x30c03780b502ca) (w 0x10b4296810500a7 0x1c4a03fc02301da 0x16a029c52d00a6 0x67408188330302)) (q (w 0x354066809d14b2 0x14c252814d0836 0x41a029c54d0a5a 0x3b404d801100fe) (w 0x16c029825e80b7 0x8c076809b0022 0x10c3748053839e 0x1fe008825e80b7))) (q (q (w 0x14e02d80530192 0x200202dc3cb0dc5 0x18e406180bf000e 0xd400b88c70c2a) (w 0x202003c0c3021e 0x1534037808d0732 0x24ec12d40178186 0x65408c85730b56)) (q (w 0x1bc00b81e30422 0x6f410888290186 0x4fc29480c30082 0x1e02d80cf000e) (w 0x23c001805d013d 0x1e00380178666 0x1f40d5824301c9 0x1640b28131003a)))))) (q (q (q (q (q (w 0xcb201ac0c30a5a 0x193c1738ab50ce2 0x2002020c0c3037e 0x30c2968183017e) (w 0x60417b837880df 0x1d0203ec52d0ab2 0x58c02085ad05ea 0x33c01a807d00de)) (q (w 0x1e003801700b6 0x10b400380df01e5 0xbcc0494007802e 0x60948001030a) (w 0xfc47b80370a25 0x134c2bd82450c2a 0x193c30986330002 0xdfc54a40018252))) (q (q (w 0x5e00380018002 0x135c25d82c90391 0x2254179899b10d6 0x141400b80b700da) (w 0x8c0298007085a 0xd60f18a94802f 0xd400b80c30001 0x60118053000e)) (q (w 0x400389eb0dc1 0x8c294802300a6 0x41c580068003 0x1c6a000c02300a6) (w 0x5e02187290796 0x9b42c282d10441 0x79c4ee84eb0d5a 0x26fc3aa80ad0bf2)))) (q (q (q (w 0x174018844f0e46 0x5e00b807f0666 0x1414003830b01ce 0x400b80c3018e) (w 0x141402980070616 0x1df2000c6e70046 0x84415e80330656 0x16940a1811b01ba)) (q (w 0x1c6a003c0f70002 0xaec00040178022 0x1d1400a4007800e 0x1c2c07a8728802b) (w 0x1d439240238e4a 0xce088871e8063 0xd9c1da883f032d 0xa5437282390b92))) (q (q (w 0xc436e80330892 0x20ca018c5df000e 0x266456c82bd05da 0xce2d2854d0a52) (w 0xc607b80010062 0xd614a81b10dc9 0xd6c01a82350e19 0x152c051864f0c2a)) (q (w 0xbd417b82b9002a 0x12e451d857d0806 0x3a42d289e310da 0x5c004801a806b) (w 0xc36e86e5052a 0x59c15340098046 0x17cc02a85a30a96 0x131408686b903e6))))) (q (q (q (q (w 0xe5409e815b077e 0xc042fe8279014e 0x6e05b834d0dd2 0x42409e80a70dd1) (w 0x1b7400b801b002e 0x16a407485290c56 0xc401a80090dc6 0x2502003c0070002)) (q (w 0x10d420084b70496 0xef430d805f0072 0x9040e58319043a 0x2c0c074862b0026) (w 0x52c4158141121e 0x2600080070596 0x3dc00383ad0001 0xf2c37040078012))) (q (q (w 0xcc03287168013 0x4e1bd84490bbe 0x16402b84810669 0x844062864f00d6) (w 0x4c06180d3061a 0x2400085a5000e 0xcc03287248027 0x642ef871d088a)) (q (w 0x155c48487248037 0x4d449b40238a96 0x11e4240802312ea 0x1f6425d89648047) (w 0x107429d816507fa 0x8c3ef83710832 0x1c5406180d3061a 0x1c00c801b0e3a)))) (q (q (q (w 0x2c1a009c0010026 0x2bd200dc4b512ca 0x183c0238aa704ba 0x100c15c824b0cf6) (w 0x294328864b002a 0x3a44f184b90c56 0xaf400d80330422 0xc26885a50a5e)) (q (w 0x5600980070002 0x10d42a580730201 0x3a425c8a3b0066 0x4e0008013002a) (w 0x15ec19c835904d1 0x98424087d90b5e 0xb9c00e879f1616 0x2f200ac30d01a6))) (q (q (w 0xdbc02b81a101e2 0xc34069807b01c6 0x98c09880d9002a 0x24008871b0186) (w 0x1c29780130002 0xa6c07880848037 0x15aa00ec52f0432 0x11e41e285af1276)) (q (w 0x95c20c8a29030e 0x6c2bb857b0afa 0x34c06c8015003a 0x4438d80c3061a) (w 0x1c29780130012 0xdd422480650002 0x2600980090022 0x4004801901fd))))))) (q (q (q (q (w 0x29a004c013000e 0x1b7437486b902b6 0x5c074803b0052 0x2400380010006) (w 0xaec37140078026 0x600480070002 0x1b12003c0c100a1 0xdb421b40018002)) (q (w 0x27741c98067081a 0x112402182390b92 0x444e881b48013 0xf5c371808900ee) (w 0x1e2c0c7823506e6 0x2438f82390002 0x902004c6e30dca 0x2009c22f028a))) (q (q (w 0x274419f4015805e 0x1e2c0c7823507ae 0x4411c800106e6 0x4c3604019802a) (w 0x2e4228878b00e2 0x4371842d0722 0x1c32009c0090032 0x641c880130196)) (q (w 0x4004842d0dc6 0x4e25281f48013 0x1cb2005c3fb0015 0x54006871b0b52) (w 0x36c38b400d8032 0x1c1c00581e48037 0x6400d8aa9094a 0x2ba005c00d002a)))) (q (q (q (w 0x5400586e3113a 0x73c006400b801a 0x5400583170096 0x741bd8332803b) (w 0x2e00a800b062e 0x5400c801b0011 0x12e40fa4009801a 0x4004800d0f16)) (q (w 0x28400980ce8013 0x2c18580090172 0x54000878b001a 0x71432840098032) (w 0xbcc40881bb01a2 0x1b82005c2cb0b4a 0x2c39940098012 0x25043f083a505e6))) (q (q (w 0x1b72005c5a50596 0x2b74188400d839e 0x3bc09e86e30dba 0x24006844d00ee) (w 0x2421680f70002 0x6e08f86e48027 0x6400480f90f16 0x2402186e90002)) (w 0x660048001089a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1245237),(1,15100207189),(2,6980034645),(3,869295894763208744),(4,14361731112),(5,572025876515299374),(6,12885942369),(8,2089172),(9,12885336104),(10,1744949),(11,14228111444),(12,6979756072),(13,69521204589656105093685352),(15,16980385985),(18,9371986444118107029657),(21,4612077867332587036697),(22,1892404),(23,1745049),(30,1108003718585065524),(33,2089175),(34,104465953792135),(36,563003285440004116),(37,1139528367697559616),(38,106114013380660),(39,972891881876021383),(46,16980287575),(49,84121834545192),(52,4362502177),(59,10268778536),(60,123709488111769),(65,62871743399174749788635270),(67,12616892456),(69,571992890830880815),(72,12953264180),(74,14430150708),(75,6493907013966452817953),(76,563017030140862524),(80,8322211925),(84,1107991623889223720),(85,12953575476),(87,1013427578131185728),(88,8560118003803140194344),(89,9076662876558893146164),(93,65289927034751440615432254),(107,53332018536473),(109,69827377766485),(117,118206560108584),(121,105561572687936),(123,1032278),(125,74357424376948685458685993),(142,1761406),(144,74355727109842020766023712),(154,38386900036986235108270105),(175,1035951073959608405),(185,11073388584),(189,11074052148),(190,774709854475821097),(196,11745419304),(198,11208286248),(204,1035923583015108649),(205,135252883456052),(209,828732157404700759),(214,6789194543930004275240),(215,8560118009300832780328),(217,1040449721691324548),(237,12819341489),(242,963886881375584320),(247,10268180532),(257,828759649960509480),(259,572025879535648872),(273,6788973833459308675159),(278,4686036001857164992577),(281,106114751782952),(292,1466420),(294,828752501658509364),(307,118210453078068),(313,1008922871139590228),(324,101165002293288),(325,1013416029232005144),(326,56630687997993),(327,12953526324),(328,12415565864),(329,12416393268),(335,15101288661),(342,572010484829167648),(349,68725987008537),(365,106115557081140),(374,572009384579162156),(391,1908776),(392,123705863905296),(395,138552828133500),(408,468396903785242641),(414,5839167529),(442,1144038014773264510),(445,15101247700),(446,74357498024303496445100072),(449,609136623999642763803825045544),(451,455612109564569950130793013318),(456,1035951623716372582),(464,9076694401757962453124),(483,846777896961876020),(485,15101255893),(487,122604070166590),(502,123709689569425),(503,35738288988177),(511,963839045975851093),(517,140200685658164),(520,139100905914420),(528,828760197904244788),(531,9076667380159930007702),(532,139101174267956),(537,117107988676660),(543,123709488226454),(556,972894630654926900),(557,116558232870965),(558,9076811514592278274198),(561,10268745780),(565,959367887646138420),(651,576949881743031782161312530582),(666,118209849376915),(687,10134659209),(724,6912925781),(848,138542827675701),(965,12416393256),(980,10268893316),(982,7932820611758193541265),(989,69823350833184),(1001,1139538264241840292),(1008,69827377725500),(1032,69823350931488),(1050,139650863194285),(1055,118761685827731),(1103,972891881875767367),(1186,101166210342935),(1197,135805256892580),(1228,69827377815614),(1229,69823350931481),(1262,15101280465),(1267,1013431976379072665),(1281,563003285574426644),(1327,122060287959187),(1381,69827377815646),(1388,563017031013433421),(1396,572014334193680422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xdf40c48007084d 0x3e42d0878b00ee 0x149c00980090002 0x3437140078032) (w 0x1c10a808a8013 0x26004811c801b 0x1a84006800b0dcd 0x407c87ac8017)) (q (w 0x6cc05d86e4801b 0x10fc22d8083004e 0x112c22e83ed0796 0x3407c85a10002) (w 0xbcc1f783110d72 0x1f4a009c0070002 0x14641ca883502fa 0x14d426082870a2e))) (q (q (w 0x297c07d8251081a 0x84030800f107e 0x11740218007022e 0x422580f90b42) (w 0xc4435c800d0026 0x2c00382f307de 0x10b407b80090002 0x14bc00340098dba)) (q (w 0xa5c00d40098012 0x407c8009089a 0x2403c80008017 0x10b400580f6801b) (w 0x414b800d004a 0x1c29780090086 0x1436f40018dc2 0x1c29780150002)))) (q (q (q (w 0xc3c4ad83828003 0xa441248173068e 0x422003c001010e 0x252004c319128a) (w 0x174005c6e10002 0x5ec133400d8dce 0x1a009c0010852 0xa441448433031a)) (q (w 0xbc36240078002 0x2c40ed8044802b 0x40c68291035e 0x3401580068033) (w 0xaec006401b8002 0x1ba444f8386803b 0x3c205804f008a 0xa3c22c89dd08d6))) (q (q (w 0xd1c227829f0156 0x3437286e30dba 0x740008249005a 0x14bc00580150036) (w 0x41474007800e 0x3600082488017 0x104200ac00105b5 0x4210401b8002)) (q (w 0x8e0008428803b 0x118a012c001078d 0x40f740298002 0xbe00080aa8057) (w 0xa4a016c0010059 0x402640318002 0xd600081728067 0x66a01bc0010121))))) (q (q (q (q (w 0x403440398002 0xfe00082908077 0x21a020c0010499 0x414440438002) (w 0x11e0008266808b 0x3aa026c0010165 0x4054404f8002 0x6000803c80a3)) (q (w 0x1b5a01ec0110e45 0x441ba40538022 0x2b2c56c813480ab 0x153429585a51332) (w 0x424070812080af 0x2dc02182c1001a 0x16601d803f008a 0x16e2d280990dc5))) (q (q (w 0xd40148041001d 0x64029800f807e 0x143718527055a 0x10c01a80070006) (w 0x204436b40038dc2 0xb04003801100b2 0x3c2d0803b0086 0x80c0d64005809e)) (q (w 0xa400787a900c6 0x3e0c4803f006a 0x62400780090d99 0x2dc02182c10036) (w 0x1c01d803f008a 0x5c294822c8013 0xb438b80050e26 0x2600380090e32)))) (q (q (q (w 0x2400280a10dc1 0xb4024815e801f 0x11405b80430582 0x240078005007e) (w 0xc4cd8054801f 0xec02182c1000e 0xe0078009000a 0x10c2d080510db9)) (q (w 0x8c02540058006 0x140018035000e 0x6b42af80328013 0x1c1c00a82330312) (w 0x1140218035000e 0x1f82001c003007e 0x1c92007c72307fe 0x3e00785a91406))) (q (q (w 0x3a00ac0070021 0x2dc02182c1005a 0x2418b803f008a 0x540018007000a) (w 0xe002800706f6 0xc115803b0f75 0x279a004c11d000b 0x3401480310742)) (q (w 0xa34396400f8b42 0x1c00b8003005a 0xcf401e40118022 0x240038005002e) (w 0xa3436940058006 0x1b32004c003005a 0x140038707006e 0x5e002802a802b)))))) (q (q (q (q (w 0x1b4400980db0dcd 0x5400280170d96 0xba41e7800e802f 0xc4000804d0e1a) (w 0x1684002802d006e 0x14f41768ae88003 0x1694103817f15b2 0x14ac2a682851332)) (q (w 0x1b4c017800b0516 0x168400b80010d96 0xc016800d0dc2 0x14b40f24001800a) (w 0x10b400480370e1a 0x14001802d000e 0xdc0294009802a 0x24002800701e6))) (q (q (w 0x1b7a000c0090002 0x35c38e4009800e 0xc06b870a801f 0x35c3934015800a) (w 0x5c160805a802f 0x2c0098047004a 0xc006800f002a 0x1b72007c0090002)) (q (w 0x7c3734013800a 0x15c38640138026 0x560028003005a 0x82c08480970d71) (w 0x66405b83310402 0x74013802102fe 0x11c14280e101fa 0x54017800b0072)))) (q (q (w 0xdec2d0852f0026 0xc016800d000e 0x60008009001e 0x9cc296800b0445) (w 0xb400387170e0e 0xc19e8003000a 0x14b40d140098002 0x2c001802d0722)) (q (w 0x240578007085a 0x140038001085a 0x400880f70003 0xe) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h36 h44 h56 h58 h59 h60 h64 h78 h91 h100 h114 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2612076 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1156 85),(R u57 Z2076 57),(R (R Z3311 u120 120) u124 124)⟩,⟨Z336,(R u91 Z1384 91),Z2346,Z3665⟩,⟨Z565,(R u91 Z1586 91),(R (R u114 Z2592 114) u122 122),Z4043⟩,⟨Z943,(R u100 Z1868 100),(R u121 Z2935 121),Z943⟩⟩,⟨⟨(R u65 Z63 65),Z1194,Z2152,Z3385⟩,⟨Z405,Z1437,(R u15 Z2386 15),Z3774⟩,⟨Z616,Z1635,Z2644,Z4131⟩,⟨Z1001,(R u37 Z1911 37),(R u121 (R u91 Z3041 91) 121),Z1001⟩⟩,⟨⟨(R u1 Z104 1),Z1235,Z2222,Z3501⟩,⟨Z474,Z1500,Z2413,Z3911⟩,⟨(R u15 Z783 15),(R u100 Z1749 100),(R u114 Z2796 114),(R u15 Z783 15)⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),Z3178,(R u85 Z1060 85)⟩⟩,⟨⟨Z172,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2285 37),Z3602⟩,⟨Z512,Z1541,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3951 u14 14) u78 78)⟩,⟨Z883,(R u100 Z1796 100),(R (R Z2853 u117 117) u120 120),Z883⟩,⟨(R u85 Z1107 85),(R u56 Z2019 56),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),(R u121 Z2100 121),Z3317⟩,⟨Z370,(R u91 Z1391 91),Z2356,Z3689⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1603 u79 79),Z2606,Z4069⟩,⟨(R u91 Z967 91),(R u37 Z1875 37),(R u121 Z2939 121),(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z67 65),Z1199,(R Z2168 u122 122),Z3418⟩,⟨(R u65 Z434 65),(R u21 Z1456 21),Z2390,Z3823⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1646,(R u60 (R u56 Z2652 56) 60),Z4140⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1932 101),(R u57 Z3112 57),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R u121 (R u91 Z1265 91) 121),(R u100 Z2254 100),Z3519⟩,⟨Z488,Z1511,Z2425,Z3923⟩,⟨(R u15 Z787 15),(R u100 Z1753 100),(R (R Z2803 u117 117) u120 120),(R u15 Z787 15)⟩,⟨Z1076,(R u37 Z1970 37),(R (R Z3183 u58 58) u190 190),Z1076⟩⟩,⟨⟨Z178,Z1322,(R u101 Z2310 101),Z3613⟩,⟨(R u15 Z519 15),Z1553,Z2474,(R (R Z3960 u14 14) u78 78)⟩,⟨(R (R Z908 u17 17) u50 50),(R u100 Z1800 100),(R u56 Z2869 56),(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1112 85),(R u100 Z2042 100),Z3247,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,Z1180,(R Z2112 u97 97),Z3322⟩,⟨(R Z376 u136 136),(R u91 Z1422 91),Z2367,Z3742⟩,⟨Z595,Z1614,(R (R Z2616 u59 59) u179 179),Z4078⟩,⟨Z972,(R u101 Z1891 101),(R u121 Z2943 121),Z972⟩⟩,⟨⟨Z87,Z1203,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3475⟩,⟨(R u65 Z447 65),(R Z1470 u157 157),(R u15 Z2395 15),Z3870⟩,⟨(R u15 Z730 15),Z1654,(R u114 (R u100 Z2676 100) 114),(R u15 Z730 15)⟩,⟨Z1038,(R u101 Z1936 101),(R u121 Z3132 121),Z1038⟩⟩,⟨⟨Z139,(R u121 (R u91 Z1277 91) 121),Z2262,Z3525⟩,⟨Z500,(R Z1521 u14 14),Z2435,Z3931⟩,⟨Z797,(R u114 Z1757 114),(R u56 Z2813 56),Z797⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),Z3199,(R u21 Z1081 21)⟩⟩,⟨⟨Z184,(R Z1337 u122 122),Z2325,Z3639⟩,⟨(R u91 Z541 91),Z1562,Z2486,Z4024⟩,⟨Z923,Z1811,(R (R (R u56 Z2885 56) u64 64) u184 184),Z923⟩,⟨(R u21 Z1131 21),(R u100 Z2050 100),Z3260,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z1189 56),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3328⟩,⟨Z401,(R u91 Z1428 91),(R Z2379 u78 78),Z3765⟩,⟨Z612,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2636,Z4122⟩,⟨(R Z985 u81 81),(R u37 Z1906 37),(R u121 Z3037 121),(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),Z1220,Z2218,Z3495⟩,⟨Z462,(R u85 Z1488 85),(R u15 Z2401 15),(R (R Z3896 u14 14) u78 78)⟩,⟨(R (R u15 Z745 15) u143 143),Z1658,Z2753,(R (R u15 Z745 15) u143 143)⟩,⟨(R u21 Z1044 21),(R u101 Z1940 101),(R u121 Z3144 121),(R u21 Z1044 21)⟩⟩,⟨⟨Z155,Z1294,Z2276,Z3560⟩,⟨(R Z507 u78 78),Z1530,Z2450,(R (R Z3943 u14 14) u78 78)⟩,⟨Z822,Z1784,Z2824,Z822⟩,⟨(R u85 Z1103 85),(R u101 Z1997 101),(R Z3207 u122 122),(R u85 Z1103 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u91 Z1372 91),Z2335,Z3649⟩,⟨(R u91 Z548 91),(R Z1575 u27 27),(R u121 (R u114 Z2516 114) 121),Z4033⟩,⟨(R u114 Z928 114),(R u100 Z1860 100),(R u57 Z2926 57),(R u114 Z928 114)⟩,⟨(R u21 Z1141 21),Z2064,Z3293,(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1157 85),(R u57 Z2080 57),(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R Z352 u69 69) u79 79),(R u91 Z1388 91),(R Z2351 u14 14),Z3666⟩,⟨Z566,Z1588,(R (R u114 Z2593 114) u122 122),Z4048⟩,⟨Z946,(R u100 Z1869 100),(R u121 Z2936 121),Z946⟩⟩,⟨⟨(R u65 Z64 65),(R u56 Z1195 56),(R Z2164 u122 122),Z3388⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),Z2387,Z3811⟩,⟨Z617,Z1636,Z2645,Z4132⟩,⟨Z1005,(R u37 Z1912 37),Z3105,Z1005⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1242 57),Z2250,Z3505⟩,⟨Z475,Z1501,Z2414,Z3917⟩,⟨(R u15 Z784 15),(R u114 (R u100 Z1750 100) 114),(R u114 Z2797 114),(R u15 Z784 15)⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1062 85)⟩⟩,⟨⟨Z175,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3603⟩,⟨(R u15 Z513 15),Z1544,Z2465,(R (R Z3952 u14 14) u78 78)⟩,⟨Z894,(R u100 Z1797 100),(R (R Z2855 u117 117) u120 120),Z894⟩,⟨(R u85 Z1108 85),(R u56 Z2025 56),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),(R u121 Z2102 121),Z3318⟩,⟨Z371,(R u91 Z1392 91),Z2358,Z3690⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1606,Z2610,Z4070⟩,⟨Z969,(R u37 Z1879 37),(R u121 Z2940 121),Z969⟩⟩,⟨⟨(R u65 Z69 65),(R u56 Z1200 56),(R Z2169 u122 122),Z3445⟩,⟨(R u65 Z441 65),(R u21 Z1458 21),(R u15 Z2391 15),Z3854⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1647,(R u56 Z2654 56),Z4152⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1933 101),(R u57 Z3117 57),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),Z2256,Z3521⟩,⟨Z489,Z1513,(R Z2430 u79 79),Z3925⟩,⟨Z794,(R u114 (R u100 Z1754 100) 114),Z2806,Z794⟩,⟨(R u21 Z1077 21),(R u37 Z1971 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1077 21)⟩⟩,⟨⟨Z181,Z1325,(R u101 Z2313 101),Z3632⟩,⟨Z521,(R u15 Z1556 15),Z2482,Z4017⟩,⟨Z920,(R u100 Z1801 100),(R (R (R u56 Z2880 56) u64 64) u184 184),Z920⟩,⟨Z1128,(R u100 Z2044 100),Z3252,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1182,Z2117,Z3323⟩,⟨(R Z377 u136 136),(R u91 Z1423 91),Z2369,Z3746⟩,⟨Z602,Z1620,(R (R Z2618 u59 59) u179 179),Z4114⟩,⟨(R u91 Z980 91),(R u101 Z1895 101),(R u121 Z2944 121),(R u91 Z980 91)⟩⟩,⟨⟨Z88,Z1213,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3488⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),(R u15 Z2398 15),Z3871⟩,⟨(R u15 Z731 15),Z1655,(R u114 Z2677 114),(R u15 Z731 15)⟩,⟨Z1039,(R u101 Z1937 101),(R u121 Z3137 121),Z1039⟩⟩,⟨⟨Z141,(R u121 Z1280 121),(R u100 Z2264 100),Z3545⟩,⟨Z501,(R Z1524 u14 14),Z2437,Z3933⟩,⟨(R Z803 u14 14),(R u114 Z1758 114),(R u56 Z2814 56),(R Z803 u14 14)⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),Z3204,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z185 100),(R Z1338 u122 122),Z2329,Z3641⟩,⟨Z542,(R u15 Z1563 15),Z2487,Z4025⟩,⟨(R u114 Z924 114),(R Z1817 u97 97),(R u57 Z2923 57),(R u114 Z924 114)⟩,⟨(R u21 Z1132 21),Z2052,Z3261,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1190,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3351⟩,⟨Z402,Z1431,Z2382,Z3767⟩,⟨Z613,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2639,Z4123⟩,⟨Z989,(R u37 Z1907 37),(R u121 (R u91 Z3038 91) 121),Z989⟩⟩,⟨⟨(R u1 Z101 1),Z1222,Z2219,Z3496⟩,⟨Z463,(R u85 Z1490 85),(R u15 Z2402 15),Z3900⟩,⟨(R (R u15 Z748 15) u143 143),Z1712,(R u56 Z2767 56),(R (R u15 Z748 15) u143 143)⟩,⟨(R u21 Z1046 21),(R u101 Z1941 101),(R Z3155 u117 117),(R u21 Z1046 21)⟩⟩,⟨⟨Z158,Z1296,(R u37 Z2278 37),Z3598⟩,⟨(R Z508 u78 78),Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3944 u14 14) u78 78)⟩,⟨Z823,Z1785,Z2849,Z823⟩,⟨(R u85 Z1104 85),(R u101 Z1998 101),(R Z3209 u122 122),(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u91 Z1373 91),Z2340,Z3651⟩,⟨(R u91 Z554 91),(R u91 Z1580 91),(R (R u114 Z2588 114) u122 122),Z4035⟩,⟨(R u114 Z929 114),(R u100 Z1865 100),(R u57 Z2927 57),(R u114 Z929 114)⟩,⟨(R u21 Z1142 21),(R u57 Z2067 57),Z3294,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1158 85),(R u121 Z2093 121),(R (R Z3315 u120 120) u124 124)⟩,⟨Z359,(R u91 Z1389 91),(R Z2353 u14 14),Z3668⟩,⟨Z567,(R u91 Z1592 91),Z2594,Z4049⟩,⟨(R (R Z957 u17 17) u27 27),(R u100 Z1870 100),(R u121 Z2937 121),(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z65 65),Z1196,(R Z2166 u122 122),Z3412⟩,⟨(R u1 Z414 1),(R u21 Z1452 21),Z2388,Z3816⟩,⟨(R (R Z643 u5 5) u14 14),Z1640,Z2646,Z4134⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1913 37),(R u57 Z3106 57),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),(R u100 Z2251 100),Z3506⟩,⟨Z479,Z1504,Z2416,(R (R Z3918 u14 14) u78 78)⟩,⟨(R u15 Z785 15),(R u100 Z1751 100),(R u114 Z2798 114),(R u15 Z785 15)⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z176 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3604⟩,⟨Z516,(R Z1547 u78 78),Z2468,(R (R Z3954 u14 14) u78 78)⟩,⟨Z897,(R u100 Z1798 100),(R (R Z2856 u117 117) u120 120),Z897⟩,⟨(R u85 Z1109 85),(R u56 Z2031 56),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),(R u121 Z2106 121),Z3319⟩,⟨Z372,(R u91 Z1393 91),Z2361,Z3691⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1608,Z2613,Z4072⟩,⟨(R u91 Z970 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2941 121),(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z70 65),(R u56 Z1201 56),Z2170,Z3449⟩,⟨(R u65 Z443 65),(R u21 Z1462 21),(R u15 Z2392 15),Z3866⟩,⟨(R u15 Z728 15),Z1650,(R u60 Z2656 60),Z4153⟩,⟨Z1036,(R u101 Z1934 101),(R u57 Z3118 57),Z1036⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),(R u100 Z2258 100),Z3522⟩,⟨Z495,Z1515,(R Z2432 u79 79),Z3929⟩,⟨Z795,(R u114 Z1755 114),(R u56 Z2811 56),Z795⟩,⟨(R u21 Z1078 21),(R u37 Z1972 37),Z3192,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z182 100),Z1328,(R u101 Z2316 101),Z3635⟩,⟨(R u15 Z525 15),Z1557,Z2483,Z4019⟩,⟨Z921,Z1808,(R (R (R u56 Z2881 56) u64 64) u184 184),Z921⟩,⟨Z1129,Z2046,Z3258,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1187,Z2135,Z3325⟩,⟨Z399,(R u91 Z1425 91),Z2372,Z3749⟩,⟨Z603,(R (R Z1627 u28 28) u160 160),(R (R Z2619 u59 59) u179 179),Z4115⟩,⟨Z981,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u121 Z2945 121) u122 122),Z981⟩⟩,⟨⟨(R u1 Z90 1),Z1216,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491⟩,⟨Z455,(R u85 Z1481 85),Z2399,Z3872⟩,⟨(R u15 Z734 15),Z1656,(R u100 Z2683 100),(R u15 Z734 15)⟩,⟨Z1040,(R u101 Z1938 101),(R u121 Z3138 121),Z1040⟩⟩,⟨⟨Z146,Z1288,(R u100 Z2267 100),Z3546⟩,⟨Z505,(R Z1525 u14 14),Z2439,Z3938⟩,⟨Z820,Z1765,(R u56 Z2815 56),Z820⟩,⟨(R u21 Z1085 21),(R u101 Z1995 101),(R Z3205 u122 122),(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z186 100),(R Z1339 u122 122),Z2330,Z3644⟩,⟨(R u91 Z546 91),(R u15 Z1569 15),Z2488,Z4027⟩,⟨(R u114 Z925 114),(R u100 Z1845 100),(R u57 Z2924 57),(R u114 Z925 114)⟩,⟨(R u21 Z1133 21),(R u100 Z2055 100),Z3262,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z1191 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3353⟩,⟨Z403,Z1432,Z2383,Z3769⟩,⟨Z614,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2641,Z4124⟩,⟨Z990,(R u37 Z1908 37),(R u121 Z3039 121),Z990⟩⟩,⟨⟨(R u1 Z102 1),(R Z1230 u120 120),Z2220,Z3498⟩,⟨Z469,(R u85 Z1493 85),Z2409,Z3903⟩,⟨Z777,Z1730,(R u56 Z2768 56),Z777⟩,⟨(R u21 Z1050 21),Z1957,Z3158,(R u21 Z1050 21)⟩⟩,⟨⟨(R Z163 u36 36),Z1305,(R u37 Z2281 37),Z3599⟩,⟨(R Z510 u78 78),Z1537,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3946 u14 14) u78 78)⟩,⟨(R (R Z825 u78 78) u79 79),(R (R Z1787 u33 33) u36 36),Z2850,(R (R Z825 u78 78) u79 79)⟩,⟨(R u85 Z1105 85),(R u101 Z2000 101),(R Z3210 u122 122),(R u85 Z1105 85)⟩⟩,⟨⟨(R u15 Z308 15),(R u91 Z1375 91),Z2341,Z3661⟩,⟨(R u91 Z558 91),Z1583,(R (R u114 Z2589 114) u122 122),Z4039⟩,⟨(R Z930 u81 81),(R u100 Z1866 100),(R u57 Z2928 57),(R Z930 u81 81)⟩,⟨(R u21 Z1144 21),(R u57 Z2070 57),Z3300,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1159 85),(R u121 Z2096 121),(R (R Z3316 u120 120) u124 124)⟩,⟨Z360,(R u91 Z1390 91),(R Z2354 u14 14),Z3670⟩,⟨Z576,(R u91 Z1597 91),Z2600,Z4068⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1873 37),(R u121 Z2938 121),(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z66 65),(R u56 Z1197 56),(R Z2167 u122 122),Z3417⟩,⟨(R u1 Z420 1),(R u21 Z1455 21),(R u15 Z2389 15),Z3817⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1641,Z2647,Z4139⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1914 37),(R u57 Z3111 57),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1256 u17 17) u27 27),Z2253,Z3517⟩,⟨(R Z480 u14 14),Z1507,Z2420,Z3922⟩,⟨(R u15 Z786 15),(R u114 (R u100 Z1752 100) 114),Z2799,(R u15 Z786 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1969 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u100 Z177 100),Z1319,(R u101 Z2304 101),Z3609⟩,⟨(R u15 Z517 15),(R Z1551 u78 78),Z2471,(R (R Z3959 u14 14) u78 78)⟩,⟨(R (R Z906 u17 17) u50 50),(R u100 Z1799 100),(R u56 Z2862 56),(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1111 85),(R Z2033 u36 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1170 85),(R u121 Z2109 121),Z3321⟩,⟨Z373,(R u91 Z1421 91),Z2366,Z3696⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1609,(R (R Z2615 u59 59) u179 179),Z4077⟩,⟨(R u91 Z971 91),(R u101 Z1889 101),(R u121 Z2942 121),(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z1202 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3471⟩,⟨(R u65 Z446 65),(R u21 Z1467 21),Z2394,Z3868⟩,⟨(R u15 Z729 15),Z1653,(R u60 (R u56 Z2665 56) 60),Z4167⟩,⟨Z1037,(R u101 Z1935 101),(R Z3129 u53 53),Z1037⟩⟩,⟨⟨(R u65 Z130 65),(R u121 (R u91 Z1274 91) 121),(R u100 Z2260 100),Z3524⟩,⟨Z499,Z1518,(R Z2434 u79 79),Z3930⟩,⟨Z796,Z1756,(R u56 Z2812 56),Z796⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),Z3198,(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1336 u122 122),(R u101 Z2320 101),Z3637⟩,⟨(R u15 Z530 15),(R u15 Z1561 15),Z2484,Z4023⟩,⟨(R u114 Z922 114),Z1810,(R (R (R u56 Z2884 56) u64 64) u184 184),(R u114 Z922 114)⟩,⟨(R u21 Z1130 21),(R u100 Z2048 100),Z3259,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1188,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3327⟩,⟨Z400,(R u91 Z1426 91),(R Z2377 u78 78),Z3756⟩,⟨Z605,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2630,Z4117⟩,⟨(R u91 Z982 91),Z1905,(R u121 Z3036 121),(R u91 Z982 91)⟩⟩,⟨⟨(R u1 Z91 1),Z1219,Z2217,Z3493⟩,⟨Z459,(R u85 Z1482 85),(R u15 Z2400 15),Z3895⟩,⟨(R u15 Z736 15),Z1657,(R u114 (R u100 Z2689 100) 114),(R u15 Z736 15)⟩,⟨Z1041,(R u101 Z1939 101),(R u121 Z3143 121),Z1041⟩⟩,⟨⟨Z149,Z1293,(R Z2272 u124 124),Z3557⟩,⟨(R Z506 u78 78),Z1527,Z2444,Z3939⟩,⟨Z821,Z1782,Z2823,Z821⟩,⟨(R Z1102 u150 150),(R u101 Z1996 101),(R Z3206 u122 122),(R Z1102 u150 150)⟩⟩,⟨⟨(R u100 Z187 100),(R Z1340 u122 122),Z2332,Z3645⟩,⟨Z547,(R u15 Z1573 15),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4032⟩,⟨(R u114 Z927 114),(R u100 Z1846 100),(R u57 Z2925 57),(R u114 Z927 114)⟩,⟨(R u21 Z1140 21),(R Z2061 u120 120),Z3263,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1193,Z2150,Z3375⟩,⟨Z404,Z1434,Z2385,Z3773⟩,⟨Z615,Z1634,Z2642,Z4126⟩,⟨Z992,(R u37 Z1910 37),(R u121 (R u91 Z3040 91) 121),Z992⟩⟩,⟨⟨(R u1 Z103 1),(R Z1231 u120 120),Z2221,Z3500⟩,⟨Z473,Z1496,Z2411,Z3907⟩,⟨(R u15 Z782 15),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R Z2778 u50 50) u53 53),(R u15 Z782 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1958,Z3168,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3601⟩,⟨(R Z511 u78 78),Z1539,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3950 u14 14) u78 78)⟩,⟨(R (R Z827 u78 78) u79 79),(R (R Z1788 u33 33) u36 36),Z2851,(R (R Z827 u78 78) u79 79)⟩,⟨(R u85 Z1106 85),Z2011,Z3211,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u91 Z1379 91),Z2343,Z3663⟩,⟨(R Z560 u79 79),(R u91 Z1584 91),(R (R u114 Z2591 114) u122 122),Z4041⟩,⟨Z936,(R u100 Z1867 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z936⟩,⟨(R Z1154 u151 151),(R u57 Z2074 57),Z3306,(R Z1154 u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
