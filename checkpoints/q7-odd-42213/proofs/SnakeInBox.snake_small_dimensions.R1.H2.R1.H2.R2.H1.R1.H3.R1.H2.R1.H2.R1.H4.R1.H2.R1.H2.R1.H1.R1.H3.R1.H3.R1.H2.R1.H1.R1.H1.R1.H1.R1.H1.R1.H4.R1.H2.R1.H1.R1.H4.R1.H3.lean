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
private def s2612076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772057652) (lf 57349) (lf 57349)) (lf 10847144907794593103878) (lf 46734412128261) (lf 15638257833)) (node (lf 84122371432581) (lf 1433647) (lf 15906611405) (lf 2056315)) (node (lf 46732801122309) (lf 103916265447573) (lf 47834259308566) (lf 3178789)) (node (lf 2214813719) (lf 106115557187765) (lf 8523604055) (lf 123154966773776))) (node (node (node (lf 872488965) (lf 1597526) (lf 872488965) (lf 872488965)) (lf 216195324652584968) (lf 15503843527) (lf 16980484269)) (node (lf 3154255887) (lf 8781505959783715618958) (lf 14027448463) (lf 68727664771132)) (node (lf 1677910023) (lf 1107989974287270038) (lf 16846135515) (lf 3211569)) (node (lf 4362346513) (lf 8523341883) (lf 123710025113761) (lf 10201423896))) (node (node (node (lf 13221798021) (lf 15772319828) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034107016) (lf 1044953874094915720) (lf 1144045712696983726)) (node (lf 7674638256168252850312) (lf 3288670225) (lf 123709085573265) (lf 69827176546366)) (node (lf 17593863929864) (lf 4228358203) (lf 6510321741) (lf 3342663)) (node (lf 123708011454609) (lf 35738289045536) (lf 15906709669) (lf 1335382))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 1925339) (lf 679987)) (node (lf 1220629) (lf 1482931) (lf 51132995510293) (lf 141304291885280)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 1135028616763703500) (lf 3285391)) (node (lf 10773096719422698307588) (lf 7121298999747529801888) (lf 495453140528185382) (lf 116559507521576)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087801408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11342766215) (lf 1745093) (lf 909419)) (node (lf 11342520453) (lf 4228243495) (lf 1695823) (lf 8523833435)) (node (lf 99516071190661) (lf 846777897163571348) (lf 14564368537) (lf 3162407)) (node (lf 6375858209) (lf 139101174472885) (lf 123160269373646) (lf 139647641436176))) (node (node (node (lf 4630618117) (lf 15436636262) (lf 4630618117) (lf 4630618117)) (lf 468400752277356552) (lf 1035941177349128326) (lf 8523735143)) (node (lf 113259362508934) (lf 3288719401) (lf 16040845519) (lf 141304224653533)) (node (lf 5838659591) (lf 12953526453) (lf 9224371956933029675162) (lf 3309875)) (node (lf 4362346521) (lf 140200686117051) (lf 141302345474209) (lf 11274616867))) (node (node (node (lf 2617319431) (lf 15435874390) (lf 2617319431) (lf 2617319431)) (lf 10994736881380318609442) (lf 745549) (lf 7449976881)) (node (lf 3422724115) (lf 106114751783057) (lf 1008921229322190992) (lf 141304358756543)) (node (lf 88520954929289) (lf 4228341787) (lf 8389369941) (lf 3260747)) (node (lf 1335331) (lf 141300197744829) (lf 129757943185572) (lf 15436374118))) (node (node (node (lf 13745036271623) (lf 17046683755) (lf 13745036271623) (lf 13745036271623)) (lf 7315234853) (lf 6241787981) (lf 2023635)) (node (lf 3556941843) (lf 1466515) (lf 50583239688212) (lf 3162371)) (node (lf 12483518610) (lf 68723570860085) (lf 6510338139) (lf 3277179)) (node (lf 11611218085) (lf 9445602264933327044768) (lf 9076870068535266394310) (lf 11275165736)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (lf 15503581351) (lf 117111747289221) (lf 1958123)) (node (lf 11342651529) (lf 11879702695) (lf 6375989319) (lf 16980599003)) (node (lf 810731505810817156) (lf 12819308711) (lf 6376104027) (lf 3309863)) (node (lf 1318945) (lf 1135012671898730668) (lf 53332689952801) (lf 98966247473176))) (node (node (node (lf 9463472261) (lf 16912449603) (lf 9463472261) (lf 9463472261)) (lf 128105521160359) (lf 15638077639) (lf 8523735087)) (node (lf 44533509398537) (lf 35737416605737) (lf 6510223439) (lf 1153060609606910172)) (node (lf 1253401) (lf 12953526425) (lf 6510321755) (lf 3227973)) (node (lf 6510092321) (lf 17114325179) (lf 9445746397716005126304) (lf 12885426211))) (node (node (node (lf 4765048839) (lf 17046683734) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 1695949) (lf 60480388137008)) (node (lf 10134659219) (lf 106114751733905) (lf 5704933395) (lf 9445881521099733975230)) (node (lf 101715631349909) (lf 12819341499) (lf 139103053766869) (lf 3211601)) (node (lf 811043) (lf 141300197744801) (lf 1892455) (lf 16912449571))) (node (node (lf 22541666230281) (lf 11879686285) (lf 5167947789) (lf 2056371)) (node (lf 3556974613) (lf 33538661720085) (lf 990910679573217476) (lf 3252619)) (node (lf 4093911061) (lf 68723839311925) (lf 69825498701903) (lf 10939924496)) (node (lf 12148121765) (lf 581699) (lf 9076870067985174806694) (lf 105565196386356)))) (node (node (node (node (lf 1335443) (lf 139650862661696) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 56630687948871) (lf 8389501005)) (node (lf 5167521805) (lf 11745419407) (lf 4058707078566841466894) (lf 9372081034554964132026)) (node (lf 954862087250813060) (lf 12819161239) (lf 8255168603) (lf 3244331)) (node (lf 794657) (lf 69823350956091) (lf 53332622835744) (lf 116558433779736))) (node (node (node (lf 10000375941) (lf 14227783764) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123428) (lf 15638143185) (lf 140203773452463)) (node (lf 6493974569610265067656) (lf 4362477613) (lf 6510223377) (lf 1153060608667254972)) (node (lf 144128933447761928) (lf 101716973658265) (lf 53332555767885) (lf 3211591)) (node (lf 53330676293649) (lf 35738356162593) (lf 13060772241828601151522) (lf 1597603))) (node (node (node (lf 10134610055) (lf 138553498501216) (lf 10134610055) (lf 10134610055)) (lf 1532067) (lf 1695939) (lf 1007699)) (node (lf 12013723795) (lf 1466419) (lf 14295916691) (lf 141304359002337)) (node (lf 7969714099905612644488) (lf 12550824091) (lf 139103053717709) (lf 3342691)) (node (lf 1859747) (lf 141300197728433) (lf 61029808136231) (lf 98967321215016))) (node (node (lf 9731907719) (lf 15906218149) (lf 14027432077) (lf 1126035161941164210)) (node (lf 46732801155093) (lf 32988905898004) (lf 990910679573102740) (lf 3350935)) (node (lf 270233571573268492) (lf 4094074925) (lf 6376087639) (lf 9664225296)) (node (lf 1368103) (lf 1630403) (lf 7047274537) (lf 12080300084))))) (node (node (node (node (node (lf 155653) (lf 138550545711156) (lf 155653) (lf 155653)) (lf 11745435815) (lf 1459208065340948484) (lf 1908905)) (node (lf 92918464454789) (lf 3288719399) (lf 14832738445) (lf 8523849851)) (node (lf 99516071190675) (lf 101716973625493) (lf 51682885550102) (lf 3227941)) (node (lf 4228128795) (lf 139101174472891) (lf 8523604047) (lf 126453501706256))) (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (lf 468400752277372964) (lf 13893165191) (lf 15906480301)) (node (lf 5301739535) (lf 1450033) (lf 14966972615) (lf 563017030879117372)) (node (lf 5838675991) (lf 1107986675349635222) (lf 14967070931) (lf 3326257)) (node (lf 6509830161) (lf 8523341871) (lf 141302345490593) (lf 15771828248))) (node (node (node (lf 7231862348606289805445) (lf 138552693194836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 1044953874766020744) (lf 1076488969238724782)) (node (lf 7674638256168252833928) (lf 4362477585) (lf 15101206733) (lf 69827176415294)) (node (lf 88520954929301) (lf 4094124083) (lf 8389402717) (lf 3162443)) (node (lf 105563922038928) (lf 35738154827808) (lf 15637979301) (lf 15033172003))) (node (node (node (lf 13356032135) (lf 139653412798566) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 1053962173398220994) (lf 67076786634802)) (node (lf 1677893651) (lf 12550840499) (lf 50583239802948) (lf 141304291885248)) (node (lf 221203) (lf 4362575931) (lf 1826911) (lf 3252619)) (node (lf 10773132750418740527108) (lf 9445602264933595545776) (lf 131407277777063) (lf 11274993704)))) (node (node (node (node (lf 1106053) (lf 116561118134336) (lf 1106053) (lf 1106053)) (lf 15503532199) (lf 14295801989) (lf 876643)) (node (lf 92919001391241) (lf 3154436111) (lf 5436465223) (lf 8523833403)) (node (lf 117108257235077) (lf 828761849185206420) (lf 15101272217) (lf 3211559)) (node (lf 4228079639) (lf 139101174472877) (lf 139652943790286) (lf 10200834072))) (node (node (node (lf 2483200005) (lf 876611) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 14027382981) (lf 7449927759)) (node (lf 113261375774854) (lf 35737416622097) (lf 14966972559) (lf 141304224653501)) (node (lf 10268893331) (lf 12416622761) (lf 1810525) (lf 3244351)) (node (lf 6509830169) (lf 12953575599) (lf 9445746397716005191888) (lf 11275624488))) (node (node (node (lf 4764803079) (lf 876630) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 745551) (lf 7449747505)) (node (lf 3422740499) (lf 106114751766697) (lf 1728595) (lf 140204578824383)) (node (lf 119307817394327) (lf 8254906427) (lf 8389369933) (lf 3293515)) (node (lf 303139) (lf 106115691389105) (lf 127558517031076) (lf 1925155))) (node (node (node (lf 22541666164743) (lf 17047576702) (lf 22541666164743) (lf 22541666164743)) (lf 7315365933) (lf 7315529805) (lf 2023603)) (node (lf 5704425491) (lf 12550824083) (lf 119311307530389) (lf 3187075)) (node (lf 14631256219) (lf 8389107771) (lf 53332690001999) (lf 3342715)) (node (lf 99517145063557) (lf 9445602263833815416992) (lf 9076870068535266394278) (lf 15771959336)))) (node (node (node (node (lf 1204359) (lf 12885778496) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 13758931077) (lf 1925347)) (node (lf 1155085) (lf 12819243183) (lf 7449731143) (lf 16980598971)) (node (lf 954846693886673028) (lf 12819308695) (lf 6241869907) (lf 3326247)) (node (lf 270361) (lf 1135011022429913260) (lf 53332622934096) (lf 105563317338136))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (lf 101716705222821) (lf 15637995657) (lf 69826438291535)) (node (lf 44533509529617) (lf 26941055115281) (lf 5436465169) (lf 1153060609606910140)) (node (lf 18143619768341) (lf 12416524441) (lf 68725718605909) (lf 3293509)) (node (lf 35736342700049) (lf 17114325167) (lf 9445746397715736690848) (lf 12886237248))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 1433763) (lf 1679555) (lf 60480119504944)) (node (lf 10403094675) (lf 864788446912544936) (lf 6107619411) (lf 9445881521099197104318)) (node (lf 119307817394325) (lf 12685107355) (lf 123709890928845) (lf 3244369)) (node (lf 1351843) (lf 106115557171377) (lf 61029942616135) (lf 16912769148))) (node (node (lf 9739988966106397196292) (lf 15906250925) (lf 7315628109) (lf 1859795)) (node (lf 5704458261) (lf 32988906012708) (lf 990910679573217428) (lf 3260675)) (node (lf 6241394709) (lf 4362575917) (lf 6510338127) (lf 92368640737296)) (node (lf 11611185285) (lf 680003) (lf 1908841) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 14227767363) (lf 1597587) (lf 1597587)) (lf 26940786663461) (lf 56630687883271) (lf 8389500973)) (node (lf 3020005381) (lf 16040452263) (lf 14027448519) (lf 2072701)) (node (lf 1237015) (lf 16577257623) (lf 6376087579) (lf 3309867)) (node (lf 2214797329) (lf 4362592303) (lf 53332488618016) (lf 10201251864))) (node (node (node (lf 11074117765) (lf 123159530176596) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 1044953874766020804) (lf 131407143362735)) (node (lf 7674566190327676371080) (lf 3288702993) (lf 12396644407632502292496) (lf 2089087)) (node (lf 17593863946260) (lf 106115288604825) (lf 68725987057749) (lf 3227975)) (node (lf 106113677861009) (lf 292768064666468384) (lf 1892579) (lf 14227767331))) (node (node (node (lf 11208351879) (lf 139653010145376) (lf 11208351879) (lf 11208351879)) (lf 1925307) (lf 1794255) (lf 1007667)) (node (lf 14161207443) (lf 3959857203) (lf 14698569875) (lf 141304359002305)) (node (lf 7969822190145161576596) (lf 16845856923) (lf 9298167940976811344076) (lf 3195245)) (node (lf 1351717) (lf 106115288670369) (lf 495453140528414790) (lf 105564391079976))) (node (node (lf 92919001325703) (lf 12684992653) (lf 14832738501) (lf 17114783975)) (node (lf 3556941829) (lf 103915996995749) (lf 52232641372183) (lf 3178761)) (node (lf 414364153214615572) (lf 68723570810925) (lf 8523604059) (lf 13087408144)) (node (lf 56628003282983) (lf 1728707) (lf 860201) (lf 123157382692916))))) (node (node (node (node (node (lf 155655) (lf 139650057355316) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 14295867589) (lf 1925227)) (node (lf 92919001325701) (lf 4228259887) (lf 15906480269) (lf 8389615707)) (node (lf 117108257235091) (lf 103915996881045) (lf 15101272277) (lf 3309861)) (node (lf 4228128791) (lf 139100906021045) (lf 140202833862875) (lf 15771762704))) (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (lf 468396903785332744) (lf 15503777927) (lf 1135037413930401964)) (node (lf 113809185431687) (lf 35737416622121) (lf 16040714439) (lf 68726725247036)) (node (lf 47830433718279) (lf 1107989974287171734) (lf 16846151899) (lf 3227955)) (node (lf 6510092321) (lf 11732696719620923932718) (lf 123709890961617) (lf 138548666662936))) (node (node (node (lf 1105927) (lf 139652204838996) (lf 1105927) (lf 1105927)) (lf 876591) (lf 1044953874766004360) (lf 1144045712696787118)) (node (lf 1204243) (lf 91880723694654925561987088) (lf 123709085556881) (lf 69826371108926)) (node (lf 101715094462613) (lf 8254890043) (lf 68725718556749) (lf 3195211)) (node (lf 123156108083344) (lf 106115691421873) (lf 15906414757) (lf 15033720928))) (node (node (node (lf 7305658333200028598407) (lf 16912449643) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 1679437) (lf 2056439)) (node (lf 29138736029715) (lf 12148170899) (lf 50583239802900) (lf 141304291655872)) (node (lf 483355) (lf 68723839311931) (lf 53332690034775) (lf 3187075)) (node (lf 99517413531813) (lf 9445602264933595545760) (lf 135805324288167) (lf 123156577386536)))) (node (node (node (node (lf 1204357) (lf 12885606464) (lf 1204357) (lf 1204357)) (lf 127004935774343) (lf 1613957) (lf 1007723)) (node (lf 10268844169) (lf 7449468967) (lf 6376005711) (lf 114248139091603012690067514)) (node (lf 117110136316053) (lf 846776247694688404) (lf 123159866671256) (lf 3227943)) (node (lf 6375858199) (lf 139100905971885) (lf 1843297) (lf 10939990040))) (node (node (node (lf 4630683653) (lf 1925187) (lf 4630683653) (lf 4630683653)) (lf 128104447402149) (lf 14564253893) (lf 7449927727)) (node (lf 26939175854089) (lf 4362477615) (lf 16040714383) (lf 141304224522429)) (node (lf 10268893319) (lf 12416622745) (lf 53332555817045) (lf 3350935)) (node (lf 4362346513) (lf 17114341567) (lf 8302034753247350751392) (lf 12080021539))) (node (node (node (lf 2617434119) (lf 1925206) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 876623) (lf 7315726385)) (node (lf 5570224147) (lf 97318390276241) (lf 5839167571) (lf 9445881521099734106334)) (node (lf 119307280507017) (lf 3959840795) (lf 123709890978005) (lf 3342667)) (node (lf 319523) (lf 106115691323553) (lf 129757540286628) (lf 1335403))) (node (node (node (lf 13745036271621) (lf 139654889193596) (lf 13745036271621) (lf 13745036271621)) (lf 11879686309) (lf 6241755205) (lf 2056419)) (node (lf 46732801122323) (lf 1482805) (lf 121510330785941) (lf 3195139)) (node (lf 4093861909) (lf 35738221977645) (lf 69825498701911) (lf 83572547584016)) (node (lf 12148088997) (lf 1597507) (lf 9076843046387410583718) (lf 138549740404776)))) (node (node (node (node (lf 1335431) (lf 15772155968) (lf 1335431) (lf 1335431)) (lf 15503515783) (lf 14295801989) (lf 2056427)) (node (lf 1140957189) (lf 16040468655) (lf 5302181903) (lf 17114816731)) (node (lf 954862087250813074) (lf 12416508055) (lf 8255152219) (lf 3162411)) (node (lf 270353) (lf 1564735) (lf 53332622934048) (lf 10201096216))) (node (node (node (lf 11074084997) (lf 17046683715) (lf 11074084997) (lf 11074084997)) (lf 97318121808009) (lf 14564237449) (lf 69826438291503)) (node (lf 2951695242168969052172) (lf 3288703017) (lf 6510223437) (lf 1153060609606779068)) (node (lf 18143619768329) (lf 106115288703145) (lf 6241869909) (lf 3342661)) (node (lf 53328528744465) (lf 1144019871287689390) (lf 9445746396616225063072) (lf 1597475))) (node (node (node (lf 11208302727) (lf 15033262176) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 1794253) (lf 59380607877168)) (node (lf 14161191059) (lf 797232803100295312) (lf 5839151123) (lf 9445881518900173848766)) (node (lf 119307817394313) (lf 16845873339) (lf 139103322218709) (lf 3318163)) (node (lf 1368227) (lf 106115557171361) (lf 61029808365639) (lf 17046683683))) (node (node (lf 9740061023700435124228) (lf 12684992677) (lf 14832771277) (lf 1859763)) (node (lf 29138736029701) (lf 32988906012692) (lf 972894631594852500) (lf 3293443)) (node (lf 6241296397) (lf 68723839311917) (lf 8523620447) (lf 98965710602256)) (node (lf 12148056197) (lf 811075) (lf 860263) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 14228676692) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786647049) (lf 12027664488512300269574) (lf 13429788191944845393964)) (node (lf 112709673787525) (lf 16040583343) (lf 14966989007) (lf 68727664902236)) (node (lf 1677910035) (lf 855785096216887446) (lf 4501428942933745877018) (lf 3326251)) (node (lf 4362346521) (lf 69823350956079) (lf 123710025212065) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 126458065109076) (lf 11074183301) (lf 11074183301)) (lf 8560118005452542083208) (lf 972891882010476680) (lf 140203773255855)) (node (lf 7674638247921714299016) (lf 35737416572945) (lf 15101206735) (lf 69826438225983)) (node (lf 13745371906056) (lf 864792845361676440) (lf 6510321749) (lf 3260743)) (node (lf 123705863905425) (lf 35738289143856) (lf 15638225061) (lf 14228414548))) (node (node (node (lf 13355835527) (lf 15435915366) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 1925327) (lf 811091)) (node (lf 14161240211) (lf 3557187603) (lf 981901281160872082) (lf 141304358772929)) (node (lf 7969822186296669536392) (lf 9224227824150620029082) (lf 1008927827197329612) (lf 3309933)) (node (lf 29140078370853) (lf 141300197695665) (lf 495453140528414758) (lf 11274838056))) (node (node (lf 10268778631) (lf 15906349229) (lf 15906480325) (lf 2089207)) (node (lf 5704425477) (lf 99517816152213) (lf 51682885648454) (lf 3211529)) (node (lf 414364153214615564) (lf 8389107765) (lf 69825364418639) (lf 116557896908816)) (node (lf 56627600613383) (lf 1859779) (lf 1908967) (lf 126455917625396))))) (node (node (node (node (node (lf 548871) (lf 12885450816) (lf 548871) (lf 548871)) (lf 127005338443943) (lf 1679557) (lf 893035)) (node (lf 10268778629) (lf 7449485359) (lf 8707854109071898083468) (lf 8389615675)) (node (lf 117110136283283) (lf 846777897163571364) (lf 123709622493337) (lf 3326245)) (node (lf 6375612439) (lf 106115557138605) (lf 140202833862863) (lf 138548129792016))) (node (node (node (lf 4630585349) (lf 15435874371) (lf 4630585349) (lf 4630585349)) (lf 468400752277372936) (lf 127007486173319) (lf 1957999)) (node (lf 113811198713999) (lf 26941189333009) (lf 13893165199) (lf 141304224768237)) (node (lf 5838659603) (lf 1107989973884518550) (lf 14698569883) (lf 3277107)) (node (lf 2214797329) (lf 12953575611) (lf 123709890896033) (lf 139648178307096))) (node (node (node (lf 1543577607) (lf 15033172054) (lf 1543577607) (lf 1543577607)) (lf 876603) (lf 647245) (lf 7449976913)) (node (lf 1543675923) (lf 106114751783081) (lf 15101206673) (lf 572024230268092478)) (node (lf 119307280507029) (lf 4228341811) (lf 6241820749) (lf 3244363)) (node (lf 123158188531856) (lf 106115691421857) (lf 129757943185604) (lf 15435874339))) (node (node (node (lf 1122313) (lf 16913358972) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 5436448837) (lf 2023651)) (node (lf 46730922074131) (lf 1532083) (lf 46734747664404) (lf 141304157438144)) (node (lf 745499) (lf 4094124085) (lf 69825498701915) (lf 3219847)) (node (lf 95119098552453) (lf 9445602264933595480224) (lf 131407143297191) (lf 126455112319016)))) (node (node (node (node (lf 1335429) (lf 123158187999296) (lf 1335429) (lf 1335429)) (lf 11745419399) (lf 14295867589) (lf 1941739)) (node (lf 11342585993) (lf 7449600047) (lf 7449747535) (lf 17114833147)) (node (lf 117110136283269) (lf 846777897163456660) (lf 1794139) (lf 3260711)) (node (lf 423372451980984334) (lf 864795044787683500) (lf 53332690051105) (lf 92369177608216))) (node (node (node (lf 4630814725) (lf 1925315) (lf 4630814725) (lf 4630814725)) (lf 128104984289447) (lf 13356277897) (lf 8523735119)) (node (lf 44532435656713) (lf 3288719377) (lf 1712209) (lf 139104127525053)) (node (lf 83573018345606) (lf 12953526441) (lf 68725987057755) (lf 3178821)) (node (lf 6509830161) (lf 140200686117039) (lf 9445746397716005191840) (lf 12080930868))) (node (node (node (lf 4764917767) (lf 16912449622) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 12175328519692063703106) (lf 60480388137040)) (node (lf 3025491222364862709779) (lf 106114751766673) (lf 6107603027) (lf 9445881521099734106302)) (node (lf 88520954912905) (lf 4501284810151336230938) (lf 139103322218715) (lf 3178833)) (node (lf 417827) (lf 141300197744817) (lf 129757942939812) (lf 1925283))) (node (node (lf 22541666164741) (lf 12685025453) (lf 7315497029) (lf 2056403)) (node (lf 1677893637) (lf 33538661834789) (lf 117112149942421) (lf 3227907)) (node (lf 6241345557) (lf 4362575925) (lf 6510338135) (lf 9663963152)) (node (lf 11342749829) (lf 565315) (lf 9076870068535266164902) (lf 139649252048936)))) (node (node (node (node (lf 1597575) (lf 138551351017536) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 1630279) (lf 1941613)) (node (lf 3020038157) (lf 12819226791) (lf 7449862223) (lf 17114816699)) (node (lf 954862087049461892) (lf 16577405079) (lf 6376087635) (lf 3195179)) (node (lf 532513) (lf 4362592315) (lf 436900847076114464) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 17047249022) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 15637979273) (lf 140203773452495)) (node (lf 114910844690577) (lf 35737416605713) (lf 53331750395921) (lf 1139548160517701820)) (node (lf 18143619751945) (lf 106115288703129) (lf 8389369947) (lf 3162439)) (node (lf 53330676293657) (lf 1581121) (lf 1859683) (lf 1335363))) (node (node (node (lf 13355786375) (lf 15772418144) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 1925325) (lf 1007715)) (node (lf 10403111059) (lf 864788446912544912) (lf 14698586323) (lf 9408965512754617893054)) (node (lf 6789122479188201341064) (lf 16845889723) (lf 139103322218701) (lf 3309923)) (node (lf 1466531) (lf 106115557105825) (lf 56631493189671) (lf 17046986878))) (node (node (lf 84122371432583) (lf 11611185293) (lf 15906513101) (lf 1728691)) (node (lf 46730922074117) (lf 29140413874196) (lf 990909030104334484) (lf 3326211)) (node (lf 6241624085) (lf 8389140541) (lf 69825364451415) (lf 105562780467216)) (node (lf 6641602578041397330052) (lf 1614019) (lf 7047274537) (lf 116560312827956)))) (node (node (node (node (lf 1089541) (lf 704579) (lf 1089541) (lf 1089541)) (lf 57727112224777) (lf 12027736546106338197510) (lf 16980484301)) (node (lf 112161729912964) (lf 16040452239) (lf 16040730831) (lf 68727664902204)) (node (lf 47830433718291) (lf 1107989974287270054) (lf 14967087323) (lf 3178801)) (node (lf 6509830169) (lf 8523358271) (lf 141302345490641) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 14227955796) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123400) (lf 1044949476048404616) (lf 1144045712696983758)) (node (lf 7674638256168252850316) (lf 4362477609) (lf 14027448465) (lf 69827176546398)) (node (lf 17593863946248) (lf 1531963) (lf 68725987057741) (lf 3293511)) (node (lf 123708011454617) (lf 35738289143840) (lf 15906709701) (lf 704547))) (node (node (node (lf 11208417415) (lf 15772467302) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 1794243) (lf 811059)) (node (lf 7748434236364146507923) (lf 11289668610479358230546) (lf 1744981) (lf 141304224555201)) (node (lf 7969822190145161576584) (lf 1548349) (lf 1135030266232520908) (lf 3342701)) (node (lf 29139809902597) (lf 141300197630113) (lf 468430992672604198) (lf 13087604776))) (node (node (lf 11342520455) (lf 15906218125) (lf 13758931085) (lf 2023655)) (node (lf 5704687637) (lf 103916265447589) (lf 51682885648406) (lf 3227913)) (node (lf 414364153214566412) (lf 8389107757) (lf 6376054863) (lf 9664380944)) (node (lf 10846892702916925472774) (lf 1613893) (lf 15638257833) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f2346c60d0d19 0xc92437c4190ad6 0x162218ec31d0cd6 0xb8419043258a46) (w 0x21c634186c28a47 0x138a439c4cd09fd 0x97243ac69d0cb2 0x1b0a1d4c3a9075e)) (q (w 0x1b742da48778cb2 0x21ee2b7850290f3 0xc2243ec0f905e9 0x19d42f5487f866e) (w 0x18a436048818cd6 0x22160f6830c9107 0x118c04f80a50179 0x222633e86cc910f))) (q (q (w 0x222e334866f0d99 0x1ac2446c66109fd 0x1334272488f8d1e 0x224e20584f49123) (w 0x21ea44ac0f105e9 0x1d84387487b8246 0xce419b87da8e1f 0x22660f6823c912f)) (q (w 0x226e34786db0d69 0x1ad244ec10d09e5 0xe2444d489f8d1e 0x1a3c1c686b49143) (w 0x142441d48a38db2 0x17d432948a58a16 0x22a62858846914f 0x202a455c6030fb5)))) (q (q (q (w 0x180c2e348ad8a12 0xcc419987da915f 0x1e3c19787929163 0x196435f48b39162) (w 0x1e3c19a8792916b 0x101427848b7912e 0x22ee285880e9173 0x1aca45ec50b10b5)) (q (w 0x1b6444f48bf8d1e 0x23063358308913f 0x1f62461c2cb04b9 0x231644b87f10676) (w 0x231e402810d1089 0x113c38d87550e95 0xb9418448c98492 0xe2435a48cb820e))) (q (q (w 0x92437c871c919b 0x233e33e83208e3b 0xc82468c2090639 0x1a4c12e48d385d2) (w 0x235e1ca83c091ab 0x236619683330fb1 0x1fa246dc26d04b9 0xba400e48dd8666)) (q (w 0x17be33f85ee91bf 0x972470c2030639 0x6fc3f843b18762 0x6fc40548e38ff6) (w 0x6fc40648e59076 0x8f2474c84711cf 0x139a475c1d303aa 0x1a2436148ed899a))))) (q (q (q (q (w 0x19a433b832291df 0x23ce33e832291e3 0x92247ac66109cd 0x155444f471b8e36) (w 0x1804106823e91ef 0xb5e13682d691f3 0x19fc21288df0645 0x11ec23148df8416)) (q (w 0x16cc2da84a30a3e 0x8f41d982d691f7 0x7216bc31d047e 0x23f641b812d0256) (w 0x171a47fc40909e9 0x10242e5490188ee 0xf0a482c1db1207 0x15bc27e4907857e))) (q (q (w 0x242e0d285949213 0x1722486c1db0445 0xe7c1e0490f83b6 0x1b32489c1a51223) (w 0x1d8c37749158d1e 0x24660048719122f 0x189248dc3ff0b8d 0x24762e385cb04f2)) (q (w 0x189413982790481 0xe141c6825c923f 0x2448b87469243 0xb841854917889e) (w 0x24962b684fc9247 0x171a493c5750b31 0xd7c18449298c3e 0x24b60f883069257)))) (q (q (q (w 0x2aa497c1ed0b91 0x1be437b49318532 0x1be617280de8def 0x100a499c2e70cf1) (w 0x1d0c49ac6eb0e5e 0x1a043614937889e 0xb9c12e4939872a 0x24f6341869c9277)) (q (w 0x14f449fc0ff09c9 0x250e34186a09283 0x9724a2c2bf0781 0x186c34f49478d2e) (w 0x252e25c85989293 0x224a6c4af0b35 0x173a377c6f10dde 0x253e30b86f183b6))) (q (q (w 0x254614b829107c5 0x254e17b866109c9 0x1a824aac5750b29 0x46c09d495786e2) (w 0x256e237869c92b3 0x754108893b0641 0x257e170830692bb 0x922103c20704b9)) (q (w 0x196c17a49199232 0x255c1b880f912c3 0x1c6638c824892c7 0x259627286590d39) (w 0x9723a3c747089d 0x196435049678702 0xc224b5c4e312d3 0x3e417b496d84ea)))))) (q (q (q (q (q (w 0x249e0cf892692df 0x139a4b8c6210b91 0x196c361497387fe 0x1bac374800892eb) (w 0x2449a86e88dd7 0xa8c1af83e08dd3 0x25de29e8594926b 0x1b3a4bcc1ab0b29)) (q (w 0x46c281497b875a 0x251e30a894692fb 0x24924bfc68f0d9d 0x196c35f4981899a) (w 0x2616091813a9307 0xefa4c3c60f0b8d 0x15bc4284989873e 0x263620a85ca9317))) (q (q (w 0x16624c7c0f50281 0x196c35049918ade 0x17224cac2f51327 0xb6419049978456) (w 0x105427c49998236 0x267620484449337 0xefa4cfc40909e1 0x15b43f749a1831a)) (q (w 0xba433c49a38fc6 0x82c3ed49a589b2 0x26a604080ba934f 0x13924d5c0ff05e9) (w 0x6642ca49ad81c2 0xd6c1ac8678935f 0x186c1bd869e86b3 0x26ce04881609363)))) (q (q (q (w 0xc2a4b3c38712cd 0x36c26e49b583ea 0x26e631886be936f 0x26ee2e5847d0b91) (w 0x4fa4dec6170ca1 0xd422249bf833a 0x270e0d483c29383 0x6441df49c586ee)) (q (w 0x16041cf86c2938f 0x20bc4db86789393 0x26de30a84610c26 0x272e00c8015025d) (w 0x14044e6c65d0bb5 0xf941648966939f 0x152444849d187d2 0xea24eac0f313a7))) (q (q (w 0xe2435983e50c42 0xb3c1d449d78d1e 0x1afa4ecc3e507d6 0x152427249db8c52) (w 0x5940b388c893bb 0x34005812e93bf 0x278e31c825c93c3 0xf9414a826f05a9)) (q (w 0x9b418749e587d2 0x219c4b349e787d6 0x18c19149e98712 0x129432249eb80c2) (w 0x18cc31a88c893db 0x18d62dd85ea8c67 0x23c41908297042d 0x1540af49ef8cee))))) (q (q (q (q (w 0x58401a830a93e3 0x195c2ed49f38212 0x27de26185b493eb 0xc142e649f98aae) (w 0x27f620b85f093f7 0x27fe427858110d9 0x56a500c11b0645 0x13e2501c15f0066)) (q (w 0xa441f44a058a56 0x259c16783ea940f 0x7044e883af0752 0x282e108831e9413) (w 0x250a506c4cb0a01 0x15540894a0f8a92 0x2c00986df0d6a 0x284e1d3825c9423))) (q (q (w 0x285633e83ad063d 0x173250bc6270bd1 0x16044384a198c2e 0x236e14988da9437) (w 0x236a50ec0570bd9 0xfac184830f05c6 0x288608684f4943f 0xc1a511c58110e5)) (q (w 0x19ec2f64a258cea 0x28a651285c8944f 0xfa2515c6750615 0x1bdc0044a2d852a) (w 0x5fc04b89de8def 0x173204bc19502f6 0x281c18f4a2f84e6 0x288c4264a078756)))) (q (q (q (w 0x8541914a318236 0x27fc439884e9467 0xd441da49ff8236 0xec61d983b0876b) (w 0x1b3c51ac29b063d 0x28de33e868f0766 0xb8429182970645 0x282e33f8a0a9473)) (q (w 0xed251dc67f0a45 0xc2a1dac5231472 0xe5418e496d92da 0x18a43284a3d83f2) (w 0x27ee4fd86b6947f 0xc72520c1091369 0xec42914a438522 0xb841da8308948b))) (q (q (w 0x291633e8a44876b 0x291e1d6867d0a45 0x29261708a371241 0xc7a525c2c10ef9) (w 0x15542794a4d80be 0xe2c1c1825c949f 0x285e20b8a1694a3 0xe4a529c0ff13b9)) (q (w 0x25fa52ac24b04aa 0x1b3a52bca51052a 0x290c1f44a598ce2 0xdc27a4a438756) (w 0x29762df86b094b7 0x24da52fc6831391 0x183c3594a618c32 0xf941848a1f0ce2))))))) (q (q (q (q (q (q (w 0x199436a4a1f8712 0x16c49846d38da6 0x1a6630a869880b7 0x10a231fc6110c7d) (w 0x1844321442987f2 0x190630886408c87 0x85a26ec3fb09b9 0x1844322421783aa)) (q (w 0x189630786248c8b 0x291a0fbc1d303ed 0x74c46d46d58652 0x24c630889ec91b7) (w 0x7fa30ec6070c39 0x73410041ff839a 0xb7e0e782de8403 0x1072201c3ef0805))) (q (q (w 0xfc420f441d87e2 0x16e630585b8883f 0x78a0f0c1cb03c1 0x1fc47c41e38396) (w 0x23f63eb88fc91f3 0x257247dc3f711f5 0x183c48f495d8cfe 0x27b636e8a08923f)) (q (w 0x237a4f7c66913dd 0x150c4d748df87f2 0x291e1ec8a569413 0x18ca52bc60714c1) (w 0x5c44346338c12 0x1bd637a8008910f 0x22376c6ed0011 0x1c5412440098de6)))) (q (q (q (w 0x92638b82488de7 0xb7a38ac72505bd 0x1ca416f47178e4e 0x1c963a1844e85bf) (w 0x113a393c745089d 0x1d2c22747298e92 0x113e3a6844e8e87 0x16e23a2c7590b71)) (q (w 0x1da434645b98eae 0x1a363b5868c8e93 0x1cda384c7650e11 0x1d9437947378eca) (w 0x1c963b287248de7 0x1bb23a5c7670eb5 0x1d9c12446ed8ece 0x1c9e3b387268493))) (q (q (w 0x1c0a37fc7630dfd 0x1d8c38647038ec6 0x1cc63b187308e1b 0x1c5239dc7630e75) (w 0x1d8439e47158ec6 0x263b080088e7b 0x1cca394c7610e51 0x1d5439f47338eaa)) (q (w 0x1bd63aa86f48e7f 0x1c1a3a1c7550e85 0x1cb438947078e5a 0x1c8e39687228e27) (w 0x72396c82f0039 0xfec00e445988b2 0xfde1fb801c87f7 0x723a6c7b50039))))) (q (q (q (q (w 0xfe400e43ed87da 0xff61fe801c87f3 0x72229c4530039 0x1f7c00e445f88be) (w 0x1d5e40e801c8eab 0x723acc8090039 0x20dc00e475b9066 0x1d8e410801c8ec3)) (q (w 0x723b2c8290039 0x209400e47678f2e 0x1dae3fa801c8ed3 0x118a00ec77b0039) (w 0x1ee4231401b8036 0x4600884628ef7 0x1dea00bc01708c5 0x1f3c39644638f9e))) (q (q (w 0x1d360e4874c8e5b 0xff21f6c7b707d9 0x7443a243fd83b2 0x16e60e885b88e8b) (w 0x1d5a3aac7ab0ea9 0x1ecc3ac47578f7a 0x1d6e3e9875a8eb3 0x1d8a3b0c7d70ec1)) (q (w 0x1f243b247638f82 0x1d9e3c687668ecb 0x1daa3b4c7c50ed1 0x1dc400e476b8f5e) (w 0x1dc64ae831c803b 0x295a3bdc3c5148d 0x1b6c4eb479787de 0x1ee600588868f6b)))) (q (q (q (w 0x1f7e096812b0eb1 0x19cc3faca190d49 0x202627c84f50a56 0x207616e82db1231) (w 0x208617c82f503be 0x2096096812b07ed 0x82c414c67f0bd9 0x16142c38016905f)) (q (w 0x20de13e86b49067 0x221e0f682e50615 0xf0a4aec3b1119d 0x3fc27349d786de) (w 0x4140858754948f 0x29861b7898894af 0x298e2bf85790e85 0xf02532c6290ff9))) (q (q (w 0xfe42204a678586 0x29a6095812d104a 0xb84535c1eb0615 0x23c410483fa94db) (w 0x4b4095875494df 0x4b4095876a94e3 0x29d610585ea94e7 0x29de16080710451)) (q (w 0x29443bd83af07d1 0xb241678a128ef7 0xfa2509c3eb07ca 0x29441648a798756) (w 0x1dec1f24a139426 0x29ee01e83068ef7 0x134626884cf122d 0x235248bc8f505e9)))))) (q (q (q (q (q (w 0x235635c86b504e6 0x29f60fd81fd1231 0x88a53fc68f0da1 0x972540c1db03f2) (w 0xf82167c2cf0592 0x159c4774a83872a 0x12c425a844e91df 0x2a1e0778140950b)) (q (w 0x1b32544c5690b29 0x1942545c6270ac6 0x88a546c6070c12 0x1872547c1cd0396) (w 0x25623aec7430eba 0x159c2ca4a918322 0x2a562968a889527 0x2a5e073811d0275))) (q (q (w 0x1ad254cc32912bd 0x14c45494a9b8d26 0x2a76211843c9527 0x1bd254fc5591171) (w 0x6c3ac4aa181c6 0x1d82551c011002e 0x2a964358011002e 0x1392553c6db14fd)) (q (w 0x193a554c6b70a56 0x18a42ed4aab8c2e 0x2abe1948320955b 0x1b0a558c4b50b35) (w 0x48409f4ab38742 0x18243274ab580d6 0x14ec2cd4ab78c0e 0x183434f88649573)))) (q (q (q (w 0xeb43704abb8c0e 0x2a1255ec3eb07c2 0x183434e4abf8d0a 0x2b0e34386a09583) (w 0xa1c3604ac586d6 0xfbc2714ac7850a 0xa1c3624ac987e6 0x1b6c45f4acb850a)) (q (w 0x2b3e392874e959b 0x2b4617083290611 0x2b02569c65f0bbd 0x98c3524ac18c0e) (w 0x2b5e1b28ac295ab 0x50256cc04f0bbd 0x2b4256dc06f01ee 0x13456c4add8712))) (q (q (w 0xca41c4895e95b3 0x1d1c07186ee95bf 0xc3433886b495c3 0x183430486be95c7) (w 0xe6434586c295cb 0x2ba61b1817895cf 0x1afa575c6170d61 0x2bb62b88599091e)) (q (w 0xfda557c2e1155d 0xe5c1df4aef8082 0x3342724af186ca 0x99456a40cd81ce) (w 0xe243e989e895ab 0x2bce1ca86c293d3 0x2a8a577c1d315dd 0x1a0436b4aa3902a))))) (q (q (q (q (w 0x2bde1cd83c095eb 0x157a57cc68b0d81 0x21d257dc4f508f6 0x246243ac46708d6) (w 0xac438d491986ea 0x5c3b14afd854a 0x2bfe426801b0022 0x1aca580c10711fd)) (q (w 0x2b6c3774b038d26 0x1d0a55acab5152e 0x1d1a56dc5710ace 0x2a922b8c5710ace) (w 0x1652552c86b0036 0x14ec2ca4b058a56 0x2c262a18594960f 0x2c2e0eb81d3060d))) (q (q (w 0xfe2586c5710d7d 0x1a1434e4b0f820e 0x2c4e08384f49623 0x1a6253dca7b0611) (w 0x1a0c35f45218a42 0xaae1558af6962b 0x176a57bcac91035 0x2fa58bc48f0916)) (q (w 0xf0a58cc0c10062 0x15cc2cc42b7856e 0x2c6e101831e8ae7 0x195c36b86270bb9) (w 0x1a7a58ec6a10d02 0xc404f4b1f86e2 0x25da018c0bf0182 0x46c18e4b218362)))) (q (q (q (w 0x2aa592c1f91647 0x27a02cc4ab00b2 0x30413880390906 0x1f43aa4b278176) (w 0x2ca60ad815f0206 0x2cae043810902c1 0x1b741d4838713cd 0x2cb633e897e93cf)) (q (w 0x13e2597c4dd0cf1 0x19f43bd4b318aaa 0x19fc519477b875a 0x287602a8a1c9467) (w 0x2cce191805502b9 0x1dea504c5751411 0x179c10b477b8db6 0x25fa2f3c0630536))) (q (q (w 0x1f41fd4b358db6 0x2ce631486c4966f 0x58259dc39f0aea 0x172a59ec15b00a6) (w 0x12bc21f4b3f9456 0x2d0e33385ca9683 0x13da5a2c56f0b25 0x6944c84b478b8a)) (q (w 0x28d614e8a349693 0x13e25a5c10f1369 0x41c3aa4b4d8812 0x12a43214b4f821e) (w 0x29fc51b85e316a3 0x285433e83ad166a 0x18e452c8a1496a7 0x17c10b4a598422)))))))) (q (q (q (q (q (q (q (w 0x34402f875496ab 0x1afa5abc321063e 0x9cc1f14b598c5e 0x1b4451a894696b7) (w 0x24b25aec3b10da6 0x14144cf492d870e 0x2d7e2828b4c933f 0x288a5b0c3a711b5)) (q (w 0x2d844af4b638246 0x2d962aa86b896c3 0x25b2509c1c11425 0x2b541e14b6781c2) (w 0x1a0c3604b6986ea 0x144428b84e496d7 0x2db62dd86788a2f 0x2b225b7c6830cc5))) (q (q (w 0x3c409d4b718a76 0x206a5bac1ab16e7 0x15b45904b7789ce 0x2de60d1894a9643) (w 0x22725bdc56f135d 0x46c280489d8a0e 0x2dfe1f983f116fb 0x18dc5c0c4210bd1)) (q (w 0x2e162dd8b838cf6 0x2e1e1f983f11249 0xfb25c4c5870da5 0x7da5c5c01b0022) (w 0x10244044b8d84f2 0x208c29e8af6971f 0x207a57bc81b037e 0xcd41874b918a02)))) (q (q (q (w 0xe2c3594b9383da 0x7825cac6210d1e 0x10242e74b978e06 0x13cc23d84f49733) (w 0x2bee57d84f288f7 0x2e6e151839507d1 0x13e25cec19d0781 0x158c2d54b9f8aa6)) (q (w 0x10242e34ba1895e 0x76c07088089747 0xbd2404c2f305ea 0x6d44a54ba581c2) (w 0x2ea633786b4974f 0x287a5d5cb711061 0x6442ca4a1f866e 0x2ebe1c48b92975b))) (q (q (w 0x289a5d8c4250881 0x289e21285bb041a 0x2ece36f81bf0b5d 0x45a5dac1a9077d) (w 0x2ede0af8159066e 0x23b25dcc62916d5 0x4345a64bbb81c2 0x2e2e00b8b8a969b)) (q (w 0xa5e11c829707d1 0x2e2a5dec1ad0785 0x9fc3124b8b905a 0x2f0626c88fe977f) (w 0x23325e1c5bb0b95 0x1a542944bc58dbe 0x127c3694bc78b0a 0xdd44a44bc9893a))))) (q (q (q (q (w 0x2f2e13689709293 0xbca5e6c2bf0ca5 0x6c44eb4bcf86e2 0x2f4e0d883be97a3) (w 0x2f5603d808507d9 0x2d325ebc56f0b29 0x4345bb4b4d8a12 0x172c01a83ec96ef)) (q (w 0xc7433a82e900aa 0x2e342e34bd98642 0x208a5c6c6730b96 0xfcc5234bdb8ade) (w 0x2f444114bdd87de 0x17e42ef85550436 0x16ec35188271062 0x76c2e785cb0c2e))) (q (q (w 0xfc417a82f90cb6 0x3841b7852b07ea 0x2f7440d84f509e2 0xcb43f983330fba) (w 0x1a9210dc331100e 0x15544188bdf86de 0x13e427e8bdb0a56 0x2e342e3810b0c2e)) (q (w 0x2f7440d821b0ce6 0xcb419988070fe6 0x207c1f983f10662 0xfcc1f889088437) (w 0x2f864118bdb903e 0xefa5f1c07d07d9 0x4343f98be586de 0x13f40c684e71036)))) (q (q (q (w 0x6fc07088070a02 0x2dfc0af815d0322 0x86c1f783f307e2 0x2f925bfcbe1103e) (w 0x19f45ec8395030e 0x2f642c0883497b3 0x207c1f884fd0a02 0x2f665bf821b07e6)) (q (w 0xfbc1f980e116ed 0x1f7415e877896ef 0x7b40c881bd0786 0xc24185815b06be) (w 0x2f643f982e116ee 0x2f8a5bbcbe10436 0x384273881b020a 0x201c0df815b1406))) (q (q (w 0x86c1f783f316ee 0xfb210dcb7f17c2 0x86c029812b010e 0x82c11e421b96fe) (w 0x2dfe0828bc096ef 0x2f66096807d02bd 0xef2599c12d1665 0x2f8e15f8be186de)) (q (w 0x20d41ca83ad100e 0x176c0fc8629063a 0x2f9e1fa83f10bbe 0x28840ae807d13dd) (w 0x1edc5f387f3021a 0xfc45be88270fba 0x180c40f85f307e6 0x1de25bec21b0bfa)))))) (q (q (q (q (q (w 0x2341ca880714ce 0x57418e819115ee 0x38408d81f902b6 0x206c27385010bbe) (w 0xfc42fe882716fa 0x17cc1fa83ef07e6 0x2e42533c81f0436 0x2df61f983f10236)) (q (w 0xe545c8c2bf0779 0xcb45ee87f297cf 0x64446b86d697d3 0x128c27a81590cde) (w 0x19f41f684290216 0x208c2ac889e97d7 0xd7c1b881a51062 0x2e2c1ca83bd0782))) (q (q (w 0x19f433b84d7064e 0x1de40d689d697db 0x13d42788151164e 0x2fac02e842317da) (w 0xcc440384330862 0x176c31385df03f2 0xfc42f9832d0fe6 0x208a218c3f5104e)) (q (w 0x2e2c4eb854d0362 0x12845f684f108ea 0x128603e8065087a 0x19dc0c888d7064d) (w 0x21c08584f502b2 0x19f421884a107da 0x176c0fc8629106a 0x2dfc41382bf0bbe)))) (q (q (q (w 0x17cc1fa83f10bfa 0x1f7419888070436 0x299c19687f30666 0x86c523881a8437) (w 0xcb43f983ef07e6 0xfc4280421b94ce 0x2df410d443187e6 0x1edc1d887708437)) (q (w 0x142c41144a1905a 0x12bc2d8421b8436 0x15bc10d48d78ac6 0xfcc1f8881f09fa) (w 0x299e1d6831c8437 0x13c25f5c6770641 0x1b644474bed8aaa 0xc8a5f8c55517df))) (q (q (w 0x4341854bf38416 0x2fde204821a97eb 0x29825fcc2d905e9 0x43456e4a61832e) (w 0x2d6e5ad88be97f7 0xc74173829d04b9 0x1edc10581e90646 0x14ac35b4bfd905a)) (q (w 0x2dc4271883117ff 0x18dc13a8b8b0d2a 0x206c1f783f30942 0x86c20385c517ee) (w 0xfc4492881e96e3 0x2dc45c5c83507e6 0x207c5dd815c96e3 0x86c1f7842d085e))))) (q (q (q (q (w 0x17a4600cbf71036 0x20942dd867f16e2 0x201a5b8c21b0f6e 0x6fc1108779057a) (w 0x5740ad8067011a 0x7e440f88ed01c2 0xfbc600850b0bda 0x209433f8bf71036)) (q (w 0x2dc4411821b0f6e 0xefa110c5bb03b6 0x6fc271880702ee 0x23b4070815b0322) (w 0xba4190881f072a 0x142c2f6821507da 0x206c1f783f31802 0x20942dd867f17ee))) (q (q (w 0x2e2a5b8c21b0f6e 0x2eac2dd89710942 0x1edc4128bf71036 0x2dc441182210436) (w 0xba45ea823c8443 0x82c2f5832317fa 0x1edc41282210fba 0x10342dd867f0436)) (q (w 0x10d40ab42218436 0xeea21ac21b02b6 0x6f43bc8177057a 0x14f441144a18322) (w 0x2bdc1ca88070942 0x3840fc8435063a 0x2df427384e30bbe 0xfbc1f983f10bf2)))) (q (q (q (w 0x10d65fb881b07ea 0x12860f681030615 0x142c3bcc09102bd 0x128452387f295ef) (w 0xfbc1f983ed05d2 0x10d43ee8bf71036 0x86a1f6c221104e 0x6440af4b71881a)) (q (w 0xe9c40383c10a16 0x8fc1ca82a311b6 0x82403d831d047a 0x208c5b8882507da) (w 0x209c21a87dd17b6 0x86c41687b70442 0x209a110c6030437 0x8843ee84350bfa))) (q (q (w 0xfc4556421b8436 0x2fa410d422187ea 0x206a10dcbf71036 0x9dc0fb43ed97ba) (w 0x209e0918500886b 0x2dc619581ed1245 0x5c008801b0ead 0x4243ab4b7d9082)) (q (w 0xa543224b8b8206 0x7b417183069757 0x230e16388c285c7 0x14025eac67f063d) (w 0x15c2144bdb899a 0x2fa621d8445094a 0x2fde2398511089d 0x7da499c67f1265))))))) (q (q (q (q (q (q (w 0xa340ff4bfd8082 0x20ba2efc5db0bbe 0x40437b4c018b76 0x6c3b34c0381da) (w 0x30163d18011002e 0x301e26c81070df1 0x302625e84c3002d 0x27ee339866f13f5)) (q (w 0x972596c3b11659 0x1ad4358827d06a2 0x30360c98b729817 0x58240ec81d05e9) (w 0x4244b64c0f8a12 0x133409184fe9823 0x305604681569827 0x20c0f382cd0475))) (q (q (w 0x30062ff8c008107 0x190a45cc5531171 0x281a60bc29f095a 0x122c20f4c198ce2) (w 0x307626586629837 0xe7c60fc87709fd 0x2dc43d44c218b02 0x29043a64c238bf2)) (q (w 0x2906170812d0256 0x173a612c3ab1635 0x2d9c2724c2787fe 0x30a631485dc96cf) (w 0x7342fe8c2b8f8e 0x29aa616c5f303a2 0xec418f4a6b821e 0x724185896d045a)))) (q (q (q (w 0xcac33e82e10f96 0x30c60cb813a985f 0xc8c50a811b0f62 0x1e2c3a682091867) (w 0x30bc070810d020e 0x1f5433e82e10656 0x19f46194c35985a 0x30de0cb83be9867)) (q (w 0x30ee1ca8c3986ee 0x17c36a88cf0f62 0x384086878b1866 0xec45264c3385c2) (w 0x724619896d148a 0x293633e82e10f96 0x14ac33c86810d41 0xd7c2e184f70b7a))) (q (q (w 0x41c26c83090616 0x19f41708a4d0e9a 0x2a3a2decc2d0faa 0x1ec42f98a4d857e) (w 0x1ea42de8c338652 0x1ea22dec7bb186a 0x16f40878c2f1866 0x26d461687d50f76)) (q (w 0x1eec2de810f05c2 0x30be52687b08b7b 0xcac1948c338f52 0x8243a64c358be6) (w 0x2dc425083230212 0x1f5433e82e11482 0x233a61ecc35185a 0x4ec1df811b072a))))) (q (q (q (q (w 0xc1c070835f033a 0x30f43c581ed16e2 0x30d461687d505c2 0x30fe52687a8987b) (w 0xc1a61ec5f3187a 0x724101822d12ce 0x30f43d88a150f96 0xb8461687d5186a)) (q (w 0x6441af8abc845b 0x1f0c29d859b0d4a 0xb04325876f13da 0xa4454785dd0c92) (w 0x1ea42fe87c7042e 0x1f2c0e481cd045a 0x16f434d85f303a2 0xb8461a8a1500be))) (q (q (w 0x1f5461e87b10daa 0x4ec3c54217985a 0x64408d80e10286 0x16f6079813a845b) (w 0x2d4a55ec1ed15bd 0x2a3c15f87b10db6 0x85c3e885f305c2 0x30ba10bc6030f52)) (q (w 0x1ea42f982170652 0x30b43ea42178c06 0xb045474217842e 0x72436f8a130ede) (w 0x4245364b538f96 0x1ec44c4a6d8656 0x40c084874d0412 0x30b65b8832b042e)))) (q (q (q (w 0x30be08181090e99 0xcac1708351060d 0x6a40338140986b 0x9bc3d88241187b) (w 0x30d412e830712ce 0x85c3e581c903da 0x28e40708c2d0f16 0x30d619582e10a46)) (q (w 0x31060f580330479 0xec43d88c210fa9 0x8fc18281e516c2 0x1d3402987bf047a) (w 0x1f2c0e483191882 0x34408d832b042e 0x1ec44b38a7a8633 0x17c101874d1862))) (q (q (w 0x46c0688319063e 0xb843e581c9186a 0x384616878b0656 0x1d3402988988633) (w 0x85c068831b1882 0x238218cc3190656 0x7b418389670756 0xcac17087cb0392)) (q (w 0x19c12043198632 0x6a41e181410546 0x30b43c580e1042e 0xc1c1af83190f62) (w 0x8e218cc32b05c2 0x48c610431b8526 0xc660f683189133 0x2d8610480d7025d)))))) (q (q (q (q (q (w 0x13da18cc31916e1 0x250c2958c2d8812 0x30d450787ba986b 0x30fc3d88add0fa2) (w 0x308e611835f0632 0x1f5417083090cd2 0x30d633f87c70cfa 0xecc3ea8581183d)) (q (w 0x158c27f4c1f872a 0x1e2a620c6d7187f 0x310e61a8a391482 0x30ca31ac2110c69) (w 0x19243524c458632 0x7244f687c30a86 0x307461149ed8f96 0x1f444f687d50d06))) (q (q (w 0xc241af8c4515ba 0x1dbc54782e1039e 0x17740e5822500e2 0x310c18c87a903a2) (w 0x307c18f49ed839a 0x8444f687c6983b 0x28e408d82e1183a 0x1f1a4f6c7bf186a)) (q (w 0x28d44f685f90c6a 0x1ea410b82e1186a 0x28d431a49ed8632 0x307610b82e10cfe) (w 0x69c11680b90edd 0x1d3401c80330276 0x38414c8291041e 0x1e2c4f680d10236)))) (q (q (q (w 0x30ca05cca391482 0xb8405c831f0756 0x1ea460e87c70bf2 0x73461440b98632) (w 0x19f43ea85f903a2 0x1ea460e87c70172 0x17ec52640b98632 0x8b63d883190f52)) (q (w 0x1ea205cc0b90652 0x26ba14cc3190bf6 0x18a43ea49ed8a7a 0xa640e885dd0daa) (w 0x6f40604a4d839a 0x307e15f87b0983b 0x30bc10a87c7149a 0xc643d48299151e))) (q (q (w 0x293619682e10646 0x6ec3d8892b077d 0x286c3e84c238322 0x1b5456e87d50f7e) (w 0x308c3b782bd0f62 0x148c1ca8a4d02ae 0x8940338a8f05c2 0x1ea414c81cb039a)) (q (w 0x1f5215ec32d0632 0xaf433e867f1856 0x290414c81cd03a2 0x64c09d42bd865a) (w 0x46c56880e11483 0x72405c87cb12ce 0x13fa526c2bd0f16 0x293460f48b5916a))))) (q (q (q (q (w 0xc643d48299151e 0x1eec282899c9847 0x2dbc3e8499d899a 0x73c263899d16a6) (w 0x276c3e341d183a2 0x1b0c1ca85230cfe 0x1f1e36a87d50652 0x1f4409a8b050d6d)) (q (w 0x1a0432c868309fe 0x7443e1856d0f8e 0xca44b386d50faa 0x1f2c0e48c23045a) (w 0x1dbc03380b9042e 0x89415e878b00e2 0x1ea414c81cb039a 0x2d042cc422d8632))) (q (q (w 0x2a6420b81350b8a 0x1f1c32c892509fe 0x1f540e887c30ada 0xca44b38a4d0daa) (w 0x2e410b87cb0392 0x1e2c038876f00ce 0x72c0e68225057a 0x8b418c87a90532)) (q (w 0x1ea414c8a8f183e 0x56a05cc7bf0632 0x1c40a041358b3a 0x7362b788728393) (w 0x2e4a0e8c1f112e1 0xd7c35b4217821a 0x19541e1852b0c2e 0xb0c25c81b90b36)))) (q (q (q (w 0x7b43018a28845b 0x189c2b186d28533 0x1a0c2b686be857b 0x1dbe29d88908633) (w 0xb8a3d4c4d91601 0x5023e3c3350702 0x142447f499d834e 0x4b403d81569453)) (q (w 0x2a3e313864e949b 0x72c0e780f105ed 0x2d4e0cf8bd69603 0x73c0e5837d05e5) (w 0xc7a5b7c0b90f5a 0x3fc17b4c1f85ce 0x2e43d681cb039e 0x30a620b8c009847))) (q (q (w 0x1ec4615c36f05e5 0x26ce28589b2985f 0x55a0e6c11b0399 0x14e45584c338122) (w 0x72c0e782f6986b 0xf8a621c0b90f5a 0x6ec1f44c4586be 0x15545d48a4e988f)) (q (w 0x5c45eb4ba98a0e 0x73c17982f702ee 0x312605c87ad0396 0x2ecc625c49d0b69) (w 0x11f43d88017037e 0x1a443a68bed06de 0x1ad408581050cde 0x1f2c1af8ba916ca))))))))) (q (q (q (q (q (q (q (q (w 0x155428380b90f5a 0x73c62487c305e6 0x1eec5b787d10396 0x1e2c05c87ad1846) (w 0x73c36f8c2e8e9b 0x1eb45b787d10396 0x1eb23c5c74d0172 0x73c0e580b91856)) (q (w 0x1f2e2b685948f77 0x1b6c0bb81710faa 0x1eec5b787d10f62 0x1e2c3e18c4305e6) (w 0x1eb40e581cf0e9a 0x2c043d641cb8172 0x249205cc1cb0172 0x72e576848b0cb2))) (q (q (w 0x2cd20e7c67f0c69 0x110231ac67d075a 0x6ec1f5474d882e 0x1eb603382248f17) (w 0x18923d8c33102b5 0x2e43df47bb8902 0x86e10d87948173 0x1d122dcc3f50b71)) (q (w 0x12145df43f587ea 0x1e5636d8b948e8b 0x2dfa3dfc10d1715 0x181c5fb47c38a12) (w 0x128619c84a08fa3 0xaaa3eac3331499 0x181c3ae42ab8342 0xa5e16382968ebb)))) (q (q (q (w 0x284a526c67f14b1 0x19f45ae4a138dbe 0x454006811894b3 0x45617284a0801b) (w 0x21d208cc3b31499 0x79456f44a18a8a 0x14b429c844e90eb 0x2e40778aa0949b)) (q (w 0x2b8c3378b469543 0x892571c6b50d72 0x1ba2576c1fd00d6 0x1b6448a46e98172) (w 0x2d1e26385b49603 0x2d7626a811f0a01 0x2dbe347867d0cf1 0x13fa5bfc04903fd))) (q (q (w 0x82411e4b8b823e 0x2c08b4b9580f6 0x43c5874ba98026 0x13dc21684f2961f) (w 0x14cc2714b0f961e 0x256c2714bbf889e 0xb448c4bf78a8a 0x2e427284e30d42)) (q (w 0x308e13081e29233 0x30ae28381bf02c1 0x17343a2c7450085 0xc3c5158389082a) (w 0xcdc086808503d6 0xfdc2af84f6985f 0x262a621c45308be 0x81411b498b8aea))))) (q (q (q (q (w 0x118403d88c304ba 0x19dc1728afb1886 0xe040f6830b03ae 0x43410b83870712) (w 0x85e2848c2f066e 0x724f1c61113c5 0x1e1400b80110036 0x30be62585ae95f7)) (q (w 0x310e141828d0ca5 0x1d725acc65916b1 0x3126327865304ca 0xada442c2e11109) (w 0x15dc35f42b78366 0x160445a4c4b8d12 0x15e427f4c4d8246 0x1d0420f4c4f8246))) (q (q (w 0x15dc2be88c898a3 0xb6c43e4c538172 0x315631086b090fb 0x26fa62bc67309ed) (w 0x11a42ca4c598246 0x2e44ef4c5b8b32 0x25e05c809693bf 0x2082319c0b90c65)) (q (w 0x2e453e48218172 0x1bae05c86ea94fb 0x1bb2004c0b90011 0x2e426846ed8172) (w 0x1bde05c86f689a3 0x1bd2377c0b90ddd 0x2e438d46f58172 0x1c7605c871c8e37)))) (q (q (q (w 0x1bca38cc0b90e31 0x2e412446f38172 0x232605c88c88493 0x2ad257ec0b915f9) (w 0x2e45704ab58172 0x207605c881c95c3 0x162205cc0b91805 0xe7c5da4c038a3e)) (q (w 0x1ec104823e98bb 0x3186205844098bf 0x2f4a631c3330f49 0x17fc2f54bd3873e) (w 0x319e2dd820b18cb 0x1a4c191820304b9 0x1bea634c6650ce2 0x31b603a8c6b8dd6))) (q (q (w 0x31be38c870d03fd 0x6c00880170ed1 0x1bdc2274c7190ae 0x31d60d88b0898e7) (w 0x14ec27482f112d1 0x147c2548c0498ef 0x120436d8b3514fe 0x19f41c48acd1142)) (q (w 0x31e43ca83a898f3 0x286263cc78d0f46 0x2243b34c7b8cea 0x23e630088f9047e) (w 0x319633a866b18c9 0x2caa103c1d5040d 0xbd44024c7d866e 0x31fe350865b0d06)))))) (q (q (q (q (q (w 0x18bc35f848d0c9d 0x92c12a838e9903 0x321609086ee9907 0x1d1a643c32b12bd) (w 0x24ea644c56b0aca 0x24ee18e895d0406 0x322e2a480ff1329 0x3236084832d1369)) (q (w 0x26aa647c3b10dad 0x19fc5f949ab86de 0x324628484f897e7 0x29aa649c40b0216) (w 0x82c2f84a6b8656 0x133448d84e6992b 0x183c2fe80ff109a 0x1854359491b8c26))) (q (q (w 0x19fc6334c978c1e 0x326e29d84e49933 0x14ac29d86b910cd 0x17f45d14c9d8c1e) (w 0x3286309860f193f 0xeb4435898b10e1 0x32844204ca3872a 0x17ba48dc91b194b)) (q (w 0x17242e3822b085a 0x329e309860f0c22 0x17cc65385fb0fd5 0x10b437882229953) (w 0x18442f585e903f2 0x29d2378c6130c1e 0x29d630986110cfe 0x13ac33c4cab8bfe)))) (q (q (q (w 0x18541708ad10cfe 0xf1448d88010c26 0x32b633b8a2089d7 0x170c2f580630bd1) (w 0x19dc17284f515de 0x184418783090cd6 0x27ac2f84caf8c26 0x1cb4170867f042a)) (q (w 0x13ac657810f020e 0xf141e586130c22 0x2cba275c91b1002 0x184c23086150026) (w 0x19e406a872c965f 0x184c30a8a7b0612 0x20041e283cb165e 0x107a1e5c4eb1236))) (q (q (w 0xf2a275c7470e76 0x3844e943cb8cfe 0x200417083ca94f7 0x29ec42043cb9236) (w 0x3440b0491b821a 0x4b43964a7b82be 0x12e42cd4b2f8256 0xe545dc41b5836a)) (q (w 0x325c43383cb10be 0xf141e783ad10d6 0x184c3078ba2878b 0x2e8e0cd813e8797) (w 0x31de29d8c7709c5 0x1a1427282f10d41 0x12c463b8937099e 0x1b5c2b18593096a))))) (q (q (q (q (w 0x31de63886e10a76 0x115c657c8ed15fd 0x2002658c46108ba 0x32c407080ff061e) (w 0x17341ff84091082 0x184c307822303b6 0x32ba659c7eb0bee 0x2004204884101fe)) (q (w 0x117422b85c31532 0x21022e1c3ff08c2 0x38442683cb11da 0x170c2e48bfd15a2) (w 0x184c307825107fe 0x32be3148c4c8b87 0x301450a886b109a 0x9440fb8b2f05c2))) (q (q (w 0xc74230845d08ae 0x2b3c25d4cb583f2 0x15b42be846b159f 0x28fc45a86531896) (w 0x32de41686050c52 0x2ea65cc9e10639 0x95c0b084390156 0xf401d8cb908ba)) (q (w 0x17340fc8cb50016 0x183c03385c30b8e 0x4f460244398c26 0x10344208b2f01fe) (w 0x173454c88010812 0x46c21c822903b6 0xa8c65981f9063a 0x183c230845d08ae)))) (q (q (q (w 0x94416a83c50c26 0xf643f585f704ae 0x1afa21cc3df07ba 0x170e31486830aea) (w 0x170c43585890da5 0x1634230845d0c22 0x219c2ae86b09967 0x115c30a858d1966)) (q (w 0x2bfa659c60f08c2 0x200429580ff1122 0x115c30a83890d62 0x32d6307846108ba) (w 0x32e623084570ac1 0x185465dc67d0d9d 0x235c35f4cbd8c22 0x21ac31486830ca6))) (q (q (w 0x32d44338cb9197a 0x32cc42b81c107ca 0x24da46bc8410bee 0x312c2718cb3805a) (w 0x20b430284cd1122 0x16c42958aff0c52 0x18642578563091a 0x1a0c51f86530d7e)) (q (w 0x115c65e886b0c52 0x1fac2fb846108ba 0x1ac20e4cb59082 0xcc411385e1180a) (w 0x15c4464873b03f6 0x186c1a084b10ace 0xc6432986bf0c32 0x1a0c5dc8a3f1286))))))) (q (q (q (q (q (q (w 0x118422e84570c52 0x10762fb882d0c0a 0x327420e8cbb10d5 0x325c4338cb518e2) (w 0x210446b83db07a6 0x115c30886150546 0xb541e2846108ba 0x10e43f5825704a2)) (q (w 0x107620485cc87b7 0x223a2b3c6130c1e 0x1bbc58645718aaa 0x7f4074865b096a) (w 0x88c17c82f30ca6 0x7dc2aa801f18e2 0xe24358835f1002 0x115c30a8251192e))) (q (q (w 0x183c302846108ba 0x76c3f585f7105a 0x14142d9473b8c52 0x194c2b184af11af) (w 0x219c34181c10d7e 0x2c342e18c70961b 0x21ac314873b10ce 0xa8c1ed8567197a)) (q (w 0xf14230845d08ae 0x17dc12b825105aa 0x23221edc4390fd6 0x2d5419044398c36) (w 0x27a464b45c3863e 0x30aa39dc25710ce 0x2d560438b0d8216 0xf2a65ac32f07b5)))) (q (q (q (w 0x162436b4cb98c06 0x1854308867d197f 0x117465e86dd1983 0x19f436b4cc388c2) (w 0x330e1e28cc2998b 0x2004078898305e9 0x1854359835f13d2 0x260e433860f04ae)) (q (w 0x1adc638852b0369 0x18544c183d90dbe 0x11741688afb0c1e 0x219c314845708c2) (w 0x6d6661886b07b6 0x1b7c63884b9114d 0xb4457d82a31307 0x18a422b846108ba))) (q (q (w 0x331e661886b07b6 0x176c3a380510ddd 0x25428d84b30bba 0x229c32f82dd0132) (w 0x69c17a817f02f6 0x27a4295880101e2 0x185435986b106be 0x20b4307860504ae)) (q (w 0xa8c0da8cc710ce 0x118422e82d115f6 0x17d4433862908ae 0x256661886b07b6) (w 0x57a0dac10b02c1 0x155404888411462 0x229c25c88570a16 0xa8c35986b107ae))))) (q (q (q (q (w 0xb4457d860f0c2a 0x32d422b846108ba 0x21ac1ed88670c52 0x260c04a87a31986) (w 0x11741688afb0546 0x21ac314845708c2 0x25643383db1986 0x142c6028c4d1099)) (q (w 0x115c45384b910ae 0x146e314846108ba 0x180c1e585610b55 0x158c25784b910ae) (w 0x118422b89db114e 0x146c341869b0c52 0xb4457d8cc310d6 0xf6c22b846108ba))) (q (q (w 0x1cb228dc0950546 0x57c2228061007e 0x26cc285844314f6 0x229c25786030122) (w 0x21ac34d86290dc2 0x330c65a83db0546 0x158628d83df012a 0x3e40cd818d0275)) (q (w 0xf2c14c88411002 0x183c4ed86c10c06 0x63643586830c52 0x30120cdccb91081) (w 0x146c1ec8561031a 0x2bec65a8cc3012a 0x117422b83db05a2 0x19ec367409588c2)))) (q (q (q (w 0x13f42668ca4831b 0x131c0e085b30ac6 0x17a4105841705aa 0x95c128867f0bd6) (w 0x217c3088613109a 0x26046524299812a 0x21ac33f85e9082e 0x213430a83c5031a)) (q (w 0x25442f86110c26 0x1174230829918e2 0x76c613418d88ae 0x82c37887ea8533) (w 0x184c151867f0bd6 0x25442f8ca90c22 0x1c4113418d831a 0xf2e37b8c5085a3))) (q (q (w 0x14ac2aa893d10cd 0xc9c20b897c87b3 0x146e33f85f107b7 0x158604a85fd10bd) (w 0x14ec567418d831a 0x1bc641686050a66 0x25f604a867f10bd 0x200416c890f12dd)) (q (w 0x2f6c08d8aaf0642 0x21343078ca11082 0x184c30885e9082e 0xf140c683dd12fa) (w 0x301404a885f0ac2 0x63622b845d08c2 0x31c22b0c613130d 0x6fc1ef83d7193a)))))) (q (q (q (q (q (w 0x139c27180e102c2 0x244653856107fe 0x63465088410676 0x1174230809510be) (w 0x185435843df88ae 0x2ff42e345618c1e 0x183c128890f8b92 0x1334420497d8c26)) (q (w 0x217c65083df109a 0xf7e176897d012a 0x21aa4bec3310319 0x140c2b185810dae) (w 0x17c408d8417109a 0x18544be867f063a 0x217c1e286130c22 0x1054396497d812a))) (q (q (w 0x31dc42089a50b9a 0x219c11181db03be 0x18543678b350dba 0x118422e84570c22) (w 0x20b4309860f0c0a 0x234a4c0c7eb0be6 0x2102469c72d165e 0xfc20a81571462)) (q (w 0x76c03381bb0b9a 0x944111822705aa 0x17cc309860f04ae 0x7e44c0886b0fd6) (w 0xcc410a88d30546 0x25442f897d0bca 0x17961e2818d07be 0x1792469c67b1669)))) (q (q (q (w 0x25442f83df0bfe 0x17966468b2e87bf 0x2004170867f155e 0x217c1e2818d07be) (w 0x4243964095812a 0x157435b418d8206 0x1854433873b0dbe 0xf16307846108ae)) (q (w 0xef21efc05f13e1 0x1394420497d873e 0x260e1af83c29303 0x95c4c3c25105a5) (w 0x183c49749f1812a 0x32ac4f8492f8c26 0x184433f8c9493e3 0x13ec65b4afb8c26))) (q (q (w 0x220c36286570bb6 0x217c15185f50c52 0x6b41e044fb93e2 0x13ec04a88150546) (w 0x25440a839f109a 0x219c2668aa8835b 0x38408683771082 0x183c30a83390612)) (q (w 0x19f443544fb86be 0xb6418f41ad835a 0x17240ed823305e6 0x183c1b783bd072a) (w 0x20540d682a30c26 0x24bc40041ad812a 0xa3c46441ad835a 0xd841b6871c8467))))) (q (q (q (q (w 0x2aa637b874093e3 0x2ff61ca811b064d 0xb4a613cc6b00e5 0x25412b8251035a) (w 0x31460db83c0835b 0x94412b860305a5 0x32ea0d6c095035a 0xb4e3088615072a)) (q (w 0x261a635c2a30781 0x29f41114095812a 0x29f61ca8b22930f 0x184c307822f132d) (w 0x102421e41ad835a 0x265e31688c8845f 0x252591c2f10785 0x1a7a04ac257035a))) (q (q (w 0xae446441ad8d06 0x32561b88bd298ef 0xbe264ec6f50e21 0xd044644ca783b6) (w 0x32d62b685929953 0x25ea65bc35f1129 0x25ee30886150cfa 0x7da65cc1db0b99)) (q (w 0x150c4a14cbb807a 0xbca663c35f1987 0x29d442f4cc985b6 0x332e2ec822494eb) (w 0x1e8a666c39915f1 0x2d6427e4ccf8352 0x333c4884cd18916 0x2602669c7eb057e)))) (q (q (q (w 0x3c4358852b0aaa 0x200464b8cb70cc2 0x185434d86df0e76 0xe8446449818c1e) (w 0x20b4302853319ab 0x18c466bc6830d42 0x1c43784cd98c5e 0x14cc46482670452)) (q (w 0x99e234882d0c0a 0x76c47681370451 0x171c2e4884d07fe 0x2104309860f0bfa) (w 0x217c2fd87a31942 0x6245dc46f18fd6 0x1a0c3788cdb93b6 0x334c40a898110ce))) (q (q (w 0x32a2378c7a310ae 0x1a7434f85330a8a 0x21c435f862f0c92 0x32a6341882d0c0a) (w 0x32a40c48a1b1099 0x260443382a9056a 0x33763d18857102a 0x1a7266fc57d1099)) (q (w 0x3292670c6190a8a 0x1a0c66d885f19ba 0x334c40a898110ce 0x1fac37887a310ae) (w 0x1afc66c88708de3 0x1e8c4c088670d06 0xd0455a8718994b 0x20b4302861b194a)))))))) (q (q (q (q (q (q (q (w 0x1a0c35f863110e2 0x32963d1898110ce 0x1a7c32a834104cd 0x99e2fd87a30d3a) (w 0x18bc13386191949 0x1a0c43886bf0c62 0x99e3d1898110ce 0x15ec652cab50e8d)) (q (w 0x1e8c66cc82d0c0a 0x336e42b881504ce 0x145a66ec0710975 0x20b430288c901e6) (w 0x1234317865299c7 0x33946708cda99cb 0x2604433868304ce 0x1e8c2fd8857102a))) (q (q (w 0x336e650885e84cf 0x219c670c68313b6 0x339e3d188151302 0x18a466d4ce99082) (w 0xac07881e299b7 0x1d4466e81410452 0x14443e887270e0e 0x23223e8c82d0c0a)) (q (w 0x20b43028cdd8af6 0x88c0ed856699d7 0x250c1a08ceb0512 0x336c5b586530fa2) (w 0x2604433861b0c32 0x33a46728841102a 0x215c66986f104ce 0x159e3f585fb0f46)))) (q (q (q (w 0x11a41b5837f1191 0x194432a85110c62 0x33942b3869d0d3e 0x20b4302826719d2) (w 0x20544c088670d06 0x1fac2fd885719a6 0x338a133c6f10f46 0x2dac2c18cd70682)) (q (w 0xaa465486490c32 0x20544c08867056a 0x151466c45678f46 0x32a42b38c810d3a) (w 0x17ec4c088670d06 0x205415a82a90f46 0x144466a456790ae 0xaa441686051286))) (q (q (w 0x1afc5b58619056a 0x219c34182670c92 0x215c66988151302 0x1bd23e8c7eb0f46) (w 0x3372654c14100de 0x20b430287d10682 0x1afc30c82b50552 0x99c3248b6b0d06)) (q (w 0x334c40a898110ce 0x337c3d187eb10ae 0x219c34186490d7e 0x1e8c42b88151302) (w 0x16b23e8ccd304ce 0x158c2828cd5898e 0x21043e883d919ce 0xb043c281c10ace))))) (q (q (q (q (w 0x334c40a86f104ce 0x24da133c8570fd6 0x1a2427184e501ee 0x12c432386bf0cb2) (w 0x20b43028593096a 0x6ac3d143d98f46 0x26e40ee871c8acf 0x196c16d8a8505f2)) (q (w 0x200465b8a9301e2 0x1adc372835f13d2 0x16542cc852b0ac2 0x183c30282570c2a) (w 0x6ac2c686bb105a 0x99c2ba87a310ce 0x15d41ec46f18fd6 0x15d467043d98a76))) (q (q (w 0x1a721ecc3d91082 0x1bc434183d90a86 0x2f9c40a426784ce 0x325c1af8981197a) (w 0x21ac3d187eb0db2 0x1b744bd43d984ce 0x310426a86ee8de3 0x48c037806b0e32)) (q (w 0x6741cd8c5915e2 0x20b430286110c2a 0x1f46426867d072a 0x21ac3e883751385) (w 0x219c3f587a304ce 0x1bc440a885707b2 0x2e74133886b10ae 0x21ac42b86f1102a)))) (q (q (q (w 0x205415f87a304ce 0x99c43587eb0de2 0x144434e43d990ae 0x1b6c4bd47d18d0a) (w 0x21cc099889092f7 0x26060cf8b068267 0x16542cc852f1509 0x118422e8cc09373)) (q (w 0xf642c6826710d6 0x25ec4334be7872a 0x1bda620c26710d6 0x32fa64bc11f024a) (w 0x184430a867d075a 0x21ac230845d196f 0x314440a858d04ce 0x99e5f387a307b2))) (q (q (w 0xf625f3c56f1099 0x31041ec8b090ace 0x1fac13382bf102a 0x1a1c1b4869e84cf) (w 0x310625888c88acf 0x99e1ec8be704cd 0x18a41ecccab10bd 0x2bea65ec2670ca6)) (q (w 0x2bee27e885f082e 0x99c34484d313b6 0x20b43028ace9983 0x11ac51f83d8959f) (w 0x32f46688acf07b3 0x1e8c66082670366 0x334e64c885e959f 0x33441b983d91191)))))) (q (q (q (q (q (w 0x330456783c3197a 0xe74133882d0c0a 0x17d453a43d98732 0x99c1ec8acf8be6) (w 0x32f636c82d287b3 0xf6642b83d910d6 0x1b1443b862915f5 0x304c4204cc184ce)) (q (w 0x21ac36c857119af 0x215c30783d91982 0x15542b043d98f46 0x1b7c2b8ccd70ac3) (w 0x1e8c1ec8cc1902a 0x99a1ecc86710ae 0xf644264acf959e 0x49463785dc87b3))) (q (q (w 0x18a44ed88b50cae 0x18441cc8cd319af 0x1e8c13382190c0a 0x334e65e886b159e) (w 0x2b9c43b8cd715f5 0x99c56782190c0a 0x1b642b84acf8f46 0xab46698acf10d6)) (q (w 0x1e8c66087a30572 0xcac291457190ce 0x2bee13188c8959f 0x215c1ec85711099) (w 0x15c63d189c507b3 0x12c26a80230ddd 0x1c6428184ff0276 0x181462c8af10246)))) (q (q (q (w 0xae41ec87a3105a 0xee62b883b9055a 0x15c60ce8377077d 0xee63d183d90772) (w 0x21aa660c68313b5 0x32ac42f8cc10de2 0x20541ec885704ce 0x99a1dcc84d0772)) (q (w 0x32bc42f43d99956 0x2134655c7a307b2 0x335e1ff88ec99a7 0x1bbc20b80f7087a) (w 0x1d1c27e811f024a 0x14b426688730a1a 0x1634416860509be 0x66c42687a30772))) (q (q (w 0x12c4257859518b6 0x99c25c8785011e 0xee43d181b70b32 0x19f459a881519b3) (w 0xe543088cd310d6 0x25ec4354cd390ce 0x217c66c88151672 0xf66669886707b2)) (q (w 0xf644c0819b04cd 0x25e20cdc3b90f46 0x1b6444443b98a86 0x21aa1ecc6110c2a) (w 0x219c42b83d91956 0x193a4bcc19b0ac6 0xae4629846908e6 0xe741cc8ccf0786))))) (q (q (q (q (w 0x66c41686050d7a 0x26062c0886a92f7 0x2132655c1930f45 0x2f9c0cd497992f2) (w 0x334e15688c897cf 0x66a4bccbe712f1 0x3e46584be78ade 0x171c400884107fe)) (q (w 0x17d442f892f1942 0x131c2d8492f8be6 0x32860708b708b63 0x2612658cb7104cd) (w 0x1e8c6588cd981c2 0x32ae42688011956 0x66c4c0c6f11301 0x333c40a884d10ae))) (q (q (w 0x1a74234864e9963 0x25ec4a14ccf8c32 0x3314435497b92f2 0xdc41df839512f6) (w 0x66c2b186110c2a 0x32c46558979109a 0x25e44c0881492f3 0x66e42688570336)) (q (w 0x66a4bcccc707c5 0x1c6a0cdc84d17ce 0x66a1ccc39d0732 0x1e8c309860f125e) (w 0x6340ad419b84ce 0x66c196850b17b2 0x99e31485e0831b 0xafc3f584fb1311)))) (q (q (q (w 0xb840cb819b0782 0x13ee40a884d073e 0x13ec43386df0e75 0x1cee52f881489f7) (w 0x2fda27dc84d09f6 0x6fc0c647a3899a 0xe5450d418d8336 0x66c2f2818c925f)) (q (w 0x246c0cd418d85c2 0x6360c684fa9237 0x384448838f17fd 0x183c12d861504a2) (w 0x2f841cf881489f7 0x66c19987eb057e 0x215c0c68801102a 0x2606285819a92f7))) (q (q (w 0x1cb408284fb1081 0x66c4c08a0302b6 0x26045ec44fb831a 0x58227dc19b09f6) (w 0x141c08584f9006e 0x28c459788410aaa 0x219c0cd897b09f6 0xb0c488403790ae)) (q (w 0x66c0c881bd0f0a 0x213442b8815006e 0x4146458840806f 0xda27dc72d0336) (w 0x113a01bc84d0e76 0x14d436386f70926 0x13f432d802f08da 0x49c17a82f909ca))))))) (q (q (q (q (q (q (w 0x133443989170252 0x3fc41686050b02 0xfac1ca835f109a 0x200404a833107d2) (w 0x21040cd81bf031a 0x13ea363c6df0ac2 0xc74501815b07be 0xe4c1f044fb8336)) (q (w 0x25412d8251125e 0x6343638867037e 0x636426819b0662 0x96e219842f0b9d) (w 0xde42b818d006d 0x28c45978a6b1081 0x89a0c6c2e10336 0x1fac0fc8067057e))) (q (q (w 0xf644db81348727 0x66c19682e10cfa 0x158430a860f0d62 0x133427280e10db2) (w 0x1ac42b0852b1082 0x4d630786150db2 0x66c0ae83930645 0x246c19685e50cfa)) (q (w 0xb8440a813510ce 0x219c48d8b710336 0x21ac42b8981026a 0x21ac42b86f1006e) (w 0x61c1df4135806e 0xe4e4c08856830f 0xccc04889c702bd 0x46c1b78b910fd6)))) (q (q (q (w 0x15842b1884110e6 0x66c36c8cbd07b2 0xafc0cb83c287b3 0x1e12219c371085f) (w 0xb0c59780591632 0x1b5c2d1859f09f6 0xefc1e1839505a6 0x10cc3f58333032e)) (q (w 0x19f41ec886706e2 0x25412b86110c2a 0x215c40088150336 0xe4c09a803710d6) (w 0xdc43588570de2 0x1662fd8037909a 0x1fac53a85f5006d 0xde01b85f300b2))) (q (q (w 0x21ac02cc2bf1225 0x2fec1e24135806e 0xb4e0cd869b0712 0x219c3708ca312f1) (w 0x21ac2c6809505a6 0x20540cd8337006e 0x2a0a09ac7eb026a 0xdc04a8871198e)) (q (w 0xda169c19b066e 0x6345f9885f1676 0x4d419c886b05c2 0x644583418d8336) (w 0xb4e01b856d05a6 0x210416989e90789 0x4d40c68815042e 0x21ac2c6819b04ae))))) (q (q (q (q (w 0x195c2ee4135806e 0x85e31489db031b 0x316c12bc48f1191 0x1b14477836d1596) (w 0x2f4c48981a51692 0x20b43028ae7073e 0x200401b886b0ada 0x25dc4204135826a)) (q (w 0x1b843568c930332 0x66c04a83e107d2 0x1e12169c0370b1a 0x66c0c881bb1296) (w 0xc43c24393806e 0x6642cc894b095e 0xb4c597831d00b6 0x117422b82510726))) (q (q (w 0x66c1988037012a 0x205443580370ada 0x17f42f4405b826a 0x184459c885f0cfe) (w 0x21dc49284170c26 0x21ac2b6805b072a 0xe5465f405b806e 0x118422e86110c2a)) (q (w 0xdc2c6805b0cfa 0x1fac0d28944812b 0x4d604a8815006e 0x2cbc33c811514dd) (w 0x184c3e7861514da 0x66c199805b0cfa 0x2f9209ac13505c2 0x4d44008095034a)))) (q (q (q (w 0x117465b8815006e 0x16c01b858d08c2 0xa2414785dc806f 0x256085815c80b7) (w 0x4f201bc0371099 0x89a09ac06b024a 0x66e20f804b00a2 0x94624b848d0ca5)) (q (w 0xb4e1e183730731 0xef21c9c19d1309 0x306a0b8c3c102e2 0x106c28043c59552) (w 0x19521eccc970dee 0x198a219c4a10c32 0x115e30682470e2e 0x117639a8403177d))) (q (q (w 0x15f427e84931629 0x128660d84fc88c3 0x1d1a22bc60b08ad 0x316c2ca848b0a5a) (w 0x13ee266859909fa 0x8022b0c34705bd 0x167e11282290506 0x2b7456f803d0225)) (q (w 0x179602882248227 0x1adc302c6810d7d 0x89c12182008c1f 0x18462cf8c2303c6) (w 0x1ba2309c7130b3d 0x12ec327461587de 0x181c30487310ea6 0x1c42c789370806)))))) (q (q (q (q (q (w 0x4f409d849100de 0xfbc23681230a02 0x133427284e70a2e 0x119c2cd458f9826) (w 0x1b5a363ca4d09c6 0x3cc2c746f1951e 0x89461182268b1f 0x1cb601386e88e2f)) (q (w 0x4f42488027126d 0x9c0a047318a02 0x21cc28b87308e77 0x133427284e708da) (w 0x1f743e7c1230f0b 0x163e079858f0fd2 0x204a363c6c7089d 0x1fae303860d163e))) (q (q (w 0x2b9c57e82d30781 0x20062ec86c485a7 0x232240ac5d90b3d 0x1bd416f482d8832) (w 0x312438988149083 0x205611283f1089e 0x206419688a31489 0x213601b87b3102e)) (q (w 0x1e9a42bc07d0eb5 0x1754331485f8daa 0x112c28a8c4b083e 0xbc15f822890cf) (w 0x49c374486b804e 0x246e027821b1227 0x246a4a2c5851809 0x11b427e887310d6)))) (q (q (q (w 0x21ae26684e509ce 0x1a043618395155d 0x13aa48dcbc50cca 0x24dc013802f1996) (w 0x1e942998b150926 0x14ac08d821b1236 0x133427e804f08da 0x1e4c42f879110e6)) (q (w 0x46c3c8879d10d6 0x133427284e710e6 0x13c236891290bf 0x13f4439886b8436) (w 0x20044084913899a 0xc7419183950cfe 0x25de0fc832d05c2 0x133427e811b0fe2))) (q (q (w 0x804433882c92f3 0x92438587190e2a 0x2b9c1588afd0e7e 0x8a4112828312f2) (w 0x244c0018027005e 0x13f4027846d0436 0x203a38ac873099a 0x20b608d87f1109a)) (q (w 0xfd2433c32d11e5 0xfd611285d70c26 0xbc11482bf1059 0x14ac439886b004e) (w 0x274c38a84cd09fa 0x217c26684e509ce 0x175c38b46138b1e 0x145439a86630e0e))))) (q (q (q (w 0x1ba449b84030196 0x12ea2ebc04f08da 0x1d3c11488150582 0x8942ec8c4b0e4a) (w 0x13c23685d7005e 0x133427e841910e6 0x198c2ea8c4a8baf 0x1cb449b80cb0a2a)) (q (w 0x11b420c85d7004e 0x21cc26684fd009e 0x1c2438386108a2b 0x175e201872f0e6a) (w 0x124c15a861d0c9d 0x1d2c39f841f1836 0x8a42cf870b0e22 0x13c23685d7005e))) (q (w 0x1846093872c8baf 0x13c23685150bae 0x145643984cd09fa 0x216c43686651789) (w 0xcdc17086d50646 0xbaf 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(6,116560313385109),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(24,62871669684270893737582734),(27,235),(44,69825498456105),(45,468430992672546863),(65,8560068465856640852101),(74,65289853400911829846261893),(75,2150163222531163259764026676248593),(92,15089819494550180372486),(102,414377896640176147),(137,9335007370533055692946),(138,99517144965267),(140,9445881510650816430255),(153,3468402264857574121497),(154,391835709247488007),(184,35738289045525),(195,427877702889340951),(198,554003234286264358),(205,98531291680769657035685929),(214,69827377856572),(218,65289853400915678338285701),(228,184665178586120209),(229,4685909891720273322016),(230,83019638169685),(231,130857454854319),(232,1139538264241643693),(240,1315075283132653572),(241,1315079681447600132),(251,810742502202318980),(255,1324083581899038726),(256,1324114368627269638),(259,8634116660276118233255),(267,572014334193680422),(269,548888),(272,69825968529475),(278,9335178458384990478353),(279,972894631460651144),(281,2251609936497372893390938420232236),(292,1769972931565568044),(296,57180980633648),(299,2251609936497483573855380341899308),(301,129755728085129),(307,572014334193483814),(331,633895424932924320242417828000),(332,129757941899301),(341,4362461201),(347,292766964148019217),(350,1153061705090981983),(359,8633945523490613641361),(360,3837138962656239230993),(361,122106193731505510781624352),(363,5172588911144632879075034330693768),(367,1819486138784964626),(369,846779546632364201),(396,572025879535558743),(397,70124745022643199228035236),(398,104465954029718),(402,123160269316302),(428,1108009767241474203),(457,47833118089236),(460,14905541226988472623148),(468,9408893426020367302818),(472,1148546560659128482),(474,76775866208405513366061204),(476,68725987065881),(482,30830597092504843537399812),(485,30830486412040401280090116),(492,1012666085185398941849200246788),(493,74356280566222827522080855),(495,7969822193993922060423),(502,14227628085),(506,31435724085085068981239814),(507,887298196832829572),(508,896305396087570564),(509,950348591616016516),(510,124804368744580),(513,178125984538628),(526,129757540425892),(527,1468229558850871302),(532,126457663250566),(535,4362567721),(536,5839020054),(537,563007133730840624),(538,810740302977540228),(540,2535571103424878000936832075251758),(551,15053020595190753755202),(553,923326993851793540),(555,1801498680323637266),(556,932334193106534532),(558,8275532635339373413657462557917188),(559,986377388634980484),(560,572025877991931983),(561,119860593524899),(573,972894631594926228),(592,98531217857769513719308294),(616,262468981064678267941168398340),(622,119860996235410),(629,262474119257666047147430658054),(637,980480551227332701892322541600),(650,11602052036813356297643718777718418253262541455401),(651,52232909922324),(653,589329282504707858800415850583),(656,1144052860663341242),(657,1107989974287294614),(688,1819488887564034066),(691,68726724976693),(696,68723839320089),(697,53331683303456),(711,756661917842055193),(719,88859885123832280323784710),(728,9445746397716004733073),(732,27112816739),(734,46731391868950),(737,74357424264358696855126184),(747,4462608012368549995782162887966816),(751,88859885128367218314510342),(754,3837242545447534395399),(755,131404995559591),(759,1071984270166769830),(770,137997233012830),(775,76473265944723366846775390),(776,26296940792502048117563398),(777,261364773733385161706139152988309431853076),(778,342311506039324676),(782,1639378441399271468),(786,138554371571884),(793,314470321470415540720478142508),(794,140204713033921),(799,139654017630414),(800,139654017630382),(801,131407076245678),(802,139654017433774),(838,15053110685878018850874),(844,1144052860663316666),(867,8275485590897981956027835883208736),(873,1153061708313116862),(874,140200686035094),(884,2804215883863232135172),(885,1751936540138848260),(886,1769950938648330244),(887,1787965337157812228),(888,631424986976067842365201383504),(889,1751958533056086060),(890,1823994134176776196),(891,1842008532686258180),(892,7748447747163028619411),(895,3252489),(897,3252517),(902,3252519),(903,3285287),(905,3350823),(907,88255421988844984502124548),(908,1783483730447679532),(909,1819512527466643500),(910,1842030525603495980),(913,3350833),(914,14352044320389790793794),(915,14499618272979467206722),(916,14794766178158820032578),(918,2804215883863232159750),(920,144295509982560145065731078566757397610516),(921,3318085),(923,3187015),(925,310765968152494085),(926,3285319),(927,3318087),(929,14942340130748496445506),(930,76171071275208273185276037),(931,14610298737421724516418),(932,14757962780698666025018),(934,1044953873960206407),(938,756685010740740136),(939,954843394345042004),(940,864771401797632064),(941,1134987379439861884),(942,37480722203628425615786028),(944,1143994578694602878),(945,80273342496854),(946,1035908187637710950),(947,684627416702812184),(948,1008886589873487968),(949,810728206269186100),(951,563003285574426644),(952,8634116662475946819734),(956,7969822195093433688214),(957,77078356106882334946771104),(962,32039744336098752479805460),(965,77378373745326615895941265),(970,140204712665261),(971,4612176960270029594628),(977,563017029469773901),(980,118761551470739),(982,617050326306177060),(984,7969862722541807911060),(986,631425893227580087885223968928),(988,4746623651983288989274405549965447),(989,138554371711148),(991,815235655193903188),(993,14295441555),(995,106115422920873),(997,572010485164728352),(999,3911101603527679746068),(1000,68726725271643),(1002,761196308224704647),(1007,864775251229179968),(1013,105561505751093),(1018,8338811117012024787004),(1024,4685936917165657014311),(1028,65289853454939626171441202),(1038,2150098844208105591415719610859524),(1040,2150098844208105591415721020260358),(1042,887298197302730884),(1043,47834259308569),(1044,1044962122311188646),(1047,1044962122311188649),(1049,9408893443614701092999),(1051,9445872513899875238061),(1056,19949416080169151068422148),(1062,4564086912474029164699185214095424),(1067,9297848144166145523836),(1071,206909293468483047601331131112528000778260),(1075,9408654726992101580950),(1079,463924093772251215),(1080,69827377741886),(1081,51682885672982),(1082,1139516820744937641),(1083,69825297276990),(1084,77077323026176458423279776),(1085,53332152991769),(1086,382838957635182617),(1087,7121289988699581522068),(1088,1071984270166614182),(1089,69827176489022),(1090,103366241099924),(1091,828761848581095571),(1092,1153061709118554334),(1093,1153061708313116883),(1094,51682885394454),(1095,1153061709319864540),(1096,50583374045204),(1097,972894631594459269),(1098,32988906012697),(1099,833265447134036008),(1100,69824827367449),(1101,1148557007965921468),(1102,8302025742199402438809),(1103,1148557008301686972),(1104,1148557007965921461),(1105,9408979012007419617453),(1106,119307280056404),(1107,60480052396080),(1108,119307280056406),(1109,128105990062120),(1110,977386682524008512),(1111,129757540286633),(1112,101715093749800),(1113,101709120864280),(1114,572017632124526614),(1115,833265441161150488),(1116,1013428677710069965),(1117,977386682524106816),(1118,1144033612632408160),(1119,1153061709319864508),(1120,1112492474403037332),(1121,8633945523490613698722),(1122,833250047998459944),(1123,9371635122109512581172),(1124,262470492037476332793191841836),(1125,959370087072440467),(1126,9445872513898734166197),(1127,1148522370933604502),(1128,855785095612776583),(1129,9408979019154983493822),(1130,633901773306272447823716139170),(1131,9445746397715535364256),(1132,101715093651496),(1133,1053947328648847525),(1134,101715094102056),(1135,69822808715641422282408068),(1136,855785096015585430),(1137,6641553030194527731764),(1138,7822144650911939199040),(1139,1013398437112758336),(1140,725163659089330240),(1141,1044936279962443912),(1142,47834460618772),(1143,69825498669118),(1144,116010826121366),(1145,1148519071995969686),(1146,46733808001044),(1147,1148557008301629628),(1148,571983915231563073497886507032),(1149,633896030576569881606447734944),(1150,1143998428126150782),(1151,118761551708308),(1152,1044959372391325892),(1153,127558517170340),(1154,127558517170213),(1155,35738154770464),(1156,53332153090118),(1157,53332622934081),(1158,743151116342337574),(1159,8707908162161353261224),(1160,69823350833184),(1162,9445881522749001547998),(1163,382843355748802580),(1164,1393962650317358500624415881583126218140696582),(1165,626465670073192428666188980318),(1166,9298212983020935807172),(1167,76171071437359852419358856),(1168,9335106447525834768546),(1169,101167217803412),(1170,572010484829143110),(1171,69825498578969),(1172,1139538264241840324),(1173,828761849185075261),(1174,869295895300423853),(1175,105011884302423),(1176,139654017376430),(1177,1126026915603955899),(1178,7121298997546894991409),(1179,32039854985043497856811012),(1180,138001528119390),(1181,631420149206582900915682164886),(1182,69827377856604),(1183,50583239802933),(1184,53332018872373),(1185,69827377725500),(1186,77077323039681759478480920),(1187,1148555905367113890),(1188,68727664549933),(1189,53332622442513),(1190,114905475416096),(1191,127556503052325),(1192,9445602263833815408807),(1193,414377898519330836),(1194,69825498677280),(1195,563017029805154357),(1196,83015275585556),(1197,563017029805252677),(1198,77077654905419305472770198),(1199,103366442524836),(1200,67623992074260),(1201,4612100396326712680473),(1202,563009333223923732),(1203,8633945525140149616802),(1204,68725651431484),(1205,563000536661000252),(1206,828761849185280148),(1207,382835108740366361),(1208,1139538264241578148),(1209,108307600261140),(1210,69825297104947),(1211,3894670824442289224547899015692327),(1214,69823350931504),(1215,9445881522749001547966),(1217,103908211294240),(1218,47830903496724),(1219,144297005627674727207321776929832091926532),(1220,69823350931488),(1221,17046446175),(1222,1044959372659425413),(1223,238708374114467845),(1224,53332153073696),(1225,68725651243059),(1226,563000534983155732),(1227,2251609940426824538008949281472556),(1228,1107989974286229527),(1229,990910679572709509),(1230,13745237663752),(1231,123709823819986),(1232,427877702754893847),(1233,1144006670839177256),(1234,1126035161941188755),(1235,1040437078246555688),(1236,62870046267194771252543621),(1237,46733606690866),(1238,81919790981202),(1239,6510329948),(1240,68727664451629),(1241,8301863588420205617300),(1242,828761849185075333),(1244,123315045764145496331927584),(1245,127558517104804),(1246,130299510718512),(1247,35735805804552),(1248,8560262142083107954821),(1249,35738154827801),(1250,68723839205401),(1252,69827176357953),(1253,10939990167),(1254,495453140528291910),(1255,4058752127208035762198),(1256,5192876272810894574414864539975825),(1257,68725315903508),(1258,68725315903513),(1259,35737685065760),(1260,5192928278684144909916849378164881),(1261,69827176489054),(1262,68725181661204),(1263,32039412254173030471008283),(1264,10201784453),(1265,9408915964908889538722),(1266,633897540553135672388972970128),(1267,42373889006622803336390581270682534036),(1268,869298644079460476),(1269,1107994922089595015),(1270,6510329941),(1271,69521019982594984262156422),(1272,15089914069593136472110),(1273,65288783476258500376731781),(1274,554003234286264390),(1275,9445746396616225038496),(1276,9445872500154570481824),(1277,76473265944736015861588117),(1278,9076870067985174544455),(1279,1144052853951660117),(1280,1107986675349635095),(1282,972894630654935133),(1283,77380329122716427379663008),(1284,8523849825),(1285,1040435979876712623),(1286,116004315774998),(1287,69827377668156),(1288,626473226044032464684051505287),(1289,76473192180267822750122129),(1290,1148524020201046182),(1291,9076843046387409870919),(1292,124257968619629),(1293,69827377684542),(1294,9076843046387410083975),(1295,633901771793463779099273273492),(1296,7969952822025031950489),(1297,69824827531286),(1298,1022420481855627428),(1299,1148545463831830663),(1300,117112082473108),(1301,1022418282630906004),(1302,77380070868302694383476896),(1303,1017921279804940452),(1305,1040432680938946695),(1306,1108016912322150575),(1307,9445881522744840306863),(1308,1107986675551035542),(1309,1040435979876737174),(1310,101165136601127),(1311,572016533284118576),(1312,1677901844),(1313,9445602261634188050582),(1314,77077654905420954740211862),(1315,46734747664437),(1316,633902378470221580884275273890),(1317,954842291477291049),(1318,123314344747336099095494722),(1319,9335065929974743187604),(1320,9335106449725394895010),(1321,68725181661237),(1322,138551150149807),(1323,7859069664260307075112),(1324,633902377769191260138602070178),(1325,7969952822021810364549),(1326,9445872513899606802629),(1327,69827377684545),(1328,8523358261),(1329,14942340133497879494722),(1330,1035926878865449012),(1331,1148524020200947862),(1332,70125667260755597067354244),(1333,959366238378991749),(1334,99517144965253),(1336,756688860172288040),(1337,810732055700734004),(1339,468396903651024913),(1340,9445602261634255282336),(1341,7969822190145161552008),(1342,101166210342935),(1343,9445881522749001416894),(1344,752191854459879465),(1346,15053020599039849799746),(1347,17593863831557),(1348,53332488708128),(1349,9445881521099733065823),(1350,7181500464),(1352,88520819679252),(1353,69825498669088),(1354,53332421550112),(1355,46731391868947),(1356,106115490029732),(1357,1153060607593251003),(1358,7969930302377627287687),(1359,1139529467276443853),(1360,1823994134646661126),(1361,981897982156210240),(1362,1144034165945630846),(1363,9408979023552426025150),(1365,130299510718544),(1366,572014334193713222),(1368,53332488593440),(1369,69827176415291),(1370,14647097636780345917465),(1371,7181500496),(1372,563003285440167968),(1373,16912310332),(1374,139101174407337),(1375,123315045840711638001000514),(1376,8389484636),(1377,68725651243067),(1378,8389361723),(1379,69827176046639),(1380,6174711875),(1381,69825296998447),(1382,1148557009039663292),(1383,1107989974085869718),(1384,106115490029716),(1385,468430990793400358),(1386,68725651152941),(1387,68725651284027),(1388,468430992672219143),(1389,122408425186410819356295234),(1390,139101174407316),(1391,139101174407332),(1392,2150158270771006118223683948429316),(1393,77380587498746592842129556),(1394,8523702366),(1395,69825297129531),(1396,2398342459554187608076),(1397,1153060609606778989),(1398,3837386660635610390535),(1399,108312969494662),(1400,68723839295520),(1401,105011884277854),(1402,9408947493956987895931),(1403,8301863588420205617302),(1404,69826370846779),(1405,2150158270771006118243477641109550),(1406,14905446628855839596585),(1407,119860593524822),(1408,9408979023553500029150),(1409,1153060608666992827),(1410,121502545199136),(1411,563003286044188704),(1412,68725987065888),(1413,103366442524835),(1414,68009936535594184767242373),(1415,66498779337645340180627590),(1416,68726725247067),(1417,7969952822025031950483),(1418,69827377872990),(1419,468430992672694351),(1421,9076653869361316356265),(1422,42374132388109497791028127430919815206),(1423,563017030878896181),(1424,572010484829167681),(1425,2398315446753254703125),(1426,104465952989207),(1427,66800826099900788803485832),(1428,4381456091033309995744568806506536),(1429,7969822201690503454853),(1430,77380661434355422365843618),(1432,9335065929974743072916),(1433,74356907728499735010640007),(1434,9408979023553499766974),(1435,7785255666367503343748),(1436,69825901346878),(1437,69825901371457),(1438,7969822190145161560199),(1439,8560172056895414370452),(1440,1044943978355556433),(1441,135805256892580),(1442,53332488675408),(1443,9445746396616224669841),(1444,53332153073729),(1445,959367887847833733),(1446,120960574726297),(1447,7859128219301800099880),(1448,131407076384942),(1449,53332488675353),(1450,8301994206005149507717),(1451,609123930094042342363931639848),(1452,69825297277007),(1453,633902378470036933849577357485),(1454,47833453633555),(1455,123709823819924),(1456,761200156649652375),(1457,69824827531289),(1458,9445872506202488479932),(1459,55617266225363472496631890),(1460,563000535318634528),(1461,69827377872958),(1462,1126035162276708530),(1463,1148557008368713906),(1464,12148088980),(1465,29139205824534),(1466,53329870921750),(1467,8560329682881567031432),(1468,6510329873),(1469,6510313559),(1470,981901280825409620),(1471,1324083581899038729),(1472,9076870068535266394319),(1473,1148545463832297679),(1474,140203303690447),(1475,69825498636355),(1476,9445881514501254799550),(1477,423386199231766547),(1478,8560239617486827618436),(1479,7969952796733042827324),(1480,35738289143849),(1481,869298094323605652),(1482,8560118005452407775367),(1483,1787953244006555652),(1484,129757943079076),(1485,9445602261633180622897),(1486,35738289045529),(1487,8302007727800557535380),(1488,9445746396616224137297),(1489,13745371881480),(1490,81917643235378),(1491,53332622385169),(1492,116560313360519),(1493,139654017433777),(1494,88517196365916),(1495,1139516820744904852),(1496,8560329700475564785799),(1497,76472860125378542650794137),(1498,35738289143833),(1499,4381525419301992256451824401318020),(1500,69827377815614),(1501,81919455436868),(1502,35738154827793),(1504,118761551200403),(1505,127558852575396),(1506,9335178524913699397813),(1507,9408852908469007302810),(1508,1153061706366836926),(1509,1139538264241610925),(1510,495453138984640553),(1511,562985691106394148),(1512,53330676457520),(1514,1040435979876712614),(1515,53332488675360),(1516,972878685320454279),(1517,47834460635158),(1518,5704802357),(1519,563009333223759925),(1521,35738289086505),(1524,8818588628805050040516),(1525,1108001519562064022),(1526,9335065929974743187652),(1527,1148557009039925468),(1528,1148557009039925461),(1529,1040432680939102358),(1530,7859141737249454194841),(1531,563017029335531597),(1532,98410317651988),(1534,1107983376008601623),(1536,15503769769),(1537,123160269398222),(1538,981897982155882520),(1539,959366236768223379),(1540,1053966022494265479),(1541,633901773896631326170330546338),(1542,3556974614),(1543,7859141725702904250504),(1544,6789217068525815013509),(1545,51682885672985),(1546,6789122479188201341073),(1547,16040902799),(1548,77380513828852892930793632),(1549,1468229559052197894),(1550,68009751991575211039375496),(1551,1107989974488645798),(1552,69824827367446),(1553,1315079681783144452),(1554,9076667380160198467753),(1555,19948161548430509430849540),(1556,15503532103),(1557,68009936535594184767340680),(1558,120960574963860),(1559,9445746396616225054880),(1560,35735805804564),(1561,6789163015433339715732),(1562,53332018831392),(1563,4362584124),(1564,8389140542),(1565,12818817089),(1566,75320908783636),(1567,122601385639958),(1568,2150175605558518084890695901233196),(1569,57179973738535),(1570,9445602264933327044669),(1571,77378373754333815150682257),(1572,307042379040141845761037533250),(1573,69826371084375),(1574,69826371051545),(1575,50033618206745),(1576,436884902143983641),(1577,2576128491667288936085707345477676),(1578,1153060609606779053),(1579,1022438075987951764),(1580,47833118089224),(1581,53332622811168),(1582,69823350931481),(1583,8560118009301034016903),(1584,8560262144832021004421),(1585,1135008822265348120),(1586,1071983716921057446),(1587,135255904018601),(1588,626473528607488220476518711446),(1589,97311141642272),(1590,19948751844240868136501252),(1591,32038674249289998237229062),(1592,1008926177124515936),(1593,262470492037476332790507159556),(1594,68725987065921),(1595,2150158270771006118245676664365102),(1596,9408978994412616089624),(1597,107764153352301),(1598,7969862734087149789317),(1599,9371756706103030153236),(1600,572024230133956687),(1601,105565801316527),(1602,14647012045846229434372),(1603,103366241099940),(1604,119687567288493311217205314),(1605,68725181481013),(1606,99517748945029),(1607,631424986976139924156146090146),(1608,990909029164458132),(1609,120960574496901),(1610,572025878662881333),(1611,15089828501747556081668),(1612,15973802153),(1613,563003285440184340),(1614,1328598175166021636),(1615,129757876076757),(1616,12148088853),(1618,2150158272886700134584117446836249),(1619,90713736257556),(1620,1002751380609958807027170033670),(1622,7969952814327443906713),(1623,69825901289497),(1625,32039854985043497856811029),(1626,572010485164728400),(1628,129757540286501),(1629,810742502202318997),(1632,69827377815646),(1633,69827377766460),(1636,32989308690468),(1638,69826370871355),(1639,563017031013433421),(1640,572008835561693263),(1641,2150158270771006118245676664365100),(1642,8302034753247350358161),(1643,108307734503444),(1644,81919455002649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612076,get4 s2612076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2014383c33114cd 0x49c37545d78bae 0x8940178c230e02 0x1844027821b044e) (w 0x46c10d85d703f2 0x1846027846d0a56 0x1c261c486df07d5 0x13f410d85150c21)) (q (w 0x184c4e98873099a 0x1394273858f10be 0xafc5464515899a 0x184e19683088c23) (w 0xc1c1f2869311b5 0xe245e286df0e12 0x6fc19b89dd10ca 0x198c16c86111026))) (q (q (w 0x182c3d088550ffe 0x14ac2c785150c1a 0x145601b84cd09ca 0x1c5620c81fb1191) (w 0x1cd624584931555 0x13aa3a5c48b1691 0x31e43d348158926 0xc82416c7910f4a)) (q (w 0x145242fc331075a 0x145626684e50a7a 0x21ae10b8a3d1671 0x17b2489c6d510d9) (w 0x24e41f24979842a 0x2bcc19049398d6a 0x9724bdc6650d02 0xc8c1d383ab03aa)))) (q (q (q (w 0x31ca4c0c0370642 0x26de07e85350a8e 0x271e2c7832d0f25 0x145415f839f02e1) (w 0xac1144171938e 0xcb43d249c78046 0x19fc20c88109407 0x38410d83b5136e)) (q (w 0x1454063811b1026 0x21cc26684fd009e 0x5c62c781710d76 0x1c342cf839f1001) (w 0x89415282b10e32 0x13c011802b138e 0x5cc0bb89888057 0x21320b8c51502e2))) (q (q (w 0x21cc08d852b0a92 0x219a400c80f0f26 0x28c6436884d85c2 0x2bf411380b500e5) (w 0x63c1cd83970402 0x26dc24584950832 0x2437e870b08ae 0x5d40b786ed0dea)) (q (w 0x31c10d80fd02e6 0x21cc26684fd009e 0x1834305866294cf 0x5c4533880094df) (w 0x1e720b8c5150b1e 0x1cd44db491b9236 0xb643388a6f0d6e 0xe2448d83370612))))) (q (q (q (q (w 0x13f429580e10436 0x142c0ad4735899a 0x1e940df83371237 0x13c2a4873510b2) (w 0x5c408d80c709fa 0x3842c784cd10e6 0xb4a0b8c2ed0a2a 0x1e843c982d3832e)) (q (w 0x5744bb87ac8e6b 0xb8418581db1176 0xbb422b82d3065a 0x13c00486f50236) (w 0x1bd439a821b09fa 0xb410d84fd009e 0x21cc063817109c6 0x163c176851501c2))) (q (q (w 0xa3c38c4735899a 0x21c4562837f0f5b 0x1c624bbca0f162a 0x38456e42a7854e) (w 0x29d639a82ed0a2a 0x2a0e3d089770f49 0x21cc08d81bf1235 0x2b1456a87ac951b)) (q (w 0x2a3442c8b1510e2 0x8a40ed89228f5b 0x46c0df815700ce 0x25dc42c4a8d866e) (w 0xbb422b87ad151a 0x1bbc54183370012 0x21cc26684fd009e 0xb439a8a750436)))) (q (q (q (w 0x133443980c709c6 0xbb428a80e10b1e 0xdb417c417182e2 0xa3438c473583ba) (w 0x1b14178836d0446 0x1bd457e839f077a 0x86c08080ed0dde 0xac37a82d28f5b)) (q (w 0x2b9c063804f0436 0x163c28a87ff0fe2 0x21cc26684fd02e2 0x77413182f88057) (w 0x25de3458ab285a7 0x29d61698acb0e31 0x1b0c2498689089d 0x1cb41144a838d8a))) (q (q (w 0x2a0c1d1871903ba 0x11b453ac97714ea 0x1bdc37784e509ce 0x21cc26684fd009e) (w 0x49c5728a838436 0x276c2cf4a8d90e6 0x98c14187190e1a 0x8a4112865b05b6)) (q (w 0x77c01382f705f2 0x13c2738a8d151f 0x2a3643984cd09fa 0x163c01580ff15ca) (w 0x246e198891a8057 0x21cc07087910236 0x14543c887fb11c6 0xac1db81710b1e)))))) (q (q (q (q (q (w 0x1bdc3778a7482e3 0x21cc27e804f0436 0x1394273846d0f42 0x13c0938a8f099a) (w 0x139c3d0887309fa 0x29d62c780ff099a 0x199433883311301 0x1b7c35c86210d6a)) (q (w 0xb7417a8a8f86be 0x14ac439811b1506 0x2aa657284cd09ca 0x2aa40ef8a8f05f1) (w 0x139429588730236 0x309a547c0ff099a 0x2a3c53a40b5816a 0x29d60b8802b0b1e))) (q (q (w 0x21cc0ef81271505 0x28f44ba4a8390aa 0xbdc16e872d044a 0x46c10d83311506) (w 0x1e7443984fd009e 0x133427284e708da 0xac0b88a7501fe 0x2c54432402b8b1e)) (q (w 0x14d438a4a3d8c12 0xb4c38c870d0b3e 0x28f454642d38506 0x1d1c299851c94eb) (w 0x2c545fb818b0926 0x205c541c68310e2 0x1bbc51e89770f5a 0x86c027810101da)))) (q (q (q (w 0x1e940df891a8f5b 0x1bbc3d68a8310b2 0x29d4070810101da 0x13f4027811b0436) (w 0x5c451e8873099a 0x1e42015c58f0056 0x124c3a140ed95ba 0x196c4ba86bf0ac2)) (q (w 0x27b4015417195ca 0x1eb626689408057 0x1ba248dc39b0779 0x25d6236821b03be) (w 0x1ba251ec67d10bd 0x29d627284e708da 0x21cc26684fd009e 0x89416982289507))) (q (q (w 0xbdc16d8a83004e 0x139c236821b12ea 0x133427e804f09ca 0x16e433142d390e6) (w 0x21cc09382d292eb 0x217c308881285a7 0x21a4537867d05b2 0x21cc08d82d30f42)) (q (w 0xac2c784cd0a2a 0x217e33e832685a7 0x25fc59683ad0f65 0xec2541c0370cfa) (w 0x2a3601b83ad0f66 0x2a3e15a82a90e31 0xa9a554ca8d10bd 0xd844c342a78566))))) (q (q (q (q (w 0x309c11242b386da 0x1bbc38c82a70506 0xda466449878436 0xe5c1cd87189557) (w 0xa2c6138226955f 0x5b438c818f0142 0x2abc0cb83bb06c6 0x63a050c21b0dde)) (q (w 0x5cc0b789b7092a 0xa2e40087f082db 0xdae343836b0d45 0xcb41708a490611) (w 0x2d605a82268777 0x138a400c0ff05a5 0xd8c1df4a6794ce 0x1bbc0508aaf15fa))) (q (q (w 0x2860cb821b0dea 0x2ace15883730785 0x240cb84570142 0x13f402780c70436) (w 0x299a050c873099a 0xb4c2c780a1005a 0x2d2050c801099a 0xd2c4ba40b58436)) (q (w 0x7e405a8285074a 0x125420c85610bae 0x26dc0b6882d0916 0xa2c2a4817502e6) (w 0x1cac37a811b0a56 0x13c00484570dde 0x21cc06384cd09fa 0x11bc32a40b58436)))) (q (q (q (w 0x13c374816d88ce 0x1c1461141738436 0x198a0bac21b0dea 0x2b54613868d07ea) (w 0x1bdc16f8987054e 0x2422b86f50dde 0x176432740098436 0x1bd43828c270e2e)) (q (w 0x2b41fa428b8436 0xd0c1a2818f0cc6 0xa2c0ca817d0682 0x11c41e5800902ca) (w 0x111c224846708de 0x5cc0ba821b0dd2 0x13c06380b509c6 0x3f443984cd09fa))) (q (q (w 0x2004169802b0b1e 0x294444d40098142 0xae01b878d0f4a 0x216c3fd88a110b1) (w 0x1bbc0d284fa8143 0x13c10d80c70202 0x1dea056c4cd09fa 0x119c2c940b58662)) (q (w 0x14f400441658dd2 0x31c10d816482e7 0x138c27e804f005a 0x163c0b2c4cd10e6) (w 0x5cc40085150012 0x21b456e88048013 0x140402585e482e7 0x6241de41758252))))))) (q (q (q (q (q (q (w 0x5f615f836f13ae 0x404128816d126d 0xec21a41898af2 0x5f4004418f8b9a) (w 0x19f41d68aa682fb 0xbe40ef893684a3 0x21940df80b483bf 0x1e8442a88691026)) (q (w 0x198a05ac0370f9a 0xa342dc822305de 0x1d7415486510c5a 0xd9c1bc871d0e92) (w 0x298c0ef844f0e52 0x77e23684cd0afe 0x77a145c6df10b5 0x133427284e70a2e))) (q (q (w 0xc7a0efc0b50436 0x203a146c1d703aa 0x2062153c6db0db2 0x77a145c2a70516) (w 0x242c7856f01fe 0xde417c417d82fa 0x16040be41df83ba 0xeb4368417d8012)) (q (w 0x40449b42d38cfa 0x1334529817c85df 0xcb43ef88f282fb 0xd163f887931032) (w 0x23f41a5c3311429 0xd161a2882d0bae 0x14ac0bc81970b02 0xd0c2b7822503f2)))) (q (q (q (w 0x9c01482df069a 0x100c00f8003005e 0x86c3a187250e5e 0x139c236851705b2) (w 0xb7e2bf84cd09ca 0x21644078adf0ff5 0xd3609687688687 0x5f4004858f05bd)) (q (w 0x18442c080b485bf 0x163c26684e50a7a 0x33a05ac2df0012 0x2ba2067c163024e) (w 0x7ec1588afd13be 0xa42cf82250452 0x33c37b802f004e 0x1d0c2278711032e))) (q (q (w 0x163c10d857f08da 0x2428b80b514de 0xa626684e509ce 0x58e20187330e09) (w 0x1404023804d0e2e 0x449b80010922 0x1fc41d68a7e809b 0x19ac14582e1100a)) (q (w 0xac417088028563 0x9c11281f9068a 0x33c37b801f005e 0x113c2c085630436) (w 0x11b402680290a56 0x29bc273851709ca 0x86c004817d016a 0x242bf84cd0b1e))))) (q (q (q (q (w 0x66a014c0090ade 0x4a461185010836 0x3ac07e89b702ea 0x1d0c39387050e72) (w 0x15fc3088547099a 0x1d6a026c21b0a22 0x291405ac12b025a 0x248c4da896d03a6)) (q (w 0x1e944368a0305c2 0x32ca067c0371006 0x5b4158c5790afe 0x138c10d8611057e) (w 0xb4a026c4cd009a 0x5b640287f10d1e 0x1e4c3d983bb1031 0x134145816d15ba))) (q (q (w 0xdc0708563019e 0x248c0ed8174809b 0x29bc19680c91082 0x38410d82470f42) (w 0x163c2c0804c848f 0xa6014817d0012 0x20143f886db02d9 0x242b78028809b)) (q (w 0x19ec31c8b008053 0x20640df8a1e82db 0xa2c3d387d710b6 0x6fc4f383e485bf) (w 0x7da1a2c037066e 0xb7c40243a58c42 0xea601b83a885bf 0x1ee212ec03704b9)))) (q (q (q (w 0xdc47d43bb806e 0x100e01b877087eb 0x259a21ac0371239 0xdc3da4447806e) (w 0x125601b88da88e3 0x29421d8c0370761 0xdc49044fb806e 0x158601b8a488a2b)) (q (w 0x27422cfc0371489 0xdc4ae45b9806e 0x4601b80108baf 0x23522f2c03713b1) (w 0xdc167468d806e 0x5e01b8016859f 0x20ca00dc0370035 0xdc4f34705806e))) (q (q (w 0x1c5e01b877a8e23 0x284a394c03714b1 0xdc605472b806e 0x1cce01b8b2c8e5f) (w 0x30223a4c0371185 0xdc6474771806e 0x81e01b82068ef7 0x31a23dac0371275)) (q (w 0x2b044324037806e 0x200613481e28f73 0x1ffa1a6c12b0699 0xa542234247848e) (w 0xcdc0df834507d2 0xb6449543458dba 0x29bc40986a3066e 0x181c30687a10ffe)))))) (q (q (q (q (q (w 0xb410d89368d47 0xeb450385c29067 0x5d2420c2e10cfa 0x2a3c38186ef03c6) (w 0x5f4266843315aa 0xdac10c858f0436 0x163c10d82b108de 0x3f407582190012)) (q (w 0x3ae266854909c6 0x1c441b5c3450da5 0x3ac2a486a28867 0x8640be858f099a) (w 0x274c10c802901c2 0x1a8e008876a81d7 0x3ae10c80eb0051 0x138c352846f0561))) (q (q (w 0x3f42a48377048e 0x86c0be8009099a 0x2607582190b1e 0x24da075c2e10c25) (w 0x244e9417d8afe 0x1dea004c2190052 0x2844074029946a 0x1dec51a85148143)) (q (w 0x19f4347896d0612 0x1f1442d82e1065a 0x19f41d886d0848f 0x1e9436c868f1146) (w 0x1e343c8879d0f4e 0x184e095875a8563 0x219c0a181470b5d 0x1ca40e981d50616)))) (q (q (q (w 0xcb417086d91146 0x4400d875a9187 0x235626184bd0ee2 0x236e26184bd1549) (w 0x4400d80170ec9 0x242c7878e91f7 0x7941c38a988b1f 0x1b544e582e10e52)) (q (w 0x3e4272491d866a 0x24ae3f887931243 0x1f9438886dd06d5 0x1f940df89ad0f56) (w 0xea21b5c009099a 0xfa41f58711870e 0x111c1d483e49277 0x24ee49d82c70596))) (q (q (w 0x25761f78c35126d 0xd7c1858c7b0d49 0xcd45c981ed12cf 0x261e07987a492eb) (w 0x133427183ff12e9 0x25d64c380e10b1e 0x22424c3c203088d 0x3fc3c8497592ea)) (q (w 0x1a8a4bac975135b 0xea2351c01b002e 0x26de1f283eb0596 0x25d644880f312e9) (w 0x158c44b856f06d5 0x3fc3ec436b8012 0x1fbc272836b13a3 0xdae4ba8009099a))))) (q (q (q (q (w 0x27660eb81d30615 0x19ac33886170de1 0x28ac18585cd0792 0x164449d81ed1726) (w 0xffc016895d0322 0x13342b5856509c6 0xcec07089d90ac6 0x1b740df84328793)) (q (w 0x16461ff87f48867 0x2e4c515835f09c6 0x13341e4885903da 0xcec07089d90866) (w 0x3fc47143c98ac6 0x1a8434082d28867 0x1fec36e89b706be 0xcec2b188030f5e))) (q (q (w 0xd7c1d683e08cd7 0x6243cb82a30d4a 0x15fc08084cd09c6 0x26cc42c41898af2) (w 0xcec098821b0312 0xf242b784330cd6 0x6264ba836b01c2 0x15bc42d81bf1365)) (q (w 0xdac19d80e10312 0x7541a5418992ea 0x624448434b83ae 0xdae4b3830e8313) (w 0x24ac0048ca10fb5 0xf264488189099a 0xdae44b81ed06d5 0xdac219c0ff0fe1)))) (q (q (q (w 0x38426684e307fe 0x62400487db102e 0x20b20c4c8910792 0x1394079869b01fe) (w 0x1d221b5c189099a 0x6c3aa43c98706 0x1d241f4466b8022 0x26dc1c583830752)) (q (w 0x1ebc47186f18db6 0x38444847978676 0x3841a289d08feb 0x1e541d486d309ca) (w 0x2426687ab0fca 0xea41f143458db6 0x1f1c58587950e92 0x225e19d86db0712))) (q (q (w 0x225c27280ff0f2d 0x158c266856f068a 0xb7a1a2c36b0312 0xb7e09880e101fe) (w 0x1c2638487c70e91 0xfac1f283a70e91 0x13ec3a48a788f2f 0x139244bc7970706)) (q (w 0xdac1a2898b05be 0x1e4a16fc189099a 0x22ac220434581e6 0xb7c1a2889086d7) (w 0x25760f7823c868b 0x1f6c4b3c5611109 0x25d607087b30012 0x26de33e8a8d0da1)))))))) (q (q (q (q (q (q (q (w 0x206444889750865 0xb7c2b781890516 0xb7c3ed83450666 0x2d8418f41898012) (w 0x1ed412e82e706ba 0x39c1ec42df8cfa 0xd1626687910ffa 0x1402219cad90bbd)) (q (w 0x2cfa2efc6f70096 0xbca4bac1ed0c06 0xcac2c749d18cb6 0x255c3c849df865a) (w 0x177c62c49578f4a 0x177e26680e70246 0x1c6a4f3c5ff1785 0x113a509c36106da))) (q (q (w 0x2dc42c74a1f8bbe 0x175a515c89101c2 0x248c4da81f114e2 0x38400487ab0fde) (w 0x2dc44ef82e11122 0x26d6515889101c2 0x29163ce80f90ff5 0x176c2e785ff0f3d)) (q (w 0xbcc248849703b6 0x2f7c1b882ef0c2e 0x255c3c8865b0cae 0x138c1ff8ac91122) (w 0x163c4da84cd0312 0x140409286e885df 0xbbc0738a1f0922 0x1334271802d1592)))) (q (q (q (w 0x1d2177c1891122 0x316438c86fb0556 0x1ff420d86ef0dd6 0x1e4407384171802) (w 0x1a943c88375104e 0x24177846f17be 0x138c0168ad71592 0x26d40c48891099a)) (q (w 0xd1422e42ef8b1e 0xd1626684171802 0xd142808c9708b9 0x112428c895701f2) (w 0x2b242c782ef0896 0x224426684e3005a 0x1a82016c9b50312 0xddc35242ef93a2))) (q (q (w 0x15fc2bc883308de 0x224426684e30262 0x782016c02d0312 0x1fd45b8416382c6) (w 0x26d449f8802868b 0x3012016c4cd005a 0x18e431b872f0aae 0x112633d8b0114fe)) (q (w 0x1122225c2810a29 0x112636c868f0f1a 0xa222ec61f1809 0x1ca2014c68f0cfa) (w 0x1fbc3f286d916ce 0xb8400484cd0f56 0x1b644b3451993be 0x1fd412389d9104f))))) (q (q (q (q (w 0x1462123c51913be 0xb42b1856f068a 0x20ce07989ac8a33 0x119c3ae49579122) (w 0x1dd416186530ca2 0x255c098821b037a 0x15e42bf84cd09c6 0x97c58086270d36)) (q (w 0x1fec36c8a7f0762 0xb433e81890ade 0x26cc28c87af0ac6 0x243ec87fb11b2) (w 0x38428c856f12ae 0xb644880ff1122 0x1464016893f1009 0xa428a402d899a))) (q (q (w 0x22144ec896d0053 0x7b4643418985c2 0x7b4301823c8a33 0xe4c07b85de910b) (w 0x255e2a4802c8bbf 0x6244b3c0e10725 0x1e744ab88590142 0x277c016852b0ac6)) (q (w 0x6262b780090fca 0x7940f5834d0b3d 0xe34014434d8f8a 0xd342a48859190e) (w 0x243f287c50312 0xb842b7802d0ac6 0x29c40ad402993be 0x26b62858b2b0313)))) (q (q (q (w 0x2c6a4dac11b17b5 0x272c1914a1f8762 0x1b7448e49cb83aa 0x4b41048866923b) (w 0x1fb4461858e9493 0x158444f4a518012 0xe4c40b4a598db2 0x228c4e5872894cf)) (q (w 0x29e633e82e10db2 0x3cc53c891d14cd 0xac652889df0562 0x2476048850b02b9) (w 0x1d6a067c131019d 0x33c08181091492 0x255c52882b11186 0x158c2b782e10052))) (q (q (w 0x4fa014c02d0a56 0x177c22742b180d2 0x1cba2efc02d0a22 0x292636883b38766) (w 0x200c528c68f0db2 0x19f42b787fb12ae 0x14ac2b180290f5e 0x4b44684029805a)) (q (w 0x299e600885291a3 0x1e7453cc1231819 0x2a9e014856f151f 0x232238bc34b0e2d) (w 0xefc16d82610736 0x3fc4d582f90786 0x203c564c19706de 0x158c2bf854704a2)))))) (q (q (q (q (q (w 0x86c014802d0a22 0x15bc42c8aa70262 0x9443c94aa792ae 0x48c5204ad58f4a) (w 0x86c5648ad495b3 0x15242a3857f15b2 0xb4288856301fe 0x22ec3bc4ad58052)) (q (w 0x251a579c11b15d3 0xb4c1f48a550596 0x2c6636e83ad0f2e 0x2922596c50b19a9) (w 0x1ecc34786d90cfa 0x15242958563102e 0x2b5455381bf005a 0x86c2bf8ac89493))) (q (q (w 0xbc0be4b2f8262 0x29241b78a4705f2 0x4c410d8511099a 0x151c01480ff15aa) (w 0x9443ed417d805a 0x2c6440b4a498fda 0x1ecc1d94b198fa6 0x1a3c36c825114fe)) (q (w 0x22c4524867d1632 0xbb429585630012 0x15240148ad5154e 0x151c597817d005a) (w 0xa4016851115aa 0xdc06881128053 0x21d44c5885b178a 0x14ac26f880502e6)))) (q (q (q (w 0x2064197886d0fae 0x44c07c8ad88227 0x255c00487ef005a 0x1462089c0290f4e) (w 0x1c2c2f081ff0896 0x9c5f986ed10c6 0x125c08d8125023e 0x139c09d81410922)) (q (w 0x151c07981a90bbe 0x1fbc26682e113be 0x255c43687d70012 0xa441a87a70226) (w 0x3e41c94173805a 0x44c0b9880502fb 0x225a089c0290f4e 0x15bc42d828b037e))) (q (q (w 0x5ce19987d71032 0x22121d9c0291315 0x247408187610412 0xccc47e885b0122) (w 0xecc225c0090fde 0x243f7811314da 0x151c56443b38052 0xecc40288350a22)) (q (w 0x255c436811302e6 0xb401480090fde 0x46c43940298afe 0x44e4168792805b) (w 0x1dbc583813302c9 0x4cc60981128267 0x5ce014853d1216 0xece17688330edd))))) (q (q (q (q (w 0xf8c16382cb05bd 0xb43da42df875a 0x1a3c36d82df0716 0x22cc3c687a5075a) (w 0x133449583b31242 0x14f4176858f0012 0x10ea1d9c02902e6 0x2e447683ff0c06)) (q (w 0x1664257848b149a 0x2f742c684df0a1a 0x69426684fd082e 0x13f4027858f1216) (w 0x5cc1d98873099a 0x46c36a41738052 0x243ec87db10e6 0x5960b288908767))) (q (q (w 0x1b3224bc53d0262 0x151e21484a3094a 0x3842ca81911865 0x12a42c445df9122) (w 0x1ed22c4ca7f12fe 0x125c0b945e18762 0x46c2ef41738052 0xbc53a449790e6)) (q (w 0x59629e81648bbf 0x1fea0dcc1b91295 0x48c3c9470b96e2 0x20b608d86d50f6b) (w 0x20b4442c1230f21 0x24860148873105b 0x2dc408181090eb1 0x46c43386d50412)))) (q (q (q (w 0x219e1d982e110e6 0xfa4165802d0bc1 0x1ebc3fd86dd075a 0x23141d988e30fe2) (w 0x2a8a1d9c8670012 0xecc49048678c3e 0x1e721d9c02902e6 0x75447949218246)) (q (w 0x248443948f383ae 0x255e09187a49257 0x23cc2a485e11146 0x24ac2c788730236) (w 0x5cc0148a2b0a56 0x28ac60987909457 0x1a1428e4a2b8052 0x21cc4ef8884949b))) (q (q (w 0x1ba2515c0291456 0x3f41bb86a508de 0x86c27284e3018e 0x133427e804f0262) (w 0xba43b5446f90e6 0x11be2a4846e94db 0x167c1a6838d060d 0x46c19c87c505c2)) (q (w 0x243f2885910e6 0x40c00b8754869b 0x30442c385850aae 0x167c12388a312da) (w 0x23cc00487ed05c2 0x46c00488d9068a 0x28ac237834d10e6 0x91e01481730766))))))) (q (q (q (q (q (q (w 0x21cc08d87f51239 0x1fec00487d911b2 0xa40b98a2b048e 0x28e43978522848f) (w 0x19f434786d90236 0x243d587ed10e6 0x1fd6104875a868b 0x14ac1a28827019d)) (q (w 0xd34439811b11e6 0x5cc1d9846f048e 0x2451588d90052 0x29643fa8a30819f) (w 0x23cc06781030212 0x23641a288730236 0x91c1a6852b0012 0x5cc1d98a2b08de))) (q (q (w 0x190c44440cf8052 0x10f430085a1097a 0x57c27383ff0882 0x24448e850b01c2) (w 0x92c26684fd082e 0x23643ec87af0bc2 0x200c36c868f0012 0x33c439811b0ff6)) (q (w 0x5cc1d98a2b08de 0xa449540cf8052 0x3fc4e9424782e6 0x139c2ef82f6868b) (w 0x18b429a88c8869b 0x214c0fc84190bba 0x197c16d8bf30646 0x19f4411834d05b2)))) (q (q (q (w 0x46c3e285e104be 0x139c093846d0666 0x13f402780ff09ca 0x21cc00487e5099a) (w 0xa40678173048e 0xece1a280ce848f 0x11be06782ed1065 0x7e410585dd0f3d)) (q (w 0xec439983270c4e 0x197c16c867d0f1a 0x227a2d0c88f0c42 0x139429582f506be) (w 0x1e9436c85a10f4a 0xd1408d858f048e 0x1394295802910e6 0x304c06784cd08de))) (q (q (w 0x3fc06743458052 0x16861748bf288df 0x1b741d682cb07d1 0xb447985e115d2) (w 0x1fb40df87168feb 0x1ac2413c8b10fb6 0x22ac22186210b4e 0x6fc3d985e10d1e)) (q (w 0xb5a221c50b0122 0x110c2a389a70c02 0x137c048891d1752 0x19f40de80091162) (w 0xa9c016868f037e 0x2441381bf102e 0x2445888270fea 0xbb40b980290766))))) (q (q (q (q (w 0x5ce1a28247019e 0x49c1b785df05f1 0x1334273804f0436 0x5c33542478262) (w 0x13f42378246854f 0x5cc0148873099a 0x57a067c0cf068a 0x5ce048850b0666)) (q (w 0x1e9a123c3a704b9 0xb5e06780291826 0x4c4014816510b5 0x1de20b2c0cf05ae) (w 0x21cc08d8345917a 0xa40b2858d037e 0x243f782d70676 0x22420b2c0cf1032))) (q (q (w 0x290c27d43b38a7a 0x18b432944438f2e 0x33c65087ee88df 0x112a2a3c8910012) (w 0xce4016891d0212 0x14f442d80090fde 0x151c067802905ae 0xccc48e885a8897)) (q (w 0x243f780e1015a 0x21cc08d82d70262 0x594067844b100a 0x2d045a440ad8052) (w 0xffc20b85478c06 0x20ba2efc4cd09ce 0x19ae3008bf30cea 0xb5c04880ad0bbd)))) (q (q (q (w 0xa40b284cd09fa 0x2b606780090fde 0x6f43c482c313ad 0x2b442d83450322) (w 0xb5c00487ef0666 0x112c40288730236 0xa6067802902ca 0x2b62b6853b0265)) (q (w 0x2b43f281bf1359 0x1f642c78add0fda 0x1fb2056c0e10012 0x13942958bb313a6) (w 0x163c2858009099a 0x21cc08d8b28819f 0x142c59580cf0ac6 0x2b41d987e5037e))) (q (q (w 0x2b600487d90b1e 0x2b2067c5810051 0x242c787db118a 0x3b43d240ad8052) (w 0x82c5ea40ed8f26 0x59656e88588267 0xb5e0e98adf0fa5 0x2b3c10184471181)) (q (w 0xcd4091878d063a 0x46c438839501c2 0x3b21a2c02910e6 0x33c1a280e11826) (w 0x175427540ed815a 0x13c09381710cc6 0x13f435f849307de 0x151429984e7099a)))))) (q (q (q (q (q (w 0x1334341889110e6 0x2af43d243458052 0x3b41a280ad1826 0xd7412e40ed819e) (w 0x3b45b187928897 0x2d8c3c840ed8052 0x902076c02901da 0x7b43e386030e92)) (q (w 0x1de629e84968bbf 0xd7c08d88c1159d 0x21c45078a23072a 0x1fd45d788588feb) (w 0x91a413c1bf0ef2 0x21d446882478756 0x1de43e2876910b2 0x3840818109068a))) (q (q (w 0x2b401481bf104e 0x33c0768009118a 0x21d603d85de904f 0x8d6187823507c1) (w 0x55c11a835f141d 0x21c443983950236 0x231406788270052 0x8d605680ed0012)) (q (w 0xb843ea86131301 0x7ac0f288c115ba 0x27fc4704613861e 0x184c1c489e90756) (w 0x209c01486bb046a 0x2b40768009118a 0x1f1443a8768846b 0x142c5db46138ef2)))) (q (q (q (w 0x46c26f875b00f6 0x1c26585870890eb 0x184c384887510e5 0x81403d82368c27) (w 0x1f4c3ad874910eb 0xe241c089e9060a 0x40c08483450c26 0x2b4413823501c2)) (q (w 0x33c00480ed118a 0xd1407087f4846b 0x3b446280ad0052 0x24721c0c0cf0012) (w 0x1de440788730236 0x8dc14988e08c27 0x14641828515040a 0x4240a781430eb2))) (q (q (w 0xe0440b86130206 0x2407688c5015a 0x53e11a87b3019e 0x244628779101d) (w 0x16345798872840b 0x2b411a814f040a 0x33c00480ed118a 0x23143bc88e2829f)) (q (w 0xb461942058012 0x33c1028009118a 0x8d60a780ad01da 0x2446287790ff5) (w 0x53c06780ad01da 0x1ebc08d8442860b 0x200c18286df1446 0x81411a80e1068a))))) (q (q (q (q (w 0x2314067814f0fe2 0xa400480ad01da 0x3b62858bd8815b 0x53e0148b210159) (w 0xd7c4d681911311 0x81646c82e10612 0x124c27583730c65 0xe7c0cb86c5077e)) (q (w 0x2244273853508da 0x53c3f2820501c2 0x2b9c43984fd009e 0x13343ee858f019e) (w 0x53e01480ad0012 0x1b02102c3ef126d 0x17fc11e42358c62 0x2dc40a7420d841a))) (q (q (w 0x124c59c84ea829f 0x27241cf86890d8a 0x133427e804f07e2 0xc16236802910e6) (w 0x139a1a2c3951671 0x53c0708891060a 0x53e05684cd019e 0xc1606384e11231)) (q (w 0x175433180cb02e1 0xc14448853309d6 0x2c543d1839d0926 0xfc4573868310e2) (w 0x21cc26684fd009e 0x319a065c029015a 0x5c633f8c011262 0x24743fe8b3b0ff5)))) (q (q (q (w 0x243ec88d90cd6 0x38427e84170236 0x1334014887309ce 0xc160a780ad019e) (w 0xc141c0c8990f21 0xc1601480ad029e 0x138448e84970ff5 0x46c00487d901c2)) (q (w 0x12bc624444390e6 0x142c532843d1896 0x125e33580910fe6 0x11b424b85470ff5) (w 0x1ff420c84431122 0x46c46c80910cd6 0x32c1ff8873082e 0xa405684cd09fa))) (q (q (w 0xc140a780090fb2 0xa40568381019e 0x9a417940ad829e 0x1b0432483bc8197) (w 0xc163188650829f 0xe060eb8bf30f91 0x110e05684cd148d 0x6fc45d809106d5)) (q (w 0x13f420b8a6102e6 0x2426688730236 0xffc06780ad0052 0xa20b9c58d0886) (w 0x21ca1b5c0ad14c2 0x1e7a24bc0cf0f6a 0xe5418e820b0246 0x21ac27584930d8a))))))))) (q (q (q (q (q (q (q (q (w 0xdac29a8497065e 0x21cc08d84fd009e 0xfbc0678029099a 0x5ce0b9844308da) (w 0x214a2a3c8df0cd5 0x105c43589410cd6 0x1334439811b09fa 0x5cc06780ad0052)) (q (w 0x13ec37045d58666 0xa8c47083e907c2 0x1b143298191072a 0xe0424584930b32) (w 0x125c197886b09d6 0x1aec53089210a5a 0x13c08d846d07de 0x2b443984cd09fa))) (q (q (w 0x33c22181730baa 0x1c343a341738052 0x194c5cd86c487c3 0x2242221c48b0926) (w 0x5ce0b980ad01fe 0x1b7c435844309d5 0x11b452985350fda 0x6fc0ad80e109ce)) (q (w 0x142c1b587db1162 0x163c3ee80ad0052 0x133427e804f0236 0x33c004817310e6) (w 0xa626680ad127e 0x133401489410fc9 0xa60048173015a 0x181c34f835f0a31)))) (q (q (q (w 0x2172056c7ff0c1a 0x140420b841b1802 0x18342c086be819f 0x21720b9c0290c12) (w 0x18240fc820b0bba 0x177420f436b8c16 0x110e387873d03fe 0x1e8446180ad10c9)) (q (w 0x32444883930a56 0x15bc42a844308ae 0xc8c409811b0a02 0x1334331836b142a) (w 0x1824122844d0c1a 0x19f400487e90c16 0x277c170817310d2 0x2b62b180290ffe))) (q (q (w 0xdac191811b019d 0x243f484cd015a 0xb840b988690cfa 0x2b601487ff13be) (w 0x21cc08d836b0645 0x33e00480290fd2 0x19f417089df015a 0xa40b988690ffe)) (q (w 0x16aa0b9c0ff015b 0x160425788690db2 0x1824303850b0c9e 0x2b643d042458ac6) (w 0x14ac2b78855048a 0x294c43281731122 0x5ce01484cd015a 0x1afc067867d10d1))))) (q (q (q (q (w 0x198c16c860902e6 0xa430584cd0c1a 0x1e840be8812819f 0x1fa406788dd065e) (w 0x2605680090052 0xa62f689310bd5 0x24c2056c7450b9d 0x2fcc632831d053a)) (q (w 0x5ce10580cf8cd6 0xb844b689810769 0x9160f283b082fb 0x25c2221c01f0de9) (w 0x18a44fa444d83d2 0x28944b8825c88af 0x904148851505c6 0x2443018291847a))) (q (q (w 0x11f431242e383da 0x322223ec5cb0b92 0x23ac14844978dde 0x1fc106429183da) (w 0x14d6140825c841b 0xfda21cc6190871 0x163e4ec8975110e 0x175631b867b1601)) (q (w 0x5a2aec51f0ab9 0x155c351460b8846 0xab418246138a9e 0x192620b84fc8c67) (w 0x126c21446638882 0x173a335c441088a 0x1b0630181ef081a 0x1b860f7840d0e8a)))) (q (q (q (w 0x2d0a017c02f122d 0x242a387c1ef081a 0x27ac1fc473d8ade 0x1de62ff8b768e8b) (w 0x164a370c0890dc1 0xf3c60f47a3950a 0x2e5c55747b58e92 0x209e3778aae8feb)) (q (w 0xc8a250c4a10b25 0x106463948878256 0xf3c62f48898836 0x278c44043cf91a2) (w 0x289a448cbd505ce 0xe7c59c48a38c06 0x1c3e301870e9157 0xb7a45dc02505f1))) (q (q (w 0x1cba16fc32f0d1e 0x29fc224816d0a9e 0x1a320b6c78d0d1e 0x46c43544498526) (w 0x1e541d4472f89fe 0x1b3c2548a7e917b 0x312c44448c18d1e 0x181435a48c3924a)) (q (w 0x23760f882468c0b 0x10fa46fc1df1041 0x12c4570490b897e 0x248634886b49233) (w 0x91a495c27503ed 0x24de1f283eb1796 0x13ec1238a2d039d 0x24de2dd89370716)))))) (q (q (q (q (q (w 0xe942e5493f8bfa 0x7d42e543a58b8e 0x17ec3c74975881a 0x277e10c88b2935b) (w 0xf8a4f1c009135a 0x27d60b88247058e 0x2f524ffc6bb0f1a 0x81c47c824705d2)) (q (w 0x278c4ff83830e92 0x1e342f985bb089a 0x278e004879f135a 0x13ec28f845d117d) (w 0x234c46086390056 0x19ec3ca83a914fe 0x1e343cf89e30f4e 0x2e43a0402b8d36))) (q (q (w 0x2e626684e50942 0x14b427584930c09 0x13c05c852b0a72 0x13342b6892510e6) (w 0x1f940df89368753 0xcc42fd87ab08bb 0xac2f9821b0752 0x329c2e543a98012)) (q (w 0x181647684a187fe 0x16ec1d4835f01fe 0x1e5a1d4c0090be6 0xcec2f9809111d6) (w 0x52c0f78a688e83 0x23ac3a0817316ee 0xcec35d85f30122 0x1d060df87968297)))) (q (q (q (w 0x24015814b0751 0x23ac3a4823e8f2b 0x278e10387978122 0xcec3ca838b0706) (w 0xac00485f30752 0x1e562fd87e68753 0x25060df894110a5 0x1f243ca833b112e)) (q (w 0xac00484cd0752 0x27fe2fd87ee8753 0xe92507c5fb0f55 0x5c00d801107ee) (w 0x22f453f88c10a3e 0x226c45f8481141e 0x17cc2dd89ff0cf6 0x13ec31c88d29447))) (q (q (w 0x27fc50788d3917a 0x147c2c44a239446 0x19ec45e889b14fe 0xcec3a0885a944b) (w 0x1bc40df8a248e83 0x1eb43a08a258676 0x23ae04888ea8e83 0x8fa513c6390bd5)) (q (w 0xe0c3a482070122 0x23ac3a08a2b8716 0xbb42f98a230676 0xcec4a086f08e83) (w 0x218c3e485fb0fce 0x133401583a90e82 0x17ec3ec402b8012 0xcdc5d689368753))))) (q (q (q (q (w 0x1d062f9853d0ada 0xcdc3a085fb08b9 0xea419b8b0b0be6 0x11760158009135a) (w 0x2422e83890751 0xb1c0b8445d8056 0x113419d89f48e83 0x1aec2f987910b76)) (q (w 0x1d241038238926f 0x16ec3e381ed089a 0x17cc49b88b71283 0xcec47548b78432) (w 0xac45b49378f1a 0x242f9845d126e 0x1e4419d8796916f 0xe2c1c18389040e))) (q (q (w 0x242f9845d116e 0xb8c3f3445d8056 0x1f243fe83370bf6 0xac004845d0f3e) (w 0x23040df8c0288bb 0x19ec450847114fe 0xcdc58589ff117a 0x1e5451183891446)) (q (w 0x2504512880488e3 0x1ff23cbc33b0be6 0x1e5a171c33b05c6 0x24dc19d82e31456) (w 0xac22e811308e2 0xae00485f30d36 0xb8e123812b0805 0x31c07e804f0789)))) (q (q (q (w 0x139449288730b26 0x1f9429e856d099a 0x1b6c4ff86df0bf6 0x3f601580090436) (w 0x36447c43c593be 0x5cc123831f0f6a 0x279a22ec67f0416 0x1172238c40d03de)) (q (w 0x113436d8937078a 0x2401585f30b76 0xb8c3b443c581fa 0x11c43d6833b079e) (w 0x17cc2dd844d0dbe 0x1fec29e8b7a85c7 0xcec4a086df05c6 0x3f449b802b078a))) (q (q (w 0x1ff2171c0090be6 0xcec04885df0f5a 0x17cc49b879f10a6 0x1b7c00480fd05c6) (w 0x52c434402b8056 0x1f342fd87e9144a 0xac004885d0f42 0x21a42b68ae481fb)) (q (w 0x3f436f86db10aa 0xcec4f140fd8056 0xb8e2fd87e88297 0x3f41c583830296) (w 0x242f9885d0f42 0xa54321402b8056 0xa562fa800881fb 0x26404b402b8056))))))) (q (q (q (q (q (q (w 0x10842f7409782fe 0x225c54888e08133 0x14b440a86be878b 0x139432d89250802) (w 0x2f74476834d14ea 0x288c3ca43cf899a 0x10862fd80088803 0x49408f801f0dd1)) (q (w 0x139443983a508da 0x3e42dd88ed07fe 0x13343ee87d90f2a 0x1ba222ec0090be6) (w 0x49408f88ed0e76 0x7441238b568dd3 0xca456e82e112ea 0x17cc3ca85bb0cfe))) (q (q (w 0x17cc4a088628e77 0x335c2e54797866a 0x74c00485f301e6 0x29243f7481583b2) (w 0x304c2b184210d36 0xf8a45bc02b16c6 0xb7c19788630e82 0xeac0b888628e83)) (q (w 0x4c42fa874105be 0x22dc0158b630012 0x1d0412887d68e83 0xac5b18c130ac6) (w 0x1e5e2fa87968e83 0x1f9c47685bb0941 0x242f987d90bea 0xcbc12383c48943)))) (q (q (q (w 0xd7c27d84a1078b 0x12861c480f30716 0x1eac2fa81710f91 0x2435d84a104a6) (w 0x17d420042538842 0xe2c00484fb078a 0x1d04129838901e6 0xcbc50a43c58056)) (q (w 0x7543eb87ab0803 0x1d0412983c503ae 0x1172129c02b0842 0x243f285f50ada) (w 0xba418f43c58842 0x82c1d5842507f2 0x11c40b88c010cfe 0x11762fa832f0ffa))) (q (q (w 0xf3c53344a181f2 0xd3432d86bf0ba6 0x2b94092811f082e 0x24266887309fa) (w 0x5cc429434d97ba 0x1cc419785f50236 0xd342b6857710aa 0x2f7447684e508da)) (q (w 0x128422e8009099a 0xac40a83c50012 0xd3612986db0dbe 0x14643d585f50e75) (w 0xf16004834d0842 0xcbc0b9811b0f09 0x1e5c431880501f2 0x1f5c43488350bea))))) (q (q (q (q (w 0x1b6c004802b13fe 0xe241e2402b84a6 0x237a015c02b069a 0x81c51342538502) (w 0x24a2103c67b04ba 0x136c551834d880e 0xda175c2eb0cf2 0xc9a01bc66d089a)) (q (w 0xa743ac82e9136a 0x5c433f8417084a 0x1aec4d38c011932 0x1f6c2fa881108e2) (w 0x1d621e2c0090bf6 0x228c5c1820705d6 0xf1440c868f0cf6 0x20442dd8471089a))) (q (q (w 0x1ecc2fd85f50fb6 0xae01580090be6 0x25fa175c6811391 0x28c24c43c58c86) (w 0xf3e258875c8147 0x802203c06b027d 0x23041e2445d993a 0x12661a8838e878b)) (q (w 0x1286347889f18aa 0x1b1226dc8c11289 0xab45094577873e 0x1cee31c81ce8e63) (w 0xbca3a0c62b132d 0xbc4159479783ba 0x37429384dc8567 0xb9c499835d01bb)))) (q (q (q (w 0x149e1708a6a85e3 0x234240ac2e11919 0xccc5ca48b78666 0x23e61998c5e91a3) (w 0x2cb2308c5fb0c21 0xfcc2684929837a 0x25062698c4e89a3 0x1dea4a2c5f5147d)) (q (w 0x86c613477b8cfa 0xf2e1f883ca932f 0x272a396c3f10e59 0xcd42ef49a783ae) (w 0x24ee19a893a8bbf 0x225a384c3350e11 0x18040a54897865e 0x13ae1f884ea8297))) (q (q (w 0x1ed2420c3291081 0x181c21c43dd87ba 0x1ed61f888888873 0x25ea304c6090e81) (w 0x1b6c16f47418ce2 0x5b633d816c85bf 0x334238ac3f10e29 0x271c1594889891a)) (q (w 0x1cb6025872c8567 0x1c5a384c3890e11 0xdf464547178662 0x5b636c816c92f7) (w 0x22aa4e5c1d50a29 0x9ac32848ab8b02 0x14540f2895e93bf 0x1034412815e93c7)))))) (q (q (q (q (q (w 0x19b44b885cd086e 0x91c24a86210d66 0xcc41f583e5074e 0x199c33a8a06874f) (w 0x209650b86c4886f 0x1cea4b8c4710a8d 0x16ec178825d0bfa 0x3fc3fe49f58762)) (q (w 0xae4156871c940f 0x1f942fc8852942f 0x1cec28a89f49447 0x7444ff868f141e) (w 0x17cc2fa87950b76 0x28962fd87e493eb 0xcf44d6889913e9 0x2401583b709be))) (q (q (w 0x13343a58924944f 0x14e429684ea8e97 0x133427f804f0172 0x13342b689250e96) (w 0x153c2508a7e8173 0x1b642fd82a70b0a 0xedc5c187ad144a 0x17cc2dd834d0056)) (q (w 0xea42fa87950cfe 0x2b9405c44a18012 0xdbc30240b98ada 0xea400485f301fe) (w 0x16ec513802b065a 0x181600485f50f2a 0x1d2e33386750641 0xa7420b89b50805)))) (q (q (q (w 0x19fc10881cf0bda 0x1eb62dd80090be6 0xe7c2c0882509f9 0x26d6266867f104b) (w 0x16ec25089ff0be6 0x2401585f50f2a 0x289e21283f88943 0x2426f89f50941)) (q (w 0x1e542dd89b48943 0x128400485f30bea 0xccc2f044a18056 0xc9c1ca86c4936b) (w 0x17b42f786750c4e 0x249427f84170236 0x1cf24fac56d0cfe 0x174c27e4a2b8a56))) (q (q (w 0x145454d825c8ba7 0x28c633686b4945b 0x23b45ed83ff0e99 0x81a3a6c0090be6) (w 0x2f54523c67505ce 0x5c252cc20b0762 0x13344844a67853a 0x29a62508c01082e)) (q (w 0x242fa80b910c5 0x1e140db86e88173 0x11b41f7885d0f3e 0x17d447684cd09ca) (w 0x1ba6015800914d2 0x1ba442a87cf0f39 0x24221f7c8ed07de 0x3e43cf46e9882e))))) (q (q (q (q (w 0x29142fa8a690ffa 0x1ff21f7c00907de 0xe0452c47858bea 0x1eb45ed81710236) (w 0x105c2e880090be6 0x17cc2dd844d1802 0x5c625083330012 0x1d2c120839518d5)) (q (w 0x30cc22681e90322 0x2440e683330bc2 0x86c1d980e10172 0xccc2f988eb0262) (w 0xfbc0b887850942 0x214a05cc02b0012 0x5c405c81cd8bea 0xc9a05cc00907de))) (q (q (w 0xd7c16c889f14ce 0x279c0ed82f905ee 0x23b427283ff0a56 0x82c33f8c99099a) (w 0x300420b8bdb0236 0x20943d343818942 0x17cc1c080f902da 0x19fc2dd80b90012)) (q (w 0xac0b884fd0ac6 0x13342508c01082e 0x5c420b8bdb110a 0xaa0b6c4a11802) (w 0x2ea448e402b8726 0x1d3425e811b0852 0x142c04884450882 0x17d4015879f0666)))) (q (q (q (w 0x17cc26f88ed07fe 0x240b680b90942 0xac2fa8a068057 0xc7a015c00902da) (w 0x1abc51682030636 0x173c5a181d90d56 0xcac17081ed0b96 0x25cc05cc519071a)) (q (w 0xac25085f3099a 0x12840158ca10012 0x5b608f813a8057 0x1d0c60d851309f9) (w 0x12410041718e7e 0xe9401e8b308403 0x17f420489030a0a 0x1564153431b8b76))) (q (q (w 0xeb446043818aa2 0x15b412887a68767 0x234c44d43ef8ac6 0x144e01e84f88943) (w 0x1a361f382c90d19 0x1aae3478837111d 0xfcc26986f71509 0x166425883cb124a)) (q (w 0x13ea39fc56d15ca 0x67c4c2425384a6 0x1eb61b08afc8e9b 0x1f3e0eb81d50645) (w 0xc9a412c1cb0b31 0x124c1e5483785b2 0x1e3c15f89d6910b 0x24263c981a50f26)))))))) (q (q (q (q (q (q (w 0x134c43b84930465 0x316c27f8503116a 0x1e42119c56d15ce 0x84441b44939212) (w 0xe2c27d82f5048e 0x183a41bc67f06be 0x1cfa307c6170c8e 0x7c33082dd02ea)) (q (w 0x17f448283a505ee 0x1e9c4d685bb0812 0x1e642ca852b0942 0x17443c7849307de) (w 0x124e3c8878d0056 0xecc2a885591809 0x1d340cc84928c8f 0x1d3618d880e8927))) (q (q (w 0x1cc61df87310781 0x202a11ac39d0469 0x14145a349058726 0x241601589049213) (w 0x223428084910795 0x1d324b9c66105ba 0x1d3624989050726 0x24162a7855716f9)) (q (w 0x189c2f4842d07e9 0x17242e586170ca2 0x87c10e85bb0bfa 0x1df417b84c703b6) (w 0x4f4038806f12e6 0x1b7c4c281910246 0x1fdc3f0883b026a 0x87633f802b0ba2)))) (q (q (q (w 0x87e2dd85fd1205 0xfd630f840f0b99 0xbdc503c1db043d 0x174409e806f12e6) (w 0x1f943fd8123026a 0xc6c249874d043a 0x8763a68493043a 0xfae1f2844907d5)) (q (w 0x8743cc831b0f39 0x8ea10ec02b0926 0xa4c12e44499756 0x1acc13c82388927) (w 0xc7433883cd048e 0x225c105832f17e6 0x30c45fe83be8e9b 0x14ac5a949738352))) (q (q (w 0xdbc5fc8972948b 0x16ec0f7898c92e7 0x17bc44083da94d3 0x21dc35f83950c4e) (w 0x19fc2b689f50cb2 0x76c252844887b7 0x19d444082f7105e 0xfe2224c20b05b2)) (q (w 0x11244178a1d0112 0x19fc0eb867505d2 0xff41fc882e8893 0x20be5338c988bdf) (w 0x27d61c98a790fe1 0x299e1b183730e35 0xde61b383790e35 0x4ec08d88370e99))))) (q (q (q (q (w 0x26123a6c8970322 0x20de36f88970322 0x19c2248a010279 0x1d3436d83dd047e) (w 0xf76197820b0cfe 0xcbc4d388d305bd 0xf6c40244498cfe 0x20dc10583dd0ff6)) (q (w 0x2f540308a6c87bb 0x11345348247063a 0xcbc10585bb1802 0x17fc22483dc889b) (w 0x19fc4fa832f134e 0x13642f743dd843a 0x10943008a69133e 0x1e642aa878d1802))) (q (q (w 0x112610e83dd0056 0xf6e10585ff07b5 0x1d9a3a6c2db05e9 0x16ec53488a3134a) (w 0x1a3c41bc6010cfe 0xac3cc83db0f4e 0xf7410e84490f3a 0x17c433a8bd4843b)) (q (w 0x21dc20b8627072a 0x19fc27f8503116a 0x189c4fe84fc87b7 0x4421eec6c510ee) (w 0x15544cf84f909b2 0x2df2224c4090a0a 0x9841e149a78982 0xf0a4fac36d05f2)))) (q (q (q (w 0x19bc4cf49fd8586 0x3845af4a018aaa 0x29b62aa821d14d7 0xfda53ac11b07b5) (w 0x103c23180170036 0x6dc1df4a91882a 0xfc41f984fc9537 0xfce235865087e3)) (q (w 0x30b2553c04b0795 0x3c410e4ac98996 0x2b2656484fe959f 0x140c45a806b1109) (w 0x4942034885827e 0x2b3c44c87f0880f 0x1fdc300844c95ab 0x1fda226c7af0056))) (q (q (w 0x1cfa574c02b0636 0x15bc0d58885024a 0x11343ec8ae90ff6 0x8742e880e301de) (w 0x8a2226cacf15aa 0xa3c4de4ad59646 0x283620b8a0c937b 0x2a9a574c0e11859)) (q (w 0x2a9e27f85010ad6 0x166462d804b1231 0x15bc43d8941027e 0x30b248cc123033e) (w 0x18045c286a309ae 0x187c62b85c695e7 0x2bce3008af3080a 0x29aa57ec6730699)))))) (q (q (q (q (q (w 0x87401587f70aaa 0x271c48c4a6b959e 0x1ffc3ec83a9057e 0x12843f88af30fe6) (w 0x1ebc3fb821d01c2 0x1fec22688050056 0x1fec5228acf14d6 0xe3a226cacf14d6)) (q (w 0x134c27f4a6b86a6 0x11345368798959f 0x11343ce8a6d8056 0x14ac0948ac895e7) (w 0x3a40cc85950e7e 0x87407085d101f6 0x15b43c8802b0f32 0x11343d38af3089a))) (q (q (w 0xac41b87988e7f 0x15ac20f48378d1e 0x31c39b84ff0a02 0x1cc4cb86fb09aa) (w 0x271c11182290092 0x1282039c22d057e 0x19ec3c686db0c8e 0x26b45038072818f)) (q (w 0x8742e888370f1e 0x1e4c536879d0d1e 0xac3cc873f018e 0x15044644073889a) (w 0x46c61088fc818f 0xccc17a82d917e6 0x237c32d8234883f 0x11420f87e505ea)))) (q (q (q (w 0x215442d876906de 0x5ca11ac1310436 0x30da226c31b0666 0x128610a8327072a) (w 0x8d41b7841f0635 0x1cc07081050216 0x107e08d8c20846b 0x1dca323ca610ec1)) (q (w 0x275c39bc2bf0586 0x168241bc191037a 0x1d822d0c3330256 0x46c0968c931842) (w 0x19fc250864694db 0x324c1b784d90cee 0x13642aa807314da 0x12b403244a1949e))) (q (q (w 0x229411a84a080cb 0x216a11ac0730056 0x24e211ac23514c2 0x158c52187cf09f6) (w 0x6fc5d986df0662 0x17c2250c7610eb2 0x117a032c42700ca 0x30bc1ed858b03aa)) (q (w 0x23f45d986df0b02 0x5140a1812d0fbe 0x113403941458236 0x414085814507b7) (w 0x1cc2838555046a 0x10140328016828b 0x19633f821500fa 0x19fc0328c930941))))) (q (q (q (q (w 0x13643398b310aaa 0x1962838a4f09ae 0x158c5d985811031 0x132c032811b09fe) (w 0x15542838145149e 0xf72032c23500e6 0xc7433a83950b02 0x1da20a2c67f0646)) (q (w 0x1e021eec1050216 0x6ec03382270582 0xf7445287b102ba 0x82c10a87e5144a) (w 0x516198814503f2 0x13fc26588a51125 0x4ac1ee87690b02 0x203c0a2811b025a))) (q (q (w 0xac11a806510b6 0xf6c3fd406580e6 0x42c5af414580ca 0x1fec2aa814514e6) (w 0xfaa032c07300ca 0xfdc5f641458dbe 0x6c11ac46307f6 0x91c20143db8022)) (q (w 0x55c042875687d7 0xb6417a80e10faa 0x55e19985a117e6 0x55c3f082bf12f9) (w 0x21143fb841f06de 0x55e015807300ca 0x1b7c3de8331127d 0x202c01580731076)))) (w 0x55e015806502ae 0x1cc0ab8a6111c9 0xac03288450fee 0x2af))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,6980034645),(6,116560313385109),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(20,76775866388575340004229286),(21,16979255381),(22,83019436843093),(23,3136216737647807332357),(24,62871669684270893737582734),(27,76473819401086577457512598),(38,9335052399378812108852),(44,69825498456105),(45,468430992672546863),(50,76776124638478873618284631),(57,1139537711398584407),(65,8560068465856640852101),(74,65289853400911829846261893),(75,2150163222530794297853257200074769),(76,1071984270166843558),(80,67707963033333395198836788),(81,4058707078566841466897),(86,76170886807767536089759877),(90,1134991228871409788),(92,1139538262228377769),(99,2150175606465544500002193808932908),(101,490925348289396781),(102,414377896640176147),(103,9371986422124787318934),(110,14228807835),(117,103366240968852),(118,1013411081966788743),(126,131407076245681),(137,5608377720134768689176),(138,99517144965267),(140,9445881510650816430255),(153,1040435979876712617),(154,391835709247488007),(162,626465670073192432516761665696),(165,8523265059048020844697),(167,4686022493804511608892),(171,9372085527155850346583),(177,2804215871770080878596),(178,8265010639265697071200),(182,391830761445163027),(184,551275048751903001356574278560723528859654),(185,1144041311294529686),(186,3837314625581896466439),(190,9372053976120003051668),(195,427877702889340951),(196,534845713757813220527819489320),(198,554003234286264358),(199,8707881124070914588813),(205,98531291680769657035685929),(214,69827377856572),(218,65289853400915678338285701),(220,53332622712849),(228,184665178586120209),(229,4685909891720273322016),(230,126458870440032),(231,130857454854319),(232,1139538264241643693),(239,29140078370836),(240,1315075283132653572),(241,1315079681447600132),(251,810742502202318980),(255,1324083581899038726),(256,1324114368627269641),(258,3911115110478942609412),(259,631419546256495266526410383522),(262,1040432680335081607),(267,572014334193680422),(269,548888),(270,9335092931777203462164),(271,15503892644),(272,69825968529475),(278,9335178458384990478353),(279,972894631460651144),(281,2576128492271751800856474963673110),(282,42041399448665933088354105327849881732),(290,9408699764637844152482),(291,106115691282594),(292,1769972931565568044),(296,140204712902849),(297,344397826783164575822232540651896745132038),(299,2251609936497483573855380341899308),(301,129755728085129),(302,102266259734690),(307,572014334193483814),(325,1157564200911634496),(326,135252682408099),(328,9335097437577800917128),(330,6912925781),(331,633895424932924320242417828000),(332,129757941899301),(339,981897982156013608),(341,4362461201),(344,144128933447737351),(345,144297005627674729323421617137594868604946),(347,292766964148019217),(350,1153061705090981983),(359,869296994543485073),(360,3837138962656239230993),(361,1153061709118423233),(363,106115020120188),(367,77078355922232000438878360),(369,11275165801),(373,137997232824385),(375,563000534983155748),(376,75566387139606454002483387),(386,572016533283668015),(396,572025879535558743),(397,9335092956520309489832),(398,104465954029718),(402,123160269316302),(417,8264880003536931782708),(418,105011884122206),(421,140200685887641),(422,139103792021709),(428,1108009767241474203),(437,92919940604008),(444,1819512527668027438),(448,9335047913926496157736),(457,47833118089236),(460,14905541226988472623148),(466,76473118397796776538341508),(467,633901772642068063979226529945),(468,98967321649204),(472,140200551743650),(473,9445881522749001294017),(474,76775866208405513366061204),(476,68725987065881),(477,539804728798110070748749037703),(482,77380661434359820144066734),(484,9334921799940844101794),(485,3763487110841554223108),(487,307042076550432525621431648300),(492,1012666085185398941849200246788),(493,626465669999509052758725066886),(494,8265100695865148883040),(495,7969822193993922060423),(496,10884056434532395089986),(501,8523265057948509159574),(502,14227628085),(503,76471679218438223237406744),(504,6308945987),(505,495453139051847728),(506,1139534964834541732),(507,887298196832829572),(508,896305396087570564),(509,950348591616016516),(510,124804368744580),(512,1148524019798319270),(515,391835709717291015),(526,129757540425892),(528,5839167529),(532,126457663250566),(535,4362567721),(536,5839020054),(537,88859885128367218314510359),(538,1135034664614461636),(539,9445755388969925075104),(540,37782953658532082238308398),(545,1824030971037630470),(547,869298644079460514),(548,9335065928323260678276),(549,619027450555899340452879679642),(551,15053020595190753755202),(553,923326993851793540),(555,572024779621326918),(556,932334193106534532),(558,30830043577577798159613956),(559,986377388634980484),(560,572025877991931983),(561,119860593524899),(567,468430991464464431),(568,15503532165),(573,972894631594926228),(574,1135034664614199460),(585,860289795288826018),(586,105015844151461),(587,2150175607069896720337864199553028),(588,864796144500637868),(616,32039670540121858879045636),(621,42540468506038256227227899320390058008),(622,119860996235410),(629,32040297760945562395926534),(637,1139516821281816738),(649,8117540287062857785477),(650,1139514621721690274),(651,52232909922324),(652,12617949353),(653,589329282504707858800415850583),(656,1144052860663341242),(657,1107989974287294614),(659,117110136447109),(666,102266125434927),(675,8523224517304854429828),(686,1008928926910283980),(688,77380661434328480975593634),(691,68726724976693),(696,68723839320089),(697,53331683303456),(699,69826371108929),(708,77380661434359819741642942),(711,6789217063576334811268),(712,8338666980381257408572),(719,9408668239440653861014),(720,127004935659667),(728,9445746397716004733073),(732,633883637795502616463772221585),(734,46731391868950),(737,74357424264358696855126184),(745,4095650118955552137298),(746,9408979015306290381007),(747,9408668237791386419350),(751,869294245227544712),(752,9408668234492650209430),(754,633902376256405123706014400657),(755,131404995559591),(759,70126220694607953212260484),(770,1139512421825306709),(772,33551491928950896100589612),(773,119860459266183),(775,76472675504764283752530001),(776,7181180969),(777,9335065932723052249140),(778,342311506039324676),(782,1639378441399271468),(786,138554371571884),(793,572016533283807279),(794,140204713033921),(799,139654017630414),(800,139654017630382),(801,131407076245678),(802,139654017433774),(804,109407715909714),(817,70125667413868634723508306),(821,8560325196875937415302),(838,5192923322692747408753945948192913),(844,1144052860663316666),(849,981897982156111924),(853,1153061709319733421),(864,15839076485),(867,8275485590897981956027835883208736),(873,1153061708313116862),(874,140200686035094),(880,138549807710341),(884,109407917236306),(885,1751936540138848260),(886,1769950938648330244),(887,1787965337157812228),(888,77078355922229801415622816),(889,1751958533056086060),(890,1823994134176776196),(891,1842008532686258180),(892,7748447747163028619411),(895,3252489),(897,3252517),(898,1148541615004549255),(899,1148524018992881814),(900,9335065917328211648672),(901,1008899235196436532),(902,3252519),(903,16577273989),(904,9408708777335999340706),(905,3350823),(906,17614360255194815450199064448174727207),(907,1148557006153711769),(908,1783483730447679532),(909,1819512527466643500),(910,1842030525603495980),(913,3350833),(914,14352044320389790793794),(915,14499618272979467206722),(916,77380661294714143345311906),(917,9335065917328412917905),(918,342312608973602825),(919,55615273643698656666902610),(920,14905446628856108064800),(921,9445881522748464136354),(922,292763115857453076),(923,92368640942129),(925,140203303690415),(926,53332488675393),(927,9372085527155850805335),(928,1130504671607119966),(929,14942340130748496445506),(930,74356280539201229489848452),(931,14610298737421724516418),(932,869296994543542434),(933,124807321944214),(934,32989308690452),(938,756685010740740136),(939,954843394345042004),(940,864771401797632064),(941,1134987379439861884),(942,37480722203628425615786028),(944,1143994578694602878),(945,80273342496854),(946,1035908187637710950),(947,684627416702812184),(948,1008886589873487968),(949,810728206269186100),(951,563003285574426644),(952,123709689569415),(956,1040432680335081608),(957,9408965508355497230498),(962,126455917649972),(965,77378373745326615895941265),(970,126455112343654),(971,270245118056177705),(977,123314344747336649321168962),(980,118761551470739),(982,122105418783588687511167017),(984,7969862722541807911060),(986,262474421489161483201370275844),(988,16912310364),(989,138554371711148),(991,815235655193903188),(993,14295441555),(995,106115422920873),(997,572010485164728352),(999,135252279582870),(1000,68726725271643),(1013,105561505751093),(1018,32038932580268223836233732),(1024,1315111018065862660),(1028,65289853454939626171441202),(1034,12147957893),(1038,2150098844208105591415719610859524),(1040,2150098844208105591415721020260358),(1042,4685909895568966672416),(1043,262463238002884740209226858500),(1044,1044962122311188646),(1046,9408524072568282841111),(1047,139653480439977),(1049,98966247743509),(1051,8301791526427650695221),(1056,77380661330747888367894688),(1062,1148517421923115158),(1067,9297848144166145523836),(1071,1148522370530853014),(1075,9335119974269313351744),(1077,6789077428895189098590),(1079,463924093772251215),(1080,69827377741886),(1081,51682885672982),(1082,55617081744409742328144007),(1083,69825297276990),(1084,77077323026176458423279776),(1085,53332152991769),(1086,382838957635182617),(1087,7121289988699581522068),(1088,1071984270166614182),(1089,69827176489022),(1090,21103563471624134987736432544797835268),(1091,9076626844464211763347),(1092,69824827498575),(1093,1153061708313116883),(1094,51682885394454),(1095,1153061709319864540),(1096,631419546256333135840313393314),(1098,32988906012697),(1099,9445872482559229968544),(1100,69824827367449),(1101,1148557007965921468),(1102,8302025742199402438809),(1103,1148557008301686972),(1104,1148557007965921461),(1105,140203236073607),(1106,119307280056404),(1107,60480052396080),(1108,119307280056406),(1109,69825901289537),(1110,977386682524008512),(1111,129757540286633),(1112,101715093749800),(1113,101709120864280),(1114,572017632124526614),(1115,104464947290247),(1116,1013428677710069965),(1117,270245116042616837),(1118,1148557006153965730),(1119,1153061709319864508),(1120,9445881522749001294014),(1121,172881721430969244987477809657993226240004),(1122,833250047998459944),(1123,9371635122109512581172),(1124,262470492037476332793191841836),(1125,959370087072440467),(1126,9445872513898734166197),(1127,1148522370933604502),(1128,1044928033289609351),(1129,9408979015304142626978),(1130,1135030815786934396),(1131,9445746397715535364256),(1132,101715093651496),(1133,1144038015041675390),(1134,869299743591014562),(1135,262463237818372264576912883718),(1136,855785096015585430),(1137,6641553030194527731764),(1138,7822144650911939199040),(1139,1013398437112758336),(1140,725163659089330240),(1141,1044936279962443929),(1142,47834460618772),(1143,69825498669118),(1144,116010826121366),(1145,140200081907862),(1146,46733808001044),(1147,1148557008301629628),(1148,1044931881915850887),(1149,1035947774888738918),(1150,1143998428126150782),(1151,118761551708308),(1152,1044959372391325892),(1153,127558517170340),(1154,9335065932723455115348),(1155,35738154770464),(1156,9445746396616023343249),(1157,8560221604188903317640),(1158,743151116342337574),(1159,8707908162161353261224),(1160,69823350833184),(1161,9298028307393566195836),(1162,9445881522749001547998),(1163,382843355748802580),(1164,32040113279987425925570564),(1165,35738154827823),(1166,8301863588419735830676),(1167,76171071437359852419358856),(1168,1153060607593504956),(1169,101167217803412),(1170,572010484829143110),(1171,69825498578969),(1172,1013431976714248337),(1173,851279296895164548),(1174,869295895300423853),(1175,105011884302423),(1176,139654017376430),(1177,1126026915603955899),(1178,7121298997546894991409),(1179,1044941227764768792),(1180,5192923322692747399744547535708254),(1181,77380661164108104280064160),(1182,69827377856604),(1183,77380587548275193358336160),(1184,6107619353),(1185,69827377725500),(1186,69826236964912),(1187,1148555905367113890),(1188,68727664549933),(1189,53332622442513),(1190,114905475416096),(1191,127556503052325),(1192,9445602263833815408807),(1193,414377898519330836),(1194,69825498677280),(1195,1134990677303287831),(1196,83015275585556),(1197,563017029805252677),(1198,8560118005452541853829),(1199,103366442524836),(1200,67623992074260),(1201,4612100396326712680473),(1202,563009333223923732),(1203,81919455272985),(1204,68725651431484),(1205,563000536661000252),(1206,828761849185280148),(1207,382835108740366361),(1208,1040432680335065238),(1209,9076545717540927774740),(1210,127558516908165),(1211,8523595835),(1212,9076843046387410583687),(1213,8389304373),(1214,69823350931504),(1215,9445881522749001547966),(1216,9076667380160198443158),(1217,103908211294240),(1218,47830903496724),(1219,7121294492298605027490),(1220,69823350931488),(1221,17046446175),(1222,1044959372659425413),(1223,238708374114467845),(1224,53332153073696),(1225,68725651243059),(1226,563000534983155732),(1227,885524789128048197636),(1228,1107989974286229527),(1229,990910679572709509),(1230,13745237663752),(1231,123709823819986),(1232,427877702754893847),(1233,1144006670839177256),(1234,1126035161941188755),(1235,68010121088617062100770900),(1236,62870046267194771252543621),(1237,46733606690866),(1238,92369178140696),(1239,6510329948),(1240,68727664451629),(1241,8301863588420205617300),(1242,9408614189647384486038),(1243,9445881521098122952768),(1244,123315045764145496331927584),(1245,127558517104804),(1246,1067410290519703599),(1247,35735805804552),(1248,8560262142083107954821),(1249,35738154827801),(1250,68723839205401),(1251,468400752277233669),(1252,69827176357953),(1253,1139514621721690279),(1254,495453140528291910),(1255,4058752127208035762198),(1256,67623992074276),(1257,68725315903508),(1258,68725315903513),(1259,35737685065760),(1260,101167217795220),(1261,69827176489054),(1262,68725181661204),(1263,495453137709432877),(1264,10201784453),(1265,76471347307691622092054690),(1266,633897540553135672388972970128),(1267,127006747730084),(1268,869298644079460476),(1269,1107994922089595015),(1270,6510329941),(1271,69521019982594984262156422),(1272,15089914069593136472110),(1273,65288783476258500376731781),(1274,292763115857379348),(1275,9445746396616225038496),(1276,9445872500154570481824),(1277,76473265944736015861588117),(1278,35738154696721),(1279,139649252049001),(1280,139105067081941),(1281,1135008823070654488),(1282,972894630654935133),(1283,15503892517),(1284,8523849825),(1285,1040435979876712623),(1286,116011832107030),(1287,11275624553),(1288,626473226044032464684051505287),(1289,14905446628856040955950),(1290,1148524020201046182),(1291,1842030526073356337),(1292,124257968619629),(1293,69827377684542),(1294,9076843046387410083975),(1295,631423775762653795970396266658),(1296,7969952822025031950489),(1297,1035951070872674400),(1298,123156577460320),(1299,1040440926202380420),(1300,117112082473108),(1301,121502545141825),(1302,77380587498728999716487330),(1303,1017921279804940452),(1304,1153060608063275196),(1305,1040432680938946695),(1306,1108016912322150575),(1307,9445881522744840306863),(1308,1107986675551035542),(1309,1040435979876737174),(1310,1148524019798188182),(1311,572016533284118576),(1312,1677901844),(1314,121502545141785),(1315,77077581330112742876848290),(1316,9408839369076446330920),(1317,954842291477291049),(1318,4612109407376003186714),(1320,77078356160943125211873442),(1321,68725181661237),(1322,138551150149807),(1323,7859069664260307075112),(1324,77077581330115491655917730),(1325,7969952822021810364549),(1326,9445872513899606802629),(1327,69827377684545),(1328,8523358261),(1329,14942340133497879494722),(1330,1035926878865449012),(1331,1819512527936528430),(1332,1044962121438535813),(1333,864795044384964763),(1335,7181320242),(1336,756688860172288040),(1337,810732055700734004),(1338,69822255232244519749271639),(1339,468396903651024913),(1340,5838905369),(1341,7969822190145161552008),(1342,101166210342935),(1343,9445881522749001416894),(1344,752191854459879465),(1345,9445881522748464136256),(1346,15053020599039849799746),(1347,17593863831557),(1348,53332488708128),(1349,9445881521099733065823),(1350,140200551743552),(1351,1008889885857865781),(1352,119861063303365),(1353,69825498669088),(1354,53332421550112),(1355,46731391868947),(1356,106115490029732),(1357,436884902144081945),(1358,7969930302377627287687),(1359,1139529467276443853),(1360,1823994134646661126),(1361,981897982156210240),(1362,1144034165945630846),(1363,252569087675446006927650267140),(1364,9408641212894684561472),(1365,68723436593188),(1366,572014334193713222),(1367,1783483730917580844),(1368,53332488593440),(1369,35737148137504),(1370,14647097636780345917465),(1371,7181500496),(1372,563003285440167968),(1373,16912310332),(1374,139101174407337),(1375,123315045840711638001000514),(1376,8389484636),(1377,68725651243067),(1378,8389361723),(1379,69827176046639),(1381,69825296998447),(1382,1148557009039663292),(1383,51683154124822),(1384,106115490029716),(1385,468430990793400358),(1386,257511175171498902040569094152),(1387,68725651284027),(1388,5838675988),(1389,122408425186410819356295234),(1390,139101174407316),(1391,139101174407332),(1392,2150158270771006118223683948429316),(1393,77380587498746592842129556),(1394,8523702366),(1395,69825297129531),(1396,120960574963733),(1397,1153060609606778989),(1398,3837386660635610390535),(1399,108312969494662),(1400,68723839295520),(1402,9408947493956987895931),(1403,8301863588420205617302),(1404,69826370846779),(1405,2150158270771006118243477641109550),(1406,139103791898829),(1407,119860593524822),(1409,1153060608666992827),(1410,121502545199136),(1411,563003286044188704),(1412,68725987065888),(1413,103366442524835),(1414,68009936535594184767242373),(1415,66498779337645340180627590),(1416,68726725247067),(1417,7969952822025031950483),(1418,69827377872990),(1419,468430992672694351),(1421,9076653869361316356265),(1422,42374132388109497791028127430919815206),(1423,563017030878896181),(1426,104465952989207),(1427,66800826099900788803485832),(1432,9335065929974743072916),(1433,74356907728499735010640007),(1434,9408979023553499766974),(1435,7785255666367503343748),(1436,69825901346878),(1438,7969822190145161560199),(1441,135805256892580),(1442,53332488675408),(1444,53332153073729),(1445,959367887847833733),(1446,120960574726297),(1447,7859128219301800099880),(1448,131407076384942),(1449,53332488675353),(1450,8301994206005149507717),(1452,69825297277007),(1453,633902378470036933849577357485),(1454,47833453633555),(1455,123709823819924),(1458,9445872506202488479932),(1460,563000535318634528),(1461,69827377872958),(1462,1126035162276708530),(1463,1148557008368713906),(1464,12148088980),(1465,29139205824534),(1466,53329870921750),(1468,6510329873),(1469,6510313559),(1470,981901280825409620),(1471,1324083581899038729),(1472,9076870068535266394319),(1473,1148545463832297679),(1475,69825498636355),(1476,9445881514501254799550),(1477,423386199231766547),(1478,8560239617486827618436),(1479,7969952796733042827324),(1480,35738289143849),(1484,129757943079076),(1486,35738289045529),(1487,8302007727800557535380),(1488,9445746396616224137297),(1489,13745371881480),(1490,81917643235378),(1491,53332622385169),(1493,139654017433777),(1496,8560329700475564785799),(1497,76472860125378542650794137),(1498,35738289143833),(1500,69827377815614),(1501,81919455436868),(1502,35738154827793),(1504,118761551200403),(1506,9335178524913699397813),(1507,9408852908469007302810),(1508,1153061706366836926),(1510,495453138984640553),(1511,562985691106394148),(1512,53330676457520),(1514,1040435979876712614),(1515,53332488675360),(1516,972878685320454279),(1517,47834460635158),(1518,5704802357),(1519,563009333223759925),(1521,35738289086505),(1524,8818588628805050040516),(1525,1108001519562064022),(1526,9335065929974743187652),(1527,1148557009039925468),(1528,1148557009039925461),(1529,1040432680939102358),(1530,7859141737249454194841),(1532,98410317651988),(1536,15503769769),(1537,123160269398222),(1538,981897982155882520),(1539,959366236768223379),(1542,3556974614),(1543,7859141725702904250504),(1546,6789122479188201341073),(1547,16040902799),(1548,77380513828852892930793632),(1550,68009751991575211039375496),(1551,1107989974488645798),(1554,9076667380160198467753),(1556,15503532103),(1557,68009936535594184767340680),(1558,120960574963860),(1559,9445746396616225054880),(1560,35735805804564),(1562,53332018831392),(1563,4362584124),(1564,8389140542),(1565,12818817089),(1566,75320908783636),(1567,122601385639958),(1568,2150175605558518084890695901233196),(1569,57179973738535),(1570,9445602264933327044669),(1571,77378373754333815150682257),(1573,69826371084375),(1574,69826371051545),(1576,436884902143983641),(1577,2576128491667288936085707345477676),(1579,1022438075987951764),(1580,47833118089224),(1581,53332622811168),(1582,69823350931481),(1584,8560262144832021004421),(1585,1135008822265348120),(1590,19948751844240868136501252),(1591,32038674249289998237229062),(1592,1008926177124515936),(1594,68725987065921),(1595,2150158270771006118245676664365102),(1596,9408978994412616089624),(1598,7969862734087149789317),(1599,9371756706103030153236),(1600,572024230133956687),(1601,105565801316527),(1602,14647012045846229434372),(1604,119687567288493311217205314),(1608,990909029164458132),(1609,120960574496901),(1610,572025878662881333),(1611,15089828501747556081668),(1612,15973802153),(1613,563003285440184340),(1615,129757876076757),(1616,12148088853),(1618,2150158272886700134584117446836249),(1620,1002751380609958807027170033670),(1622,7969952814327443906713),(1623,69825901289497),(1626,572010485164728400),(1628,129757540286501),(1629,810742502202318997),(1632,69827377815646),(1633,69827377766460),(1638,69826370871355),(1639,563017031013433421),(1641,2150158270771006118245676664365100),(1643,108307734503444),(1644,81919455002649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c21d9c67d0765 0x1eaa201c55109ae 0x19dc18f441f926e 0x49446f444d8cd2) (w 0x6ac078813b01e2 0x1f5c1af84fb0502 0xf8a250c83510d2 0x794183464791ba)) (q (w 0x44427b47d5866a 0x6c008801707f6 0x1f7e30f8a9108c6 0x224e078813511bd) (w 0x13da46ec66f09e1 0x21fa49bc5cd1976 0x1564638487f821a 0xebc5c44a438aa2))) (q (q (w 0x29b62848a9e949f 0x229446f81350f39 0x1024616840301c2 0xd7c42a88230056) (w 0x1f1444d84fb0502 0x187c63884d7101e 0x1a6c52180a1111e 0x216c1d987e510b6)) (q (w 0x54c27b4135901e 0x13ca0a9c4d70806 0x21d412083dd02aa 0x1bc40a985bf0b8a) (w 0x135c53c879d0676 0x187c27d8c71058e 0x290c050888f1136 0x203c42d87c50d36)))) (q (q (q (w 0xecc40740a1826a 0x1c141ed415590b6 0x15542838bb30b0a 0x9421edcbf10c3e) (w 0x2fc41ed87df0b0a 0x29aa1edc5551142 0x227c26b8bc7113a 0xa0444943dd8aaa)) (q (w 0x2f141af84fb100a 0x20d443485550d6a 0x6fc61745bf8fae 0x18f452746f18a0e) (w 0x222c44e84988e0b 0x141c2d5849f1792 0x109c2f848758b0e 0x1002109c63b0426))) (q (q (w 0xc1a200c1d703aa 0xcd446681ed0ce2 0x100427d43078712 0x17c62aa889f0e0a) (w 0x18ee28284bd0b55 0x1c163488a5d0805 0x219e5f8858710cd 0xf12449c46307f5)) (q (w 0x227c35584991906 0x161c2ea489d8aaa 0x228661f86d08bab 0x166a399c6270e65) (w 0xa941e04a4f8a82 0x2a840b68ca8854b 0x2216092888482db 0xc252ec39d0549))))) (q (q (q (q (w 0x311a05fc0bf04f6 0x29e4459878f048e 0x88a13dc7db0f56 0x158c4d742018402) (w 0xebe1d7863d0da6 0x29ae16780a70061 0x6440d784af0ee6 0xebc4d185950b26)) (q (w 0xe041c1838b09f6 0x156429587ab0fb6 0xe0c53584fa875f 0x192421e4a6b8716) (w 0x29b4284808d0996 0x134c02789248c93 0x8cc1cc88c902e2 0x146c108825d04be))) (q (q (w 0x276c1ca86270fce 0x1a0434986c30d7e 0x1ad451886330ce2 0x316c295860f0396) (w 0x1eac3ee85950b32 0x19420b8cae70fd2 0x38417c4233851e 0xb1426b826109ee)) (q (w 0x189c31e8651054e 0x2a1420487231506 0x16542cc85310972 0x185c14087e90fba) (w 0x29221ccc88f0c3e 0x17d41d783990ac6 0xe2446987d90fce 0x1f6c3f784fb0716)))) (q (q (q (w 0xe661af869b0f56 0x2a0a0a9c40902a5 0x185c35586510c4e 0x16221d7c5fb111e) (w 0x54e33e871702a6 0x204c1c7833f1191 0x1aac5468152867f 0xb6c57482f482a7)) (q (w 0x29e43d0438f9192 0xecc3ef84d7071e 0x1aac1af833f02a6 0xebc15482b5111e) (w 0xfc42cc84b118b6 0x2a0a0a9c5950a62 0x3364089433f8d56 0x2fc26b81bb185a))) (q (q (w 0xcfc31e8c170d46 0xe0c46984fb059e 0x54c3f887af0eea 0x166425c84af0d36) (w 0x230205fc88f0c3e 0x30b2089c67d151a 0x15840898301064a 0x2fc1c487b3136e)) (q (w 0x1d8205fc68f0d56 0x14240dd833117b2 0x12843d387c31926 0x20643c48389100a) (w 0x15bc2cc84b9017e 0x14ac5eb40bf8732 0x2dea05fc199017e 0x2fc34786b50a56)))))) (q (q (q (q (q (w 0x14244c287a68227 0x19bc27b84f101c2 0x165429584090d6a 0x44c0cc81538ade) (w 0xb2413d40bf817e 0x13ec2b6894b0ee6 0xe243ec838b0f56 0x265a089c1990fb6)) (q (w 0x88c07d80e90092 0x77415a81df0452 0x2e1c5498a791192 0x16640e58c5b15ca) (w 0x15b44a585fb12ee 0x72e27d82810093 0x1243e483a31671 0x15b40e581d3043e))) (q (q (w 0x6ec19883e88093 0x1e445328c4c8397 0x1aec1d581cb0e7e 0x13ec4a587750592) (w 0x44c2b680490f5e 0xb240e540498712 0x9ee3408aea8227 0x12605f81990091)) (q (w 0x10f43ac84231545 0x1f0c3248c930806 0x102401588ad011a 0x276c32c872e8593) (w 0x261407789188603 0x1ddc1648793064b 0x16644a5852b095e 0x204c403856d0b2a)))) (q (q (q (w 0x12605f80490332 0x384284821d0fcd 0x1a0461684f113b6 0x165429586b50cde) (w 0x8762b6840905da 0xcfe43f85091959 0xe0e204850909e1 0x30b21c7c6b50cde)) (q (w 0x1ad4337879f19b2 0xb3c0e24399871e 0xca449c83e31616 0xe541c7839900e6) (w 0x1a0434989db0d86 0x15b42ca852b0d6a 0x1ad20e2c049017e 0x14ac4d7438f91ba))) (q (q (w 0x7160cc81c48733 0x204431385fd1701 0x1a444ed86bf1546 0x28c430f86650d02) (w 0x165429586b90d6a 0x1240e2856d0332 0x19f44604049817e 0x10f421182a6817f)) (q (w 0x23432484030eaa 0x102428487c31926 0x16542cc852b095e 0xf0c39b856f038b) (w 0xc921d7c35f0092 0xebc3c787e90fba 0x6941af8049120e 0x28ac35a43af8092))))) (q (q (q (q (w 0x1652250c7ef0d1e 0x185c2958651057a 0x54c34788bf0d6a 0x69415f83c1072a) (w 0x54e1d780490942 0x1ad42dd8b830701 0x27fc2fa868f0f2a 0xebc0a985f30bf6)) (q (w 0x6942b6817082a7 0x2d3c10982a682e3 0x2b8c51686650d22 0x2c142dd87ab0d6a) (w 0xd342b6821d0fb2 0x16ec2e3821f04f2 0x17d43ca81b10812 0x54c02c81710be6))) (q (q (w 0x1942024c049075e 0x65c4c140598e66 0x1f9409a8153857e 0x9ec4a241718092) (w 0x102449b421393b6 0x185c358866d0cde 0xe54089421d928a 0x160453c8b390f3a)) (q (w 0x874089c2c10f02 0x1fec35d806510a6 0xe2c3e284fb0712 0x87602487e502e2) (w 0x3a407d81fd0ded 0x1d740ee81df0446 0x312c329846b089e 0x44c074c629128a)))) (q (q (q (w 0x290c244806510a6 0xe2427d87fb043a 0x1f1442a88230d36 0x1aec0248a250fca) (w 0xd7c4be40fb82e2 0x3ec40782bf02e2 0x214a07dc0490fca 0x65c4eb411380ca)) (q (w 0x16210ec2bf02e3 0x4d431082bf0f8a 0x22fc30b8a250fca 0x16602480fb10b6) (w 0x276a09ac3310f15 0x194429827b8b02 0x3ec02486b50d02 0x19215ec0590d76))) (q (q (w 0x19602c86bb0092 0xb043c08135151d 0x19442980e90546 0xbb415e8a430912) (w 0x1f9442a88230d36 0x16407d8049144a 0x1a6c0868164826b 0x91c592813a857b)) (q (w 0x7c407081930446 0xd0c0b2832903b6 0xaf43ce87c50d36 0x191a0b2c80f0ff6) (w 0x59415183430652 0x1f1434d81350ff6 0x203c07d8a250fca 0x251408941358092))))))) (q (q (q (q (q (q (w 0xafc02c86bb0c2e 0x12417687e5026a 0x19407488528227 0x44c35c8a430912) (w 0x2154411869b05da 0xafc02c80fb144a 0x19602487e5026a 0x2212075c10d01d5)) (q (w 0x1af40b680050002 0xf0c328894514ce 0x1e740d483c114ba 0x2154411861701d6) (w 0xbac3594001857e 0x289403287fb0002 0x1f9409a805901f6 0x26f435b40018092))) (q (q (w 0xf0c628835f14ce 0x840bc40058362 0x293a010c0ef0282 0x1bc64b4049896a) (w 0x1960378a8680b3 0x1bda077c06f131d 0x4ec09f80e300d6 0x3ee2278065192e)) (q (w 0x21a4089c1ab0092 0x1e4a09ac8350f4e 0x1b6c40388130226 0x2b944344113826a) (w 0x714192878e826b 0x1fa43ee894b0ee6 0x43ed86db1346 0x324c1d241658b1a)))) (q (q (q (w 0x10f20e2c409169a 0x100c3b082bd8c16 0x324c3e1808d0c92 0xbae3c484090a12) (w 0x5e2164c2c90eed 0x26c4a289c704d6 0x62c461871b056a 0x7ec32c868b024e)) (q (w 0x85c59c89db116a 0x166425887430c52 0x13aa04dc5950a62 0x5e627e84ff009e) (w 0x26c0bc84cb0705 0xb2436d813505d6 0x14c425784b90962 0x86c2ca85990a56))) (q (q (w 0x1112164c56f0262 0x14c408942eb8bfa 0xc0c51d43258b2a 0x1e7c616821f00e6) (w 0x66c281811b01f6 0x21dc35f83950c96 0x5e439c86590996 0xc94572809b0e4e)) (q (w 0x166429585310962 0x26e16483f10b2a 0x38c03583d90795 0x325c280813b027e) (w 0x159408940fb80ca 0xb2404d856d0ad6 0x26e2c6800102ca 0x26e04d856f18b5))))) (q (q (q (q (w 0x16ec2e386a90389 0x44e2f987950812 0x6640b285fb0135 0x159429885948137) (w 0x1c743ae823282cb 0x12c41e0837306c6 0x166415f8907150a 0x12e400e417998b6)) (q (w 0x105c21e808d00fa 0x324c1c184cb09fa 0x16542cc852b095e 0x15bc3e185090812) (w 0x140c0258ae0803b 0x8464b8c31027e 0x299c4648a9b0692 0x1d0c00282ad0572))) (q (q (w 0x5943f4878f150a 0x165429583f10092 0x5e2002c5990962 0x1a6c1f880050c22) (w 0x1b94347856f02ca 0x26c1db858d0002 0x10246484005803a 0x26c0d28004803b)) (q (w 0x42fa8112800b 0x30b2010c0050b1a 0xfea089c67905fa 0x44c26c84d7002e) (w 0x171c5c189750d52 0x19ec10f8073069a 0x1e54204868f0b76 0x401085f50dca)))) (q (q (q (w 0x17cc04d83b70b1a 0x2a12002c005141e 0x862cc85950a62 0x111204dc3a30d89) (w 0x102428480910c06 0x142cc84af02f3 0x14ac2cd419b8332 0x66e2b7819a8467)) (q (w 0x140c245853115c1 0xb262cc859518b6 0xb2464484b7149d 0x1bbc37686fd00ea) (w 0x30b2164c02301c6 0xbf617489e10222 0x13ec26b8a350bc2 0x16244bf8c030716))) (q (q (w 0x31e41d683b305be 0x1634128867d0db6 0xc963c9878d000a 0xbb439f83010f3d) (w 0xc943d3879307de 0x66c00282191166 0x1e4c55e8790864b 0xc96192819b000a)) (q (w 0xab41df83970e35 0x275c1b787430572 0x596258821b02ca 0xd0e3018409087d) (w 0x1e840b24349882e 0xc942cc8c5b0336 0xa46301829082cb 0xcac1c68a1f0a29)))))) (q (q (q (q (q (w 0x14641c0c67d05c2 0xebe0478290874b 0x1e4419581b90eda 0xc940cd800502ca) (w 0x59619281a50ade 0x4fc26a80f518d9 0x106c1f884ff0276 0x12e40dcc1230a06)) (q (w 0x59400282190b32 0x28d426b82fc864b 0xf142c48c0311c2 0x1b6c1d683b3166a) (w 0x1fc4026867d065e 0x142c686bb064a 0x592026c19b00e6 0xcbc18042fd94f2))) (q (q (w 0x13417e88050fe2 0x29e43fe404d800a 0x1cc0b2804d064b 0x8b40dc404d8336) (w 0x59402680050432 0x12c16441b98d1e 0xfc409f813b0a06 0x134c1f084328593)) (q (w 0xd0c20b84fd0cba 0x12c43ba808f0592 0x1a3c0dc87ff045a 0x316c1f880050432) (w 0x5940268599095e 0xbf444c8804811f 0x1360b2804d011e 0x1cc02682fd0ff9)))) (q (q (q (w 0x177a026c56f0336 0x278c2cf408f80fe 0x19f41958a3911e6 0x13410c82c90236) (w 0x257a0cdc165000a 0xcac170831f048a 0x1f341b583810cfa 0x66e02680050336)) (q (w 0x6e60028abd0099 0x12e40dc83af0eed 0x134002832b0b32 0x23844e5831c8373) (w 0xcac1af8a9b072a 0x4d4164811b0a32 0x1410c819b0372 0x240a026c04d02ca))) (q (q (w 0x15bc026419b8c06 0x1102026c165033e 0x2443e18409144e 0x74c0b2ca690a12) (w 0x17d43cf41b9843e 0x5c57e8a6c845b 0x100c220849b0852 0x1024284809102f2)) (q (w 0xb262f9822d048b 0x25ca17ec01107f5 0x17d4408434381e2 0x19d44f0898086d7) (w 0x7bc360819b0c42 0xcbc2f982450e1e 0x30b406981108703 0x26041ae86a90cd2))))) (q (q (q (q (w 0x97411582e707c6 0xc7401b819b09f6 0x4ec08d874b11c2 0x102405c81ab01e2) (w 0x9143108247065e 0x2e43c282c90702 0x1402685f30812 0x260408d8b7481a7)) (q (w 0x173c333867503d2 0x102405c87850b8e 0x66a115c32f0be6 0x8aa1aec1d303b2) (w 0x1341ae82c901a6 0x20ac37940d3800a 0x4940f087010dd6 0xbe414282db05ba))) (q (q (w 0xefc17a813b13ea 0x8ae1b780f10786 0x8ac1aec8bb0281 0x6dc115c36f01e2) (w 0x2e43c280d306d6 0x1410c82c90812 0x1ca05cc04d0be6 0x34e10f81b903da)) (q (w 0x1402685f30172 0x1361d983da800b 0x187c43a83dd1545 0x15545f8889f0d56) (w 0x6e607282b28173 0x2e32159c32d17e9 0x2bc11443818216 0x9ac13484bb0786)))) (q (q (q (w 0x2224393875d0ea2 0x312c4a28bcd08d6 0x100a057c629057e 0x1bc44fc82a70812) (w 0x14142aa86df037e 0xc9c1a287ee875f 0x18403185630db2 0x20dc21e85ad0b6a)) (q (w 0x19dc1fd877100fa 0x1f0c20187d90cd2 0x1f6c2048b4d133e 0x15543d58c93075e) (w 0xd1600287e50a0a 0x1b7c0268caf0fdd 0x1e3c00287e50fb6 0xf2e4b38b5e875f))) (q (q (w 0x15541a2878f075e 0x276a1a2c0050fca 0x194c2be8b170cae 0xeea074c62901d2) (w 0x187c310864f095e 0x237c1af86b70c2e 0xa8c16082a90f02 0x208c34d862901d2)) (q (w 0x16a1d7c04510aa 0xef446f805b8cbe 0xa2c15f836f05ea 0x19bc022807d075e) (w 0xe0c3b487fb01c2 0x208c6498b4d003a 0x100c3e1800510aa 0x3021d7c5090812)))))))) (q (q (q (q (q (q (q (w 0x6ec25f843d094e 0xa8c1608781011a 0xa2c19f87fb01d2 0x2154411869b101e) (w 0x1fea046c509000a 0x23415f80eb02e2 0x10241d78a430d5a 0x41a285f50f3a)) (q (w 0x32bc145408d800a 0x275a19fc00501d7 0x6e41e143af8352 0x2154411819d0726) (w 0x5b20dcc2bf000a 0x1c6438181e315da 0x19440b6c62d14ce 0xd8c1b986b70c2e))) (q (q (w 0x6a403283c306be 0x1a3c15f88551046 0xcfc1db86e50372 0x6e62fa80050002) (w 0x187426980fb0ebd 0x2f34328846b0eba 0xafc0d483c306e6 0xf0c1b1837302da)) (q (w 0xafc0d483af00ca 0x6e4521848901d6 0x208c42a8001011a 0xd142fa80050d36) (w 0x5b60e08908811b 0x18a41098ba10ca5 0x111402b843a8373 0x2e605c879280af)))) (q (q (q (w 0x1bc45524213809a 0x5ea19fc8190f4e 0x1a2c38a818b08d2 0x276c59c84fd09fe) (w 0x158c0c88135042e 0x193c25785ab0b6a 0x6e415a86291896 0x187c109833f026b)) (q (w 0xe3c358835f0c2e 0x141420484030bea 0x3844cf84cb0cde 0x1dda0bdc55516be) (w 0xa8c160805d183a 0x1f43b880e9087a 0x324c5a687590fe2 0x1b7c14588130f26))) (q (q (w 0x1434d821b02f6 0x141420484030bea 0x5ee2aa899f09b2 0x134433863b1545) (w 0x187c28284090806 0x15544cf866f0d62 0x4d42df8818809b 0x1ac41af8617009a)) (q (w 0x102428285f5071e 0x3844cf84cb0cde 0x3ac0bd855516be 0x2272026c00502f6) (w 0x1a8a075c3b705da 0x18ea09acb4d10ea 0x3ac09a8c050b0e 0x9f41db86690806))))) (q (q (q (q (w 0x187c2828409071e 0x15544cf866f0d62 0x231c41b85b481d7 0x6e407587a711b6) (w 0x2d7c2fa802b057e 0x13428284090806 0xe4c0468555068a 0x1342aa8b5f01c2)) (q (w 0x2082075c345011a 0x1141de82f500b6 0x1e9c649876106de 0x32ea02dc7350436) (w 0x185c2e686b704ea 0xbb4308805b128a 0xafc07084090bea 0x4d646387a680b7))) (q (q (w 0x187c1fa892b0d6d 0x1dc421e8423002e 0x324c5a6876b00fa 0x19bc28284090806) (w 0x15544cf84d90ce6 0x5ec3d080ae82f7 0x1a6c10d805b026a 0x2d7c2fa80050056)) (q (w 0x267c26c86730cde 0x1b641c9804d0aaa 0x2d7c070804d01d6 0x1361a2808d0aaa) (w 0x23ec3788a790f3d 0x2f1435887fd0c3e 0x141420484030dbe 0x214c2aa899f0cde)))) (q (q (q (w 0x5ea02dc005009a 0xe4c3cf408d82e2 0x16c40882bf011a 0x1f9c2aa8b5f01c2) (w 0x136002804d10a6 0x19a427d83c71635 0xdbc61b405b8cee 0x2be0878766811b)) (q (w 0x8aa075c4d51715 0x554050418b8352 0xf6a050c0050516 0xfa205cc0b90be2) (w 0x1f5c19d81450792 0x2e440c87a7037e 0x1414580a10aaa 0x203c45e885a82ab))) (q (q (w 0x171435841b98f8a 0x1a443828403052e 0x2ecc0a2858b09f6 0xcec28381bf0de2) (w 0x2e440c87a70fae 0xa2c0aa81b90aaa 0x180c12240b9800a 0x134002879d028b)) (q (w 0xf745488b3082ab 0x227c36c850710ea 0x6e65f886210aaa 0x41408580170469) (w 0x141c0dc887507ba 0x187c2aa889f0db2 0x1b420dccbf10c42 0x187c0dc867d09b6)))))) (q (q (q (q (q (w 0x6e63478bf10db2 0xe540dc81450f4d 0x55402680b9076e 0x2e602680b9011a) (w 0x22cc0aac5810601 0x6e602680b90432 0x2e60dc88ab0171 0x1e743fd810d0e15)) (q (w 0x1402682c90172 0x5160a2804c8373 0x66a109c6df060d 0x7b4115c99f0ce6) (w 0x15540a28791046b 0x13416480b90372 0x28665780a08173 0x216a0c5c2190316))) (q (q (w 0x1f141d241b99132 0x6e4002818b0ff6 0x8aa050c0050142 0x4c40c5c44903de) (w 0x6e605082ed0aaa 0x62a115c2350fe1 0x4c40dc822b0426 0x13405c80a10aaa)) (q (w 0xdb406589448317 0x15541e540cb8572 0x2e40c5804d0142 0x2840a2879e8143) (w 0x155410983248173 0x1405088530172 0xf2c408404d809a 0x214c2aa80b9009a)))) (q (q (q (w 0x4fa026c0050142 0x241a050c1230326 0xccc52c40b9833a 0x7d420a85cc828b) (w 0x71435480008317 0x171c039831b0373 0x17f406985bb0812 0x5ec0dc41c5809a)) (q (w 0x34c2dd84090b8e 0x714176804d0bfa 0x31c4212890a82f7 0x136426b83fb143a) (w 0x19fc08941b98cd2 0x1a9c53b87810372 0x1f94512879d0d52 0x76c0e980050002))) (q (q (w 0x10242e3834d01a6 0x7140fa85bb0bfa 0x60bd804d043e 0xfec3b884250875) (w 0x2d7c4cf8403020e 0x7d400085550a0a 0x10242fe81d3038a 0x1c7a000c04d043e)) (q (w 0x21c04a40058de6 0x2560798a40809b 0x13c2069c617163d 0x5a2089c4f90702) (w 0x267a06bc0d706a6 0x27f20b4c4d70a9e 0x64434886b506be 0x16ba0bdc54f0b5e))))) (q (q (q (q (w 0xbd20dcc54f11ce 0xf1c1ea8c0d1332 0xde440e41c586be 0x11c03682af0dea) (w 0x84e60681410caa 0x50447080710fc5 0x714334852901ae 0x248427d83c707aa)) (q (w 0x1e6c46680f30ff2 0x64434887c1101a 0x6e4015854f0b5e 0x131c3bf802b02f6) (w 0x35e015854f0b56 0x5ee40580011019 0x6e61ca867d14fd 0x1df40c889fd1015))) (q (q (w 0x8ae53c8838838b 0x23345d987990fee 0x131c0b485af038a 0x1ad41af85ab01ae) (w 0x1fda06bc6910a9e 0x48437b416994f2 0x23820e2c44f023a 0x141441c4235865e)) (q (w 0x1df213ac0d7048b 0x1e640c881a70b62 0x40b487988517 0xefa13ac27502d3) (w 0x444c88450372 0x5ec00087990516 0x9d435a835f178a 0x35c12286910a9e)))) (q (q (q (w 0x6e606b858d114a 0x9163fb802b0ff1 0x9d611f85c1046d 0x1fc054863f0541) (w 0xf5c27d820304ea 0x19fc35a86b1078e 0x1a442a7845b0cfa 0x4ba054c1c10dbe)) (q (w 0xc7c174827500fe 0xf5c27d820311c2 0x9d635a86b1078e 0x1e6c3f180f10391) (w 0x2334145c7f90efe 0x6fc13a81c10322 0x9d6348854f0dbe 0xa5e1228a790f31))) (q (q (w 0x9d40b4c02b02d1 0x1b7c348854f119a 0x23340b44275837e 0x2a414581bf0dbe) (w 0x1a442a788cd04ea 0x6fc0e081910dbe 0x9d62c282d28153 0xa2e000802b0ead)) (q (w 0x6400780150f82 0x1ad2054c0a90543 0x1a442a780a907aa 0xd7c12940a98dbe) (w 0x50403586b504a7 0x1fe4078881f0f82 0x1e6c0c982af919a 0x1a44425854f0662))))))) (q (q (q (q (q (q (w 0x1b7c3e088970fc6 0x1f8c0d382ae8593 0xc1e36f86910a9e 0x194c314893f1091) (w 0x21442a785b5095e 0x1f8c160869104ea 0x1cac3bf86df112e 0xc1c3cd88a90f82)) (q (w 0x1f8c425858d0bf6 0x1cac3bf86df112e 0xb2605487c10592 0x21140ab83011079) (w 0xcc42fd802b0002 0x158c44b81690fc2 0xac00081b90f7a 0x23342c680a90592))) (q (q (w 0x1b7c34882750a9e 0x29e400087f68153 0x7c412383e482af 0x6e656f83290712) (w 0x1ac43ef8505185d 0x2a40dc82970aaa 0x6e40ab42978dbe 0xa5c36f8a010f32)) (q (w 0xb2600087bc852f 0x55a183c74907c5 0x55e0008799157a 0x5a456e80e10271) (w 0x48c0ab87e100e2 0x70400087990efa 0x4e616482970322 0x19940688a110ec5)))) (q (q (q (w 0xb544a8831f063a 0x1b7c0f8824707c6 0x2b7c01e82e10712 0xb5c194872b15ba) (w 0x55e09c803d8d36 0x5020b4c1391071 0x1fe43cd80f10326 0xb262fd87e2852f)) (q (w 0xa5c038816d0efd 0x1b7c2aa879b0fc6 0x55e09c815702d2 0x225c197805b133d) (w 0xc1a02dc6df0aaa 0x1ad43108693048e 0x1b7c3e0805b16ca 0x15540ab832f0272))) (q (q (w 0x13ea02dc1391072 0x4e619783c711c2 0x84c42480b11289 0x207c197861702e6) (w 0x21445b9811d0236 0x55c15d865082af 0x1acc2fa86290c2e 0x46c4b880371092)) (q (w 0x21443018c0d0282 0x225c0c8884b05be 0x3cc197872b0efe 0x1f0455e87f90f36) (w 0xde02d802b0dbe 0x3cc01b89590271 0x1f043cd88970322 0xde02d802b0dbe))))) (q (q (q (q (w 0x38407c8add0ff1 0xdc01e41398056 0x243a01ec05b0056 0x5fa0abc5c904ee) (w 0x1acc1af82af0a56 0x1f8c04981570cda 0xf4c58182ce8127 0x1a041ca888282af)) (q (w 0x22fc35983e710a2 0x24c2fe884904a6 0x207c3e081570186 0x131c3f181c10ff2) (w 0x119c25d40938dbe 0xa8c295865509d2 0x1d4c53583e70d1a 0x91c57f8489156a))) (q (q (w 0x24c30b86210c3e 0x207c42580a90b1a 0x704033813b008e 0x131c2fd87c10e56) (w 0xf40a080710efe 0xdc3f1879b0272 0xde36f805b0056 0x16c01581930f35)) (q (w 0xa0404b4037806e 0x2e8a01ec35f09f6 0x3fc01e405b80e2 0x1fe43bf8489032a) (w 0x2a439583a715fe 0x27e4098821b0662 0xdc28581bf0dbe 0x1f04015884b0a56)))) (q (q (q (w 0x17f4487403d8056 0x13ec0748437107a 0x20e4525838b0d5e 0x1f843fb872b074e) (w 0x1a6c42287bd107e 0x4c410d87170662 0xdc28581bf0dbe 0x6e201ec03d0aaa)) (q (w 0x1b7c34d803d05ae 0x1f8201ec037037e 0xac16440938bf6 0xf62aa803d0126) (w 0x1c2453d800f022d 0xf404889b3112e 0xcc40df86df0aaa 0x2bfa01ec0370a16))) (q (q (w 0x2fb4049cb7d0056 0x6c00883f707f6 0x27e401e8c2f08c6 0x2a436f850b01da) (w 0xde01b8331037e 0x4ea01ec2c1114d 0x1e5a04bc13f0046 0x19dc23d40a986f6)) (q (w 0x4e61a9839081d3 0x13420abc52f089d 0x13a42728047004e 0x20320b4c13b0282) (w 0x1d7c30e416d8012 0x1a1421c417f8e3a 0x150c56286a1032b 0x65634381948373)))))) (q (q (q (q (q (w 0x140a109c3710779 0x4ba129c9cf1516 0x34c2e7427781a2 0xbe417a81db0cb6) (w 0x2142f740d386e2 0xccc105823d11a2 0x441d42978b42 0x32e417c42af8056)) (q (w 0x741c180e10ce6 0x1a8434f852b0c2e 0x2dc0e342bb8812 0x22dc47c8bd9079a) (w 0x10240b281790cd6 0x2de04883330c06 0x5963fc80010489 0x1d5a0c3c395030d))) (q (q (w 0x643e08009043e 0x9160e98015001e 0x283c164c33311d5 0xb3e3e482450be6) (w 0xaee17a865b0575 0x64070810d0ed6 0x14245c78015001e 0x17cc004875706ee)) (q (w 0x1d6414587d303a6 0xb5e00a800f0032 0xb5c0ec81d31205 0x17e416487aa85bf) (w 0xb3c16f87bd0012 0x3c3b1878d05ae 0x107a164c0150032 0xb2400485f30bf2)))) (q (q (q (w 0x154c25e8462859f 0xb5e2d785b30a9a 0x118c16fc55313ed 0x1b7416b85870b0a) (w 0x1f5c497828c85af 0x1f0414587d30696 0x1e3400a82c90662 0x1732146c00f0032)) (q (w 0x19a420483830f76 0x7640e9824d051a 0x1f0416787570516 0x5400c800f0f1a) (w 0xb3e4b484e4851b 0x18940ec81d31375 0x7640e9824d0b92 0x1600282c4860f))) (q (q (w 0x52c3aa85fb0489 0x1e34164828d0f92 0x3c12c824d0297 0x2c42122c0150032) (w 0x21bc1ec844f0a5e 0x11942408c2d0996 0x1d942e686170c4a 0x1d5c10f84090f82)) (q (w 0x93407c80f501ca 0x74c00a800f0032 0x1f4c3e687b703b2 0x150c352431b81c2) (w 0x10242e68617064b 0xc341af87d303b2 0x25aa19fc1d303ae 0xcfc3de853b0b22))))) (q (q (q (q (w 0xc6c3d7830d06be 0x74c0eb80e1048a 0x91615087d303b2 0x19641ff8a190d39) (w 0x74c29d84e509d2 0x3ec3e0431b83b2 0x196434284b1150a 0x150c0d5869d0b36)) (q (w 0x1d5c20485cd0c2e 0xc1c30187550636 0x1f343db81d903a6 0x6400782a10fa6) (w 0x9340a58245002a 0x5400c800f04b2 0xd7c07982ce81f7 0x17cc183414b8a92))) (q (q (w 0x75c19b8bf4848b 0xca41c8430783a6 0xc6e12682590542 0xc2c19fc0e115b1) (w 0x1d9c0e981d70636 0xa841c887c1060e 0x54007824d04b2 0x2b643b3424d8032)) (q (w 0x93418680e10f7e 0x74c0eb80090eae 0x6400782a1048a 0x1524167424d802a) (w 0x3c126876284b3 0xf0a126c0150032 0xc9a0d9c2c30366 0xe545da42a1825e)))) (q (q (q (w 0xdc433e81d70542 0x1dac14587d30eb2 0x640ea800f049a 0x75e00a82c90262) (w 0xb240eb88990fad 0x5400c800f0eb2 0x1a7c30b841c83af 0x1f5c34181d903a6)) (q (w 0x91400487570fa6 0x5400c800f0516 0x1f4c126876b06fa 0x5400c800f0516) (w 0x76628282d683a7 0x7640df8a790ecd 0x9343b580fb0f8a 0x75c00a8019001e))) (q (q (w 0x100450740fb83a6 0x74c07d87bd0012 0x3c00a876303ae 0x15344cf400f8032) (w 0x3ee1b88c5c802b 0x17b42f4829b0c89 0x75e31285cc83a7 0x23fc070837d0575)) (q (w 0x38450241d98eae 0x17ec00481d8848b 0x114c22c8aff07f6 0x142c0ecc00f08be) (w 0x141408888fe849b 0xfec2fd80090eae 0x117c229845915fe 0x936176824d001e))))))))) (q (q (q (q (q (q (q (q (w 0x934150c28b0eb5 0x117c229845915fe 0x14240ec424d801e 0x243ab828b0eb6) (w 0x114c22c8aff0bf6 0x30b20ecc00f08be 0x93463883fb148a 0x17ec57f80090eae)) (q (w 0x116422f81d90ece 0x764088800f08a6 0xa2c21a41d985da 0x2bfc1fb83fd0c06) (w 0x3c229845908be 0x7660ec8755049b 0x288427a833f0ecd 0x243ab83fb07ee))) (q (q (w 0x31c45a987668517 0x117c57f85050a12 0xa2c007845308b2 0x243ab81d90ed6) (w 0x117c229845915fe 0x141463841d9801e 0x243ab84f10a86 0xfec1fb81d90a56)) (q (w 0x114c22c845f15fe 0x117c57f82a1001e 0x17ec007845308b2 0x28ba0ecc24d0eaa) (w 0x3c44ca424d84da 0x1964280428b86fa 0xcac10482368543 0x35e36c80d68577)))) (q (q (q (w 0x10fa164c9010869 0x9e423b81f7006a 0x1a7a167c4350b8e 0xb5e38e843906fe) (w 0x285218dc10b09e9 0xb8419486d500be 0x40c0848762868b 0x4ac09687628697)) (q (w 0xd8e086830886a7 0xde603d80850ec5 0xdfe4d580ff11e9 0x6c1c0c01103b1) (w 0x2e3a1c7c4c30ee2 0x3c43d381db0a12 0xbbc1768c7f01c2 0x150c1be897b108a))) (q (q (w 0xe9629f859a8723 0x10d2020c0410a25 0xb9c12e43a78b76 0x154c21a43af9302) (w 0x10429582ee8777 0x421e3c50703b6 0x10602085530a9a 0xf2613582650785)) (q (w 0x14ac42d898b0b29 0x2f041e6cc2d0a0a 0xf3447f43d389b2 0x1d8402f831f0cd2) (w 0x64c56c80e107a6 0x1f5c0f881f5048e 0x2114428832905c2 0x14ac5a9885a80bf))))) (q (q (q (q (w 0x16ec41443cd8a0a 0x3c41be82f887a7 0x4436880507ab 0x17c1ebc1db10a2) (w 0x48c02d405f908a 0x13d41e684f680b7 0x3840be86690812 0xca409181930276)) (q (w 0x211402f83d710a2 0x5f626c8b1280bf 0x1c6c37a80c90725 0x1bc5ce83470512) (w 0x21a40ba82290446 0xafc33081db106a 0x17ec02f881910a2 0x2114000886d1292))) (q (q (w 0x196c02f881910a2 0x494531888c8193 0xefc142871b0dea 0x11cc0ce83c90786) (w 0xb6c17c82ef01ea 0x7b4402837105ba 0x20d443480c90fde 0x2114000886d03b6)) (q (w 0x32602f881910a2 0x196c06483770d3d 0x2144422800110da 0x21b2064c05f1032) (w 0x17c40c800106ee 0x20644e1884510a2 0xafc3f7417580be 0x7b40ba805f1032)))) (q (q (q (w 0x76c0648bcf100a 0x2064422800110da 0x301a02fc85100be 0x106427e40c98272) (w 0x14dc38d88c914c6 0x1a84431826508e6 0x196c33081330d3e 0x4ce41a886905b2)) (q (w 0xd8c47e80c90ec1 0x201417081e503d6 0x22dc5788133179e 0x17c3d381db0666) (w 0xefc1428395076e 0x443683770786 0x4d2064c851108a 0x17c0ed80e105f2))) (q (q (w 0x32448387ee8267 0x2144000886d06ee 0x21b2064c197108a 0x56a09cc0010722) (w 0x4e440283370a12 0x32402f87a71032 0x4e642d8851108a 0x443683910269)) (q (w 0x5d602f884510a2 0x7ae02f88fd0f4d 0x7ac01a8331181d 0x32440c805f0f4e) (w 0x5d409c884502ea 0x262c584413990b6 0x21b442d81390322 0x4e642288510002)))))) (q (q (q (q (q (w 0x2cf401a87c30ec1 0x201409a83371856 0x4e40df88450a0e 0x17c3d380c91032) (w 0xcc447e815a826b 0xf1a0bac1bf0a0e 0x4436817506fa 0xdf4099417590a2)) (q (w 0x206409c813502ea 0x21b402f87a70192 0x17e42288510002 0x34a064c3771779) (w 0x2447685f307fe 0x4d6205831a8267 0x1b0422284c3123d 0x41c2794139881a))) (q (q (w 0x98417c417589b2 0xbac21441eb84c6 0x157a175c00b010e 0x2e7a18dc45108b6) (w 0xa7c0554347881e 0xa7e4f286ce8157 0x1dd2088c00b0221 0x6fc0e0879100b6)) (q (w 0xe462c08cc080b7 0xf1e0b288030ffa 0x113c1d183a105ad 0x160c2bd868305af) (w 0x1b3c07e83e2879b 0xf5e5e485b281fb 0x2aa1edc1a30b35 0x243fb40ab895a)))) (q (q (q (w 0x7bc0cd43dd8ff2 0x1dd40d182328337 0x12bc25e84bf0ff6 0xf860cc859a8467) (w 0x184c3fd852b095e 0x14ac4a642338466 0x67c3c843e38ff6 0xea21f1c7fb07c6)) (q (w 0x20c26443e79802 0x82c2d081450bde 0x1ebc1f384250752 0x20e3c284750be6) (w 0x20c4028cb50ff1 0xf8c3fd852b095e 0x8cc23a855b08b6 0x51616180c88107))) (q (q (w 0x200c04184c70eea 0x27543c843e38466 0x29ec08b89b287cf 0xf9c04888c50272) (w 0x1fe41f183a90bf6 0x1fdc2f982331006 0x20e04185a70b4a 0x11d42f98409074d)) (q (w 0x20e3c280830466 0x12f408bcb450ff5 0x11d429584af0d46 0x153408b42338ff2) (w 0x14ac25787f90466 0x8ce00487f8822f 0x20e041811707b9 0x1fea08bc4af1689))))) (q (q (q (q (w 0x330440243a7933e 0x15d42bb43e38ac6 0xfbe2ba89ae87cf 0x2cda118c2310679) (w 0x20c2d743f1810e 0x2244ae43f58b66 0x10060858a5a87fb 0x442207c5530d45)) (q (w 0x150c40141118026 0x103e2a6840e883b 0x6b220fc29d0c89 0x1d5a219c945126a) (w 0x10de068803300a6 0x1d5a224c56d1049 0x124a229c12d0256 0x121a22fc35104de))) (q (q (w 0x3c43cd418f831e 0x474090882688c7 0x119e08e8c8488cb 0x11ee1cd83970de5) (w 0x121e41880011035 0x124e33f842512f1 0x171c0f887bb09ed 0x102410f84d9020e)) (q (w 0x16ec24989750eb6 0x384476884e8943 0x17241ff827d061a 0xb842dd81f10b96) (w 0x12862fe84a11086 0xc441d8841f0bd5 0xb8433f82f10612 0xc2418a86f8894f)))) (q (q (q (w 0xa74193431585c2 0x73e33f8211039e 0xc9c2528351094d 0xb842dd867f1052) (w 0x1364337824f0032 0xc2214ec0db01aa 0xc4617083510622 0x28ec1c282ff08f9)) (q (w 0x19bc12785bb05e2 0x17aa178c0db09b2 0x3541788311053a 0xa214ec5bb0cfe) (w 0xb8414e8679128e 0x95400c867f0b76 0xc0c23e42f1849e 0xbc418a80d11476))) (q (q (w 0xd64349835506ae 0x19fc127829d0cf2 0x202a14ec2e10b76 0x1a7c34e854906ee) (w 0x35425086790d02 0x9f41868a99020e 0x7c40e885c90c2e 0x16ec33f821104ba)) (q (w 0xbc614e801905c2 0xc9c33c86cb083d 0x129417080d101aa 0x16ec17885eb1052) (w 0x9f418640d58cfe 0x6a17fc1f10b92 0x2142181c34d0d22 0xc464c58b150a06))))))) (q (q (q (q (q (q (w 0x216c4078a5f108d 0x2f6c42743118622 0x10b42d583111086 0x149458784350856) (w 0x1b8c34c852108aa 0x46c06d86790606 0x1cec51a81cf0652 0x189c06a82ff04ba)) (q (w 0x20a42f58417094a 0x4c00c829d05e2 0x6617085bb0cfe 0x17b40e9821508b1) (w 0x16ec33f89750e8a 0x191206ac01905c2 0x17ac0308427039e 0xb8433f82151052))) (q (q (w 0x18143b1429d8b76 0xcac00c829d0eae 0x3c06a85bb12ea 0xa764ba83f881ab) (w 0x17ac2f481d5042a 0x75600c85bb0cfe 0xec406e85150895 0x3545b7868f0c72)) (q (w 0x75417085bb03a2 0x17242498aee81ab 0x137422a8625086a 0x16ec33f89470cf2) (w 0x37606a801905c2 0x172c01f849307ed 0xb842dd81f105fe 0x24c4414403f8032)))) (q (q (q (w 0x7460ea85bb042a 0x7441fc845903a5 0x37400c85bb0cfe 0x104c31240dd807e) (w 0x3740fa85cb0b92 0xfe01f80d50b76 0x73c41480610539 0xb842dd803f0422)) (q (w 0xfda01fc00f0032 0x76206ac5cb131a 0x172a06ac0d503ea 0x19e40f882ff09de) (w 0xc9c49886cb0762 0x8544148061039e 0x6417085bb01aa 0x75433f803f001e))) (q (q (w 0xcb444387448033 0x1ada01fc2e1102a 0x7c454c40d58ab2 0x28ca06ec247088e) (w 0x175c1da41cf825a 0x1f8a0e8c2e112da 0x620e9c7e10056 0x11e40c740198bfa)) (q (w 0x756241848508fe 0x84649882550d31 0x95626785331499 0xdc4341814f163d) (w 0x4140858458829f 0x15342a982a6853b 0x8fc173849485e3 0xccc0488bf3063a))))) (q (q (q (q (w 0x2ba17fc601052e 0x142402640af820e 0xbfe10582fe809b 0x1a94142846b1191) (w 0x2da456b83c3077e 0xc46078899c8607 0x81e3368697040d 0x7d418482e503b1)) (q (w 0xcbc6124315861e 0xd564df87f086a3 0xd5e438828f1629 0xeca1acc5f50f29) (w 0x155448243858db6 0xed62ff8a688767 0x8d206bc58501ad 0x43405742358756))) (q (q (w 0xfde1c387d4815f 0x9d2209c5051171 0xeac06e42758d2a 0x5fe303817e81bb) (w 0x2da0e8c9d903a1 0x22409c40b78a12 0xc0e56083028273 0x836106847103b1)) (q (w 0x7640308cd70881 0x4e407080090be6 0xcec0af8a7b02c2 0x242f9802b0122) (w 0x1fb209cc1bf0a16 0xea44bd841f8bf6 0x4e6004802b0272 0x109e004801906b1)))) (q (q (q (w 0x109c215c0910bbd 0x76209cc00f0272 0x163a047c00f011e 0x4e0478013066a) (w 0x972213c5f510c1 0x3443e383f7046a 0x3c04782e50026 0x4c04485de8027)) (q (w 0x1cb45ed4013801e 0x1334272846d027a 0x137c006408f91da 0x812006c0130272) (w 0x23c43980030922 0x4f609180d197b6 0xfde3d280f91005 0x124c1fc80d917a9))) (q (q (w 0x30040b9820b105e 0x8120b9c00f0b76 0xb74248851714de 0x2f6c04788730006) (w 0x139c272846d0246 0xe0048785099a 0x124c1fc80d91429 0x30042a3820b02e6)) (q (w 0x23e197800f0b76 0x17cc04780030459 0x2409c80131066 0xe006802b0dc2) (w 0x139423685330279 0x641d480f911da 0xb8c1ac841f135a 0x133401581390006)))))) (q (q (q (q (q (w 0x335c06940038012 0x3600485f301f2 0x241ac80190751 0x2f7c4a782ee8027) (w 0x23e1b883ff09c2 0x133420f8a530025 0xa5a009c02b0012 0xdbc07f82f903b6)) (q (w 0x236448e40d9902e 0x110420b85010236 0x152407084e307fe 0x17cc266897b13a6) (w 0x24428582190012 0x45410641398026 0x364401833903da 0x242f98139084e))) (q (q (w 0x4c0158003001e 0xac00c842681b3 0xfdc1c941398012 0xac3d288170272) (w 0x204c09e87928273 0x1394099846d0a66 0xc9a099c4cd11da 0x13f4174811b030e)) (q (w 0x124c20b87670a02 0x16ec600820b0cfe 0x3e4370879306e2 0x17cc266813301c2) (w 0x4c06c81390012 0x8b2099c02b0006 0x24099836b001a 0xe00180d90272)))) (q (q (q (w 0x360098c2917b5 0x139428b846d01a1 0x343c28ca111da 0x4c266800910e6) (w 0x1e42006c1230006 0x364004822d0032 0xffc5dd40d18006 0xb6442e89e7061a)) (q (w 0x29bc2fa81ed06be 0x34400687ff1576 0xac00480130006 0x174c58a4003899a) (w 0x4e0138614801b 0xec2068c3b1183d 0x98c0d640d9801e 0x1a1428886a08267))) (q (q (w 0xca4123831e8273 0x202c001880c827b 0x8161be8894830f 0x212401580011079) (w 0x123c2468b14841b 0xce662b85ca85c7 0x26421fbc3710785 0x1f820d1c4b90346)) (q (w 0x16ca216c7ed0002 0x28fa225c5af08ea 0x135c00a44558bee 0x1f1c3a48238802b) (w 0x198a19ac33503da 0x9c29c86ef1912 0x139408f812500ce 0x23b41ff813b0282))))) (q (q (q (q (w 0x17cc266883110ca 0x2426f81310a1a 0x2b82238c00310b2 0x1654027848b0a5a) (w 0x13f462d859910e6 0x2164266883110ca 0x4fa027c0f70006 0x133464b83d9154e)) (q (w 0x13c2b585650d8e 0x219423880f701ce 0xc42c84cd1062 0x13e0018859033e) (w 0x318c10583fd02e5 0x242f98427083e 0xa5c21340e7809e 0x5ce0f485f30fa6))) (q (q (w 0x15bc0b9802d1369 0x2400188590fa6 0x107c073804f0f4a 0x21c42b402d8012) (w 0xa7c60c82d4809f 0xeb41f483e504de 0x100433b89f281cf 0x87c20482ce82e7)) (q (w 0x27a454c429f8b76 0xf666448020859f 0x4340ae87a9009d 0x2d2027c1311406) (w 0x13e284804f102a 0x2d6421802d109d 0x14c15d404f809e 0x2d6a11ac2350eb6)))) (q (q (q (w 0x1640a042bb8716 0x2a141d240598276 0x15ac2b2844f0717 0x15b41ab43a59372) (w 0xf6e25c83da87fb 0x16ec10f8a810bd5 0xa3c1de44018bfa 0x1d3c06484bb0ca6)) (q (w 0x18640ca8725055a 0x1ffc35086a50d0a 0x14ac20784890fe6 0x3263fd82330fee) (w 0x1dd449483cb0f21 0x6dc55c428f828a 0x18b40fd85dc877b 0xf7420986a28797))) (q (q (w 0x1b3c369866f0b0e 0xeb433e86dd04ea 0x104620884f8884f 0x165409880730839) (w 0x1076402819f0ada 0x2e32238c5710fe1 0x10d422884130082 0x16ec10f84090bfa)) (q (w 0x26943b540418a0a 0x300400a84930422 0x19fc2dd8c99076a 0xc3fb80410c02) (w 0x4c4039841d0ff6 0x297c402441d8ff2 0x1daa23cc1651006 0x29cc3d8810501da)))))))) (q (q (q (q (q (q (w 0x10743c883310a0e 0x1fc4471833116aa 0x1fe400187f708f2 0x11e63fd841d0f22) (w 0x11f610c83a907b9 0xc7410a804d0ed5 0x21c43a08395134a 0x11e43fc856d0cfe)) (q (w 0x1e440b28803100a 0xcc423e85bb083a 0x13da026c41d0f22 0x15b427f84cb0732) (w 0x29cc08587f9082a 0x201423c804d0236 0x13620e879108fa 0x1a0c02689c90fe1))) (q (q (w 0x20143fc81651006 0x1e4446c80ce809b 0x1343ec820b083a 0x33c1da8a72819f) (w 0x1e4402687d907ba 0x7bc53940cf883a 0x1e4406785f3052e 0x1343ec87af083a)) (q (w 0x1e4402687d905fe 0x96a026c7af083a 0x7a411c877904e6 0x82c60085ff14b2) (w 0x8ea067c04d0f5e 0x19c300825b83d2 0x1a4377429786aa 0xb341e08775155e)))) (q (q (q (w 0xd5404b82970546 0x1fcc3ff811b033a 0x86446c87910416 0x97c067832f0fe2) (w 0xa8c12d4069818a 0x48c09f83c100ce 0x6741ca86010ff2 0xba4034885f0fe2)) (q (w 0x1e44197820b009a 0x1a610c80cf11b2 0x1b02062c8a30099 0x79c044823b04e6) (w 0x82c03480c50ed6 0x2f6c3fb40698c02 0x30041da84170ff2 0x1804523885f0236))) (q (q (w 0x1ebc03483b10416 0x36c5b640c5809a 0x19fc45180c50ed6 0x1804523885f040e) (w 0x1ebc03483b10416 0x21ec3fd404d809a 0x59414f8041082e 0x1063fc879107ba)) (q (w 0x102034c6dd04e9 0x1341d485fd009a 0x9744a389328083 0x171c2408434818b) (w 0xf7428484090226 0x1342fe81650752 0x8ca020c0410b76 0x267a026c0410f0a))))) (q (q (q (q (w 0x297c3fc40cf8a56 0x31d206dc1651006 0x200c3fc82078ade 0xc0c2cd423382ca) (w 0x8ce11987fa84b7 0x2682139c55514a1 0x1fe435082a1032e 0x9cc401852b06ee)) (q (w 0x201433e82330ac6 0x1ebc02687f701b6 0x1343fb8233133e 0xefc1428194852f) (w 0x1a940cb87f30786 0x267c29583770d42 0x9cc40182970922 0x201433e82330ac6))) (q (q (w 0x1ebc02687f701b6 0x3261bb80c881b7 0xe0c3fb42738b1a 0x1043c280c9009a) (w 0x59440182330b1a 0xa5e09185028193 0x20c21e80e11879 0x14144cf840911fe)) (q (w 0x1343fb8297082e 0x1fe43c880db0466 0x8ce04b87b481b7 0xa3a064c0c901b5) (w 0x132c27e856304e6 0x3240b288030ff2 0x1043c2804d0fee 0x102c041843c81b7)))) (q (q (q (w 0x1dc411742739926 0xfc4139876b052f 0x13643d780db082e 0x1fdc28380c909ae) (w 0x135c14b40db809a 0x46c2828501082e 0x1fdc06484cb0ff2 0x20c1474273809a)) (q (w 0x9cc3b5840b087a 0x141427f856309b2 0x200c08d8501082e 0x32426587f902ca) (w 0x26fa041c04d0fee 0x1e4408d808300ce 0xcf44f7408381b6 0x23c2139c00b0112))) (q (q (w 0x1dac03f8055067a 0xedc02087af04e6 0x1343fb80c909b2 0x8ba139c08301b6) (w 0xedc3d7833d0e8a 0x141406d86770cd2 0x13643b5877104e6 0x1343fb80c909ae)) (q (w 0x48c1a48500845f 0x132c3b58771045e 0x1fe43c884d709b2 0x1343fb80db0192) (w 0x8c4190422f84e6 0x19ac2388395064e 0x9cc117800b0816 0x19dc33483b70a0a)))))) (q (q (w 0x59440180410f22 0x36c02687f70192 0x81c3fd400b8106 0x1fe40b288030016) (w 0x164c235869c8017 0x150c5bd40838a7e 0x36e0b288030193 0x21ec09180eb0465)) (w 0xb2c56f033e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980287575),(1,15100207189),(2,262462633281657466569179332624),(4,6980034645),(5,12080128052),(6,38388006931717495716503634),(7,163),(8,119860593524869),(9,342311506039349254),(10,15101288661),(11,119860593524871),(12,1892533),(13,119860593524883),(14,120960574496916),(16,15053020599040118112288),(20,76775866388575340004229286),(21,16979255381),(22,138546787311701),(23,3136216737647807332357),(24,62871669684270893737582734),(27,16980385985),(30,495452589228630033),(31,9076694400107889836185),(32,15503622196),(36,6510190624),(38,12080291892),(39,138550613057660),(43,1044953874766004359),(44,123615875086324776118198292),(45,68009198607271792415768617),(47,139649050722388),(50,22542136057861),(52,140202833830081),(57,1139537711398584407),(65,563017030140936269),(70,4362584117),(71,70122309606510825361022997),(73,1139530566720929996),(74,5704458262),(75,17593863946245),(76,1071984270166843558),(77,69826371108911),(80,5838675976),(81,4058707078566841466897),(84,562979093835259945),(85,16040190086),(86,76170886807767536089759877),(87,959366236432547864),(90,16913170556),(91,1008923425862074521),(92,35738154770457),(95,1153061709319626942),(98,77077544414123639885365410),(99,2150175606465544500002193808932908),(100,8389402711),(101,4685936901221530353709),(102,414377896640176147),(103,123709354033245),(104,77078097640791171919036578),(105,8560172024452035813396),(106,9335178530960543686844),(107,1148557008301678808),(108,17114325164),(109,98962556772404),(110,106115691356322),(115,633902378211782513517766377616),(116,972894631259168916),(117,51682885181459),(118,1013411081966788743),(119,238713322386694149),(125,572025876515299353),(126,42540468498610616175906491167111872696),(136,98966248267911),(137,574470677118448066485179187353),(138,99517144965267),(139,114905475416151),(140,9445881510650816430255),(153,572025879400947757),(154,972894631594500229),(156,68725852823612),(158,74356059164761546764370082),(162,8389140497),(165,103912238129177),(167,572025876515373109),(169,12684107817),(170,828732157404700759),(171,1010196854899879905402200621122),(177,2804215871770080878596),(178,32040334685965505014628377),(180,262471096758649569834780794900),(182,105560096284736),(184,4362510384),(185,534854479060395816388842823813),(186,990910679572979859),(188,117111948386457),(189,139101106503744),(190,972894630655205523),(191,4575283464424686731308),(195,123709286776896),(196,534845713757813220527819489320),(197,1062973771169046661),(198,554003234286264358),(199,584376010969011970168549965992),(202,4612240021110173220910),(205,124259109511301),(209,6510272529),(214,69827377856572),(217,35738154639377),(218,65289853400915678338285701),(220,37782953690057279629918254),(226,262470492037476332790977060868),(228,184665178586120209),(229,9445602264932789985425),(230,126458870440032),(231,1040432680938971271),(232,9076662876560772219028),(233,139102449369128),(234,1017926227808551053),(235,9298176938828740526244),(236,9798992004),(239,29140078370836),(240,1315075283132653572),(241,1315079681447600132),(245,29140346839060),(251,810742502202318980),(255,1324083581899038726),(256,727940178934465571109608914953),(258,68723033915417),(262,16980426854),(264,9372081034555299676359),(265,562985691710398512),(267,572014334193680422),(269,548888),(270,4362510377),(271,15503892644),(272,69825968529475),(277,116553870123033),(278,126454038601752),(282,41874596820465848183354071720620228732),(290,972894630654484501),(291,106115691282594),(292,1769972931565568044),(294,124257968726189),(296,140204712902849),(297,5192928283521803164900275335512086),(298,563001636575420442),(299,2251609936497483573855380341899308),(300,68725181480980),(301,2535541388632694783153534759567392),(302,102266259734690),(307,572014334193483814),(314,1153061707440677057),(315,83573018370182),(317,69827176489047),(325,68725651185689),(326,10939588632),(328,1139511872942579848),(330,6912925781),(332,129757941899301),(334,7859245309593845407878),(336,67625804152854),(338,292768063793995808),(339,981897982156013608),(341,4362461201),(343,139103254085719),(344,144128933447737351),(345,959366238378950809),(347,292766964148019217),(349,77380661434330680401526957),(350,65894427099298018381332615),(356,1135034664614502596),(359,869294245563105404),(360,3837138962656239230993),(361,1153061709118423233),(363,2576175541549732102266694465503295),(367,9445746394417000456352),(369,69827377635407),(373,65289669032575576407482501),(375,563000534983155748),(376,8302030245798761267240),(382,65894242622850079749456006),(384,6788973833459308675159),(386,572016533283668015),(387,959372835650035865),(392,29138735996936),(394,846777897163325574),(396,572025879535558743),(397,138553499295951),(398,104465954029718),(402,68726725287996),(410,8560158544446459527330),(412,8560280159230396498068),(415,9999933465),(417,1107976772160757785),(418,140200686035079),(419,1013428677710028948),(421,815235655193903190),(422,139103792021709),(424,1107991623152033961),(425,84122774044758),(427,69827377741871),(428,15436415081),(430,2213847997219260760069),(433,7859159753297432559769),(437,126456722956352),(444,761192459464155222),(447,46733808115765),(448,981897982155833478),(449,120960574963865),(450,140204712779969),(453,1010196854899879903752865988640),(455,123709689569486),(456,69827377815639),(457,47833118089236),(466,123315045764145495862165536),(467,8117526774613633925172),(471,74356059178270146623193238),(472,140200551743650),(473,1139534415615606868),(476,68725987065881),(477,76170886942909064915099844),(478,4612122914325856264217),(482,77380661434359820144066734),(483,1035926878865252404),(484,59927746158624),(485,468430992672415785),(486,38388006936216696089231423),(487,307042076550432525621431648300),(489,127558852591782),(490,68723033800729),(491,633902377437149884405962490016),(492,1010278759624158793230117781536),(493,6510313489),(495,7969822193993922060423),(496,6510313552),(497,9371950391125791793204),(499,69826371133505),(501,8523265057948509159574),(502,14227628085),(503,8523620444),(504,950348592085876873),(505,495453139051847728),(506,77379554490087313092378676),(507,562985691106377760),(508,896305396087570564),(509,950348591616016516),(510,572025878663061551),(512,74357719596927398881656873),(513,1139531116745236676),(515,391835709717291015),(519,8302030245798761365556),(520,8117540287063461625989),(521,123709354033357),(527,138549740404841),(528,5839167529),(531,77077802664027726744977460),(532,126457663250566),(533,869294245227544729),(534,756672912958324776),(535,4362567721),(536,5839020054),(537,477902285929710945889732624487),(538,1135034664614461636),(539,954846144130785364),(540,37782953658532082238308398),(545,1824030971037630470),(547,869298644079460514),(548,572010484829118496),(549,9445746397715736666272),(550,116011228922022),(551,15053020595190753755202),(553,954847243776589908),(554,572016533216559145),(555,572024779621326918),(556,932334193106534532),(558,30830043577577798159613956),(559,105016045478050),(560,572025877991931983),(561,83568655507477),(562,262463238002884740209696759812),(563,1787965337627713540),(567,468430991464464431),(573,1751958533525987372),(579,68175560081475),(585,127558852821127),(587,2150175607069896720337864199553028),(588,864796144500637868),(637,1139516821281816738),(650,1139514621721690274),(652,12617949353),(657,1107989974287294614),(659,117110136447109),(666,102266125434927),(686,1008928926910283980),(688,77380661434328480975593634),(691,68726724976693),(696,68723839320089),(697,53331683303456),(719,9408668239440653861014),(732,633883637795502616463772221585),(734,46731391868950),(737,74357424264358696855126184),(746,1148557008704381135),(747,9408668237791386419350),(754,633902376256405123706014400657),(755,131404995559591),(772,33551491928950896100589612),(786,138554371571884),(794,140204713033921),(800,139654017630382),(801,131407076245678),(821,8560325196875937415302),(849,981897982156111924),(873,1153061708313116862),(874,140200686035094),(884,109407917236306),(887,1787965337157812228),(890,1823994134176776196),(891,1842008532686258180),(895,3252489),(897,3252517),(899,1148524018992881814),(902,3252519),(904,9408708777335999340706),(905,3350823),(907,1148557006153711769),(908,1783483730447679532),(909,1819512527466643500),(910,1842030525603495980),(914,14352044320389790793794),(916,77380661294714143345311906),(920,14905446628856108064800),(923,92368640942129),(925,140203303690415),(926,53332488675393),(929,14942340130748496445506),(931,14610298737421724516418),(932,869296994543542434),(934,32989308690452),(938,756685010740740136),(941,1134987379439861884),(942,37480722203628425615786028),(945,80273342496854),(946,1035908187637710950),(947,684627416702812184),(948,1008886589873487968),(951,563003285574426644),(952,123709689569415),(957,9408965508355497230498),(962,126455917649972),(977,123314344747336649321168962),(980,118761551470739),(982,122105418783588687511167017),(984,7969862722541807911060),(988,16912310364),(991,815235655193903188),(993,14295441555),(995,106115422920873),(997,572010485164728352),(999,135252279582870),(1000,68726725271643),(1013,105561505751093),(1018,32038932580268223836233732),(1024,1315111018065862660),(1028,65289853454939626171441202),(1034,12147957893),(1038,2150098844208105591415719610859524),(1040,2150098844208105591415721020260358),(1046,9408524072568282841111),(1056,77380661330747888367894688),(1062,1148517421923115158),(1071,1148522370530853014),(1077,6789077428895189098590),(1079,463924093772251215),(1080,69827377741886),(1081,51682885672982),(1084,77077323026176458423279776),(1086,382838957635182617),(1088,1071984270166614182),(1093,1153061708313116883),(1094,51682885394454),(1096,631419546256333135840313393314),(1097,65894242622850078675615876),(1100,69824827367449),(1101,1148557007965921468),(1103,1148557008301686972),(1104,633902378359595160180791853078),(1108,119307280056406),(1111,129757540286633),(1112,101715093749800),(1113,101709120864280),(1118,1148557006153965730),(1120,9445881522749001294014),(1124,262470492037476332793191841836),(1125,959370087072440467),(1127,1148522370933604502),(1129,9408979015304142626978),(1130,1135030815786934396),(1131,9445746397715535364256),(1132,101715093651496),(1135,262463237818372264576912883718),(1137,6641553030194527731764),(1138,7822144650911939199040),(1140,725163659089330240),(1143,69825498669118),(1145,140200081907862),(1147,1148557008301629628),(1151,118761551708308),(1155,35738154770464),(1158,743151116342337574),(1160,69823350833184),(1161,9298028307393566195836),(1162,9445881522749001547998),(1163,382843355748802580),(1165,35738154827823),(1169,101167217803412),(1171,69825498578969),(1172,1013431976714248337),(1173,851279296895164548),(1174,869295895300423853),(1175,105011884302423),(1176,139654017376430),(1181,77380661164108104280064160),(1182,69827377856604),(1184,6107619353),(1185,69827377725500),(1186,69826236964912),(1187,1148555905367113890),(1188,68727664549933),(1193,414377898519330836),(1194,69825498677280),(1195,1134990677303287831),(1197,563017029805252677),(1199,103366442524836),(1200,67623992074260),(1201,4612100396326712680473),(1202,563009333223923732),(1204,68725651431484),(1205,563000536661000252),(1206,828761849185280148),(1207,382835108740366361),(1211,8523595835),(1213,8389304373),(1215,9445881522749001547966),(1218,47830903496724),(1219,7121294492298605027490),(1220,69823350931488),(1221,17046446175),(1222,1044959372659425413),(1223,238708374114467845),(1225,68725651243059),(1226,563000534983155732),(1229,990910679572709509),(1231,123709823819986),(1234,1126035161941188755),(1235,68010121088617062100770900),(1236,62870046267194771252543621),(1240,68727664451629),(1242,9408614189647384486038),(1248,8560262142083107954821),(1250,68723839205401),(1252,69827176357953),(1254,495453140528291910),(1256,67623992074276),(1257,68725315903508),(1259,35737685065760),(1261,69827176489054),(1262,68725181661204),(1263,495453137709432877),(1269,1107994922089595015),(1270,6510329941),(1272,15089914069593136472110),(1273,65288783476258500376731781),(1274,292763115857379348),(1276,9445872500154570481824),(1277,76473265944736015861588117),(1283,15503892517),(1284,8523849825),(1285,1040435979876712623),(1286,116011832107030),(1289,14905446628856040955950),(1290,1148524020201046182),(1291,1842030526073356337),(1293,69827377684542),(1296,7969952822025031950489),(1297,1035951070872674400),(1300,117112082473108),(1306,1108016912322150575),(1307,9445881522744840306863),(1310,1148524019798188182),(1317,954842291477291049),(1318,4612109407376003186714),(1322,138551150149807),(1323,7859069664260307075112),(1326,571992889958408224),(1327,69827377684545),(1328,8523358261),(1329,14942340133497879494722),(1330,1035926878865449012),(1336,756688860172288040),(1337,810732055700734004),(1338,69822255232244519749271639),(1340,5838905369),(1341,7969822190145161552008),(1342,101166210342935),(1343,9445881522749001416894),(1346,15053020599039849799746),(1348,53332488708128),(1352,119861063303365),(1353,69825498669088),(1354,53332421550112),(1355,46731391868947),(1358,7969930302377627287687),(1364,9408641212894684561472),(1365,68723436593188),(1366,572014334193713222),(1367,1783483730917580844),(1368,53332488593440),(1369,35737148137504),(1370,14647097636780345917465),(1371,7181500496),(1375,123315045840711638001000514),(1377,68725651243067),(1378,8389361723),(1379,69827176046639),(1381,69825296998447),(1382,1148557009039663292),(1383,51683154124822),(1384,106115490029716),(1385,468430990793400358),(1386,257511175171498902040569094152),(1387,68725651284027),(1388,5838675988),(1389,122408425186410819356295234),(1390,139101174407316),(1391,139101174407332),(1400,68723839295520),(1402,9408947493956987895931),(1403,8301863588420205617302),(1404,69826370846779),(1405,2150158270771006118243477641109550),(1407,119860593524822),(1411,563003286044188704),(1414,68009936535594184767242373),(1416,68726725247067),(1418,69827377872990),(1422,42374132388109497791028127430919815206),(1423,563017030878896181),(1427,66800826099900788803485832),(1433,74356907728499735010640007),(1438,7969822190145161560199),(1441,135805256892580),(1444,53332153073729),(1445,959367887847833733),(1446,120960574726297),(1448,131407076384942),(1449,53332488675353),(1450,8301994206005149507717),(1452,69825297277007),(1454,47833453633555),(1455,123709823819924),(1461,69827377872958),(1464,12148088980),(1466,53329870921750),(1468,6510329873),(1469,6510313559),(1471,1324083581899038729),(1478,8560239617486827618436),(1480,35738289143849),(1484,129757943079076),(1490,81917643235378),(1491,53332622385169),(1493,139654017433777),(1496,8560329700475564785799),(1500,69827377815614),(1504,118761551200403),(1508,1153061706366836926),(1510,495453138984640553),(1511,562985691106394148),(1512,53330676457520),(1515,53332488675360),(1518,5704802357),(1521,35738289086505),(1524,8818588628805050040516),(1525,1108001519562064022),(1527,1148557009039925468),(1532,98410317651988),(1537,123160269398222),(1538,981897982155882520),(1542,3556974614),(1546,6789122479188201341073),(1557,68009936535594184767340680),(1558,120960574963860),(1559,9445746396616225054880),(1562,53332018831392),(1564,8389140542),(1565,12818817089),(1568,2150175605558518084890695901233196),(1569,57179973738535),(1570,9445602264933327044669),(1573,69826371084375),(1574,69826371051545),(1576,436884902143983641),(1577,2576128491667288936085707345477676),(1579,1022438075987951764),(1580,47833118089224),(1581,53332622811168),(1582,69823350931481),(1584,8560262144832021004421),(1590,19948751844240868136501252),(1591,32038674249289998237229062),(1595,2150158270771006118245676664365102),(1598,7969862734087149789317),(1600,572024230133956687),(1601,105565801316527),(1609,120960574496901),(1610,572025878662881333),(1611,15089828501747556081668),(1612,15973802153),(1613,563003285440184340),(1615,129757876076757),(1618,2150158272886700134584117446836249),(1623,69825901289497),(1626,572010485164728400),(1632,69827377815646),(1633,69827377766460),(1638,69826370871355),(1639,563017031013433421),(1641,2150158270771006118245676664365100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe206dc0db0ff1 0x130c43c4207989a 0xfd42c386a3081e 0x1fe2117c5050dba) (w 0x1343fb822f00b6 0x36c3fd86dd04ea 0x2c3f8832f0fb2 0xcc410387908463)) (q (w 0x104118880514ca 0x1942103c00b0fe2 0xe8c21c88c90266 0x333c2bd85830742) (w 0x2d545398af68267 0x36c1d3423191c6 0x1fc2119c04d0fee 0x36c3fd800b0462))) (q (q (w 0x8c602687f7040e 0x109c139c3c71009 0x2c3f883510c86 0x19dc3fc80410f0a) (w 0x36c3fd840f0466 0x2012147c04d0fee 0x16c123822f0866 0x1f640c786170c46)) (q (w 0xdc40187fd0f5e 0x81c020800b0fe2 0x101426186730ff2 0x103c11984d70d46) (w 0x1343fb80db0ff6 0x91c334828e848f 0x36c3fd840f0466 0x16b2123c04d0fee)))) (q (q (q (w 0x1043fe822f07c6 0x2c3f880371006 0x116c02687f70a0a 0x36c3fd8247097a) (w 0x16ac36e8804851f 0x48c27f85630b02 0x1fdc28282330996 0x1fe412384bd009a)) (q (w 0x2c3f880db0ff6 0x1a843a48c448467 0xeb416986810d2e 0xa5c1c88804852f) (w 0x81c3d7859d0b52 0x200c02087fd0ff2 0x1fc406d87fb006e 0x1e44119852b0016))) (q (q (w 0x8bc13942078462 0x1fc406d87fb040e 0x1343fb80410016 0x81e123845b0ff2) (w 0x89c11180251001 0x23243808ac70512 0x333c30d8ac50e4a 0x29946258bb9127a)) (q (w 0xa3c402852b0d06 0x81c3ec805b045e 0x1fe4123845b0912 0x200c3c2804d0fee) (w 0x1ffc06d87fb006e 0x1fc402087fd0fe6 0x994002400b8016 0x148a002c64f0ca6))))) (q (q (q (q (w 0x95a020c81506a6 0x25dc62d859904c6 0x26241f38acb11de 0x1361cf81a50782) (w 0x2a02dc4470015 0x11b44ad40db8712 0x16142c38afe840f 0xb3c0838234844f)) (q (w 0x1f1c3a48b710a4e 0x8be00081ed0fa6 0x141400a88d50879 0x111c19f8ad08463) (w 0x8ce02787a50fa6 0xca450a815510d9 0x2d4c42c423585c2 0x1ea461685050a56))) (q (q (w 0x13c3d2812f09b2 0x218411a820f1226 0x107c11983ab1416 0x91e19482e101c2) (w 0x13dc42c852b0f95 0x1d6c20b84d90462 0x10241238b4b04ce 0x76c1128067026e)) (q (w 0x13c3d280e10616 0x218411a820f03f2 0xeac19482e11416 0x2b6411987ed083e) (w 0x4de427804f0f4a 0x2a107c1b70785 0x115c4ed40198032 0x8c62a98410844b)))) (q (q (q (w 0x5260a6814902e5 0x2c1a0a6c2e10565 0xda456141738ada 0x38e07184968467) (w 0x264a11ac9870669 0x91e102837d0a86 0x2212bc2e903b1 0xca4005426586b2)) (q (w 0x18c02a843c84cf 0x9ce030843c80c7 0xa3e031831d00a6 0xc4214bc37d0359) (w 0xc3cd407180e2 0x3cc0e4429f8f32 0x72641c87e30efe 0x2112159c0f912a5))) (q (q (w 0xa62166c8510006 0x14c18e42998c2e 0x14141a3405380aa 0x2124001883c80ab) (w 0x8d611a8518859f 0xbfe1d083a31191 0x213c05a822f026d 0x8be1578846826f)) (q (w 0x25aa157c36110f9 0x3e43b7408f811e 0xc4632d8b1e8607 0x1314153432985ea) (w 0xcf61d58a0a866b 0xaea02cc0590749 0x6ec4d442bb875a 0x4ac04081d8867f)))))) (q (q (q (q (q (w 0xd1e0ad8161167a 0x334a1a4c565159d 0xae43528ad70c32 0xdc404789948573) (w 0x1554049408f8a76 0x161419a40938aae 0x6f42d785b5185e 0x179438885b8866b)) (q (w 0x12f43b882fc86a3 0x4444942fd8986 0x1f6c1bb87ec86ab 0xe261bb880c86c3) (w 0x30405d8271013d 0x6c00b8380813f 0x202c015880c8037 0x5e00b835484e3))) (q (q (w 0x6a1aac62f0871 0x30a1c0c5510ab2 0x161400d40c38546 0x16d42d784c50733) (w 0x136417e43a58382 0x102400a899f088a 0xea60a28772874f 0x274c01643b5898e)) (q (w 0x15ac2c943c78056 0x40e943dd8962 0x150c3f641d38fc6 0x74e3f18b7b03a6) (w 0xa9a1f1c66f09e9 0x9d45e483e78986 0x1f943f783ad0dba 0x235c3f043f583a6)))) (q (q (q (w 0x141443c440b8006 0x1f843f7858705e2 0x102c0e987e50006 0x1f943f187ef0dba) (w 0xc3f1440b83a6 0x1f92207c1d30fca 0x103c3f081d30a0a 0x16bc2c283e68823)) (q (w 0x1b741d68bc905e2 0x104420581d30fca 0xf9e3f7840f0fc2 0x130c25e8015054d) (w 0x1674252888a8817 0x2d7c47f82a7087a 0x19c02a80150812 0x6444c280a101c2))) (q (q (w 0x1e3c36e87e30fc2 0x74c3f283e7037e 0x14143f7840f07ea 0x74c3f2840f0fc2) (w 0xb8c12a88c883a7 0x20c13583a30306 0x21c435085950b26 0x25dc29d8683127a)) (q (w 0x25540e940838aea 0x24f20c1c5430332 0x13fc21c84cb019e 0x2504318862f12ee) (w 0x1f7462685810246 0x33e0e981830fca 0x3b45aa8a570311 0xedc3c788b3037e))))) (q (q (q (q (w 0x33c3f141898a0a 0x33e0c187e50312 0x7da0c1c2f116bd 0x188c2a9875502ea) (w 0x11142e38435006a 0x102c204821f0b76 0x5d628285f306b2 0x137c067842d0fc5)) (q (w 0x1362ba804c819f 0x44a0c4c0090859 0x327a089c5090812 0xd8212ac6170b76) (w 0xb94005426b8d36 0xb8e2978594854f 0x8c6283810b0461 0x3a616c8ba501d1))) (q (q (w 0xb963188ac70ca5 0xe8e4328001107d 0x251219bc3370015 0x3c44fa43e784d2) (w 0x9844e843f58352 0xdb41e483c3163e 0xf2626289a684c3 0x2a0f2c1e50015)) (q (w 0x148c005430b8616 0xc26184800a8823 0x2a1c3c3870015 0xc34005410d821a) (w 0xc3e187800a861b 0x2a081c1030015 0x4240054107820e 0x43e087800a8213)))) (q (q (q (w 0x2a195c32b0015 0xb84005432d865a 0xbee17d800a85c3 0x2a0f6c1ed0015) (w 0x7d400541f183e2 0x7de17681f683eb 0x2a1c6c38d0015 0x1b54005441d92be)) (q (w 0x109e510800a883f 0x2a219c96d0015 0x158400544478a2a 0x11b62cf800a88af) (w 0x2952238c9f30015 0x2b74005447985da 0x11fe56f800a88fb 0x2a241cad10015))) (q (q (w 0x1efc0054485969a 0x123e4fd800a8917 0x2a248c2ed1719 0x248c005449596e2) (w 0x45608a800a892f 0x2a250cc7d0015 0xbb464144a7902a 0x12ee426800a896f)) (q (w 0x2a261c8410015 0x24ec00544c58a32 0x1266176849889a3 0x2a148c2910015) (w 0xc1c005418b8316 0x1ce1768072860f 0x24aa1b1c3630015 0x5f400544d585da))))))) (q (q (q (q (q (q (w 0x136e465800a82fb 0x2a1a2c3450015 0x74400540dd81ba 0x75617681d483a3) (w 0x2a0c7c2ed031d 0xbb408840af815e 0xfe01f800a8223 0x2a18ac3150015)) (q (w 0x4f400544dd9696 0x13e027800a827b 0x2a020c0410015 0x8d4005414d829a) (w 0xd2e1a5800a846b 0x2a09bc1370015 0x10ac00541498292 0xd461a8800a8857))) (q (q (w 0x44a005c92d0015 0x19844b7411385da 0x9e013802509ce 0x56c0af807d0695) (w 0x1dfc0d381c885db 0x6fc0a5879a834f 0x52e01b80b51072 0x1e6c0e084c5034d)) (q (w 0x2d441c897b037e 0xbfa0a5c14b006e 0xbe20d3c5830af6 0x20e2017c101005e) (w 0xdc05a810192f6 0x12841a982ec8393 0x4a176c2671152 0x13a40a080470c32)))) (q (q (q (w 0x64c04a80cd127a 0xbb43cd854901e6 0x2d4166858d0296 0x20e40e4841f006e) (w 0x4c08d80948027 0x16340e482ed0f36 0xf5a009c14b1072 0x2562c383ad0dba)) (q (w 0x1ec418e83df0539 0x2d541a940cd8662 0xcc43e08013019a 0x14ac1be86a0819b) (w 0x207c21c82968297 0xbd20e4c6310c5e 0xb6c1a786a102de 0x6435e81c906d2))) (q (q (w 0x213c34186291092 0x7220b7c847006e 0x213c0b788710742 0x18a44248019006e) (w 0xd4c5f5416f908e 0x6c548823109e2 0x15ec4388395019a 0x640a5816f0a1e)) (q (w 0x141c1db88e90662 0xdc42786830026 0x211c31488490cfe 0xd045638afa819b) (w 0x6b464086510fa2 0x1a0c6678b1516d6 0x2dac0998b148297 0x207c4258683019a))))) (q (q (q (q (w 0x3364238037109e 0xe941a989b501cd 0x9bc00d85530462 0x2541f283e904ea) (w 0xcc433e83ad0dba 0xcc45aa40958a0e 0x332073c8470026 0x4141bc87e30bf6)) (q (w 0x39c1a987b102be 0x4c283809510a2 0x23a419888470f82 0x12f41c74095876e) (w 0x39e0ed830e819b 0x19cc08584d50b99 0x266a099c4f109f2 0xcc1fc416f8216))) (q (q (w 0x136417e843b0222 0x267c20483a716be 0xf4436b4111802a 0xdf417741c98d9a) (w 0xb6015802c8463 0xaea13ac08718c1 0x4c42342bb8db6 0x107a176c4df0a76)) (q (w 0x19dc59942ff86a6 0x1f0c51487630cd2 0x170c2f18274869f 0xeb450a8a350bce) (w 0x165c2b1898b0392 0x6440dd877f0972 0x14ac043819b02c2 0x19dc33483e302de)))) (q (q (q (w 0x25420a84f50ce6 0xd4a043c34f101a 0xb841844095894e 0x66e357862482df) (w 0x19a459981f50ec5 0xbec28487c31452 0x4340b7810d029a 0x65c15f8910829b)) (q (w 0x7c4236885102df 0x1f042538353083a 0xe2442741c986be 0x45608a83790522) (w 0xedc08a81c90fc5 0xe5417088ce822b 0x65c4c483bf10a2 0xd2c24b41c9822a))) (q (q (w 0x7260f681c9025a 0x7c622884c1013d 0x4540e4842f0fc5 0xbfc1f78850822b) (w 0x4c42388390a7a 0x4240a68115101a 0x45440681bb182a 0x14f41ed4095812a)) (q (w 0x20340098839108e 0x2543bf814d022a 0x10a08ac337012b 0x10e0f985cd04fe) (w 0x1fbc0c483711285 0x2ab20c4c7e30fb6 0xbbc17988610cbe 0x431285cd03b6)))))) (q (q (q (q (q (w 0x11ac065817e8393 0x333432f8945073a 0xafc5c88943179a 0x212440686290bb6) (w 0xdbc40640cb8392 0x8c611888168393 0x18942e681db06de 0x14ac06581c90002)) (q (w 0x17c00081d68197 0x137c0c480cb10a2 0x114420b85f30a56 0x19cc021877b003a) (w 0x108c251829d07f2 0x10f422285fd094a 0x1f0c1f881790812 0x32e00785090cde))) (q (q (w 0x21c5aa80010635 0x7406583b70662 0x10f4211829d07f2 0x1f0c00783f10a12) (w 0x66c18640878812 0x10c04381f50316 0x108c14e83f9003a 0x10f4339867708a2)) (q (w 0x1f0c00783f10a12 0x19a401f40438812 0x17f4021842900c6 0x1424204843d088a) (w 0xfe3e1800f07e2 0x57429583310461 0x21e0ed850909da 0x2f404383b7038d)))) (q (q (q (w 0x5642e681f7049a 0x13b42ac85530902 0x10a402e806105d6 0x102421e84450bfa) (w 0x75400783f10a12 0x135c0218017007e 0x21e0bc86730f86 0xefc0cc832910b1)) (q (w 0x162c371844b06de 0xc9c0a883950762 0x384214806113d6 0x196c34f40bd876e) (w 0x5460a883228197 0x20644068a1b102d 0xc9c5548331072a 0x19a4284815102be))) (q (q (w 0x188c30f80bd0cee 0x21c00e818f0c2e 0x10a40318061007e 0x10f42fe8043002e) (w 0x14242048179088a 0x135c33986770cd2 0xfe3e1800f07e2 0x42021c4750abd)) (q (w 0xbf402140118936 0x1f0c26b800f007e 0x208432f83ca80c3 0xdf4043c1df05ea) (w 0x2f63f2885310aa 0x26520a8c2a908dd 0x2f40aec37d0a86 0xf8429880c682f3))))) (q (q (q (q (w 0x21bc043815106ce 0x1fb4430885903be 0x1140bc8865109e 0xfec07085f30bfa) (w 0x184649801d0226 0x12bc26581310436 0x135c007803f05fa 0x126c00b40618f86)) (q (w 0x180c457844108ee 0x135c33985090812 0xfc3e1800f07e2 0x12441a68010818f) (w 0x352008c6730882 0x5c1c084770266 0x17a00bc4d70cde 0x203432986db0c52))) (q (q (w 0x1dfc0d782c113ae 0x4106822f0fc6 0x35633985cd09be 0x1f8c3bf86290079) (w 0x245402f8001041a 0x19a426f85cd01aa 0xb0432a403d8ce6 0x17e00087e30efe)) (q (w 0x12fc24e803d0c2e 0x17cc2fe8017093e 0x142420480610022 0xfc17e84af07e2) (w 0x31c3e184d7001e 0x5e00080428023 0x121400b832d0299 0x135c01f82fd0022)))) (q (q (q (w 0x2142008c7c3001e 0x7243298acd0c52 0x185c04382c106be 0x83402f87e30efe) (w 0x2adc264831b0002 0x213a00bc4af08ea 0x1e1a01ec84702ba 0x216201fc15d07b6)) (q (w 0xe0401f8043817a 0x14ac00b843d0846 0x1dc415e4017808a 0xe0c20480150aa6) (w 0x4d43e181d900fa 0x2a7201fc5090022 0x6445eb405f897e 0x10f402e8b2680c3))) (q (q (w 0xf40218061022e 0x142400b805f0702 0x14ac07081310436 0x2ec200bc07d008a) (w 0xd6400b403d8bfa 0x23fc213800f016e 0x76401f807d007a 0xe0c28481350f86)) (q (w 0x8ba008c4090022 0xec436740178aaa 0x10e03c805e807b 0x11606e82670639) (w 0x13f202ec94102c9 0x15ac3158419139a 0x18638e802080bf 0xae203cc02d0859)))))))) (q (q (q (q (q (q (q (w 0xd844e286a10d0a 0x1fb43ee87e90fb6 0x21e06787da80fb 0x2de3f180e10726) (w 0x42c03b80a5013d 0x2dc3c7829d037a 0x27e26084510f56 0xcb4458819707ed)) (q (w 0x58415187e300f2 0x6f404f84c10182 0xa8c1278030816f 0x65c06f83c302d6) (w 0x22c446c82e906de 0x29c40ad845b08a2 0x1dc040845909b2 0x27c26087ab016e))) (q (q (w 0xd6c3bd4031837a 0x23640b58189049e 0xba40ad87b101be 0x1eac22c8a7109b2) (w 0x2bd4350407788b6 0x2364198836f0312 0x58418b83131162 0x14ac03b808102b2)) (q (w 0x12ac25680a50b5a 0x13043f180790062 0x1f6a018c1bd013e 0xa8c18589c504ce) (w 0x2ec06081f10076 0x120a01dc2e10982 0x16b4295807d00b6 0x1eac01d84ab014e)))) (q (q (q (w 0x31da01dc4c10912 0x15c4578854b050a 0x7043ed807d138a 0x2840c980670076) (w 0x1f743f4894114f2 0xc43c784890002 0xc63f18079013e 0x1e406781450fb5)) (q (w 0xc601887730fc6 0x5d4205840900ad 0xc42f987e30002 0x1e3c19a87368063) (w 0x38413583930786 0x16142d1801b00aa 0xc417887e300f2 0xee0c880cf0fb6))) (q (q (w 0x1e3a02ac9290751 0xbc401d80550726 0x60c07080cf0fb6 0xee3f180790062) (w 0x29c403180e910bd 0x1e3c6498a57021a 0x161400d8393080a 0xec2da85ad0d92)) (q (w 0x9ac07087db05e2 0x1e406780310306 0x33043f3403b8fc6 0x6b42d582550ac6) (w 0x401d87ef0dc6 0x33c018826b05e2 0x1f6c1da87e300f2 0x14143f18079019e))))) (q (q (q (q (w 0x33c44c87da8063 0x15ac25885988077 0xec0e987db036e 0x1bda02ac0310fca) (w 0x140c04b813f0096 0x316c297844f0246 0x1f743f480eb0b2a 0x74c3ed81b700f2)) (q (w 0x15401887e50076 0xee01887e50ade 0x1fa42eb804d0fdd 0x1f9408684330fba) (w 0x236417087ab0062 0x29c202ac03b0f1e 0xec3c78055094e 0x1f6c66181d280ab))) (q (q (w 0xb841b1835f00aa 0xc43f2807911b2 0x310201dc03b0f1e 0x316c1718af1050a) (w 0x2d2413083f7077e 0x21c2b78371034a 0x1f9403c87dd0fd2 0x4fa018c03b0062)) (q (w 0x15d44bb403b88ce 0xc601887e280ab 0xc2202bc05118dd 0x310c0c6407781c2) (w 0x63203cc62905ca 0x1f8203ecac70506 0x24a018c031081e 0xcec01840818a9e)))) (q (q (q (w 0xf1425b86b4810f 0xe7462940938d1e 0x2ee46608ccf199a 0x27e34189490c52) (w 0x1e62052c0010f35 0xdc3ce857513da 0x29605283ad0f4e 0x1e9c43885810f35)) (q (w 0xeb41ca80a50f4a 0x29e10d8082814b 0xc205bcc990061 0x30ec3c940bb898a) (w 0x14ec4b240a5814a 0x21140158850817b 0x1df4015877e8183 0x33e0f68030818f))) (q (q (w 0x1a3c16983851805 0x118a06ac6db006e 0x18d200ec0e1003a 0x197c0fe85dd0c4e) (w 0x207c42582f511be 0x83427d828106be 0x37e2fd87c111a6 0x37c07f801d1071)) (q (w 0xe141c0401d81aa 0x94206ac01d1136 0x2b3444d84810aba 0x7601b80d5003a) (w 0x203206ac32d0129 0x90401840df822a 0x40c153830a81d3 0x42e29e83ee81ff)))))) (q (q (q (q (q (w 0x1ef2089c56f1075 0xf740dc4117860e 0x288a099c5430d4a 0x1f1400485f3046a) (w 0x1f1441d805b067a 0xb842418337022a 0x16c1408132826b 0xd7c098821b022e)) (q (w 0x120c06d804f022a 0x4d424a80310842 0x130a099c011022a 0x30aa09ac6dd09a2) (w 0x4b40ec83370292 0x4520a4c1330256 0x36c027868304f6 0x5240ad404f8906))) (q (q (w 0x4cc0df83370a0e 0x20f4027884481b7 0x16c19e813501b6 0x4cc0df8003022e) (w 0xcdc08a848305c2 0x6fc19b80ec809f 0x40c1a281d881b7 0x762076c04f0212)) (q (w 0x13c084810301b6 0x45e132884481b7 0x2441d856d0601 0xcdc2fb80ed022e) (w 0x4542e8804f021a 0x2206dc03101b6 0x10ac06d40ed8bf2 0x277206dc131051a)))) (q (q (q (w 0x1334016804f01c2 0x1ec0184115822a 0x20f417081ce80f7 0x45419b848b01b6) (w 0xc92027c04f021a 0x8f401840db86fa 0x45e1008228822b 0xefc1fa82851039)) (q (w 0x50409d83c3008e 0x2bfa023c0f106de 0x1acc35a851f0902 0x213c3478a7f1182) (w 0x962099c35f0712 0x6442940f381e6 0x232431389de826b 0x16542b185690dae))) (q (q (w 0x5262cd84b1096a 0x27c44648a850ae5 0x121a0a6c1a506da 0xb41d14151805a) (w 0x56e181802c82b3 0xb7a0aec1730059 0x2c1c01641618a0a 0x4f6170813c82cb)) (q (w 0x1020b5c5f70795 0x1f3c1d74041865a 0xf633e803c82e7 0xd5203ec28700f9) (w 0xdc419441758c62 0x60e2fa830082f3 0x442013c0f7004d 0x23cc2eb40f78a0a))))) (q (q (q (q (w 0x62616580308223 0xc20c5c1e70061 0xb1c018418d83ca 0x6462ff8030831f) (w 0xc20cdc6030061 0x22c01841ad865e 0x24604880308117 0xc2042c0850061)) (q (w 0xccc018407f80fe 0x6e61958030835f 0xc20e3c2030061 0x7a401841c98416) (w 0x74e0f78030839f 0xc2044c0890061 0x8e401841d58412 0x79611b803083af))) (q (q (w 0xc20f3c23f0061 0x8640fb40318476 0x7b610c82d483d3 0x7a20f7c52f1511) (w 0x7a62e585c704f2 0x2f3a0f8c1c90bd9 0x19fc0f841f58622 0x123409c825a83e3)) (q (w 0x2440f341398b36 0x6bc048811483ef 0xdbc1ae804683fb 0x7540ec404781e2) (w 0x11e0d480468403 0xc72101c83110ca 0x2b2104c1c70526 0x2852056c1d3081a)))) (q (q (q (w 0xce2105c1c9035a 0x1c6a019c0350066 0xa2402b403594c6 0x1ec210cc5dd0bb6) (w 0x2145864105820a 0x57c09681d88463 0x4ac082415f94f6 0x8d662b85cc820b)) (q (w 0x8de3d280010f31 0x76211cc0730419 0x79211dc15f00f6 0x154c602423d8316) (w 0xe7c0a7423f8a9a 0x333c42583cc829f 0x1a0c3148bb91982 0x39416e82f68483))) (q (q (w 0x93e48685cc849b 0x94609681d50e0d 0x6442dd81d31319 0x6d60da815e84ab) (w 0xb9c18e81c704b9 0x20ea12cc5d70762 0xe4442c425b8022 0x33c24b4265845e)) (q (w 0x2164497831c84d7 0x99409a4275845e 0x214c53a8274826b 0x1604439825a84eb) (w 0x1c6c221876884f3 0xfac190825f05d2 0x9e408d8129024e 0x203c1ca8275042a))))))) (q (q (q (q (q (q (w 0x272450d835712ee 0x21543e288230b02 0x994429867f0d06 0x203a093c22f10b2) (w 0x4d40938331029e 0x20ea093c22f10b2 0x9ac070810d078e 0xe6c152810d865a)) (q (w 0xab448d4129832e 0x2164407812906e2 0x2412d4129845e 0x53e210825a826b) (w 0x85642985f50269 0x8f212dc2e91479 0x3140ec8189010a 0x72433a867705d2))) (q (q (w 0x216043820b04a2 0xa04094814f042a 0x21e093885b0f8a 0x17aa094c3690e99) (w 0x72431c86750322 0x53c33d80850416 0x734093885b0f8a 0x2b4c1794085826a)) (q (w 0x856095825a839b 0x2232068c67d01a1 0x84c1fb8035030a 0x186c30c8aab179e) (w 0x6441e9403583ea 0x193409a41858392 0x215441181f5006a 0x203c1178859010e)))) (q (q (q (w 0x66c0744035810a 0x1e0404582a3035e 0x76c042880f0586 0x2282043c14f006a) (w 0x96434086590236 0x4d633e825f1292 0x4ac3b4801f0fe9 0x1b3a00fc855025a)) (q (w 0x19c40e486d116a2 0x964467831d0496 0x19f40d78135003e 0xd40438213072a) (w 0x49c42d87c5029e 0x8bc3738859101e 0x241a00fc10d010a 0x7c01ac19706ee))) (q (q (w 0x8bc42c8085101e 0xc7c22f81d6803f 0x16c0e3813c810b 0xdc4054087870e) (w 0x49e0e08350821b 0x41419882310475 0x2ea082c507037e 0x15340664087810e)) (q (w 0x4d628285b30b5e 0x58409a85870731 0x4f60c6841c826b 0x40e095810303a1) (w 0xb8446c84710475 0x12ec08482008257 0x236433e810303a2 0x6e41c6813c8213))))) (q (q (q (q (w 0x53e0b6880a827b 0x2ea0b0c01f108d 0x5b60dc800f08ae 0x4aa0dfca17089d) (w 0x42408181470286 0x40e0d7867d04d6 0xacc05e829909d1 0x1e9205ec53b01f2)) (q (w 0x1b640b641098406 0x25646c80948257 0x19f4347812304a5 0x21e33e80868287) (w 0xf0a0b6c4b10ae5 0xe6c1cb814d037e 0x30d40b687430e62 0x1c620a6ca9517ba))) (q (q (w 0x4842338c6d0556 0xabc5ee8027152e 0x50409d80f913ea 0x58a013c19d01f2) (w 0xbe448b854504d2 0xdc44b18179005e 0x48403a402f81f2 0x50417c813b004a)) (q (w 0x2dfc02581cc804b 0x1bd4233813f03c2 0x1c3401280e501ea 0x2abc38d86ff0e06) (w 0x1bba012c285072e 0x2abc01284650562 0x3d60d2814c804b 0x58e423814d9096)))) (q (q (q (w 0x23c43041798012 0x17cc2fa8853041a 0x14ec09c417982f2 0x1e720b2c02d02ca) (w 0x8bc0b08859005e 0x11141ff837e805f 0x69628580d7019a 0x6940dfc97b0169)) (q (w 0x1e6a0d2c19b0122 0xc42581a5004e 0x69651b83c4804f 0x53a0bcc02702f1) (w 0x5e60bc88110bea 0x73c0e9845304b1 0xdbc1e182a301d2 0x24400781af0362))) (q (q (w 0xe5c03041cd8336 0x6c440d883f0226 0x73441d40619076 0x1720d8c1791016) (w 0x7365a4873d08d2 0x20fc41d81b10f32 0x5e44058839107a 0x6f416180c68363)) (q (w 0xe5446083b30b6a 0xdbc0cb808d0786 0x1b6406b80cd0cfa 0xe4061408d8a16) (w 0xd1c0cb815f13ae 0x5143be84c7037a 0x210c0d780910a16 0x6c40bc880b011a)))))) (q (q (q (q (q (w 0xefc15b8aae8073 0x1bbc37a82ab1426 0x316404b80e518da 0x106c0ce81230726) (w 0x1b6440d883f0286 0xefc0728024811b 0xe4c13083f7012e 0x20fc1b8819d0246)) (q (w 0x20e404688431036 0x202c01c8799107a 0x20f42fa81b102f2 0xddc079402582f2) (w 0x4ec22380768073 0x175c18f811b038e 0xb8433e813d01b2 0x63418740778372))) (q (q (w 0x5a4394835f01c2 0x2c1c25885630272 0x2d4373853b077a 0x30d404a879b00ee) (w 0x9417081b9032e 0x211c40f884b0f82 0x25203bc009029e 0xe405a408d8012)) (q (w 0x234004879b0256 0xe60128077029e 0x504151806701d1 0x9ac1af80e10786) (w 0x1de0dc80cf0176 0x23629d89691935 0x592061c5f50419 0x1e743cd835f0436)))) (q (q (q (w 0x65c08180bb00ee 0xdac01c85f3004a 0x17d416740c78072 0x40a01cc039018e) (w 0x66c03b40c7804a 0x9406387990352 0x79a012c0391016 0xf14367818f0536)) (q (w 0x3c36d868f117a 0x214c14a88468073 0x73c068853480ef 0x176c2e781f900ae) (w 0x1a7430486170bba 0x196432e84cf040e 0x326c1b4837b07fe 0x31e29d808d09d2))) (q (q (w 0x3f451b835f17f1 0x1b6c3478385078a 0x31a079c3ad0cfa 0x76405a80ad01c2) (w 0x24410a82510072 0x2f740d6867d001e 0x2124425802500ee 0x2d207ec19b0012)) (q (w 0x1e6c07c80c701e6 0x6b4007819b01fa 0x212c012807717ba 0x962063c0091092) (w 0x3a433581470312 0x2b60e9840d015a 0x24410a82510eca 0x8b207cc1ad001e))))) (q (q (q (q (w 0x30c42480f902b6 0x1dc06385f30bea 0xc00940c3804a 0x30e01280c3018f) (w 0x94061800f010d 0xe405681d88187 0x3c048821504a2 0xe60d6867d0336)) (q (w 0x3c412380f31085 0x20ec0d680390f32 0x4a056c0250186 0xe43cc80f115b2) (w 0xe601280c3015a 0x44c0cf8c5b00b9 0x12202ec83b107e 0xe404340ad8356))) (q (q (w 0x532012c025001e 0x5843ce4039805a 0x6440478038810f 0x2242017c02f004a) (w 0x7f40f3826d01b2 0x7240c88091035e 0x205c05e87930073 0x3c017880f04e2)) (q (w 0x92017c0250322 0xba01cc00f0072 0x9e0178187004e 0x3140c4818b03ad) (w 0x82c33a81f0805f 0x19d415d80c4811f 0x7241058119089a 0x2f636d83ad035a)))) (q (q (q (w 0x109431c802f03b1 0x113433a82e91102 0x6b40e4820b011e 0x940078191075a) (w 0x640124027804e 0x8e2013c027005f 0x9c41c85d10072 0x19845e7408f804a)) (q (w 0x12c018850103b6 0x19c63682a30322 0x316404b80e50786 0x206c0918393033a) (w 0x940e483710366 0x1e6441c808f1086 0x812018c0270072 0x202c0d68a1505b2))) (q (q (w 0x1e6404788430062 0x9c01281c90072 0x1eb41df4027805e 0xac0b1402f8782) (w 0x1a8430680f48063 0xc405a853b06e2 0x74406403180ee 0x9c018802b003b)) (q (w 0xe545f1402b837e 0xe61b880b88063 0x23e36c803114fd 0x189c328861717dd) (w 0x20436c82bf12fe 0x17e433e808f0b0e 0xc44068027059e 0x31c0df8027101a))))))))) (q (q (q (q (q (q (q (q (w 0x1c5a015c02b0006 0x2abc01740318376 0x1bc37786f513ea 0x4ec0a0811d0242) (w 0x3d400e402f833e 0x9c21088471096 0x187c5f740b9837e 0x204210808f044e)) (q (w 0x9c21080c7101a 0xac0df867b0baa 0x2a54652402b8172 0x67c047cc3502da) (w 0xd041cd81488173 0x2aba061c3c1072a 0x241c06cc3c106ea 0x3d615f819d156a))) (q (q (w 0x3e63d280350f25 0x10206cc0d90785 0x1e6a020c3950cfa 0xafc1e08041011e) (w 0x212c0cb8847103e 0x16f2020c0270842 0x107c3cd811b0356 0x1084423880d01be)) (q (w 0x106013802b0082 0x7e41a580e70445 0xcb4208831f025a 0x1b64099408f85c2) (w 0x23c3cd80f5016a 0x241c1e0835f072a 0xafc425881f0bf6 0x31c40681970cfa)))) (q (q (q (w 0x10401580270842 0x33411385b28057 0x10636c80d713f2 0x39456a806b0ddd) (w 0x3bc628802f155e 0xbe107836d036e 0x119406181770275 0x23e0328ab30782)) (q (w 0x1bbc37b838b0e8d 0x4fc09d806b01ca 0x30e0f7816d01de 0x30a06fc53f1561) (w 0x3bc0b681ef038a 0x2712061c19f01be 0x6441e40df857e 0x202c15f8bd081cb))) (q (q (w 0x68c3be88430062 0xac41d8839004e 0xac41c883b0192 0x1e6402e82388063) (w 0x39e01588390062 0x1e6407380c31085 0x20ec40d883f0062 0x182018c02b004e)) (q (w 0x241c1e083730736 0x202c15f8839032e 0x9c0158031009e 0x1e6402e883880c3) (w 0xc4072802b00c2 0x87408640318056 0x1760158031004e 0x28dc1ca80190789))))) (q (q (q (q (w 0x65c170832d0782 0xafc36c867d00ba 0x9c0158031021a 0x227c05f808080bb) (w 0x241c1e0835f072a 0x1b6402e87990352 0xc4421810d057e 0xcfa02ec0270056)) (q (w 0x12a4055801b013a 0x1b441e4812d08a6 0x251c0f68173007a 0xf941f4847904de) (w 0x1b740348331075a 0x19f40b8880b11ca 0xc42c68027001e 0xac3cc805d0d36))) (q (q (w 0x186015822a807b 0xeb40e5403d807a 0x202c36e8a4b0546 0xac013803d057e) (w 0x1843cc403d8062 0x17201ec02b007a 0xf4027880b006a 0x194201ac0270056)) (q (w 0xd43cc40618872 0x176403040358056 0x2d7411181170afe 0x1c3437781e301d6) (w 0x3641cd80970e06 0x101c2fd81231282 0xd941ba82bf0782 0x206c41f8197120e)))) (q (q (q (w 0xd4013883900ba 0xb4202ec03d0056 0x49c0fc877d1496 0x202c36e8267142a) (w 0x17ec00782e100ba 0xf401380310056 0xeb440b4027806a 0x66c0e980e88057)) (q (w 0x77408b40318112 0x3c12e4035856a 0x16e007805a807b 0x37202ec00f088d) (w 0x3c22f4061801e 0x25e00780c48103 0x11204ec00f01ed 0x3c05e4045801e))) (q (q (w 0x21600780848157 0x95a007c00f01a1 0xeac0c78a0b0062 0x6442dd84930052) (w 0x1e8a014c67f0392 0x73c04b40318692 0x2fe36e8134817b 0x3162bc81671499)) (q (w 0xc1204cc6370131 0xf62068c75d0552 0x49408f8c970dde 0x22c0da40d98092) (w 0x10c00d408b837a 0x1fc0ec401b8806 0x98c4ef40438112 0x226106886080ff)))))) (q (q (q (q (q (w 0x8ca06ec0010039 0x2032072c129048a 0x34446440e7806e 0x7ac1f382f881a3) (w 0x3ae086884281d3 0x15e2ed80570bb9 0x3a2073c0e7109d 0x25844d840e980fe)) (q (w 0x18a407440f586f6 0x32e06582f481d3 0x1954542819f1525 0x5fc56d8ba7058a) (w 0x924390871d0e36 0x3dc25a892681ef 0xfcc00240f780aa 0x2c44c7803a81fb))) (q (q (w 0x193c32882c50166 0x924390871902fe 0x218401b88528077 0xb1407e40b1816e) (w 0x30340a0846700da 0x2c4313803b0326 0x92438c872101e2 0xe8457c403b81ee)) (q (w 0x3dc01d80b10c4e 0x1b62ba809a8077 0x61204dc03b0c62 0x26c05886411262) (w 0xee35d803b0502 0x26e16d836705e9 0x1c7438d8adb0041 0x3c40d580ad0136)))) (q (q (q (w 0x2c607388468137 0x2142059c0eb1075 0xec42788490156 0x19fc1a1403b901a) (w 0x212c023803a81cf 0xa60d680288077 0x1aec42480f7901a 0x212c40f804d01fb)) (q (w 0x212c40f80468207 0x40e08180b1021b 0x124c08bc9a503b1 0x19ec2f985bb04aa) (w 0x40c42880270d1e 0x207c01d8849109e 0x1aec01488168077 0x87a014c8990112))) (q (q (w 0x11342dd873b017a 0x205c01581c9035a 0xa44368191016a 0xae01d82390112) (w 0xac0ac8151008d 0xdb462e402b8076 0xee03986bb01ee 0x214405580e71019)) (q (w 0xac03981c90076 0x1cec01e403b8112 0x7240c881ad001e 0x3c0848816801f) (w 0xec427802910da 0x3e015825f0112 0x18c418283cf0ca5 0x26c0248a930552))))) (q (q (q (q (w 0xa62fd884b0356 0x934037806b08b9 0xad42fd82290446 0xa2015c1dd0486) (w 0x207c01580b1103e 0x434007808900e6 0xba015c08900e6 0x17ec15f884b103e)) (q (w 0x211c0a988f6805f 0x2144013801d005e 0x224007802b00e6 0x762fe809c801f) (w 0x2dd40d580ef01b1 0xbe53c884e8057 0xf3c182400f801e 0x3a404d807900fa))) (q (q (w 0x3c40d580491526 0x3c425881f0bea 0x214423180f28077 0x3c2e881ad0076) (w 0x6b40c1403b901a 0x5ec01380c10ada 0x3c01d802d0002 0x3c40ef80288077)) (q (w 0x37440f88510053 0xa201ec03b0002 0xa61f6802b07da 0x302015c1591095) (w 0xf4013802b0052 0xfb402640298076 0x440f804c8077 0xee01580290076)))) (q (q (q (w 0x30201ec02b008d 0x207c01e4047804e 0xa401d80470002 0xc00080ea8053) (w 0x298401dc22f0162 0x1264049403d8052 0x16ac11384130cd2 0x35c36c827d019a)) (q (w 0x14144288bef113e 0x11c1178001002e 0xa401d83b7007a 0x3e017800f0ba2) (w 0x9c4224029848e 0x185c0cd8b98805f 0x14fc0ab403b83b6 0xf5401d80ca807b))) (q (q (w 0x69c4ed404986fa 0x2ee466789b10442 0x13634186290bea 0x122035c00f01fa) (w 0x25ec007802f08c6 0x29e4425806b001e 0x15fc21c8b1e8093 0x1c02585030542)) (q (w 0xab423d86fb00ea 0x8c1fb8261077e 0x2bc41c981231282 0xedc3f58c59033a) (w 0x3c02483710366 0x12407d800e800f 0x7420483ba8047 0x3c34d81910b76))))))) (q (q (q (q (q (q (w 0xa60038029108e 0x182417a865f00ad 0x14dc2a58285072e 0x265461c83c301ea) (w 0xdc401488490bea 0x207c42580f1001e 0x1e02481a9000e 0x1c013897b1089)) (q (w 0x72003c023001e 0x13414588490a56 0x203200ec00f1096 0x3c07d80138026) (w 0x185c11a401d803a 0x2aac2b3852b03b6 0x207c06140238466 0x1c014c84b108e))) (q (q (w 0x7a200ec00f003a 0x87c2dd85fd1382 0x15f45ac84608093 0x7653c801c8097) (w 0x2fc0e080710efd 0x9c166405790a2 0xe4406805700d7 0x7600e8007001e)) (q (w 0xe6054865b1361 0x1c007801d0051 0x3e3cd800794f2 0x542498211022d) (w 0x16ec05b818504aa 0x435d867f0322 0x76003800f053e 0x64404c823f0139)))) (q (q (q (w 0x1e9c003829f0392 0x86200ec007003a 0x10242e380e50b6e 0x26c40a586170336) (w 0x86c5dc86830c52 0x8dc14f85050f42 0x74116879f0006 0x10a014c00f000e)) (q (w 0x33407084451782 0x1414204801501a6 0x1c0018237053e 0x16743694043801e) (w 0x334204809d17d2 0x1e4c36e8069017e 0x29414f85050086 0x3c00e8003046e))) (q (q (w 0x66c00380290f4e 0x36a00ec0070f3a 0x16ec20485c70c2e 0x1e9a014c191003a) (w 0xa401387990106 0x7400387a10436 0x36c01d82ee8053 0xa543cc837d0a86)) (q (w 0x3c00e80290f3e 0xb411b401d800e 0x1c007801d0053 0x3342048048803b) (w 0xa7c00e8505002a 0x13201dc0070f3a 0x1e7c3cd80290f42 0x1e4a021c0070076))))) (q (q (q (q (w 0x12600e8007043a 0x182425984190145 0x11cc29b8a630872 0x1e7c10d86a10d3e) (w 0xdf40e0876d0076 0x12402187a7017e 0x102407287a10e36 0xe43ce829f0a0a)) (q (w 0x74003879b0052 0x202432d865f02d6 0x74282840906fa 0x1e7414f879b0052) (w 0xee003803b0f3e 0xf4200864b1969 0xff418c871d0c4e 0xec3d0821b0096))) (q (q (w 0x1e645038aab0072 0xa400e85fb0842 0x1ba2021c007001e 0xcc04b843f0996) (w 0x7a416481f30902 0x87c39d84350b8e 0x1e9c2fe85bb0812 0x1a6c01d867f0086)) (q (w 0xa400e84210f32 0x8a019c007001e 0x1024014812901c2 0x7400784210f32) (w 0x60428e4023800e 0x1c74464803109a6 0x2c42018c56f0b2a 0x12d438e88c9007a)))) (q (q (q (w 0x86c328864f0552 0xec02f80390f42 0x3c01485fb0046 0x164a021c007003a) (w 0x1c7401e869d157e 0x1e8410d80430c5a 0x1e7c011805f0072 0x7401485fb0066)) (q (w 0xec007856f000e 0x65401e80308087 0x93a018c6190e3a 0xaa40b581fb0b6e) (w 0x8c02186170062 0xcc3cf805f0812 0x1e6401d87a10436 0xa42fd80390842))) (q (q (w 0x1e00e8007001e 0x2440138bab03cd 0x6142528161007e 0x1c0d781c9016e) (w 0xfda007c8490322 0x1a00ec2c30342 0x2eac0fb40238022 0x6bc0e480b7094a)) (q (w 0x9c0c88007030a 0x743c140298046 0x22428381af0116 0xa4003801f059e) (w 0x414408401d801e 0x7c01482cf003a 0x29a007c007001e 0x60a00ec0070262)))))) (q (q (q (q (q (w 0x1334006401f8ada 0x211414a8862801b 0xc60148023004a 0x217400ec01d1079) (w 0x202c006814e8067 0xa40198c950ada 0x61a006c0310046 0x8c006816114be)) (q (w 0x9c2006c031000e 0x8c00680b514c2 0x74007400d8062 0xc4011802910ba) (w 0x6bc2c08182801f 0x3e003800f0062 0x224016801f0165 0xc400683b7001e))) (q (q (w 0xa40118007035e 0x3e0118100801b 0x2984428401d801a 0xa40118025001a) (w 0x7fc3898a84803f 0x1b4002868900a2 0x2de44ed8225042e 0x86c4c580550c52)) (q (w 0x9442880070262 0x2c401488491096 0x74011800d003e 0xa400688490bea) (w 0x360118838800b 0x11c003810b02c1 0x7600684df109e 0x11c00e8a610025)))) (q (q (q (w 0x3c427800d09be 0x9c5308844801b 0x3e00680090046 0x34438982430069) (w 0x14c40cc84490042 0x86c4bb83ef0a82 0xcc4180883f0262 0x2cc2b68007029e)) (q (w 0x240028027108a 0x3e011800f001a 0x16044bb81751629 0xa5c00381310436) (w 0x1a0c1be86a10a6e 0x240118027108a 0x142fd800f001a 0x640e68088800b))) (q (q (w 0x4443287a5109e 0x444ab4007800a 0x23fc506843c801b 0x4fc007c0e100ce) (w 0x1414066800d0276 0x213c0cb8409002a 0x443d2800710b2 0x1c09b8816800f)) (q (w 0x2d0c0424007800a 0xb8406784090336 0x3600280bb0372 0x761df8a7d0275) (w 0x2ec02e81c70019 0x5fa00fc005000e 0x241c22a84b500fe 0xafc6668bcd14ba))))) (q (q (q (q (w 0x21aa010c629032e 0x6ac09d811b1316 0x5ec23e826701c2 0x137c00c80890042) (w 0x43cd801f0bf6 0x1435d8011000e 0xafc04789068043 0x1a3c2fd881f036e)) (q (w 0x8e00088510cfa 0x99c03086db0349 0xb8433e802302f6 0x137c01088510032) (w 0x1c000879b003e 0x86002802b0022 0x267c247861708a9 0x1415f840916be))) (q (q (w 0x10400d81c28047 0x123c42881d90c3e 0x267c011817d021e 0x224204850516be) (w 0x2c400b80370032 0x4400f8021108e 0x600280070002 0x1e00280950f35)) (q (w 0x5e26985370189 0x1415381070615 0x18642a5893c8037 0x360ea800c803f) (w 0x140dc826b015e 0x1406a879a8043 0x14c13980448047 0x99c26e876700c6)))) (q (q (q (w 0x324000402581f2 0x92014c023010e 0x54282817d019a 0x1a6c00880a50812) (w 0x1417080210002 0x38c02c40118052 0xee40568065080e 0x20402940218356)) (q (w 0x7540dc81d7022a 0x340ec4025800a 0xb840dc84dd0036 0x2122006c005019e) (w 0x207c00c80010482 0x37c000401b800a 0xae50480008053 0x7e426d835f1639))) (q (q (w 0x19f41a28a15025e 0x99c00588510222 0xac424880d00c2 0x150c17080190262) (w 0x1400083b90ac6 0x762005c00d0052 0x99c0be834509ba 0x2034282801b10a2)) (q (w 0x141708409108e 0x4400680290016 0x406f800c8017 0x10c441688348037) (w 0xee43dc856d0042 0x34098869b0a86 0x86002801b0002 0x8400c8caf10a5)))))))) (q (q (q (q (q (w 0xa600280110016 0x1a0c50d801705ad 0xa3c0ec4017803e 0xb84030826709ba) (w 0x7e002840902fa 0x7c4098807002d 0x12c2828015019a 0x4400580010036)) (q (w 0x300c58e40178052 0x30b41af852b0636 0x9dc18a81f909b2 0x107c1a28a15025e) (w 0x216c03082670cfa 0x434d8853101e 0x600282e10032 0x48c050800f15b1))) (q (q (w 0x141400a80cd0812 0x8400b81310002 0x17ec00580110036 0x141334001801a) (w 0x36002805a8017 0x11fa007c00500b9 0x142534011800a 0x5e0028018802b)) (q (w 0x33a00cc0050089 0x14027401b800a 0x8600281b8803f 0x2ea014c00501fd) (w 0x14135402b800a 0xc60138850800b 0x762019c0270f4d 0x8400d80150052)))) (q (q (q (w 0x57401280330053 0xc00480870be6 0x1c015801b0002 0x1ec10481e48007) (w 0x400a802908a6 0x1e0e380210036 0x71c003801d0f31 0x384015835f001e)) (q (w 0x40cb8021000a 0xbc2fa809e800f 0x20f441c881b107e 0x40038843002e) (w 0xefc0e38a7c800f 0x2d4011800f0276 0xac1af8001005a 0x65c010800501c2))) (q (q (w 0x23403b4009800e 0x384015835f002e 0x1c0048021000a 0xc62e806a8013) (w 0x65c015835f0002 0x9c2001c009000e 0xc00d80010022 0x79421b8018800f)) (q (w 0x202c006818f038e 0x14015801b0002 0x250a004c0030042 0x36406885105da) (w 0x3414a876f10a5 0x3e0008026801b 0xac1af80170019 0xc010800501c2))))) (q (q (q (w 0x240008007016a 0x31c0c34005801e 0x240018001000a 0x218a002c16f0007) (w 0xbc001801701da 0xc2003c0270002 0x4002802f0842 0x3b43cf40058006)) (q (w 0x1e62004c003002e 0x14000880b003e 0x20442fc814e801b 0x5c0008009003e) (w 0x8c00680050006 0x3600088388013 0xc40f80b9108d 0x2600680091096))) (q (q (w 0x2400280010025 0x17e400583008013 0x441e880b0226 0x10840018005002e) (w 0x552006c0090006 0xc00b82cf0bf2 0x340c380010016 0xe00280010012)) (w 0x400180070011 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h36 h44 h56 h58 h59 h60 h64 h91 h100 h107 h114 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4045,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z962 u27 27),Z1730,(R u100 Z2683 100)⟩,⟨Z178,Z1129,(R u101 Z1939 101),Z3105⟩,⟨Z479,Z1326,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3488⟩,⟨(R u15 Z725 15),Z1527,(R u15 Z2401 15),Z3909⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4084 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1797 100),(R u114 Z2797 114)⟩,⟨(R u15 Z308 15),Z1180,(R u101 Z1988 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z517 15),(R u91 Z1390 91),(R u101 Z2310 101),Z3546⟩,⟨(R u15 Z785 15),(R u15 Z1569 15),Z2470,Z3934⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1041,(R u100 Z1868 100),(R Z2854 u120 120)⟩,⟨Z404,(R u56 Z1201 56),Z2046,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1449 21),(R u14 Z2344 14),Z3651⟩,⟨Z823,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u114 Z2580 114),(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4152,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u101 Z1901 101),(R u57 Z2928 57)⟩,⟨Z459,(R u121 (R u91 Z1265 91) 121),Z2135,(R (R Z3311 u120 120) u124 124)⟩,⟨Z617,Z1501,(R Z2380 u78 78),Z3823⟩,⟨(R Z906 u50 50),Z1653,(R (R Z2619 u59 59) u179 179),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4066,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z970 91),(R u114 (R u100 Z1752 100) 114),(R u37 (R u21 Z2716 21) 37)⟩,⟨(R u100 Z183 100),(R u21 Z1140 21),Z1958,(R u57 Z3117 57)⟩,⟨Z499,(R Z1337 u122 122),(R u100 Z2264 100),Z3498⟩,⟨(R u15 Z734 15),Z1539,(R (R Z2430 u79 79) u107 107),Z3917⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4090,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1015 u28 28) u148 148),(R Z1817 u107 107),(R u56 Z2811 56)⟩,⟨(R (R Z348 u69 69) u79 79),(R u56 Z1189 56),(R u101 Z1998 101),Z3198⟩,⟨(R u15 Z530 15),(R u91 Z1421 91),Z2325,Z3560⟩,⟨(R u14 Z789 14),Z1583,Z2477,Z3981⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4126 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R u56 Z2863 56)⟩,⟨(R u1 Z414 1),Z1216,(R Z2061 u120 120),Z3247⟩,⟨Z596,(R u21 Z1461 21),(R u14 Z2348 14),Z3666⟩,⟨Z830,Z1636,(R (R u114 Z2589 114) u122 122),Z4004⟩⟩,⟨⟨⟨Z146,Z4160,Z146,Z146⟩,(R u21 Z1083 21),(R u37 Z1907 37),(R u121 Z2937 121)⟩,⟨(R u14 Z465 14),(R u121 (R u91 Z1277 91) 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3317⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1507,(R u15 Z2386 15),Z3870⟩,⟨(R u114 Z922 114),Z1657,Z2641,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z980 91),Z1756,(R u101 (R u85 Z2742 85) 101)⟩,⟨(R u100 Z187 100),(R u85 Z1156 85),(R u37 Z1969 37),(R u121 Z3137 121)⟩,⟨(R Z506 u78 78),(R u91 Z1372 91),(R u37 Z2278 37),Z3505⟩,⟨Z777,(R Z1550 u78 78),Z2444,Z3923⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1024,(R u100 Z1850 100),(R u56 Z2815 56)⟩,⟨Z372,Z1193,(R u56 Z2019 56),(R Z3205 u122 122)⟩,⟨Z565,(R u91 Z1426 91),(R u14 Z2333 14),Z3635⟩,⟨(R u14 Z793 14),(R u91 Z1592 91),Z2485,Z3987⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4132 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R u101 Z1889 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u65 Z434 65),Z1225,(R u57 Z2074 57),Z3260⟩,⟨Z603,(R u85 Z1475 85),Z2361,Z3690⟩,⟨(R u21 (R u1 Z849 1) 21),Z1642,Z2594,Z4013⟩⟩,⟨⟨Z158,(R u85 Z1105 85),(R u37 Z1912 37),(R u121 Z2941 121)⟩,⟨(R u14 Z471 14),Z1305,(R Z2164 u122 122),Z3322⟩,⟨(R u14 Z683 14),Z1513,Z2390,Z3899⟩,⟨(R u114 Z927 114),(R u37 (R u1 Z1672 1) 37),Z2646,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,Z1782,(R u56 Z2767 56)⟩,⟨(R u14 Z262 14),(R u85 Z1167 85),(R Z1983 u167 167),Z3155⟩,⟨(R Z511 u78 78),(R u91 Z1384 91),(R u37 Z2290 37),Z3521⟩,⟨(R u15 (R u14 Z781 14) 15),Z1557,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3929⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4114 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1037,(R u100 Z1861 100),Z2850⟩,⟨Z400,(R u56 Z1197 56),(R u56 Z2031 56),(R Z3210 u122 122)⟩,⟨(R (R Z586 u28 28) u140 140),Z1434,Z2340,Z3644⟩,⟨Z797,Z1614,(R Z2511 u50 50),Z3992⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4139,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1069 85),(R u101 Z1894 101),(R u57 Z2924 57)⟩,⟨(R u65 Z446 65),Z1235,(R u121 Z2100 121),Z3293⟩,⟨Z613,(R u85 Z1490 85),Z2372,Z3774⟩,⟨(R u85 (R u65 Z875 65) 85),Z1647,Z2613,Z4017⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1109 85),(R u101 Z1935 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z475,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2169 u122 122),Z3328⟩,⟨(R (R u14 Z692 14) u142 142),(R u14 Z1517 14),(R u15 Z2395 15),Z3904⟩,⟨Z936,(R u101 (R u65 Z1698 65) 101),(R u60 Z2656 60),(R Z4040 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z967 91),(R (R Z1735 u36 36) u50 50),(R u114 (R u100 Z2689 100) 114)⟩,⟨Z179,(R u21 Z1130 21),(R u101 Z1940 101),(R u57 Z3106 57)⟩,⟨Z488,Z1328,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491⟩,⟨(R u15 Z727 15),Z1530,(R u15 Z2402 15),Z3911⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4085,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1798 100),(R u114 Z2798 114)⟩,⟨(R u15 Z309 15),Z1182,(R u101 Z1995 101),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u15 Z519 15),(R u91 Z1391 91),(R u101 Z2313 101),Z3551⟩,⟨(R u15 Z786 15),(R u15 Z1573 15),Z2471,Z3935⟩⟩,⟨⟨⟨Z87,Z4122,Z87,Z87⟩,(R u21 Z1044 21),(R u100 Z1869 100),(R Z2855 u120 120)⟩,⟨Z405,(R u56 Z1202 56),(R u100 Z2048 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z592,(R u21 Z1452 21),(R u14 Z2345 14),Z3661⟩,⟨(R (R Z824 u78 78) u79 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u114 Z2583 114),Z3999⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u14 Z460 14),(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u15 (R u14 Z619 14) 15),(R u14 Z1503 14),Z2382,Z3854⟩,⟨(R Z908 u50 50),Z1654,Z2627,(R Z4024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4068,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z971 91),(R u100 Z1753 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z184,(R u21 Z1141 21),(R u37 Z1959 37),(R u57 Z3118 57)⟩,⟨Z500,(R Z1338 u122 122),(R u100 Z2267 100),Z3500⟩,⟨(R u15 Z736 15),Z1541,(R (R Z2434 u79 79) u107 107),Z3920⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,(R u100 Z1845 100),(R u56 Z2812 56)⟩,⟨(R (R Z352 u69 69) u79 79),Z1190,(R u101 Z1999 101),Z3199⟩,⟨(R u91 Z541 91),(R u91 Z1422 91),Z2329,Z3609⟩,⟨(R u14 Z790 14),(R u91 Z1584 91),Z2482,Z3982⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4127 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),(R u37 Z1879 37),(R u56 Z2869 56)⟩,⟨(R u1 Z420 1),Z1219,Z2064,Z3252⟩,⟨Z598,(R u21 Z1462 21),(R u14 Z2349 14),Z3668⟩,⟨(R u21 (R u1 Z836 1) 21),Z1637,(R (R u114 Z2591 114) u122 122),Z4006⟩⟩,⟨⟨⟨Z149,Z4161,Z149,Z149⟩,(R u21 Z1085 21),(R u37 Z1908 37),(R u121 Z2938 121)⟩,⟨(R u14 Z466 14),(R u121 Z1280 121),Z2147,Z3318⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u14 Z1510 14),Z2387,Z3872⟩,⟨Z923,Z1658,Z2642,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,(R u114 Z1757 114),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z247,(R u85 Z1157 85),(R u37 Z1970 37),(R u121 Z3138 121)⟩,⟨(R Z507 u78 78),(R u91 Z1373 91),(R u37 Z2281 37),Z3506⟩,⟨(R u15 (R u14 Z778 14) 15),(R Z1551 u78 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3925⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1026,(R u100 Z1854 100),Z2823⟩,⟨Z373,Z1194,(R u56 Z2021 56),(R Z3206 u122 122)⟩,⟨Z566,(R u91 Z1428 91),Z2335,Z3639⟩,⟨Z794,(R u91 Z1597 91),Z2486,Z3988⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1065 85),(R u101 Z1890 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u65 Z437 65),(R Z1230 u120 120),(R u57 Z2076 57),Z3261⟩,⟨Z604,(R u85 Z1481 85),Z2366,Z3691⟩,⟨(R u85 (R u65 Z862 65) 85),Z1643,Z2600,Z4014⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1106 85),(R u37 Z1913 37),(R u121 Z2942 121)⟩,⟨(R u14 Z472 14),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2166 u122 122),Z3323⟩,⟨(R u14 Z684 14),(R u14 Z1514 14),(R u15 Z2391 15),Z3900⟩,⟨(R u114 Z928 114),(R u37 (R u1 Z1677 1) 37),Z2647,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4081,(R u65 Z32 65),(R u65 Z32 65)⟩,Z990,Z1785,(R u56 Z2768 56)⟩,⟨(R u14 Z264 14),(R u85 Z1168 85),(R u101 Z1985 101),Z3158⟩,⟨Z512,(R u91 Z1387 91),(R u37 Z2291 37),Z3524⟩,⟨(R u15 Z782 15),(R u15 Z1561 15),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3930 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1038,(R u100 Z1865 100),Z2851⟩,⟨Z401,(R u56 Z1198 56),(R Z2033 u36 36),Z3211⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1437,Z2341,Z3645⟩,⟨Z820,(R (R Z1627 u28 28) u160 160),(R u121 (R u114 Z2516 114) 121),Z3995⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1073 85),(R u101 Z1895 101),(R u57 Z2925 57)⟩,⟨(R u65 Z447 65),(R u57 Z1242 57),(R u121 Z2109 121),Z3294⟩,⟨Z614,(R u85 Z1493 85),Z2376,Z3811⟩,⟨Z883,Z1649,(R (R Z2615 u59 59) u179 179),Z4019⟩⟩,⟨⟨Z175,(R u85 Z1110 85),(R u101 Z1936 101),(R u121 Z3036 121)⟩,⟨(R u14 Z476 14),Z1319,Z2188,Z3351⟩,⟨(R (R u14 Z694 14) u142 142),Z1518,(R u15 Z2398 15),Z3905⟩,⟨Z943,(R u101 (R u65 Z1703 65) 101),(R u60 (R u56 Z2665 56) 60),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,(R u100 Z1749 100),Z2700⟩,⟨Z181,(R u21 Z1131 21),(R u101 Z1941 101),(R u57 Z3111 57)⟩,⟨Z489,Z1331,(R u100 Z2260 100),Z3495⟩,⟨(R u15 Z730 15),Z1533,Z2411,Z3913⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1801 100),(R Z2803 u120 120)⟩,⟨Z333,Z1187,(R u101 Z1996 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z521,(R u91 Z1392 91),(R u101 Z2316 101),Z3557⟩,⟨(R u15 Z787 15),(R Z1575 u27 27),Z2472,Z3938⟩⟩,⟨⟨⟨Z88,Z4123,Z88,Z88⟩,(R u21 Z1052 21),(R u100 Z1870 100),(R Z2856 u120 120)⟩,⟨Z406,Z1203,Z2052,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z594,(R u21 Z1456 21),Z2346,Z3663⟩,⟨(R (R Z825 u78 78) u79 79),Z1634,(R u114 Z2586 114),Z4000⟩⟩,⟨⟨⟨Z139,Z4158,Z139,Z139⟩,(R u21 Z1080 21),Z1905,(R u121 Z2935 121)⟩,⟨Z462,(R u121 Z1271 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u15 (R u14 Z621 14) 15),Z1504,Z2383,Z3866⟩,⟨Z920,Z1655,Z2629,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4069 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,(R u114 (R u100 Z1754 100) 114),(R u37 (R u21 Z2720 21) 37)⟩,⟨(R u100 Z185 100),(R u21 Z1142 21),(R u37 Z1960 37),Z3129⟩,⟨Z501,(R Z1339 u122 122),(R (R Z2272 u107 107) u124 124),Z3501⟩,⟨(R u15 Z743 15),Z1544,Z2435,Z3921⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1019,(R u100 Z1846 100),(R u56 Z2813 56)⟩,⟨Z359,(R u56 Z1191 56),(R u101 Z2000 101),Z3200⟩,⟨(R u91 Z546 91),(R u91 Z1423 91),Z2330,Z3613⟩,⟨(R u14 Z791 14),(R u91 Z1586 91),Z2483,Z3983⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4128 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1061 85),(R u37 Z1880 37),(R u56 Z2872 56)⟩,⟨(R u1 Z421 1),Z1220,(R u57 Z2067 57),Z3258⟩,⟨Z600,(R u21 Z1464 21),Z2356,Z3670⟩,⟨(R u21 (R u1 Z842 1) 21),Z1640,(R (R u114 Z2592 114) u122 122),Z4007⟩⟩,⟨⟨⟨Z152,Z4167,Z152,Z152⟩,(R u85 Z1103 85),(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨Z469,Z1288,Z2150,Z3319⟩,⟨(R u14 Z677 14),Z1511,Z2388,Z3895⟩,⟨(R u114 Z924 114),Z1659,Z2644,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z982 91),(R u114 Z1758 114),(R u101 (R u85 Z2746 85) 101)⟩,⟨(R u14 Z258 14),(R u85 Z1159 85),(R u37 Z1971 37),(R u121 Z3143 121)⟩,⟨(R Z508 u78 78),(R u91 Z1375 91),(R u37 Z2284 37),Z3517⟩,⟨(R u15 (R u14 Z779 14) 15),Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3926⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4101,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1027,(R u100 Z1859 100),Z2824⟩,⟨(R Z377 u136 136),(R u56 Z1195 56),(R u56 Z2025 56),(R Z3207 u122 122)⟩,⟨Z570,Z1431,(R u14 Z2336 14),Z3641⟩,⟨Z795,(R Z1603 u79 79),Z2487,Z3990⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u101 Z1891 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u65 Z441 65),(R Z1231 u120 120),(R u57 Z2080 57),Z3262⟩,⟨Z609,(R u85 Z1482 85),Z2367,Z3756⟩,⟨(R u85 (R u65 Z868 65) 85),Z1644,Z2606,Z4015⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1107 85),(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨Z473,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2167 u122 122),Z3325⟩,⟨(R u14 Z689 14),Z1515,(R u15 Z2392 15),Z3901⟩,⟨(R u114 Z929 114),(R u37 (R u1 Z1678 1) 37),(R u60 (R u56 Z2652 56) 60),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4082,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,(R Z1787 u36 36),(R Z2778 u50 50)⟩,⟨Z286,(R u85 Z1170 85),(R u101 Z1986 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z513 15),(R u91 Z1388 91),(R Z2299 u173 173),Z3525⟩,⟨(R u15 Z783 15),Z1562,Z2465,Z3931⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4117,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1039,(R u100 Z1866 100),Z2852⟩,⟨Z402,Z1199,(R u100 Z2042 100),Z3231⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1446 u124 124),(R u14 Z2342 14),Z3647⟩,⟨Z821,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u114 Z2571 114),Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1896 101),(R u57 Z2926 57)⟩,⟨(R u65 Z450 65),(R u57 Z1245 57),(R Z2112 u107 107),Z3300⟩,⟨Z615,Z1496,(R Z2377 u78 78),Z3816⟩,⟨Z894,Z1650,(R (R Z2616 u59 59) u179 179),Z4020⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1111 85),(R u101 Z1937 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u14 Z477 14),Z1322,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3352⟩,⟨(R (R u14 Z695 14) u142 142),(R u14 Z1519 14),Z2399,Z3907⟩,⟨Z946,(R u101 (R u65 Z1704 65) 101),(R u114 (R u100 Z2676 100) 114),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4065,(R u1 Z11 1),(R u1 Z11 1)⟩,Z969,(R u114 (R u100 Z1750 100) 114),(R u37 (R u21 Z2710 21) 37)⟩,⟨(R u100 Z182 100),(R u21 Z1133 21),Z1957,(R u57 Z3112 57)⟩,⟨Z495,(R Z1336 u122 122),Z2262,Z3496⟩,⟨(R u15 Z731 15),Z1537,Z2416,Z3916⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4089,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1014 u28 28) u148 148),Z1810,Z2806⟩,⟨Z336,Z1188,(R u101 Z1997 101),Z3186⟩,⟨(R u15 Z525 15),(R u91 Z1393 91),(R u101 Z2320 101),Z3559⟩,⟨(R u14 Z788 14),(R u91 Z1580 91),Z2476,Z3939⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4124 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1057 21),(R u37 Z1873 37),(R u56 Z2862 56)⟩,⟨(R u1 Z408 1),Z1213,(R u100 Z2055 100),(R (R Z3237 u59 59) u191 191)⟩,⟨Z595,(R u21 Z1458 21),(R u14 Z2347 14),Z3665⟩,⟨(R (R Z827 u78 78) u79 79),Z1635,(R (R u114 Z2588 114) u122 122),Z4003⟩⟩,⟨⟨⟨Z141,Z4159,Z141,Z141⟩,(R u21 Z1081 21),(R u37 Z1906 37),(R u121 Z2936 121)⟩,⟨Z463,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u15 (R u14 Z622 14) 15),(R u14 Z1506 14),Z2385,Z3868⟩,⟨Z921,Z1656,Z2639,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4070,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z979 91),(R u114 Z1755 114),(R u101 (R u85 Z2736 85) 101)⟩,⟨(R u100 Z186 100),(R u21 Z1144 21),(R u37 Z1961 37),(R u121 Z3132 121)⟩,⟨Z505,(R Z1340 u122 122),Z2276,Z3503⟩,⟨(R (R u15 Z748 15) u143 143),(R Z1547 u78 78),Z2439,Z3922⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,(R u100 Z1848 100),(R u56 Z2814 56)⟩,⟨Z371,(R u56 Z1192 56),Z2011,Z3204⟩,⟨(R (R Z560 u79 79) u107 107),(R u91 Z1425 91),Z2332,Z3632⟩,⟨(R u14 Z792 14),Z1588,Z2484,Z3984⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4131 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R Z429 u137 137),Z1222,(R u57 Z2070 57),Z3259⟩,⟨Z602,(R Z1470 u157 157),Z2358,Z3689⟩,⟨(R u21 (R u1 Z847 1) 21),Z1641,(R (R u114 Z2593 114) u122 122),Z4008⟩⟩,⟨⟨Z155,(R u85 Z1104 85),(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨(R u14 Z470 14),Z1293,Z2152,Z3321⟩,⟨(R u14 Z678 14),(R u14 Z1512 14),(R u15 Z2389 15),Z3898⟩,⟨(R u114 Z925 114),(R u37 (R u1 Z1666 1) 37),Z2645,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4077,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,Z1765,Z2753⟩,⟨(R u14 Z261 14),(R u85 Z1166 85),(R u37 Z1972 37),(R u121 Z3144 121)⟩,⟨(R Z510 u78 78),(R u91 Z1377 91),(R u37 Z2287 37),Z3519⟩,⟨(R u15 (R u14 Z780 14) 15),(R u15 Z1556 15),(R (R Z2459 u64 64) u176 176),Z3927⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1036,(R u100 Z1860 100),Z2849⟩,⟨Z399,Z1196,Z2026,(R Z3209 u122 122)⟩,⟨Z576,Z1432,(R u14 Z2339 14),Z3642⟩,⟨Z796,Z1606,Z2488,Z3991⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),(R u101 Z1892 101),(R u57 Z2923 57)⟩,⟨(R u65 Z443 65),(R Z1232 u120 120),(R u121 Z2096 121),Z3263⟩,⟨Z612,(R u85 Z1488 85),Z2369,Z3773⟩,⟨(R u85 (R u65 Z873 65) 85),Z1646,Z2610,Z4016⟩⟩,⟨⟨Z172,(R u85 Z1108 85),(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨Z474,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2168 u122 122),Z3327⟩,⟨(R u14 Z690 14),(R u14 Z1516 14),Z2394,Z3903⟩,⟨Z930,(R u101 (R u65 Z1692 65) 101),(R u56 Z2654 56),Z4039⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4083 u107 107),Z35,Z35⟩,Z1005,(R Z1788 u36 36),(R u114 Z2796 114)⟩,⟨(R (R Z298 u69 69) u78 78),(R u85 Z1171 85),(R u101 Z1987 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z516,(R u91 Z1389 91),(R u101 Z2304 101),Z3545⟩,⟨(R u15 Z784 15),(R u15 Z1563 15),Z2469,Z3933⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1040,(R u100 Z1867 100),(R Z2853 u120 120)⟩,⟨Z403,(R u56 Z1200 56),(R u100 Z2044 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1447,Z2343,Z3649⟩,⟨Z822,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u114 Z2579 114),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u101 Z1898 101),(R u57 Z2927 57)⟩,⟨Z455,(R Z1256 u27 27),Z2117,Z3306⟩,⟨Z616,Z1500,(R Z2379 u78 78),Z3817⟩,⟨Z897,Z1652,(R (R Z2618 u59 59) u179 179),Z4021⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1112 85),(R u101 Z1938 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u14 Z478 14),Z1325,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3353⟩,⟨(R (R u14 Z697 14) u142 142),(R u14 Z1520 14),(R u15 Z2400 15),(R Z3908 u107 107)⟩,⟨(R Z957 u27 27),Z1712,(R u114 Z2677 114),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
