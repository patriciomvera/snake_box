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
private def s2612047 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7315365933) (lf 16040714439) (lf 1153061709118554334)) (node (lf 5167521805) (lf 846777897163571364) (lf 6376087635) (lf 126453501706256)) (node (lf 17593863946248) (lf 4362592303) (lf 141302345490593) (lf 123158187999296)) (node (lf 99517413531813) (lf 1695943) (lf 8523735087) (lf 99517413531813))) (node (node (lf 4630683653) (lf 7449468967) (lf 123709085556881) (lf 3252619)) (node (lf 10403094675) (lf 12416622761) (lf 53332555767885) (lf 138548666662936)) (node (lf 6241624085) (lf 35738289143856) (lf 127558517031076) (lf 16912449603)) (node (lf 11342766215) (lf 15638143185) (lf 1007715) (lf 11342766215))) (node (node (lf 4764803079) (lf 3288703017) (lf 414377900465750036) (lf 3211569)) (node (lf 5704458261) (lf 16845856923) (lf 139103053717709) (lf 15436374118)) (node (lf 4362346513) (lf 141300197695649) (lf 1908841) (lf 15772467302)) (node (lf 101716168335525) (lf 1794255) (lf 8389615707) (lf 101716168335525))) (node (node (lf 9740061023700435124228) (lf 3959857203) (lf 122060287918278) (lf 3195219)) (node (lf 954862087049461892) (lf 68723570810925) (lf 140202833862875) (lf 15771959336)) (node (lf 123708011454609) (lf 1859779) (lf 1925347) (lf 123708011454609)) (node (lf 1433773) (lf 14832738501) (lf 139105067180253) (lf 1433773)))) (node (node (node (lf 1597573) (lf 12684992677) (lf 8781650092566125265038) (lf 1148555359906676926)) (node (lf 113811198713999) (lf 846777897163456660) (lf 16846135515) (lf 10200834072)) (node (lf 88520954912905) (lf 8523341871) (lf 8302034753247350751392) (lf 138551351017536)) (node (lf 12148088997) (lf 15503777927) (lf 140203773452463) (lf 12148088997))) (node (node (lf 11074084997) (lf 12819226791) (lf 6107603027) (lf 3178761)) (node (lf 12013723795) (lf 12416524441) (lf 6510321741) (lf 12080021539)) (node (lf 4228128791) (lf 106115691421873) (lf 56631493189671) (lf 123159530176596)) (node (lf 15503581351) (lf 1044953874094915720) (lf 811059) (lf 15503581351))) (node (node (lf 13355786375) (lf 3288670225) (lf 990910679573217428) (lf 3293509)) (node (lf 3556941829) (lf 4362575931) (lf 1135030266232520908) (lf 16912449571)) (node (lf 4362346521) (lf 9445602264933595545760) (lf 860201) (lf 16913358972)) (node (lf 101716168335497) (lf 1053962173398220994) (lf 17114833147) (lf 101716168335497))) (node (node (lf 10268778631) (lf 12148170899) (lf 122059885166742) (lf 3252619)) (node (lf 1677910023) (lf 139101174472891) (lf 17114587355) (lf 12080144436)) (node (lf 319523) (lf 1679557) (lf 8389500973) (lf 319523)) (node (lf 1433763) (lf 8707854109071898083468) (lf 1153060609606779068) (lf 1433763)))) (node (node (node (lf 1335443) (lf 15906349229) (lf 6510223437) (lf 141304224555201)) (node (lf 6493974569610265067656) (lf 12013854871) (lf 9224371956933029675162) (lf 105563317338136)) (node (lf 7969714099905612644488) (lf 17114341567) (lf 9445746396616225063072) (lf 15033172035)) (node (lf 12148056197) (lf 14564253893) (lf 1144045712696787118) (lf 12148056197))) (node (node (lf 13221601413) (lf 16040452239) (lf 14698586323) (lf 3227943)) (node (lf 1677893651) (lf 106115288604825) (lf 8389369941) (lf 1597475)) (node (lf 6375858199) (lf 141300197744801) (lf 495453140528185382) (lf 138552693194836)) (node (lf 22542605918217) (lf 876623) (lf 2056403) (lf 22542605918217))) (node (node (lf 13356032135) (lf 106114751783057) (lf 14967054547) (lf 3162443)) (node (lf 117110136283283) (lf 8389107771) (lf 69825498701915) (lf 98967321215016)) (node (lf 6510092321) (lf 1597507) (lf 1908905) (lf 6510092321)) (node (lf 8560081976655523119240) (lf 7315529805) (lf 17114816699) (lf 8560081976655523119240))) (node (node (lf 92919001325701) (lf 1482805) (lf 1843417) (lf 9663963152)) (node (lf 10268893319) (lf 139101174472877) (lf 53332690051153) (lf 126455917625396)) (node (lf 1368227) (lf 1613957) (lf 15906480301) (lf 1368227)) (node (lf 1925307) (lf 7449747535) (lf 69826438225983) (lf 1925307)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 14027448465) (lf 3162371)) (node (lf 7674638256168252850312) (lf 101167016493206) (lf 6510321755) (lf 123155503644696)) (node (lf 7969822190145161560200) (lf 1144019871287689390) (lf 15906709701) (lf 876611)) (node (lf 56627600613383) (lf 15637995657) (lf 60480388137040) (lf 56627600613383))) (node (node (lf 7231862348606289805445) (lf 3288719401) (lf 1744981) (lf 3244331)) (node (lf 5704425491) (lf 12685107355) (lf 139103053766869) (lf 14228414548)) (node (lf 794657) (lf 106115557105825) (lf 1071984270166999238) (lf 15772418144)) (node (lf 468396903785332744) (lf 1679555) (lf 1728691) (lf 468396903785332744))) (node (node (lf 13745036271621) (lf 106114751733905) (lf 14967054487) (lf 3342667)) (node (lf 117110136283269) (lf 4362575917) (lf 8523620447) (lf 116559507521576)) (node (lf 53330676293649) (lf 811075) (lf 876643) (lf 53330676293649)) (node (lf 876589) (lf 7315628109) (lf 68727664902204) (lf 876589))) (node (node (lf 10268844169) (lf 32988905898004) (lf 14564368537) (lf 105562780467216)) (node (lf 1253401) (lf 1135011022429913260) (lf 53332622934048) (lf 139650057355316)) (node (lf 29140078370853) (lf 14295801989) (lf 8523735143) (lf 29140078370853)) (node (lf 4094042157) (lf 14027448519) (lf 69826371108926) (lf 4094042157))))) (node (node (node (node (lf 1106053) (lf 11879686309) (lf 13893165199) (lf 1153061709118554302)) (node (lf 94567664820356) (lf 846777897163571348) (lf 6376087579) (lf 15771762704)) (node (lf 17593863929864) (lf 69823350956079) (lf 123709890961617) (lf 126456722931776)) (node (lf 95119098552453) (lf 13893165191) (lf 69826438291535) (lf 95119098552453))) (node (node (lf 4630814725) (lf 11879702695) (lf 15101206673) (lf 3293443)) (node (lf 12013707411) (lf 12416622745) (lf 68725987057749) (lf 139648178307096)) (node (lf 414348759649124364) (lf 35738289143840) (lf 129757540286628) (lf 16913031292)) (node (lf 15503532199) (lf 1044953874766020804) (lf 1007699) (lf 15503532199))) (node (node (lf 4765048839) (lf 4362477613) (lf 50583239688212) (lf 3309875)) (node (lf 29138736029701) (lf 9224227824150620029082) (lf 9298167940976811344076) (lf 1925155)) (node (lf 6509830161) (lf 141300197630113) (lf 860263) (lf 138553901154406)) (node (lf 128104447402149) (lf 1925327) (lf 8389615675) (lf 128104447402149))) (node (node (lf 84122371432583) (lf 3557187603) (lf 122060287918230) (lf 3318163)) (node (lf 954862087250813060) (lf 8389107765) (lf 15101321423) (lf 138549740404776)) (node (lf 123156108083344) (lf 1613893) (lf 2056427) (lf 123156108083344)) (node (lf 1417379) (lf 15906480325) (lf 141304224653533) (lf 1417379)))) (node (node (node (lf 1204359) (lf 11611185293) (lf 1712209) (lf 141304359002337)) (node (lf 113261375774854) (lf 12819308695) (lf 14967070931) (lf 10939990040)) (node (lf 101715631349909) (lf 12953575611) (lf 9445746397716005191840) (lf 139650862661696)) (node (lf 11342749829) (lf 15503843527) (lf 1144045712696983758) (lf 11342749829))) (node (node (lf 13221568645) (lf 11745419407) (lf 5704933395) (lf 3227941)) (node (lf 12013756563) (lf 106115288703145) (lf 8389402717) (lf 12080930868)) (node (lf 6375612439) (lf 106115691421857) (lf 495453140528414790) (lf 126458065109076)) (node (lf 15503515783) (lf 1044953874766020744) (lf 679987) (lf 15503515783))) (node (node (lf 11208351879) (lf 4362477585) (lf 972894631594852500) (lf 3211591)) (node (lf 5704687637) (lf 68723839311931) (lf 1135028616763703500) (lf 16912769148)) (node (lf 6509830169) (lf 9445602264933595480224) (lf 1908967) (lf 17046683755)) (node (lf 101716705222821) (lf 1679437) (lf 16980599003) (lf 101716705222821))) (node (node (lf 11342520455) (lf 1532083) (lf 15101272277) (lf 3187075)) (node (lf 10268893331) (lf 139100906021045) (lf 17114587343) (lf 13087703092)) (node (lf 417827) (lf 13758931077) (lf 13429788191944845393964) (lf 417827)) (node (lf 1532079) (lf 1695823) (lf 1139548160517701820) (lf 1532079)))) (node (node (node (lf 1597587) (lf 15906218125) (lf 6510223377) (lf 141304291885280)) (node (lf 7674566190327676371080) (lf 12819161239) (lf 1810525) (lf 10201096216)) (node (lf 7969822190145161576596) (lf 140200686117039) (lf 1859683) (lf 15033983072)) (node (lf 6641602578041397330052) (lf 15637995717) (lf 7449976913) (lf 6641602578041397330052))) (node (node (lf 11074183301) (lf 8781505959783715618958) (lf 14295916691) (lf 3326247)) (node (lf 29138736029715) (lf 864792845361676440) (lf 8389369933) (lf 1335363)) (node (lf 1318945) (lf 106115557171377) (lf 495452590436827174) (lf 139652204838996)) (node (lf 26940786663433) (lf 876635) (lf 2056371) (lf 26940786663433))) (node (node (lf 7305658333200028598407) (lf 106114751766697) (lf 14564352199) (lf 3195211)) (node (lf 99516071190661) (lf 35738221977645) (lf 6510338139) (lf 105564391079976)) (node (lf 35736342700049) (lf 565315) (lf 1925227) (lf 35736342700049)) (node (lf 8560118005452542083208) (lf 6241755205) (lf 9372081034554964132026) (lf 8560118005452542083208))) (node (node (lf 10268778629) (lf 32988906012708) (lf 15101272217) (lf 10939924496)) (node (lf 1253527) (lf 139100905971885) (lf 53332689952801) (lf 12080472116)) (node (lf 1466531) (lf 14295867589) (lf 139104127393965) (lf 1466531)) (node (lf 1053944579064430754) (lf 6375989319) (lf 69827176546398) (lf 1053944579064430754)))) (node (node (node (lf 2483101701) (lf 4228259887) (lf 123709085573265) (lf 3187075)) (node (lf 1543675923) (lf 104465954029718) (lf 68725718605909) (lf 126454038577176)) (node (lf 12483518610) (lf 1581121) (lf 15637979301) (lf 1925187)) (node (lf 10846892702916925472774) (lf 15638143173) (lf 60480388137008) (lf 10846892702916925472774))) (node (node (lf 1105927) (lf 35737416622097) (lf 50583239802948) (lf 3309867)) (node (lf 46732801122323) (lf 16845873339) (lf 123709890928845) (lf 15033172003)) (node (lf 2214797329) (lf 141300197728433) (lf 1071984270166999206) (lf 138553498501216)) (node (lf 468400752277372936) (lf 1794253) (lf 137454121795762) (lf 468400752277372936))) (node (node (lf 22541666164741) (lf 864788446912544936) (lf 14967005383) (lf 3178833)) (node (lf 810731505810817156) (lf 68723839311917) (lf 8523604059) (lf 123156577386536)) (node (lf 106113677861009) (lf 1614019) (lf 1007723) (lf 106113677861009)) (node (lf 876591) (lf 14027432133) (lf 68727664771132) (lf 876591))) (node (node (lf 11342585993) (lf 103916265447573) (lf 15101272217) (lf 9664225296)) (node (lf 144128933447761928) (lf 1564735) (lf 53332622835744) (lf 12885450816)) (node (lf 29139809902597) (lf 1630279) (lf 7449927759) (lf 29139809902597)) (node (lf 7315267629) (lf 14966989007) (lf 141304358887615) (lf 7315267629))))) (node (node (node (node (lf 1204357) (lf 12685025453) (lf 16040845519) (lf 1153061709118423230)) (node (lf 112161729912964) (lf 828761849185206420) (lf 14967087323) (lf 138548129792016)) (node (lf 88520954929301) (lf 8523358271) (lf 123709890961569) (lf 12885778496)) (node (lf 11611218085) (lf 1892551) (lf 69826438291503) (lf 11611218085))) (node (node (lf 9463472261) (lf 12819243183) (lf 1008921229322190992) (lf 3326211)) (node (lf 14161191059) (lf 12953526441) (lf 6510321749) (lf 11274616867)) (node (lf 414364153214615572) (lf 35738289045536) (lf 129757942939812) (lf 17046683715)) (node (lf 127004935774343) (lf 972891882010476680) (lf 1007667) (lf 127004935774343))) (node (node (lf 10134560903) (lf 35737416572945) (lf 121510330671253) (lf 3350935)) (node (lf 46730922074117) (lf 1548349) (lf 1008927827197329612) (lf 1335403)) (node (lf 6510092321) (lf 7121298999747529801888) (lf 7047274537) (lf 139653412798566)) (node (lf 101716705222823) (lf 1794243) (lf 8523833435) (lf 101716705222823))) (node (node (lf 9731907719) (lf 11289668610479358230546) (lf 118761350283414) (lf 3309933)) (node (lf 1237015) (lf 8389107757) (lf 17114603743) (lf 139649252048936)) (node (lf 1335331) (lf 1459208065340948484) (lf 1941613) (lf 1335331)) (node (lf 1532077) (lf 15906611405) (lf 1153060609606910172) (lf 1532077)))) (node (node (node (lf 1335431) (lf 15906218149) (lf 6510223439) (lf 141304359002305)) (node (lf 44533509398537) (lf 12416508055) (lf 16846151899) (lf 92369177608216)) (node (lf 101715631349897) (lf 140200686117051) (lf 9445746397716005126304) (lf 14227767363)) (node (lf 12148121765) (lf 13893165191) (lf 1144045712696983726) (lf 12148121765))) (node (node (lf 10000375941) (lf 16040452263) (lf 12470404363979179180050) (lf 3309861)) (node (lf 7748434236364146507923) (lf 106115288703129) (lf 68725718556749) (lf 12885426211)) (node (lf 6375858209) (lf 106115691323553) (lf 495453140528414758) (lf 14227955796)) (node (lf 8486285992611741450374) (lf 1044953874766004360) (lf 67076786634802) (lf 8486285992611741450374))) (node (node (lf 11208417415) (lf 91880723694654925561987088) (lf 990909030104334484) (lf 3227975)) (node (lf 99516071190675) (lf 4094124085) (lf 1135030266232471756) (lf 17046683683)) (node (lf 4362346513) (lf 9445602264933327044768) (lf 15638257833) (lf 17047576702)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 16980598971) (lf 6789194545579406164104))) (node (node (lf 84122371432581) (lf 1466515) (lf 1777877) (lf 3219847)) (node (lf 10268893331) (lf 106115557138605) (lf 1144037465621479630) (lf 116560312827956)) (node (lf 811043) (lf 1745093) (lf 16980484301) (lf 811043)) (node (lf 1925295) (lf 5436465223) (lf 1153060608667254972) (lf 1925295)))) (node (node (node (lf 873787397950718084) (lf 8707709976289488437388) (lf 12396644407632502292496) (lf 141304291655872)) (node (lf 7674638247921714299016) (lf 104465954128038) (lf 53332555817045) (lf 13087473688)) (node (lf 7969822186296669536392) (lf 17114325179) (lf 1892579) (lf 15435874371)) (node (lf 1368103) (lf 13356277897) (lf 7449976881) (lf 1368103))) (node (node (lf 13221666949) (lf 1450033) (lf 1794259) (lf 3162411)) (node (lf 46730922074131) (lf 4228358203) (lf 123709890978005) (lf 1597603)) (node (lf 270361) (lf 106115557171361) (lf 131407277777063) (lf 126458870415456)) (node (lf 57727649128457) (lf 12175328519692063703106) (lf 1859795) (lf 57727649128457))) (node (node (lf 1122313) (lf 97318390276241) (lf 14564352151) (lf 3244363)) (node (lf 117108257235077) (lf 4362575925) (lf 69825498701903) (lf 11274838056)) (node (lf 53328528744465) (lf 581699) (lf 893035) (lf 53328528744465)) (node (lf 8560118009301034123400) (lf 7315497029) (lf 2072701) (lf 8560118009301034123400))) (node (node (lf 11342520453) (lf 32988906012692) (lf 1777817) (lf 92368640737296)) (node (lf 1237139) (lf 864795044787683500) (lf 53332555735073) (lf 15772057652)) (node (lf 1859747) (lf 117111747289221) (lf 1135037413930401964) (lf 1859747)) (node (lf 1417261) (lf 7449731143) (lf 69827176546366) (lf 1417261)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 15101206733) (lf 3195139)) (node (lf 5570224147) (lf 104465551376534) (lf 6241869909) (lf 10201423896)) (node (lf 14631002258) (lf 35738356162593) (lf 129757943185604) (lf 1597547)) (node (lf 11745435815) (lf 14564237449) (lf 60480119504944) (lf 11745435815))) (node (node (lf 1543577607) (lf 4362477615) (lf 50583239802900) (lf 3326251)) (node (lf 1677893637) (lf 16845889723) (lf 139103322218709) (lf 15033720928)) (node (lf 4362346521) (lf 106115288670369) (lf 1044962122311188646) (lf 139653010145376)) (node (lf 468400752277356552) (lf 1925325) (lf 2056315) (lf 468400752277356552))) (node (node (lf 22541666230281) (lf 797232803100295312) (lf 14161600663) (lf 3211601)) (node (lf 954846693886673028) (lf 8389140541) (lf 8523604047) (lf 126455112319016)) (node (lf 123705863905425) (lf 1630403) (lf 1941739) (lf 123705863905425)) (node (lf 876603) (lf 14832771277) (lf 68726725247036) (lf 876603))) (node (node (lf 11342651529) (lf 101716973625493) (lf 1794139) (lf 13087408144)) (node (lf 17593863946260) (lf 4362592315) (lf 53332488618016) (lf 13087801408)) (node (lf 10773096719422698307588) (lf 56630151012359) (lf 7449927727) (lf 10773096719422698307588)) (node (lf 4094009381) (lf 16040730831) (lf 141304358756543) (lf 4094009381))))) (node (node (node (node (lf 1335429) (lf 15906250925) (lf 16040714383) (lf 1153061708313116862)) (node (lf 113809185431687) (lf 846776247694688404) (lf 14832853203) (lf 139647641436176)) (node (lf 119307280507029) (lf 8523341883) (lf 9445746397716005191888) (lf 15772155968)) (node (lf 99517145063557) (lf 1630343) (lf 140203773452495) (lf 99517145063557))) (node (node (lf 10000343173) (lf 16040468655) (lf 1728595) (lf 3350935)) (node (lf 10403111059) (lf 12953526425) (lf 68725987057741) (lf 11275624488)) (node (lf 414364153214566412) (lf 35738154827808) (lf 1892455) (lf 17047249022)) (node (lf 11745419399) (lf 1044949476048404616) (lf 811091) (lf 11745419399))) (node (node (lf 11208302727) (lf 4362477609) (lf 990910679573217476) (lf 3178821)) (node (lf 46732801155093) (lf 35738222026805) (lf 1135030266232520916) (lf 1925283)) (node (lf 2214797329) (lf 9445602264933595545776) (lf 7047274537) (lf 16912449643)) (node (lf 128104984289447) (lf 1925339) (lf 8523833403) (lf 128104984289447))) (node (node (lf 92919001325703) (lf 1482931) (lf 122060287819926) (lf 3342701)) (node (lf 1677910035) (lf 106115557187765) (lf 140202833862863) (lf 105565196386356)) (node (lf 303139) (lf 14295867589) (lf 8389501005) (lf 303139)) (node (lf 1925293) (lf 15906480269) (lf 1153060609606910140) (lf 1925293)))) (node (node (node (lf 1597575) (lf 12684992653) (lf 5436465169) (lf 141304358772929)) (node (lf 44533509529617) (lf 12819259543) (lf 14967070875) (lf 98966247473176)) (node (lf 6789122479188201341064) (lf 12953575599) (lf 9445746397715736690848) (lf 14228676692)) (node (lf 11611185285) (lf 15503777927) (lf 1076488969238724782) (lf 11611185285))) (node (node (lf 11074117765) (lf 16040583343) (lf 1745107) (lf 3326245)) (node (lf 1220629) (lf 101716973658265) (lf 6241820749) (lf 12886237248)) (node (lf 6375563287) (lf 141300197744817) (lf 468430992672604198) (lf 15772319828)) (node (lf 1384489) (lf 647245) (lf 2056419) (lf 1384489))) (node (node (lf 13355901063) (lf 106114751783081) (lf 990910679573102740) (lf 3342663)) (node (lf 117108257235091) (lf 68723570860085) (lf 1826911) (lf 17046986878)) (node (lf 6509830161) (lf 9445602263833815416992) (lf 15638257833) (lf 139654889193596)) (node (lf 8560118009301034123428) (lf 6241787981) (lf 17114816731) (lf 8560118009301034123428))) (node (node (lf 9731907717) (lf 12550824083) (lf 14564368537) (lf 83572547584016)) (node (lf 10268893319) (lf 139101174472885) (lf 1843297) (lf 123157382692916)) (node (lf 1351843) (lf 14295801989) (lf 16980484269) (lf 1351843)) (node (lf 1532067) (lf 6376005711) (lf 2089087) (lf 1532067)))) (node (node (node (lf 1089541) (lf 1433647) (lf 15101206735) (lf 141304157438144)) (node (lf 7674638256168252850316) (lf 104465954128022) (lf 68725987057755) (lf 116558433779736)) (node (lf 7969822190145161576584) (lf 17114325167) (lf 15638225061) (lf 15436636262)) (node (lf 56628003282983) (lf 14564253833) (lf 7449747505) (lf 56628003282983))) (node (node (lf 13221798021) (lf 35737416622121) (lf 1728659) (lf 3195179)) (node (lf 3556941843) (lf 12819341499) (lf 139103322218715) (lf 14227767331)) (node (lf 532513) (lf 141300197728441) (lf 131407143297191) (lf 15033262176)) (node (lf 468400752277372964) (lf 1695949) (lf 1859763) (lf 468400752277372964))) (node (node (lf 22541666164743) (lf 106114751766673) (lf 14967054535) (lf 3293515)) (node (lf 117110136316053) (lf 68723839311925) (lf 6510338127) (lf 13087604776)) (node (lf 53330676293657) (lf 680003) (lf 909419) (lf 53330676293657)) (node (lf 8560118009301034107016) (lf 5167947789) (lf 68727664902236) (lf 8560118009301034107016))) (node (node (lf 92919001391241) (lf 29140413874196) (lf 15101272277) (lf 98965710602256)) (node (lf 1237127) (lf 1135012671898730668) (lf 53332622934096) (lf 138550545711156)) (node (lf 1351717) (lf 13758931077) (lf 1957999) (lf 1351717)) (node (lf 3288703013) (lf 7449862223) (lf 69827176415294) (lf 3288703013)))) (node (node (node (lf 2483200005) (lf 4228243495) (lf 14027432081) (lf 3227907)) (node (lf 10134659219) (lf 12953526453) (lf 8389369947) (lf 15771828248)) (node (lf 14631256219) (lf 292768064666468384) (lf 129757943185572) (lf 1925315)) (node (lf 127005338443943) (lf 15637979273) (lf 59380607877168) (lf 127005338443943))) (node (node (lf 2617319431) (lf 35737416605737) (lf 46734747664404) (lf 3178801)) (node (lf 3556974613) (lf 12550824091) (lf 139103322218701) (lf 15435874339)) (node (lf 6509830169) (lf 141300197695665) (lf 1071983720075411622) (lf 15435915366)) (node (lf 97318121824421) (lf 1695939) (lf 8523849851) (lf 97318121824421))) (node (node (lf 9739988966106397196292) (lf 1466419) (lf 14966907031) (lf 3244369)) (node (lf 954862087250813074) (lf 4094074925) (lf 15101321435) (lf 11275165736)) (node (lf 123708011454617) (lf 1728707) (lf 1958123) (lf 123708011454617)) (node (lf 10994736881380318609442) (lf 15906513101) (lf 141304224768189) (lf 10994736881380318609442))) (node (node (lf 1140957189) (lf 103915996881045) (lf 6376104027) (lf 116557896908816)) (node (lf 13745371906056) (lf 69823350956091) (lf 123710025212065) (lf 116561118134336)) (node (lf 10773132750418740527108) (lf 1468216364241534982) (lf 8523735119) (lf 10773132750418740527108)) (node (lf 7315234853) (lf 14966972615) (lf 140204578824383) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17da3a8c267052d 0x168c21d47538b7e 0xc4c0f947558bae 0x168c2fb430d861a) (w 0x1d6606382748eaf 0x17d23adc4eb08c1 0x624143475d8af2 0x1d862d886008ebf)) (q (w 0x119a3b1c5c90bc9 0x112a3b2c4e30702 0x9d23b3c0d906de 0x6240e94769817e) (w 0x172430685e88ed7 0x16723b7c2ef0edb 0xe1c02947718a86 0x1dce2a886d280a7))) (q (q (w 0x1b4a3bac5510a39 0x1a423bbc2a70552 0x1dde3bb868d054a 0x1de61c281a30a79) (w 0x14f23bdc6d30e06 0x153c381477d870a 0x11923bdc6d30ef6 0xd9c223477f870a)) (q (w 0x1e0e2e485e68f03 0x13943c2c38708cd 0x1e2612981f28f0f 0xed431d86630cad) (w 0x68414c478b83be 0x1e3e1c380148f1b 0x18f60ef86270c79 0xa5a3c8c42f0891)))) (q (q (q (w 0xbec192479384da 0xa8c15486d08f2b 0xea41ed83aa8f2f 0x80e10181f28f33) (w 0xa6a3cdc2a90dbd 0xc540f9479d833a 0x1bbc0af86e6862b 0x1e3e1ae878e8f3f)) (q (w 0x17a23d0c5b908c9 0x5c40e947a38a02 0x137c3c247a582de 0x1e9e2e285f68f0b) (w 0x12423d4c5b90531 0x18ec0ef47ab8b96 0x5c40b982988c77 0x1ebe25585da8f5b))) (q (q (w 0x45a3d8c36d0895 0xf7c28e47b380f2 0x1ede2d582748f6b 0x13e23dcc247064d) (w 0xc1419247bb828a 0x1efe2e486008f7b 0x18e43e0c6690c3d 0xd8c28e47c38002)) (q (w 0x148410685748f8b 0xbcc0f947c78a3a 0x1f0432a47c985d6 0xa123e0c3b50002) (w 0x136427d47cb84ce 0x1f3e2b6851c8f9b 0x9be13785cd0b75 0x147a3e8c18d0501))))) (q (q (q (q (w 0x8ac04547d38312 0x189631386248fab 0x16ea313c2690159 0x9ac2dd47d78b9e) (w 0x1f163e2843a8fb3 0x191e30d864706c9 0x7ca3edc3b50ca2 0x16fc2eb47dd84d6)) (q (w 0x1f862e585ba8fbf 0x1f8e25280cb0879 0xc923f2c5bf0bb5 0x17440f947e7848e) (w 0x1fae20984fa8fd3 0x23f6c40b09f9 0xd1a30fc6210c3e 0x10f2310c2290446))) (q (q (w 0x13e23f7c2770b56 0x17408047f189b2 0x1fd616b85da8fe7 0x175a3fbc0e501f9) (w 0x1f7414b43d587aa 0xa023eec1710352 0xaf42dd47f984ce 0x5c40f987dd04d6)) (q (w 0x67c0f947dd8352 0x1f0e3e181de833f 0x31c3fdc5a504e9 0x1b4c36887f505ae) (w 0x18e631c81de8feb 0x7ca32ac6550769 0x168c2ed42e785ce 0x9ba3ffc43b0ffb)))) (q (q (q (w 0x824141426f886e 0x200e06382769003 0x147a3e6c13f0f99 0x16942fb48058ade) (w 0x186c30c8000900f 0x2026252843c8c37 0x186600086470c31 0x13e2323c4a509f1)) (q (w 0xc44301480b8296 0x1fa62b187e8901b 0x203e0b3816b1005 0x402408c4cf09f1) (w 0x9ac1614813827e 0x205e2e48602902b 0xc8a40cc5a50be5 0x30c081481b860a))) (q (q (w 0x20762d285da8187 0x6fc28f481f84ea 0x208612f8296837f 0x16ea411c36d088d) (w 0x209e219882584da 0xb8c414c0cb04e9 0x20b609c84f89057 0x16ea417c42f08c5)) (q (w 0x176215fc2c1057e 0x462160c56905c2 0xbb4173483180fa 0x20ce10482f685cf) (w 0x17ca41ac1910509 0x10bc22548378b02 0xb740a483269073 0xd2412882e69077)))))) (q (q (q (q (q (w 0x15e42f9483d869a 0x2106258843c907f 0x1182421c4e308c1 0x1192422c43509be) (w 0x212607a8847886e 0x212e18884e50c09 0x2136177874905cd 0x213e02780510531)) (q (w 0x1e2a428c4010b21 0x14ea2c1c5830b0a 0x8a40d648538a2a 0x16e43d4829710ab) (w 0xa5c427885490af 0x215607984650532 0x34c08c80290509 0x216e2d0852a90b3))) (q (q (w 0x217625f841d0a21 0x215442fc0f30f59 0x218617d875290ab 0x218e08b80270225) (w 0xa1414182b71065 0x2196111834c9067 0xd3a433c0e5052d 0xc4c18682e704ae)) (q (w 0xa5241ec161107a 0x12c43f248698352 0x21b618581f290d7 0x118a437c3110529) (w 0x11ac41748718a0a 0x212e307884a90e7 0x80a43ac5650a45 0x12429e4203844a)))) (q (q (q (w 0x147c2db828090ef 0x1896312800090f3 0xa5243dc4e508cd 0xa62432c30f10ca) (w 0xadc18c487d8356 0xc5618b831490ff 0x180c440c22d0529 0xa62441c5c9062e)) (q (w 0x221613387510452 0xeaa43fc75110fe 0x200414248878712 0x222627284629003) (w 0x222e0ca82fb0535 0x1822446c5790b35 0x20d2447c2fb0aee 0x88c14d489181a6))) (q (q (w 0x225618a87509127 0x225e2b285bd0bd5 0x21fe133887f0505 0x1d4244cc2490cdd) (w 0x220c3e4489b8622 0x1fa4301489d84ce 0x22860268294913f 0x7ca451c4bd0891)) (q (w 0x167a452c2f105d2 0x2102453c5650816 0x7ac17c48a98196 0x89c40b42f983c2) (w 0x224c1a648ab914a 0x159c3ed4893861e 0x22be2d78522915b 0x12c3ea48b18bca))))) (q (q (q (q (w 0x174e2b185d28fab 0x163a2c5c55f0b15 0x157c2c6458f8abe 0x1d9623887648b1b) (w 0x16420d6c1710359 0x15742ba45918abe 0x64e0b781928aeb 0x80a44dc29f1135)) (q (w 0x157c428420382de 0x15ae2aa856a90a3 0x9920cdc1690335 0xd5c216426582d6) (w 0xd961a98364885b 0x5f21bfc35506fd 0x59c0bf417d82ce 0x1e1e238878682ff))) (q (q (w 0x20b241ec60f1079 0xcec45548b38956 0x22b62aa88ac9157 0x22c1c5570b05) (w 0x187400046238c46 0x187631a81de8003 0x9920efc63703bd 0x19441da42658c86)) (q (w 0x18de32983b48c6b 0xed2321c6570769 0x198421643b58cb2 0x1876335861c885b) (w 0x231ac66b0c69 0x19b40ef40018cda 0x18de336863683bf 0x18aa216c66d0859)))) (q (q (q (w 0x19a4318462b8cd2 0x1936334864c8c63 0x188a324c6630c91 0x198c32146238cc6) (w 0x18be322862e8c87 0x52319c6450c65 0xefc00a46458e3e 0xd7e1af8014877f)) (q (w 0x521adc35b0029 0x1c7400a46518d62 0xd461a880148ca7 0x521aec35d0029) (w 0xee400a436186c2 0xf161e280148773 0x5232bc6d70029 0x1bf400a46598e1e))) (q (q (w 0x198e39180148cc3 0x52334c7270029 0x1a5400a466b8e2e 0x1a5638980148cdb) (w 0x52358c6eb0029 0x4c1e440158cfa 0x19f635a83c88027 0xf22004c0090791)) (q (w 0x1b1c33e400f801e 0x191636386448793 0x194a328c1650ca1 0x1acc1a846538d8a) (w 0xd860ba836086a3 0x196232bc6a70cad 0x1abc33046598d72 0x198e36586628cc3))))))) (q (q (q (q (q (q (w 0x19aa334c6cf0cd1 0x1a2c336466b8d82 0x19f635e86948cdb 0x5234ac6ab0d61) (w 0xca445540158ce6 0x1ac61a988ac8ce7 0x1f0a35ac8750bb9 0x5ec363c26304c2)) (q (w 0xeb236bc27904ea 0x3ac1ad46eb86e2 0xc5414b46fd81de 0x1c4e16a83268e1f) (w 0x195a38bc0cb087d 0x206a38ec0cf01aa 0x15e4378471f85aa 0x1c9e12583248e47))) (q (q (w 0x22ae13381870509 0x22b607780eb0d29 0x6f245ac1a30a75 0xd3245bc24900ba) (w 0xc4e45286730626 0xd24128825710d9 0xc3c1a64673869e 0x19cc452825110db)) (q (w 0xc4e18983488ce7 0x1f0245cc0330501 0x1f0a3e0c42b0852 0x18123e1c1970332) (w 0x15dc2cd48bb8b92 0x95c12881f2917b 0x95e1c2846884a3 0xed23d3c4d10f4d)))) (q (q (q (w 0x40a45fc40d0822 0x134c27c40bd817a 0x15542ab859a9183 0x5a40b381b69187) (w 0x1294060843c918b 0x190c332856a918f 0x232e214843c9193 0x10ea466c1330fed)) (q (w 0x134427c48cf892a 0x2302469c49511a3 0x39c07e48d5892a 0xa7c3fc48d7816a) (w 0x234624c88d091b3 0x1d6a46dc3830749 0x13043c048dd8702 0x238606c844891bf))) (q (q (w 0x2400780130cc1 0x166444b85f291c7 0x240078668912f 0x183445d48e58e9a) (w 0x23a62b2859891cf 0xa5a475c5790a55 0x104427e48ed853e 0x23c618385f691df)) (q (w 0x23ce02b80e90201 0xd3c1a283110c25 0x23de188860891eb 0x176a47cc55b0bad) (w 0x23ee16885c38b86 0x23f610d821d0be9 0x23fe1ab83530875 0x240610d821d0bf1))))) (q (q (q (q (w 0x40a481c60d0f05 0x18d432d4905815e 0x196e1c284608c6b 0x241e133829f0505) (w 0x2426217846d08c5 0x242e07b80f50cc5 0x6e247cc55511f1 0x17720dcc16902ce)) (q (w 0xb2c2e1490d83f2 0x16c06281028b87 0xfcc1fb852a921f 0x241e177890687ef) (w 0x244614f82ef0ff1 0x2c632a80b10c3d 0x244e2ad85570be5 0xc8a48ac3850a71))) (q (q (w 0x246617d8917858a 0x17ca48dc5650bc9 0x247626a84fb07e2 0xd6a476c26711d9) (w 0xbf4191491f806e 0x2bc14342cb8596 0x24360fd890c9243 0x1dfa491c6170c09)) (q (w 0x2132492c42f08da 0x247a426c2ef0d96 0x133c233491f82de 0x1c1c471492781ca) (w 0x24a6180832491c7 0x1322495c5c70be9 0xd72496c44b07c2 0xf443aa492f8026)))) (q (q (q (w 0x16bc3044755879a 0x24ce06887b09263 0x24d61c380f708c9 0x196e236842f0cb5) (w 0x119a49bc64f06fd 0xe141d5493986f6 0x24f626c874e9277 0x23cc46b890f0c3d)) (q (w 0x12ac16e85da91e7 0x13542688642927f 0x135426886549283 0x233e21488ce9287) (w 0x23963a6801311c9 0x13e24a2c4a309f1 0x5bc14049478956 0x250c2f9494982e6))) (q (q (w 0xe041c3892e9297 0x253645f84fc925f 0xeb23b3c42f0ecd 0xc9a4a7c41f06d6) (w 0xe14233495185b6 0x5cc3f083c892a7 0x253a3f0c36106ba 0xac1d1494f80de)) (q (w 0x34422549558756 0x11743d6885692af 0x22e645c828292b3 0x256e1ef83dd0bd5) (w 0x1efc4aec22f0b1d 0x1141d2495f9176 0xdac20f83a492c3 0x3dc233496380de)))))) (q (q (q (q (q (w 0x10dc1af4965870e 0x25a62df85f292cf 0x210211dc23b1251 0x23fc38648418182) (w 0xfde1fb84fa9253 0x19924b5c04306fd 0x14aa1b2c3650c92 0xfde1fb83f107da)) (q (w 0x25a324c25f0b59 0x13ea332c099004a 0x67414a496d89ae 0x25c6274846092df) (w 0x131a4b9c2d70bb1 0x212263c4cd0776 0x21604b8099004a 0x143a04bc1510c8d))) (q (q (w 0x13fc3d144cd882e 0xc4e18883128f47 0x45243bc04710ed 0x118a4bac299008e) (w 0x15bc2f3497781e6 0x25ee2b785ec92f3 0x6b2189c60d0625 0x25f6028822d0a6e)) (q (w 0x4624bfc60d102d 0x1ea4232406d80da 0xd7a4c1c0f31303 0x15e42fc498580d2) (w 0x22061178880930f 0x11924c4c0d91069 0x10142c7498b885e 0x25fc45d88830a6a)))) (q (q (q (w 0x6b229ac86f0622 0x15fc2f9498d809a 0x26462178446931f 0x181c30288810fd1) (w 0xbb43e84993862a 0x265626c86e48fa3 0x17b2411c4771045 0x5843394997897a)) (q (w 0x266607b898a8ce7 0x243616d890d064d 0x14224cdc5bf0be9 0x138c20b85070682) (w 0x11fc240843c933b 0x111c01a84488903 0x23fe25188fe933f 0x52c4d0c0bf01f9))) (q (q (w 0x269625284429347 0x50c3f549a78182 0x26ae27386069353 0x26b6009800906a1) (w 0x4524d7c3710749 0x129449449b180fa 0x26ce386815f0e22 0x15bc2e482f10bcd)) (q (w 0x18ae315817c936b 0xea41fc895b0011 0xffc232495b875a 0x15b42f649b788c6) (w 0x11241f0844a9373 0x24b649684489377 0x118a4dec13d0649 0x119a4dfc461009e))))) (q (q (q (q (w 0x134232438d871a 0x270e2bc87249383 0x271620584cf0a0d 0x271e300895d0c09) (w 0x9d24e4c36d0a39 0x11b446f49cb85aa 0x5543f548df885e 0x4441a08114939b)) (q (w 0x273e47f87208683 0x2746249813309f1 0xc8a4e9c0af0f61 0xda41d249d58292) (w 0x15e44cd49d7883a 0x1d943c2800e93b3 0x26b600789ac8f0b 0x26b24edc14d064d))) (q (q (w 0x3c41c649ad8e36 0x275c3c2438d89c6 0x1e1603480f1070e 0x1ec2109c2130ae9) (w 0x145429049d78866 0x1eae26f87aa93bb 0x277e26f84e31359 0x27861fd83fd0c0d)) (q (w 0x26ba4f1c9bf06b9 0x16c42f249e580e6 0x27a603983a493cf 0xc9a4f5c2470b39) (w 0x10dc3bf49ed828a 0x27c60a8832293df 0xe924f9c42f0f61 0x119c03489f587f6)))) (q (q (q (w 0x1a41df49f781e2 0x27ee034811093f3 0x1e4606b846f0f21 0xea24c8c36d1321) (w 0x24bc4d6884913f2 0x11024fcc71b0d66 0x2bc067870d094a 0xd44388826d015a)) (q (w 0x118c49a848f13be 0xd4c1ab89f9086a 0x1c3c276444181e6 0x1c6c3598855030a) (w 0x3cc23183bb076e 0x6b417d829c93f3 0x64c0ac81e10e4e 0xa9c15182a90df6))) (q (q (w 0xd44136843713f2 0xe1433d87110a4a 0x107c20e83df070e 0x110407983ad0752) (w 0xa740ca81ba8883 0x9140ac832505f6 0x1c940a087bc93f3 0x9144fc87111112)) (q (w 0x21542a382a70df6 0x9b421b877f0e2a 0x1a436a867b06a2 0x110402a807d00f2) (w 0x10d4231444181e6 0x10744d689df13f3 0x14ac27489c293bf 0x270e1ac83550a8e)))))))) (q (q (q (q (q (q (q (w 0x19ec4fec1590e4d 0x270c23149ff929e 0x256c39049c3886a 0xa7416282d70b66) (w 0x91c17d8159064e 0x26b44a789ff0cf6 0x151c29781951386 0xaa437d86e90daa)) (q (w 0x1c6c1aa82a70546 0x1c441c2871506b2 0xeb41d483f913be 0x1c324a7c0f300e6) (w 0x45405780d5134a 0xfe44ef8711129e 0x110403983ad0752 0x1c82220c0f306a6))) (q (q (w 0x12ec26087111166 0x10bc2318447099e 0x1724425494f81e6 0xd4c1ab871692b7) (w 0x269616a83228e2f 0x45a4e1c0cf13ad 0x277e07789d780d2 0x26b24bac0ef12e9)) (q (w 0x1194231848507fe 0x3cc217894f088e 0x4541cc8982929f 0x10fc29780af032a) (w 0xd641a9835706aa 0x152c38a80f30a82 0x253e4a7870c8733 0xc821ccc4410732)))) (q (q (q (w 0x26b6123844185aa 0x1ba24ffc2470641 0x253c500c2a30e2e 0x102c28643998732) (w 0x11d41cc450d899e 0x253e188829a8733 0x111a501c5b9052d 0xe544244a05897a)) (q (w 0x3cc4ba8115123e 0xac01a811492eb 0x11c0248982940f 0x28261dd84ec808f) (w 0x9d2505c36d0731 0x4dc38f4a0d84be 0x1dfc2dc89748e3f 0xd5c21f80af08ea))) (q (q (w 0x282c386839906a6 0x25d61cc86b30dfa 0x14f40d5884906a1 0x283e28a838508f6) (w 0x1c6c40284370fb9 0x6ac1a889cf0a2a 0x282c38683850a7a 0xe6435986fd0a2a)) (q (w 0xdc4507871112ea 0xe7408747dd8732 0xc7a087c3990226 0x57433d8121048a) (w 0x1294388431f8266 0x26cc17d86fb063e 0x2bc0ca810f0536 0x3cc21f843b0a5e))))) (q (q (q (q (w 0xd4c1ab83550a8e 0x43e505870d06b2 0x1f418fc4750229 0x3cc08786d50733) (w 0xd4c1ab843f015e 0xe7638a8a0b0e1a 0x19ee0c480cd0509 0xe724bac4cf0c8d)) (q (w 0x1f408b439d8fba 0x26ce2a8839c8fbb 0x1b54087854b0e29 0x1802087c39d1366) (w 0xd54475439d89ca 0x2804087435986b2 0x1c32087ca0b0e1a 0x82c0c948eb8e2e))) (q (q (w 0xa840c487ca8417 0x1c34060843e9367 0x1a4c1a9835708da 0xb5c19149cf821e) (w 0x282e03783a49403 0x3c00480130cb1 0xe3c4b34a0f8e5e 0x16424b3c46708c6)) (q (w 0x93c3c44a11844e 0xf6423f83b48f13 0xde01b81929427 0x19b250ac4a30ffd) (w 0x1a7c004800f0026 0x12dc21a87aa942f 0x105c20e800e8f57 0x286e18a88169433)))) (q (q (q (w 0x179410882b703e5 0x4d44d04a1d8bd2 0xbc01281cc943f 0x1b1e3638274804b) (w 0x1eba4b8c43512e1 0x119a3d7c5bf05c6 0x1e02510c0f308e6 0x7fc2ee47818976)) (q (w 0x8c4203858e9447 0xb845118272944b 0x3d441a86509447 0x1942513c26701ee) (w 0x1942514c283013e 0x99c07780eb1122 0x28ae07984649123 0x1afc516c5790a59))) (q (q (w 0x15040b681690a96 0x1e3607b878c945f 0x20040e183150529 0x99c3618165050a) (w 0x4dc07e4a318542 0x21bc07286ad1467 0x19440d08a358532 0x2bc06b80d10d12)) (q (w 0x1b3413382a11462 0x4dc1914a37945e 0x1ab417d8a3985ba 0x28d4026889b052e) (w 0x99c05780d70d12 0x225418a88a0946b 0x1b0c0b28a351002 0x16f42ed48a184ce)))))) (q (q (q (q (q (w 0x113428b84930b76 0xa0c14282c50a36 0x228432880d10866 0x145e51786cd04ce) (w 0x150428dc2471189 0x145c450c29f0d5a 0x145e35b8a370d4a 0x1a923b3c46d0ecd)) (q (w 0x145c06c8a311142 0x20d451786cd0d6e 0x1adc28b80d904ce 0x228628d86ac8a2f) (w 0xa8414f8a318d4a 0x13945104a358a82 0x34c0d08650946f 0x22444d9867b0532))) (q (q (w 0xa5a33dca3504ce 0x3f419180e505f6 0x2bc162813d1477 0x1a240c489b30502) (w 0x19ee51a82670cf6 0x150433d851b0d49 0x70c17382808cf7 0x21bc3618165033a)) (q (w 0x1b3451a867b0d5a 0x23d20e1c267145e 0x13f42ee8133058a 0x19c441e86bb0946) (w 0x14b42ca82490b2e 0x1afc0d68223118a 0x5a40e186a50a96 0x15040b686c302ca)))) (q (q (q (w 0x21bc02685170baa 0x1ab444d8267146a 0x70e51786cd0cf6 0x1a2228bc8b91451) (w 0x394057810501fa 0x30407e467b8266 0x20f60c489108d77 0x91c356860d0a69)) (q (w 0x1b242a08267118a 0x70e2a886a50386 0x15040e1829f1141 0x1b320e1c5510d4a) (w 0x1daa0e1c1c3145e 0x34c32881a100ce 0x26cc15081c3019a 0x99c15b82808a6b))) (q (q (w 0x154081476b8542 0x81435681d70292 0x1dac0f9828105ce 0x70c36181650312) (w 0x221405785350d12 0xa0615082670ea2 0x1dae0c3802703a5 0xa4c3b580f70ca1)) (q (w 0x1dae04f82a10386 0x28cc35682e71171 0xa54026819d0ca2 0xa04072809f0ed6) (w 0xa8413386c302ca 0x26cc05785350d12 0x14d651388848503 0x22043b5c1a910a5))))) (q (q (q (q (w 0x19c20e1c1c304ce 0x3f40a3867b0122 0x69c328802d004e 0x394057822b0446) (w 0x22443448535013e 0xc3c518402d910a 0x151c133802d052a 0xa0435281c30d7e)) (q (w 0x5b40b48a2c805b 0x1a942a4851a8123 0xb414f86ad0502 0x69e4f986b6805b) (w 0x70e14085490d49 0x1ab2111c4a51059 0x4d407e422b848e 0x3f229ac0af0a37))) (q (q (w 0x3dc28b4671827e 0x6340f9830b11da 0x8ac14f82e711b2 0x1a9413386c302ca) (w 0x1a94462802d0502 0x40a016c1c30502 0x16e4142416580ba 0x3c00986508387)) (q (w 0x12f44c8422b8012 0x634402428188ee 0x10bc23687b08a2f 0x214e16285ea8cf7) (w 0x167c19384930aca 0x92c209815909fa 0x6242a888789123 0x228621b865090f3)))) (q (q (q (w 0x20fa462c5151229 0x101400749b3899e 0x24ce2198932944f 0x9da514c1470205) (w 0x59c0b58a2d817e 0x203c3544a2f8d12 0x11ec4184a31805a 0x28d625088ee9063)) (q (w 0x1aa40b3816b04ed 0x102c27d4a3d805a 0xc444bf4a3f899e 0x8ae361822a9483) (w 0xea23bcc5150ef1 0x27ba521c37100e6 0x10d451349ef81da 0x21dc3bf84670f32))) (q (q (w 0x290c4f7865101e2 0x1b0c28a83850a72 0x25c404886cc8ca3 0xeac3cc83fb001e) (w 0x3c41c3806908ce 0x194435f85430d86 0x2462a180908d87 0xdec52188a108c9)) (q (w 0x150c0b681690a5e 0x3cc32886bf0d86 0x203c35b46c388ea 0x1aa43618a2e8f33) (w 0x203e2a586c3805a 0x8aa3bfc4750efd 0x18041f284e909d6 0xb142bb85e90f06))))))) (q (q (q (q (q (q (w 0x5ac0b482730a5a 0xb4354816d02ce 0x1b342e486c30a82 0x24640786bf0122) (w 0x5a6217846b1145 0x1aa2048c0910d91 0x2440b5802d1056 0x24433d86b68123)) (q (w 0x1a22048ca3d015e 0x1aa423a846d0f32 0xaa44d8416d805a 0x1a22115c16d01e6) (w 0x1aa4057822b017e 0x1afa115ca3d005a 0x5b42a085470ca2 0x1ab2328c22b0d4a))) (q (q (w 0x5b4079834105aa 0x2bc0dc805504e6 0x8ac352809104ee 0x59c01686a902d6) (w 0x1a2451881a68123 0x5ac13b80af0122 0xb4354816d02ce 0x28f421789d2805b)) (q (w 0x19443448a310d6e 0x1a4a016c16d005a 0xf9c1094091821e 0x59e30689b4821f) (w 0x270a0b5c46d1321 0x11d44f7416d88f2 0x6e615088aa834f 0x1de2109c5551425)))) (q (q (q (w 0x50411d422b8a9a 0x8ee23a87848283 0x23221a0c4711339 0x184433943e78aaa) (w 0x19ce12189508ca3 0x37e06f800501c5 0x211a071c4ad0ea9 0x6044884689813e)) (q (w 0x186601686188d27 0x16ea352c60b0f7d 0xc07046a98b92 0x10d4234400b8016) (w 0x1b6069806c8d5b 0x1ade07680cd0225 0x5201cc10f0071 0x1a0c00780090026))) (q (q (w 0x864110859c821f 0x1afe2d1898e8443 0xf9a361c46b1409 0x1b262cc859d03f6) (w 0x119a366c2670ebd 0x119a3aac04d00a2 0x2112024c0450092 0xdbc505475f870a)) (q (w 0x1d6613087588ef3 0x1e16210841b0011 0x1e6627d83cf09f1 0x1b5a2c1c02d0b05) (w 0xb43e146d7805a 0x186e016861a8f87 0x1f02000c02d0001 0xb431247c1805a))))) (q (q (q (q (w 0x187e016861e8c4b 0x18ea311c02d0c45 0xb431e463b805a 0x18e601686388c7b) (w 0x77a30ec02d0c39 0xb43c541df805a 0x203e01688f28f17 0x1b1a058c02d0161)) (q (w 0x1214276402d805a 0x20ae2a588c48d8f 0x14ea422c30513e1 0x211e28a81a30a9a) (w 0x18430dc61b0c51 0x18e4318819a80c3 0x24007867c8c53 0x251a318c7390026))) (q (q (w 0x101450b48a182a2 0x18344bf88bb090a 0xbbc481876f07ca 0x22ac0b3830c9157) (w 0x118a455c68b0d3e 0xe92462c43701ea 0x26ec4cf802707ba 0x16cc2f248c986ce)) (q (w 0x67e0b8819e91e7 0x14a4a8c2a31109 0x14e07887550092 0x16e407982a7052d) (w 0x263e079882e8eab 0x15fc2f983ef0b31 0x7840f582f49323 0x26c6074861e933b)))) (q (q (q (w 0x14f24dac2a10ff1 0x207a0d2c1a5071e 0x20d24e1c4b10196 0x18224e9c0d30546) (w 0xb5441449ef862a 0x282e25187ba9053 0xdbc06a8479089d 0x284e01383a4889f)) (q (w 0x14fa513c0d90899 0x152c48a4a2f8346 0x179a518c5610abe 0x1d2251ec55d0ac6) (w 0x157424984a30bda 0x15742a589c89487 0x157c45a4a458ac2 0x29432248b58ac2))) (q (q (w 0x158c45c82830b76 0x3cc14c4a478ac2 0x45c04f81189493 0x293607786449497) (w 0x104c27e4a4f81d6 0xbec4ec4a5182aa 0x28f43a48a310e82 0xca419783110e9a)) (q (w 0xcbe26c86308653 0x27262b0855d1391 0x294e0a784a509f9 0x191252ac13b0201) (w 0x65414a4a579092 0x292c526811694b3 0x18942bd8936949b 0x169c215852d0a5e)))))) (q (q (q (q (q (w 0x293450b8057087e 0x1c6c1e383c3077a 0x1bd249bc54500aa 0x24dc05780cb0512) (w 0xdb41cd83710e5e 0x147c29183630dc2 0x6dc0dd81770036 0x1b842a285610aba)) (q (w 0xdc407b8a568513 0x296249bc3930736 0x147c01b8a5784ce 0x15842ae81e7126e) (w 0x64a01bc1950536 0x105249bc1e714ae 0x22c04946358c6a 0xf0c0f681190742))) (q (q (w 0x296412f8a2c8127 0xbc37a8093142e 0x24dc00180330322 0x148c1e383c3077a) (w 0x1540d880370a3a 0xde37085610aba 0x293c06580ff142d 0x1bd41b683710e5e)) (q (w 0x6f40bb852311b2 0x65414d80e5006e 0xf0c1de82350512 0xca42b0855d078e) (w 0x15140f681e704ba 0xd0c19f833b0dc2 0x24e49c8530806f 0x15e42df84d90be5)))) (q (q (q (w 0xa26301874c8233 0xcfe2af85630232 0xcfc3a484c50bc9 0xf1c1de856309de) (w 0x157c4bf433f8aba 0x16a452c852c8743 0x1d342bc827504be 0xbbc37a80cb0742)) (q (w 0x132a1d0c2c50a8a 0x180a49bc3c7077a 0x17ca49cc55f0ac6 0x15e42df859d0a1a) (w 0x1d2449b89390e9a 0x1ce40b083490742 0xcfe3978545067e 0x133c1d0c4710a1d))) (q (q (w 0x16fc2ce85f30816 0x151449c874d0af2 0x15c1bf450d8dc2 0xa9c0dd8531142e) (w 0x250c3c5864d032e 0x15a415a840d09a2 0x1f942ce85f30ace 0x15e42df89d9111a)) (q (w 0x154c1e383c3077a 0x290c14485450e36 0x28f43a4850d0c62 0x1cbc19f833d0666) (w 0xef42af8563046a 0x97419483c70786 0xdc37081ed03ce 0x15741b685228377))))) (q (q (q (q (w 0x187c4a542898ac2 0x66405b85a50822 0x6dc13c82730b3a 0x64c25e80170c62) (w 0xbbc2f282c50dea 0xef42b181e7147a 0x15742a983c70786 0x5dc37085450e36)) (q (w 0x11dc28740b78af2 0x17cc2ce84cf0816 0xcce3a485bf02c2 0x1d2419981190c61) (w 0x24e43a68579016e 0xef411a81bb0512 0x97419483c70786 0x1b842a281ed03ce))) (q (q (w 0x15a43c54037806e 0x6ee0678644816f 0xcce14a898d052d 0x7b43a4884d1479) (w 0xcfe1528036867b 0x2932286c5511391 0x154403e84750dd6 0x13ec26786088dd7)) (q (w 0x104c3758a1702aa 0xd0c3078631084a 0xf0c12c810f1272 0xcfc01b83bd078e) (w 0xca62b1855f0652 0x1bd405f881904e9 0x158c2f382c5109a 0x1bae3a4855d03da)))) (q (q (q (w 0x17ac318849314a1 0x158c375833b0c22 0xf0c12c810f0aba 0x1d242bc83bd078e) (w 0x1bae194874d006e 0x184431884130ee1 0x96408782351033 0x15e41de83c70786)) (q (w 0x24de194874d006e 0x14ac32a80430c3d 0x1fc241840f0a5a 0x1dc42d482630102) (w 0x51c13a8127024a 0x213424986f5017e 0x158c2f385e5058a 0x1c6c2ae855303da))) (q (q (w 0x8d437589370e92 0xf1c1e18259021e 0x150c3a48579077a 0x1fe194874d006e) (w 0x1f4040c0f3022d 0x1dc4209873908f6 0x158c11a85e70672 0xf0c12c810f0aba)) (q (w 0x15e419f83bd078e 0xca43a680370e92 0x8d440c807f0d3e 0xf1c1e18259021e) (w 0xca43a68579077a 0x1ce203fc749006e 0x15e43b8841308e2 0x27242658506824b))))))))) (q (q (q (q (q (q (q (q (w 0x102c20987390aa2 0xef441f8771099e 0x16fc2ea8579078e 0x158c21785ba824f) (w 0x120e133840f8ac2 0xca43a68125024d 0xf1c1e18259021e 0x1fc11a8037077a)) (q (w 0x13c01a8644824b 0xeac5258117075a 0x154403e883108f6 0x15e430987710816) (w 0xdc11a874d0baa 0xd0c03f8329067e 0x4c407e4127824a 0x1bd4063813b0263))) (q (q (w 0x15444e488790e5e 0x15e42ae883f0bea 0x1cba1a1c74d0b7e 0xd0c50b450d8a1a) (w 0x1fc092833b024e 0x964087833f0652 0xf1c1e183bd006e 0x157c2b08914806f)) (q (w 0x1d2203fc0370e82 0x49624984bd0fbe 0x1fc01b854b0e81 0x126c2518634806f) (w 0x179203fc71b0aa6 0x1d32093c55d0ac6 0x293c3c943298c12 0x274c527433b8c8a)))) (q (q (q (w 0x3340698644867f 0xb14435884c8687 0x3b40678114877b 0xf1e21e872e8787) (w 0x28601a80a106b9 0x96a309c13d0f79 0x15743e9463583ce 0x10bc36146eb8ac2)) (q (w 0x12f4217899e8d87 0x20663d484628fa7 0xa520ddc0d50375 0x5dc0e5827304be) (w 0xb5419082fb0a3e 0x1c1c11a85610aba 0x139430441cb806e 0x1bd2418c55f0ac6))) (q (q (w 0xe720e5c1cb0dd6 0x18f21cec55f0ac6 0xeaa375c2c705a6 0x98c3e1487980f2) (w 0xdc41d3493784c2 0x252e16d878a9273 0xa7243cc47510f1 0x17a4c6c2fb01ca)) (q (w 0x72c12d405f8c36 0x72e01b81ed03ce 0x96a30dc1570649 0x72c0f381ed0aa2) (w 0xbec30141cb806e 0x18d212dc55f0ac6 0x1444e04037806e 0x15740e381be8c6b))))) (q (q (q (q (w 0x21ea0dfc1cb0ac2 0x15f43c541c781e6 0x7b40df80368397 0x6fe2df85d8806f) (w 0x1b432280631499 0x1e2a031c15b0d6e 0x13643a6406d856a 0x1ade213843c8afb)) (q (w 0x20324e0c2c50ed1 0x1d02406c55f0ac6 0xbfc49549c9916a 0x29360a4869e945b) (w 0x293e37082470f7a 0x179424984bd078d 0x28f44e085ab017e 0x1754308833d0dea))) (q (q (w 0x1e2a1e3c55d0ac6 0x154c24d8a57860e 0x29662df85db0e36 0x1fa52dc57f0b02) (w 0x1e2c0fe81bd00ba 0xf3c38d85530936 0x2976518874080ff 0x297441f812d13b1)) (q (w 0x1c1c1e387490b7e 0x297634f8739149e 0x176424d84ad00d9 0x17cc2bf85950bae) (w 0x16fc38d85530ea6 0x159c25685d680db 0x17cc52d875294bf 0x1a7c1e387490b7e)))) (q (q (q (w 0xad4407863894b7 0x1c6c2a9856914b6 0x16fc2f985810ea6 0x296e34f83c70e92) (w 0x17642cf82b500fd 0x1fe2a4869f0bae 0x15fc03f856714b5 0x16fc3a985f30b02)) (q (w 0x1fe34f83c70e92 0x136c52dc80f0ca9 0x1a7c530c71b0aa6 0x298e39c870700fe) (w 0x1202532c05d0829 0x1c6c2a9878b0182 0xfbc2bf859c94cf 0x29a452f8a6294d3))) (q (q (w 0xf1c3a485bf00fe 0x1a7c2a487390e0e 0x2916522874080ff 0x1d2452fc5bf107e) (w 0x298e34f8707078e 0x15e45224a6b8e5e 0x7c05f817e948b 0x19745328103037a)) (q (w 0x11fc10986370c5e 0x1e2a00fc71b0aa6 0x1c6c2a9817f89b6 0x6dc0bb82888427) (w 0x1f9415a8213043e 0x29144cd859d003e 0xf1c3a485690ace 0x29ac534872f0e0e)))))) (q (q (q (q (q (w 0x1ce45278a5d00fe 0x7e37085490d3e 0xf3c16882e50f15 0x166c2cf847f0b02) (w 0x29a400f85d70bb2 0x1c6c2a9807f14d6 0x1c1c1e387490b7e 0x1b842a48739149e)) (q (w 0x299a00fca5d0d3e 0x266c26e8a59056a 0x8e403685950ace 0x1c1c1e387490482) (w 0x12b4530407f8d3e 0x1b403f89910bae 0x15241e387490b7e 0x1c1c12082390d3e))) (q (q (w 0x11fc52b406d8e72 0x8e438d85530fca 0x17cc4cd85670482 0x1d242df801f0b2a) (w 0x1ce45278707078e 0x5fa03fc6e10d3e 0x1c6c2a9807f056a 0x17cc2b382410472)) (q (w 0x7c2ca899b0b7e 0x293c38383c70e92 0x1fe34f86e10e72 0x14c43d881b31209) (w 0x28c43a0842f08d6 0x16542f9807f07e6 0x1c1c1e387490b7e 0x1cbc34f85490e72)))) (q (q (q (w 0x293c52e801f00da 0x108c284407f8dc2 0x298c267847702ff 0x1b4397807f024a) (w 0x7c124868302c2 0x1b84527870714ba 0x18f445f401f8e72 0x10f406287da80db)) (q (w 0x17cc2d185c50876 0x13dc208840d0b26 0x1fe34f871b0aa6 0x5aa092c14b0d3d) (w 0x5e431e42138926 0x98445f8279106e 0x270446880bf0b4a 0x1854162884d0dea))) (q (q (w 0x13ec24981270bd6 0x154c0f6856309f2 0x13bc2f7871b0aba 0x136434f87490296) (w 0x1fa11cc6e1003e 0x297a03fc4a309b2 0x1fe03f872f09b2 0x16fc03f84ab0bad)) (q (w 0xc9200fc01f0472 0xbec4de407f949a 0x906307880c8473 0x7c3a682fb1061) (w 0x90438389bd0e72 0x1a7c00f874d0e72 0x1b841208707048e 0x90639c801f0e9a))))) (q (q (q (q (w 0x157c2b182fb0c11 0x926267801f0e9a 0xb462e0847f0bad 0xc9c1e3c49310a5) (w 0x15742b1815709f2 0x20322cac2410d3e 0x1654383862f8c1a 0x25122cac01f0e9a)) (q (w 0x84c27c465d827e 0x1cbc41bc13f101b 0x1a7c2ca87490cba 0x18bc3a445958482) (w 0x1652426c01f0e9a 0x23dc38342498492 0x165426782490c36 0x7c3a6855f0ac6))) (q (q (w 0x902124c2410d3e 0x21341208947024a 0x1b8412482470e0e 0x49426788f6824b) (w 0x1d3412482470e0e 0x157c2b186e1003e 0x15042a189c8803f 0x906305825a824b)) (q (w 0x1d02124c4bd024d 0x16562bc825b908e 0x20c4426c3050e99 0x49400f490585f6) (w 0x97c43380fc824b 0xd1c1a689c10266 0x1a7c00f8037054a 0x1bd439780c710cf)))) (q (q (q (w 0x1c1c308833d0492 0x1d2434f82fb120a 0x124c16285ec920b 0x1d5c403843d04ea) (w 0x1d3437a872f018e 0x18441ce833d0492 0x1574482807f0e0e 0x1fe3a487390d3e)) (q (w 0x17e2120c2411099 0x165600f855f0b2a 0x1652426c60b0739 0x906426874d0482) (w 0x1cbc06382fb10cd 0x219e34f86110492 0xf4c4a3c1f90f15 0x17142e382750afe))) (q (q (w 0x201c2fc843f087a 0x240443387570bee 0x92437a872f018e 0x9043838611067a) (w 0x154c03f884d0e9a 0x1d2439c869f0e36 0x9062df883e80ff 0x7c2af883f04b5)) (q (w 0xbec418874d0b7e 0x291a433c07f0e72 0x26f615082670f1a 0xc8c16282d70dea) (w 0x1d344258707027a 0x7c34f85630ea6 0x1fe433807f0e72 0xc82433c54f1169))))))) (q (q (q (q (q (q (w 0x24543a048b58486 0x15842af85410a86 0x219e433801e9383 0x22fc2ce81fb0b31) (w 0x10c314819b0c66 0x171c296852b043e 0x20fc2bc85a10b8a 0x1c6c2a988670e82)) (q (w 0x1fc092801f035e 0x90c4298326824b 0x191210fc55d0ac6 0x11b44138935133e) (w 0x1e2c46a872f085e 0x103418082fd043e 0x13e427d87990926 0x1d344bf870702ae))) (q (q (w 0x154c2af8563024a 0x1a7c03f871b0ac2 0x1e2a092c74905f6 0x4942ca46298942) (w 0x13e41e383228b2b 0x1fc2ae856302ae 0x49609287490d3e 0x1d2431785950e99)) (q (w 0x7a092c1250e0e 0x1a7c092865d0a1a 0x55c500407f80fe 0xf1e255880a824b) (w 0x1a7a286c2c5148d 0xb5437a4595826a 0x241419182c5137a 0x1844093465d803e)))) (q (q (q (w 0x48c1eb87c0824f 0x10f422187ef0046 0x137409781270926 0x1c1c308833d0dea) (w 0x3f4081803d0cba 0x1fc38d85530b2a 0x1d24426874d0182 0x1912091c69f0e72)) (q (w 0x10bc3e988c5137e 0x133c091872f08d6 0x48e39c874900fe 0x99c2dd8427118d) (w 0x49e34f85610ac6 0xb1411e87590c75 0x290c10f859d1282 0x154c24984f10942))) (q (q (w 0x1a7c0ab807f0e36 0x13bc18d85ef0c2a 0x104401187c0825f 0x13f421e84430fde) (w 0x154c26a8579025e 0x1fc43387410e36 0x31c07e8103007a 0x1a7c0ab81270dea)) (q (w 0x4be11e878a8047 0xc9426b82d3058e 0x182424082fb0646 0x8c37a874d018e) (w 0x154c2af8563024e 0x28d403f84cf0e36 0x15f2011c69f02ae 0x1c1c03f81278c5e))))) (q (q (q (q (w 0x8e09187490046 0x87e01184830e5d 0xcf634f82d50ed1 0x97c19e81270e0d) (w 0x87c37a807f081e 0x1d2409180230e5e 0xbec19140239382 0x175c1e785988247)) (q (w 0x7b41de41278ace 0x27640d18740843f 0x99c18c8305052a 0x7c0f881ed0542) (w 0xcf618d85ef0046 0x1e34397821f148d 0x7c15582670906 0xc8a10fc33d0e0e))) (q (q (w 0xa84133878d0a1a 0x20c417d8595003e 0x1d341ce860f0e0e 0x96a10fc739043e) (w 0x49c3c5425b93b2 0x154c2f88309060e 0x137401185bf0e36 0x157c12d807f09b6)) (q (w 0x16fc1608023003e 0x7e10f86f50046 0xbec38382d713a9 0x1d341ce88310c1e) (w 0x1ce410f86f5003e 0x1fa00fc0230d3e 0x185a10fc01f09b2 0x1d3430086090622)))) (q (q (q (w 0x133c2af8563043e 0x7c27785d500fe 0xbfc31d401f8046 0x158c47b40238606) (w 0x270400f407f8abe 0x277c1a18112803f 0x87e00f82a308f6 0x1d4212dc85b0eb9)) (q (w 0xc8a17fc0f30632 0xa8c17f433d829a 0x17bc00f81f103da 0x7c0af821e85ff) (w 0x87e133801f067e 0x45c43180490c89 0x87c17f433f803e 0x11041828706843f))) (q (q (w 0x7c15486e1048e 0xbfe10f86f50e0e 0x574341824b0f79 0xcea1dec01f0266) (w 0x45c43180470632 0x7c40f683bd05fe 0x3cc23987070bde 0x1cba0f6c739003e)) (q (w 0x7c600f80cf1386 0x44c07084371049 0xa9c23980f310c6 0x57c10f85610ac6) (w 0x9263088249003e 0x11c32282e303e1 0x3cc08b88630226 0x7c0af82a708e6)))))) (q (q (q (q (q (w 0x87c37a82490e92 0xc9a023c73903da 0x7b616b8247026e 0x99c42783431065) (w 0x7c23981c70546 0xe743078831109a 0x7c616b89fe838f 0x4cc0ae87270d05)) (q (w 0x3cc46282a9067e 0x1bd40f886e109ca 0x1c1c00f8473038e 0xe7441882fb0c1e) (w 0x11c3a6884d0e92 0x168429640478e72 0x87e2bc883f038f 0x1cba124c3f10f15))) (q (q (w 0x1f9a17fc1390c8e 0x514023433b828a 0xbec1cec323067f 0x7c07982a30ea2) (w 0xf3e12389ec877b 0x1c418f43d7808e 0x68413a8645015e 0xa5c14d825f04da)) (q (w 0x3cc1eb86e10552 0xbec1de86f5003e 0xef606a8114863f 0x1c1a18fc31f0e0d) (w 0x119218fc31f073a 0x148c28f84750726 0x15842ae827302ee 0xa5c37a825f003e)))) (q (q (q (w 0x3cc3aa82a711da 0x11a1c9c31f003e 0xe7602387eb029e 0x1a0c031846f05fd) (w 0x7c1568047073a 0xbfe17d839280c7 0x191a1cec063063d 0x44a1ebc0470266)) (q (w 0x28f2089c01f08ea 0x2bc089832b0662 0x1d4c3a4880704ea 0xa9c1c983110e9a) (w 0x1bd417f831f003e 0x44e00f80f3073a 0x120c397833f0c8d 0x44a17fc6f5008e))) (q (q (w 0xbfe38382ff05aa 0x1d5c3f1406380c6 0xd1417d83110e9a 0x7c01b82a707ae) (w 0x1bd417f8113058a 0xe9201bc04700c6 0x8042cf41138816 0x3540c98288863f)) (q (w 0x10bc3d8801f03ce 0x7c01b872f08de 0x6ec00f406380c6 0x79e23a87dc8377) (w 0x6ec144c38708c9 0x11bc21782b10732 0x18c01b872f003e 0xde00f80f305fe))))) (q (q (q (q (w 0x158c17d84d90651 0x11c01b84cf0abe 0x18c19d804680c7 0x1f8a031c7070dc2) (w 0x15f20ddc8290b56 0x133c023807f80fe 0x118a031c03700c6 0xbfe397842f08de)) (q (w 0xd8c23a83870749 0x2bc1a1844300ce 0x13f42058399003e 0x544031801f055e) (w 0x18e02384a50e0e 0x1c1c03181bb0de9 0x133c03f4063808e 0xbfc0318047006e))) (q (q (w 0x3cc01b84cf003e 0x54c393401f803e 0x11e30588ba806f 0x241c488803301b9) (w 0x1fe1a9861880c7 0x186217fc3cd09f9 0x740814329803a 0x99631182648663)) (q (w 0x198a19fc15709f9 0xa8c14c434380d2 0xe4e153894e868b 0x1a8a1cec2471185) (w 0xf5e34786a11156 0x103e1538311052d 0x110610f888b130d 0x7ca241c1ab0a79)))) (q (q (q (w 0xa64185830f02e2 0x1a82286c01f052e 0x99c1a245538546 0xfb41fa85988abb) (w 0x15543ef874687db 0x5e4169827887eb 0x15862e388f08abf 0x10f421f83d30c31)) (q (w 0x15f61ce87048ac7 0x165617e83010c71 0x8fe11f82d9064d 0x82e291802f0415) (w 0x1cf216cc31111cd 0x5c414a45f18c22 0x182c380460182e6 0x17c438546198c1a))) (q (q (w 0xb7c13c45f18c32 0xc44302417982f2 0x18be153886e8c33 0x191607580ef0cc5) (w 0x64a32ec5af0a39 0x7c18646838ade 0x7ce00f81f2861b 0xb9a34fc01f0f8d)) (q (w 0x7c10142e7803e 0xc5600f83148407 0x1f22370c01f1149 0x7c44e46f5803e) (w 0x1c6e00f88948e0f 0x22387c01f0e1d 0x7c1284009803e 0x3e00f800e84a3)))))))) (q (q (q (q (q (q (q (w 0xc4a009c01f0025 0x7c4974313803e 0x1ce600f89928e5f 0x194211dc01f0475) (w 0x7c50e4651803e 0x1d2600f8a1a8e83 0x28623a6c01f0f11 0x7c3c24789803e)) (q (w 0x1f1e00f89ee8f0b 0x1d1a00fc01f033d 0x2194199419f91f2 0x1a52199c2670622) (w 0x65c0db47c98012 0x209600986628fbb 0x10f2413c07b0749 0xbb41864831818e))) (q (q (w 0xd22419c34d069e 0x93c12982e7061a 0x32c34748339066 0x4c00787c8909b) (w 0x5cc0b782848f93 0x1ad61b186b490a7 0x18be0b981710c5d 0x219600480130cad)) (q (w 0xd3c1a4830b0e99 0x1b843a6886c90cf 0x9ca433c86705d2 0x15344ee42738b4a) (w 0x24007882490db 0xb1c169863a904b 0x1a6406386ee9117 0x9ce13985da912b)))) (q (q (q (w 0x26d2426c0c11099 0xc544b7489d8312 0xd160d08344914b 0x22ae30283170e81) (w 0x5fa317c62f0625 0xf5c348417f88f6 0x13ec02a811287af 0x5643f541138206)) (q (w 0xd1613383448fd7 0x2092463c2711099 0x219220dc41b0842 0xc2c0f94421801e) (w 0x5bc48886ca904b 0x2096187882490cb 0x27ea435c2c510d5 0x31431248e788f6))) (q (q (w 0xd4c3ed48f1816a 0x1f6e2c085f486a7 0x23de37a82250399 0x5f2482c5810b35) (w 0x1cfa0bec27503fa 0x6540d189078a5a 0x14ea497c5590aae 0x14924a7c53d10a2)) (q (w 0x30434c40398072 0x10741b583a49327 0x2004286887e937b 0x9fc47b49c184ce) (w 0x23de0c2880484ff 0x15d242dc57910b5 0x2726290851f07c6 0x19da05bc567016d))))) (q (q (q (q (w 0xfc42cd49d582ba 0x219435743f18b3e 0xe0e1c1800e93bb 0x277e25b84bf0f91) (w 0xd724f6c23d1209 0x126c3c5484f909e 0x18ac2ca49ef895a 0x27ee30f85948c57)) (q (w 0x261a4ffc4130b39 0x19742f24a01860a 0x9e232ec56d06d2 0x128421e4a198036) (w 0x59e0b3830c9437 0x101445d4a1d8c0a 0x28f62e486031463 0xa6a0aac1550fe5))) (q (q (w 0x5e436b47f3845a 0x290e116858e8daf 0x64a522c84d1011 0x1a0c29042098412) (w 0x64429046838a3a 0x1d340ea4a4786e2 0x152436e47a58f4a 0x1b842c4897e949b)) (q (w 0x15243684a4f82ce 0xdc40c5886c94af 0x29762a486de94b3 0x205252fc2270b1d) (w 0x178c3e248158b9a 0x15b43c145e38926 0x1c5c131856294c3 0x158e1b487ce84c7)))) (q (q (q (w 0x205a3e7c1330245 0x10341f348178b1e 0x29961e883e694c7 0xbd240bca3d102d) (w 0x1e1433242f5856e 0x299e18285f88f0b 0x72a445c23d1115 0x11c43af41cb8af6)) (q (w 0x1ab627486ac8ebf 0x274a4c7c46f131d 0x11ac3e949d384ce 0x14e23a80528fa7) (w 0xe721e1c46f0785 0x5740bf4a698a92 0xd5e1ab87c082ff 0x17a3e0c5431119))) (q (q (w 0xd54194405f8122 0xaae15588328653 0x26a21aac2a510cd 0xa7c199483389b2) (w 0x2de2aa80b68667 0x9fa0e5c5570395 0x104194427b84f6 0xca6153862e84ff)) (q (w 0x1792317c2e31385 0x16cc14e486787c2 0x29b6100859a94d7 0x29be20e84170011) (w 0xe7c1b886fd022d 0x179c2d788050a46 0xc2c41282030ade 0xd3e153834f0692)))))) (q (q (q (q (q (w 0x1a321cfc0c10d15 0x71c3ae46fd8182 0x15ce2b980088ebb 0x8f6121823d0c79) (w 0x1bc22dbc5b7052d 0x150c39a48058a86 0x12e4260842094e3 0x29d61888a3c94e7)) (q (w 0x208253bca4f0ed9 0x97c14e482185f6 0x29ee2a5853c94f3 0x222e191888b0649) (w 0x29f625b84bf141d 0x7ca53fc56f1049 0x1ec3d24225844a 0x28cc4c683228f4b))) (q (q (w 0x90c011498d8292 0xb54506898c8047 0xc8c01183269503 0x2a0e13082748047) (w 0xb4c13c81f7064d 0x3c009835a950b 0xdce1bc83730792 0x166a543c1570645)) (q (w 0x13043e44a8987a2 0x23a42f24a8b8972 0x91c1258674951b 0xf6c1fe800e951f) (w 0x12e4218844687b7 0x2a4e0b38a3c9523 0x3c1af80db0899 0xdcc1e480130012)))) (q (q (q (w 0x105c283444d8ada 0x2a5e04f80da952b 0x17a428c85b11409 0x281228cc4bd132e) (w 0x12f41b9844d13ce 0x28160a5869a93cf 0xc92254c4a909f9 0x20b211bc303046e)) (q (w 0x2240424303899e 0xbc417486e104a2 0x22603c83a4810b 0x17a54cc0790759) (w 0x16f448d405f807e 0xdb423c84469237 0x2a76249882c9537 0x1f0254fc9490d55))) (q (q (w 0x1c4a48dc83f1236 0x12a2389c247026e 0x16c05e44a98822 0x2a8602d80c2817b) (w 0xe92551c9130e95 0x18343a543838706 0x10642104aa58e0a 0x126445f4aa7883e)) (q (w 0x17e224cc4fb09f2 0x124c27e4aa98612 0x14a4324829c9557 0x229437a4529832a) (w 0x192613382a105e6 0x1802452c2d90e09 0xb143248a8705f6 0x1fdc38746018542))))) (q (q (q (q (w 0x1fe44a480af0302 0xa8413386010d9a 0x19262a1869a8c03 0x19c2366c0bf1501) (w 0x28640814671815e 0x64e01781929433 0x15e448d89c50b39 0x1b84195896e9237)) (q (w 0x364336496f8b72 0x271609e87b881b3 0x163a30ec61d0c7d 0x8b429b863f8802) (w 0x181c2d88a6b08d2 0x3cc3bf4a6b8c0a 0x139423884609503 0x29761158a5c950f))) (q (q (w 0x2ab642585b1150d 0x124c251816b0e59 0x1db20cfc747033e 0x293c267834b13a2) (w 0x1cdc0cf8aa5114a 0xc6c3628385155a 0x297446182350622 0x1cb21a5c73f0e96)) (q (w 0xd2c2be48a58fa6 0xe142a7853c8697 0x194c29a88348a9f 0x3cc07a80f70d3a) (w 0x1b7a2bec26701ca 0x1cfc52e834b0456 0xef603983bc8697 0x15642ab85430a55)))) (q (q (q (w 0x1394230837b13a3 0x2206440858e94bb 0x2064299c1950a65 0x15642ab837b08ba) (w 0x1041324aaf89ca 0x235c07e8101018e 0x194c00b89d10b5a 0x2abc43d80e501ee)) (q (w 0x212c3968705027a 0x29742d88427085e 0x15640ee855b118a 0x274623884e50e32) (w 0x3f4063846d0e59 0x15f43794a5d827e 0x1cdc0728a5d0afb 0x29763a5834b13a2))) (q (q (w 0x1fe449f82f30e8d 0x226c38d8705031a 0xa6a38dc55b0d8a 0xc444bf8a751486) (w 0x24fe3a58705154a 0x150c29681950d99 0x1c6c379819f127e 0x1d2c29385590aae)) (q (w 0xd2c4e8873714ba 0x6544c0419f8e96 0x150c295852d06f6 0x15f2366c5590aae) (w 0x67c36680e5143e 0x10b4294419f8696 0xc4447880e50136 0x6cc38281030202))))))) (q (q (q (q (q (q (w 0x193c319819b14d2 0x14b4021837f0c96 0x156c2a188c30a56 0x155c1d981db0762) (w 0xd2c3a587190ab2 0x26e34e813f0d3a 0x151c295837b150d 0xa9442586df0b62)) (q (w 0x194a0cdc5590aae 0x1d0425f800f0012 0x172436288c513f2 0x1b7a0d9c4e51176) (w 0x1bcc13282a1121e 0x1cda0edc71903ba 0xc5c0d941dd88e2 0x1a9430588bb0802))) (q (q (w 0x14aa0d9c87b09ca 0xa8436f82658a8e 0x1bca1d8c5590aae 0x1d1c1d8c3b112e6) (w 0x77443d837b0366 0x66c382855b0aaa 0xdec1d841b38e6e 0x66c382855b0aaa)) (q (w 0x10bc235846083bb 0x14ac02081da8763 0x16b406380b50202 0x1184213854301fa) (w 0x3942ac85570ab6 0x1cb40cd8705027a 0x11c427281dd0762 0x66c02387468337)))) (q (q (q (w 0x1cdc27281b30516 0x1d2c34e819f0136 0x151c1ce409b8696 0x66e153879b0e0a) (w 0x24bc1bd84751305 0x29a42a186df0a56 0x3cc49f85590aae 0x22220cfc19b0a4e)) (q (w 0x3cc2398a37155e 0x20641bd85328367 0x3cc2ac855708ce 0x76c26788b283b7) (w 0x11d40d987370e8e 0xd2c04d819b033e 0x280c231409b8e96 0x11cc26c87368337))) (q (q (w 0xa5c2dc84cf08c6 0x67e2f78aa301e6 0x156c0cf82fb0be9 0xc142fa419f8aae) (w 0x67c15381b38e0a 0x17e20cfc5570ab6 0xa6c40c82fb099e 0x776060851a83b7)) (q (w 0x1cb41a5c4b107e9 0xe1439f439d8762 0xd2e1a587468767 0xa9436f82650765) (w 0x15642ab83050e0a 0x155c4cd426586f6 0xd2c39683b104ca 0xb8c37942658e8e))))) (q (q (q (q (w 0x12c4396434b91c2 0x3dc22e86530696 0x17d417d819b0926 0x156c2aa85d907ea) (w 0x99446287470aae 0x4c20cdc747073a 0x9960638131825a 0x66e04d84710335)) (q (w 0xa521a5c4711189 0x1bd4013819d04f6 0xd2c32988b90372 0x99c36282a10f1a) (w 0x6a40da89068373 0x26340818327032a 0xbbc38280c10292 0x155c36282c50dea))) (q (q (w 0x1c120dac2670ab2 0x17d417d88ed14d2 0x6ca13dc5570ab6 0x3d432988b9053e) (w 0x6ce13385570ab6 0x6cc32981b51149 0x1b7c13d80f701ea 0x4c455141b38372)) (q (w 0x6cc37980bf0bea 0x1a742f785570ab6 0x66e0cd809b033e 0x244a0cfc373088d) (w 0x66e04d819b099e 0x1cdc2f784d91545 0x10f20cdc09b0336 0x31c07e41b38f6e)))) (q (q (q (w 0x6e61fd8a12836b 0xa7213dc56512e5 0xb5413c434b81e6 0xece305895e873b) (w 0x17a405382b90235 0x172c21a87ab08c6 0x3a431240a7896e 0x16ea08dc3b501ce)) (q (w 0x19e215cc17302ea 0xa721fac13d0276 0x11c4053442d80a2 0x3ea22ec61109be) (w 0x138430c451b81ca 0x14ce3a683468a53 0xd1c12e86210529 0xbbc308818d104a))) (q (q (w 0xa7c328891104ce 0x118212ec5d510ca 0x36c45145578702 0x1ae4217846b0fa6) (w 0x17407d40db8022 0x39409981610cfe 0x138c20b87650a1e 0x11c43088a7d017e)) (q (w 0x15b419a85ec81f7 0x3ec1a08a0f10ba 0x3ee238845d0c22 0x17b445882f10325) (w 0x10741b4856d07d2 0x138c54a41938c22 0x18440c98a0f066b 0x146c3b2434188e2)))))) (q (q (q (q (q (w 0xd0453e80bf026a 0x3ec328867f00ba 0x1a5c37686d908ba 0x278a07dc25d01b6) (w 0x279c27183b1118a 0x1174217846b0fa6 0x97406d80fb0c22 0xa944b7882281f7)) (q (w 0xd0630884bd06aa 0x15bc2e688250a65 0x36c1a089970bd2 0x3ec1528611107a) (w 0x1d41df40db897a 0x105c1c083a512ca 0x26e21a0c4e3118a 0x196228dca0f14fa))) (q (q (w 0xd041b88965118a 0x117428d84e308e2 0xa521a0c6110d72 0xcac370819d141a) (w 0x2fc1a0851b858a 0x184435c83550dda 0x3d42864341854a 0x18e133869300c6)) (q (w 0xa9406d86970682 0xa9403140db81f6 0x2b4185811e80c7 0x9b421b80f5052e) (w 0xd742b985ec81f7 0x1d94231846509fe 0x18441aa845d08e2 0x47c2d88978823f)))) (q (q (q (w 0x1e3414b850d0656 0xa9430880fb06aa 0x1e74370411f88ba 0x17a2185c2a50656) (w 0x16e418587a310e2 0x18441aa811f0b66 0x9ac1478532823f 0xb0c3a64341854a)) (q (w 0xa942f38a7f068e 0x18441a0845d023a 0x60c01282148587 0x14142f0846106ba) (w 0x1f221a0c5b109fe 0xd044bd45339342 0x1d341a388250526 0xd5415282c30b9a))) (q (q (w 0xa9407d80f70c22 0x8ca161c11f08ba 0xd7400484030802 0x12fc27f850508c2) (w 0xfe41ef80088467 0x221a0c4610a0e 0xd061a084e30ada 0xd041df83b90a65)) (q (w 0x23cc23882330266 0x25bc0ce82950466 0xb0c19583390dc2 0x3ec08f80e501ee) (w 0x18441aa806301be 0xa9406d843908ba 0x73402a80fe823f 0x3f2119c17102de))))) (q (q (q (q (w 0x8cc12c80150276 0x1aac3d680c701ca 0x44003800d13ba 0x36c18d85d5023e) (w 0xce440a411f854a 0x85209dc32d0e9a 0x960c180250ade 0x1a6c32485790eb9)) (q (w 0x209401281950346 0x1a2c152834705f6 0x17a42828818804b 0x68418585b30f46) (w 0xd5415280f70f1a 0x9435142158c22 0xd5408e813b12b6 0x1a2c10a866d0c22))) (q (q (w 0x10e403180df01f6 0x1174152811f01b6 0xd54347884d0a36 0x10e4031868b0c22) (w 0x96152811f01b6 0x18e27184710aad 0x2594462895506bd 0x11c420b838100c6)) (q (w 0xc243ed40fb89c6 0x47e25f8192823b 0x1ada087c165021d 0x11c419a80630926) (w 0x4ec08784208277 0x184412e884d023e 0x4cc06d802508ba 0x138c26640db82c2)))) (q (q (q (w 0x17452a410f88e2 0xa7c50f89de8277 0x5421186510a22 0xd7c23280e50276) (w 0x3c00980090e5e 0x217408784210792 0x9422e861101b6 0x97408f40db88e2)) (q (w 0x15943e0411f804a 0x22641d280290a46 0x5842a583710d36 0x259446285b506be) (w 0xe04031810f01f6 0x47c50b84e3082e 0x36c34586a30d1a 0x1844012895b08e2))) (q (q (w 0x3cc449402588ba 0x1844153834f0dc2 0x217c012847b02be 0x28aa06dc025054e) (w 0x14fa08fc35d06be 0x29a0b2c4610b6a 0x23343b2419389be 0x122c2764215821e)) (q (w 0x17e2119c46708ca 0x1cba12ec4d50afe 0xb0e3448909090a 0xc2e2c3838b0a71) (w 0xcae07b80f506b5 0x66080801901f9 0x1852023c4e5008d 0xcb62f685eb0b92)))))))))) (q (q (q (w 0x62c290802b03a1 0x1e603c86768057 0x7461b984bb088d 0xd5a19cc5b91375) (w 0x110c21e803d003a 0x2b21a0c0fd0206 0x2b621b826d01ea 0xd3e1ae835f08c1)) (q (w 0x5c40b980c11319 0x18f4333856a86ab 0x100e16a884486af 0x40223dc4cf12d1) (w 0x9ec292415382a6 0x9e413a81770b4a 0x5d429e427b85ae 0x13361c2848b82e2))) (q (w 0x141627584e90f91 0x217a28dc2a310bd 0x10bc15c45338552 0x1a922abc5c90a7f) (w 0x152c266455989ca 0x441c087e0899b 0x2adc00d000e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(5,116560313360519),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(12,17593863946245),(15,1040433780048076967),(17,14905541226988472598560),(18,139103321989272),(21,8560307160485383684229),(22,2150098844208105591415719610859524),(27,35738288857105),(28,76170886807767536089759877),(35,140204712927422),(36,122060287320199),(41,122056059502727),(47,1438954134037080383492),(48,19948751844240868136501252),(49,15101214927),(54,262472608100405034161413668908),(60,810732054760554512),(63,342311506039324676),(64,972878685320454280),(66,5131964675349653641390788703420561),(68,7969930297429825101969),(72,548888),(73,67103352657652185947758630),(75,53332622876737),(77,1032299),(80,7342691439533838475398),(83,9445872500154973249752),(86,10335977619),(88,2150158270771006118223683948429316),(91,37782953658532082238308398),(94,22542136057861),(97,238708374114467845),(108,64381978300462753186365464),(109,16980385985),(111,116560313385109),(113,68725181653069),(125,127558450012322),(135,140752589545632),(137,534849946030915780637762986004),(140,69827377815649),(141,262470492037476332790977060868),(142,8523825199),(143,7969723107104598835332),(145,105007723020320),(146,4612122903329531928601),(147,563017031013433421),(151,2150158270771006118245676664365100),(152,52231030382612),(157,22541666271249),(160,4362461201),(169,292747721150963720),(170,436871705521209361),(178,8781690632659956973734),(179,1148557006153965730),(180,139103322153108),(181,1802453),(182,14295441555),(188,29140078370836),(190,88253540411941717050294276),(191,1013431976714248337),(201,1153060607929049304),(205,107),(207,8117549295912521187534),(210,1044962122310951047),(211,15503401107),(214,1035923583082487942),(217,414377898989232148),(218,382835107532316694),(220,67405584369309406687568005),(221,53332018733109),(223,69827377856572),(225,950360688592978068),(227,554003234286264358),(229,33551491928950896100589612),(232,68010121106633660036661453),(237,7969822193443494944878),(238,5704458262),(239,1769972931565568044),(243,828755250907390102),(246,68723839246377),(248,562985691710398505),(249,102266259734690),(257,105015844151461),(260,851279296895164548),(261,8707881124070914588813),(265,1744989),(266,1153045213556711444),(271,572014334193680422),(272,57179973738535),(273,6510329941),(274,860289795288826018),(277,1892521),(281,9371954914522065059990),(283,571992889958408224),(284,105007722922009),(285,15100747911),(286,1842030526073356337),(287,35737148137504),(288,69827377815646),(292,2251609936497483573855380341899308),(296,869296994543485073),(299,127008492896406),(301,4685968447862754295870),(302,69825498570814),(305,25692699171557777468342276),(306,427888698072670233),(311,139103389048979),(313,563000534983155748),(317,8560172024452035813396),(319,342312608973602825),(320,16980386005),(324,118761349890183),(341,77380661164108104280064160),(348,16778936483),(351,124258908332187),(352,68727664451629),(353,4482947376886817343697789012566148),(357,68723839295520),(360,68726725271643),(364,140204712902849),(371,869298644079460514),(378,864796144500637868),(380,138551150149807),(383,436899746557763616),(385,14966071388),(389,1148545463832297679),(390,1148524020670759074),(393,9408978994412817498272),(394,140200551743650),(399,468418345805676589),(404,1148557006153711769),(405,108312768209028),(406,9335115473969160388796),(407,8265123243004034801759),(408,310765968152494085),(409,77380661330747888367894688),(410,1153045214430691535),(412,972894631259168916),(413,53330676531241),(414,35738289143825),(415,436899746759057433),(416,262471096758649569834780794900),(417,9297848144166145523836),(418,815244451555491975),(421,104465551376537),(423,8191327235316793786500),(424,80273342496835),(425,3911115110478942609412),(426,734133472868139033),(427,37480722275684918933962796),(428,69825968529475),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,124804368744580),(434,200665972908036),(441,119861063303365),(447,179225630400518),(449,65894427099298018381332615),(454,1013428677306949767),(457,1148524018992881814),(460,828755250437603476),(462,35737684967444),(463,89620398907413),(464,1153045214564843680),(472,123709958037702),(473,9408979014756534567118),(474,15053020595190753755202),(476,923326993851793540),(478,7969952807728494854277),(479,932334193106534532),(481,959367885968531592),(482,986377388634980484),(483,68725987065881),(484,119860593524899),(487,53330676514857),(490,563017029805252677),(491,5608377720134768689176),(493,1076480171736342663),(499,37480722203628425615786028),(502,59380607868999),(504,59380607868976),(506,105562780213273),(507,3837386691975785865248),(513,69825498456117),(519,1148524019798188182),(525,9298172442926566744188),(528,981897982156013608),(534,896320791397974151),(544,6789077428895189098590),(550,626469296850763880140341936280),(551,120960574496901),(558,139103322202305),(573,122604070346862),(576,52232909922324),(577,1044962122311188615),(581,127558852591779),(588,15053020599040118112288),(596,6510190624),(611,138553499295956),(614,1892515),(642,1148540514217656372),(646,869295895099048086),(651,1139538264241643693),(652,77380587557299986947023036),(653,12148039833),(660,9445881521098324664513),(665,11342733465),(666,9999425558),(671,16778961059),(679,127008760996006),(681,1135008823070654488),(683,140204712829091),(684,140204713033953),(685,1139526168137490595),(686,99516943638678),(687,292763115857453076),(688,8523595835),(689,139103792021709),(693,1639378441399271468),(698,138554371571884),(705,314470321470415540720478142508),(709,139654017630414),(710,139654017630382),(711,131407076245678),(712,139654017433774),(714,1783483730917580844),(731,124807321944214),(737,68725651284027),(745,1144052860663316666),(753,77682819007700594703638610),(760,1157564200911634496),(768,631425891272117081844413104153),(777,69823350833177),(780,1153061709118423233),(781,436884902143983641),(782,1373656164356964396),(783,1787965337157812228),(785,1823994134176776196),(786,1842008532686258180),(787,7748447747163028619411),(788,17614238568165740802326436309092384812),(789,32038932580268223836233732),(791,8389304373),(792,1008926177124515936),(794,118761350029447),(795,14499618272979467206722),(796,1783483730447679532),(797,1819512527466643500),(798,1842030525603495980),(799,131407076188334),(801,14942340130748496445506),(802,1134991228871409788),(803,53332622876704),(806,3252551),(809,80273342496875),(810,14610298737421724516418),(811,756685010740740136),(812,954843394345042004),(813,15503966421),(814,1153060608398819533),(816,864771401797632064),(817,1134987379439861884),(818,7674638256168252850309),(820,1143994578694602878),(821,1035908187637710950),(822,684627416702812184),(824,81920126033942),(825,68723839180832),(829,1745044),(830,1008886589873487968),(833,76473118397796776538341508),(836,118760544575635),(842,810728206269186100),(847,1135034664614461636),(852,1148557008368713906),(854,140202431004822),(856,4612176960270029594628),(858,8338666980381257408572),(859,116004651442196),(861,46731391868950),(863,69825297277007),(865,139103322153156),(867,1144037465621504206),(868,307042379040141845761037533250),(875,262463237818372264576912883718),(885,15089914069593136472110),(890,1139514621721690274),(894,756688305986535445),(899,77380661434328480975593634),(903,9408668237791386419350),(905,4362510377),(907,5704802357),(910,7859069664260307075112),(911,8523358261),(913,1035926878865449012),(915,35738288914449),(919,981896882308792452),(924,77380661294714143345311906),(928,77380587633858430155210914),(932,9445881522748464136354),(936,104465954152598),(937,69827377741886),(938,116011430297753),(939,69825297276990),(940,382838957635182617),(941,1148536666329833670),(942,4685968447862754230310),(943,15503991003),(944,1153061708313116883),(945,1153061709319864540),(946,15101190294),(947,14295670917),(948,32988906012697),(949,130857454854319),(950,1148557007965921468),(951,1148557007965921461),(952,60480052396080),(953,128105990062120),(954,129757540286633),(955,101709120864280),(956,7969952820925654245509),(957,1017919075747627048),(958,127558852821158),(959,127007687123094),(960,1013428677710069965),(961,1153061709319864508),(962,68010120926460533521105029),(963,140202833264775),(964,123709689569415),(965,262470492037476332793191841836),(967,109412279795844),(968,120960574726297),(969,104465953898643),(970,105007722922016),(971,101715093651496),(972,53332622811168),(975,6641553030194527731764),(976,118760544821398),(978,70124818818631641123307665),(979,69825498669118),(980,116010826121366),(982,12349366422),(983,69827377766453),(984,118761551708308),(985,7969822190145161576593),(986,1044959372391325892),(988,35738154770464),(989,53332622934081),(990,69823350833184),(991,1153061709319880926),(992,69826236964912),(993,2150190453584585897409895756611588),(994,8707908162155446968402),(995,9408965508355497230498),(996,981897982156111924),(997,101167217803412),(998,69825498578969),(999,105014165512252),(1000,869295895300423853),(1002,13825794191),(1003,1148542164491976882),(1004,137454121795771),(1006,3837386664484639416356),(1007,69827377856604),(1008,626461136084909589234153734276),(1009,53332018872373),(1010,69827377725500),(1011,35738288988192),(1012,1148555905367113890),(1013,53332622712849),(1014,114905475416096),(1015,414377898519330836),(1016,69825498677280),(1017,1076464776895651990),(1018,475423382946137693177195593753),(1019,83015275585556),(1020,103366442524836),(1021,67623992074260),(1022,68725651431484),(1023,563000536661000252),(1024,828761849185280148),(1025,382835108740366361),(1026,126455917649972),(1027,69825297104947),(1028,53332018872340),(1029,53332622934041),(1030,117104498688032),(1031,14647097636780345917465),(1032,122602056810528),(1033,53327991848968),(1035,9445881522747927412910),(1036,999917876881440918),(1037,69823350931488),(1038,68725651243059),(1039,563000534983155732),(1040,101165136601139),(1041,123709823819986),(1042,106115691282594),(1043,7969930297429825233041),(1044,46733606690866),(1045,1949927),(1046,6510329948),(1047,122060287942806),(1048,414377900465627161),(1049,8523620369),(1050,828761849185075333),(1051,117104498688025),(1052,118761551593620),(1053,68723839205401),(1055,69827176489054),(1056,68725181661209),(1057,1013428677508718790),(1059,15973802153),(1060,14497136787),(1061,140204511600833),(1062,98966247743509),(1063,7342632901535245418628),(1064,139654017376430),(1065,101167217795220),(1066,69521204567138108836216985),(1067,69521019982594984262156422),(1068,65288783476258500376731781),(1069,572024779621326918),(1071,12349366425),(1072,105011884302430),(1073,7969822190145161576581),(1075,9445872513899808006341),(1076,1040435979876712623),(1077,103912372674645),(1078,127006747730084),(1079,1148524020201046182),(1081,123709958037654),(1082,124257968619629),(1083,1044962122310688903),(1084,1044949476048052369),(1085,1148541614534738070),(1086,1040432680938946695),(1087,9371810781740125044884),(1088,1076486768604676274),(1089,9445881522744840306863),(1090,101167217893526),(1091,8560329700476370092167),(1092,1148541614534836374),(1093,14905446628856108064800),(1094,572016533284118576),(1095,1148555358832025663),(1096,9335178458384990478353),(1098,8264952076524132671509),(1099,626464157735029013051152777296),(1100,684626311486185496),(1101,140200686035094),(1102,12617949353),(1103,77380661366775035649687714),(1104,68725987065921),(1107,130306154496048),(1108,68725181661237),(1109,77380661434362018630697122),(1110,810732055700734004),(1111,138004548583588),(1114,35738289143853),(1115,468396903651024913),(1116,846777897163571333),(1117,1153061709319749822),(1118,131398888128560),(1119,15053020599039849799746),(1120,53332488708128),(1122,14899937427),(1123,83568588398613),(1124,7969952822025636069509),(1125,50583642480660),(1126,88520819679252),(1127,53332421550148),(1128,69825498669088),(1129,572010485097603104),(1130,53332421550112),(1131,46731391868947),(1132,106115490029732),(1133,7969930302377627287687),(1134,140202229776591),(1135,16980287693),(1136,8117540287063797440645),(1137,981897982156210240),(1138,1144034165945630846),(1139,8301755493232384573575),(1140,130299510718544),(1141,14227628085),(1142,106115624247446),(1143,53332488593440),(1144,15089819494548301324294),(1146,76170591646364754410602656),(1147,1139538264241578153),(1148,8389484636),(1149,8389361723),(1150,69827176046639),(1151,68725986992195),(1152,69825296998447),(1153,1148557009039663292),(1154,572016533283668015),(1156,14899912854),(1157,138548599619708),(1158,563000535318634528),(1159,382828510462550021),(1160,139101174407332),(1162,130857454854370),(1163,103908211408928),(1164,105016044560416),(1165,5192923324204900924512264046567472),(1166,572024229395554336),(1167,108312969494662),(1168,846776247694688277),(1169,77078319285468826546208958),(1170,15503892630),(1171,118760544133143),(1172,14227832899),(1173,69826370846779),(1174,76170591758970140204089492),(1176,1148548762098712766),(1177,118761551470739),(1178,14497235079),(1179,2150190453584401461496005454520324),(1180,1044949476047913093),(1181,1044962121640181896),(1182,1144052852139499615),(1184,122408425186410819356295234),(1185,119688342092277903713206338),(1186,563003286044188704),(1187,2150158270771006118243477641109550),(1188,103366442524835),(1189,20771337592410081520240230993746149422),(1190,123314344747335549675126816),(1191,9371990951566763212966),(1192,99517547618454),(1193,127008492945558),(1194,1044953874766020741),(1195,7969952822025031950483),(1196,8486452642841525289094),(1198,131407076245695),(1199,9445881522747927675086),(1200,7969930297429825085575),(1201,972890232742617221),(1202,14899937415),(1203,8523395679929217761412),(1204,69827377872990),(1205,179225630400551),(1206,53331683303456),(1208,140202431152326),(1209,563017030878896181),(1210,122602056753184),(1211,122060287918233),(1214,131404995559591),(1218,7785255666367503343748),(1219,69825901346878),(1220,959367887847833733),(1221,118761551610006),(1222,6567788523516898517012),(1223,14899912857),(1224,572024230133956687),(1225,1008889885857849365),(1226,1144006670839177256),(1228,118761551609991),(1229,69827377872958),(1230,105565801316527),(1231,990910679573217413),(1232,29139205824534),(1233,53329870921750),(1234,35738289086496),(1235,53332018757657),(1236,6510329873),(1237,9445881514501254799550),(1238,35738289086505),(1239,972891882009985157),(1240,14647012045846229434372),(1241,122604070322279),(1242,103366241099940),(1243,118761350357142),(1245,972894631594926228),(1246,8302007723402040770693),(1247,122060287918215),(1248,1144015472569794708),(1249,68725181481013),(1250,35738154770457),(1251,9445881521098660233422),(1252,1135034664614199460),(1253,35737685082132),(1254,53332622385169),(1255,1777731),(1257,12147957893),(1258,8301845569623179034640),(1259,7969822190145161576583),(1260,69827377815614),(1261,35738154827793),(1263,9335065932723052249140),(1264,1153061706366836926),(1266,972891882010124421),(1268,7969930297429825101957),(1269,495453138984640553),(1270,572016533283807279),(1271,2535563671855448907461402672087084),(1272,53330676531260),(1273,14497259668),(1274,8228220748206714683528),(1275,7969925793830197731463),(1276,122060489293974),(1277,262463238002884740209226858500),(1278,53330676531217),(1279,495453140125351953),(1280,69825901346881),(1282,1035911484024823841),(1283,7969880750134456926341),(1284,1144037465621381325),(1285,563003286044188737),(1286,98410317651988),(1288,139654017433777),(1290,563003285440069692),(1291,981897982155882520),(1292,2213847997219260760069),(1293,436895898602676244),(1294,77380661434362018630475938),(1295,3556974614),(1296,123709957914777),(1297,563000534513369133),(1298,16040902799),(1299,8117526774614708363397),(1300,13745237663752),(1301,118761350283417),(1302,69826370871355),(1303,1071983720075411625),(1304,9445881522748531531966),(1305,35735805804564),(1306,53332018831392),(1307,140202833658009),(1308,8389140542),(1309,55617155035930145912463380),(1310,1153061709319626942),(1311,122609573044256),(1312,140204713033921),(1313,131407076245671),(1314,810731502320656466),(1315,127558516908165),(1316,101167016493209),(1317,7969822190145161552008),(1318,126455112343654),(1319,9408979015304142626978),(1320,53332488167441),(1321,53332018855953),(1323,98967321649204),(1324,15503532165),(1325,2150158272886700134584117446836249),(1327,131407076245681),(1328,1153061709319610556),(1329,307042076550432525621431648300),(1330,37480722203630075017445420),(1331,69826371108929),(1332,7181180969),(1333,1153061707239112854),(1334,495453137709432877),(1335,123709689569413),(1336,126458870440032),(1337,9335047913926496157736),(1338,1153061709319626945),(1339,9408979015305954599074),(1340,104464745938995),(1341,127008761233574),(1344,15503868057),(1345,32989308690452),(1346,292763115857379348),(1347,140202833756358),(1348,495453139051847728),(1349,9335047913926496256052),(1350,77380587633858424718819408),(1351,92368640942129),(1352,1139531116745236676),(1353,9445881522746383933602),(1355,810731505945059460),(1356,8560262142083107856529),(1357,120960574963865),(1358,14831853662),(1359,103366442377268),(1360,238713322386694149),(1363,981899629007347752),(1364,69826371108911),(1365,121502545084448),(1366,140202833658049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612047,get4 s2612047 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612047 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146e345851b0d55 0x5c41a582fb03e1 0x1c299865702e6 0x148a299c011001a) (w 0x5bc1b485738ada 0x10d41e4457d82ea 0x156e2be83810ab6 0x10d41e484eb0631)) (q (w 0x15f42ad846508ce 0x14cc36581ef03d2 0xd2c07984750cc2 0x44003817302e2) (w 0xc66345851b001a 0x2ec28dc42b0879 0x14ce153885e8177 0x1ff22adc68b0632))) (q (q (w 0x10f22d6c43d058a 0x2bc2d645e18ffa 0x5bc0b98285153e 0x16842f945ad8d56) (w 0x1a2a1f9c52d07e6 0x187412645ed8a66 0x156c26788368c3b 0x10bc236838108c2)) (q (w 0xf2425c816a8c43 0xae2310c8df0c42 0x286a319c4350b96 0x1934327865511e2) (w 0x15f41e483eb06fe 0x168c2e2852b0086 0x1acc2f9821f0b42 0x15e42a1855b0d8a)))) (q (q (q (w 0x18ce36784d90c66 0x1b221cfc0f9073d 0x10f424084f10942 0x10d41e483eb073e) (w 0x1acc2be82b9084e 0xcc2240c55b0baa 0xfac364835309ea 0x10f421f83c90942)) (q (w 0x15f415c8427086a 0x156c2ea86c50d66 0xcc631985c90a86 0x1286296896b0a55) (w 0x12542ad839f0661 0x17242a1848109f2 0xcc62ad8633027e 0x109c21f801d06a5))) (q (q (w 0x40c24a85c90572 0x4fc51a839f0682 0x15ec362855b0c66 0x133436043318662) (w 0xcc631086b90662 0x44063867b0cb1 0xe7e057800d000e 0x148c2b284ab0bb9)) (q (w 0xb14365817506da 0x12060b78173050e 0x1ae425186b50ffd 0x1aac14382c50902) (w 0x5cc057855b073e 0xcc4365817502de 0xd8c43a85d6873f 0x128c21e84430b46))))) (q (q (q (q (w 0x5aa240c17502de 0xdb4291857507ca 0x5bc0f184810cb2 0x1c19886cb02ea) (w 0xcc61cf800d0022 0x1b3a1cfc4e510e5 0x11ac25e85571236 0xc9c162828701ba)) (q (w 0xcc435e816f02e6 0xc6c18c814901f2 0x120600880070a86 0x1b3a24ac16f1369) (w 0xb1427ac5571036 0x37415082848afb 0x1a9c24a857d0c43 0x5bc0b98481048e))) (q (q (w 0xc6c18c814901f2 0x1ae2240c0070022 0x13d418d831906aa 0xd5618d83190292) (w 0x14641b9838b0a79 0x37423586c30326 0x1b041aa82c5050e 0xc6c18c80f90902)) (q (w 0x5d40b8816f02e6 0x4400383310d7a 0x5d406d86ae82eb 0x1af20bac3310d7a) (w 0xa1c06e83310502 0xc6407c816f02e6 0xcc435e81750c22 0x188206ec0070022)))) (q (q (q (w 0xc9c12386a70a7e 0x52406e82c50bbe 0x1844330831901f2 0x1af40b7817302ea) (w 0x1c008800d0662 0x5d606085e081bb 0x1b2c35c84b1058a 0xab42d6435581ba)) (q (w 0xbdc13883550d16 0x1ae425881e303de 0x176a0f1c0dd0d96 0xae436585bd0426) (w 0x37416281e3085e 0x5bc0b9892083c7 0x78c14f894882df 0x12d403183c885ef))) (q (q (w 0x1af4235878102d6 0x17821aac42f0662 0xd5435c83c98962 0xbdc33082dd02de) (w 0x1c06e86cb03c6 0x263206ec00d0022 0x184a0b7c17102e6 0x8542c74171848e)) (q (w 0x156c06383110c0e 0x183c27281e9099a 0xcc435e80dd0d2a 0x5ce0088007001a) (w 0xc6406382d502dd 0x1a5435c81730cc2 0x34008800701ba 0xc6405f816e82e7)))))) (q (q (q (q (q (w 0x155c365866105ae 0x3406e869502e6 0x181a0b7c011000e 0x196c031858f0622) (w 0x183c272842f03d2 0xcc435e816f02e6 0x5ce25a882282df 0x7bc21782b90ba6)) (q (w 0x2764098824083c7 0x1ae406384cd0cd6 0x1a540b786cf03c6 0x1af401286cb01ba) (w 0x342f680f90662 0x1982012c0070022 0x1a540b786cf0e3e 0x44003802501ba))) (q (q (w 0x11cc5154007801a 0xd741e2813d142e 0x1c1af83b9077e 0x340a28630801b) (w 0x1c1dc83bf078a 0xd741af8a86801b 0x28fc1d24025800e 0x180434a40dd88c2)) (q (w 0x25d4234416f836a 0x11d4336816f01ca 0xd741ad807b01ba 0x195c4fe801506be) (w 0x18c40068325048e 0xf141dc83bf004a 0x11b4413416f800e 0x5ac24984fd0816)))) (q (q (q (w 0x18c4006835d06b6 0xf141dc83bf004a 0x540b78659000e 0xc94123865713fa) (w 0xefc0128631001a 0x5be00383c50772 0xd7c1ae846d08c9 0x11d423241e3800e)) (q (w 0x1c1af835d01e6 0x5bc092866283d3 0xee41df80250c62 0x195a092c007078a) (w 0xc941628247113a 0x19b409286950646 0x2532092c00d03d2 0xbf4180863d11aa))) (q (q (w 0xd4432984ab0ce6 0xee41df8631024a 0x1c0068025078a 0x1aa20b7c46d0cb2) (w 0x5bc33141ef84ce 0x1c1b0835f03de 0x5bc408846082df 0xd840f786630956)) (q (w 0x18c4006835f06ba 0xf141dc83bf004a 0x11b41a7416f800e 0x6d432c41ef800e) (w 0x5bc34a800d03de 0x31c225865883df 0x7bc22c80fd015e 0x341af835b01ca))))) (q (q (q (q (w 0x7be0b78695000e 0x2a1427d88d500d9 0x194c0f18659018e 0x94318800d06a2) (w 0x1a541e283b9077e 0xc0417e84cf02de 0xd7c1ae81ef08d2 0x7a43368125000e)) (q (w 0x19ac2bb8a2e80db 0xd741b089870bf2 0xc941238657000e 0x13642388630824b) (w 0xefc1e284cf069e 0x1b433480070772 0x5bc182812482df 0x360368669001a))) (q (q (w 0xf141df847309d9 0x1192036c5ef000e 0x3cc003835f06ba 0xd74079846900da) (w 0x188a036c00706be 0x164205ac0b5018a 0x49629e8539045a 0xefc1ae83610a96)) (q (w 0x11820b7c5ef000e 0x36c238866308f6 0x34471835f06ba 0x1c1dc83c5077e) (w 0x7a60b7866b0af2 0x16ec26c85bd107d 0x19ac1af836104ce 0xefc0f4863102de)))) (q (q (q (w 0x7be00383c50772 0x4660b781190cd5 0x85632a864d0941 0x133c1d882650cb1) (w 0xd7408c89690c62 0x1c1dc83c5077e 0x1a54036866d0af2 0x4660b7866b03de)) (q (w 0xefc00680db11c5 0x198c00383b9078a 0xefc197800d8232 0x46600383c50772) (w 0x1e641fb80190161 0x14ac021813f01fa 0x87c41f85a10b8a 0x194c23480e50232))) (q (q (w 0x15e41af835d06a2 0x19ac2a1806d0cda 0xefc006863102de 0x13b400383c50772) (w 0x1c1df83c5001a 0x13b4234400d8bde 0x1b60fe86288033 0x394058c13f0369)) (q (w 0x1a541af835d08d2 0xefc0f4863103de 0x46600383c50772 0x1604401806d04e9) (w 0x17e440385c7087a 0x46426785f70eae 0x1a541a88653018e 0x18c43d3825d03de))))))) (q (q (q (q (q (q (w 0xf141dc83bf03d2 0x62036c00d000e 0x17bc1af835d01e6 0x285c00383c5077e) (w 0xefc1e281e900da 0x198a00cc0070772 0x133c3a984ed0d86 0x17bc1e283bf06b6)) (q (w 0x1c00680190cb2 0x1b62368460801b 0xd7400c8659001a 0x222006c00706be) (w 0x102c209801508ea 0x56003835d06b6 0x13ea00cc4a509ed 0x18c400a84cf0272))) (q (q (w 0xefc006866909ca 0x5600383c50772 0x394080805501b9 0xd741ad81e308da) (w 0x54336813f06be 0x3433484e50c62 0x1c1dc83bf078a 0x22432386588113)) (q (w 0x18c400a866d027e 0xf141df84cf09ca 0x3433480070772 0xd7c1ae806d002b) (w 0x30432c406d800e 0x11a407280fd00da 0x1c1af835d002a 0x3cc50b406d827e)))) (q (q (q (w 0xee41e283bf00da 0xd7c1ae801508d2 0x2a1c3184015800e 0xee41e283bf002a) (w 0x19a4003835f06ba 0x2fc40f400d801a 0x182c053401585c6 0xe8c3da869e80db)) (q (w 0x29e01483a68113 0x21ba06ec0d50895 0x99c14f889b009a 0x4660778344809b) (w 0x4c0b7c0090019 0x13f20f1c41d0f12 0x145434f41e9894e 0x143413581f283df))) (q (q (w 0x12d403188e484bb 0x996236842f0f02 0x52c089892701f9 0x5b449a86688227) (w 0xcc236842f0d46 0x1d3a15cc7330cf6 0x27c16184c105c6 0x1b3c13c89350cd2)) (q (w 0xb0e057846d085e 0x34433483870225 0x99439e82c30df2 0xdb423681770572) (w 0x19ec01980af02d6 0xffc1b940338e66 0x10bc4b38465090a 0x14e420284608227))))) (q (q (q (q (w 0x1004202846684cb 0xb0e1c588428573 0xc9a157c2af0731 0x14f217bc20103f6) (w 0x174514432f8a2a 0xcc6219895680bb 0xb9617285690bb9 0x275a1a2c2dd13b5)) (q (w 0x137c4fc434f854e 0x3761b780dc86a3 0x7de0fc81f704f1 0x13f21aac5950649) (w 0x18ea071c4a301c6 0x40a1b0c2371282 0x1a521dcc68f0296 0x9c1dc80cf00d2))) (q (q (w 0x10921dcc055015e 0xe0400443c587f6 0x9bc00f43ff8e5e 0x69447b854f0d2a) (w 0x295c402851514b2 0xf743e4401f8a82 0x19ea0d2c48507f6 0x8c4045426f813e)) (q (w 0x8c62bf89ee8117 0x18dc4a185c5107d 0xa72219c64b0c9a 0x14ac0ca837b0f42) (w 0xfdc10a447b8a5a 0x245c2f34215946a 0x3dc07a869487ef 0x12564aa86948903)))) (q (q (q (w 0x133623485b50f89 0x27ba27ac3350f91 0xe3c4cc4519860e 0x180c52f83468a7f) (w 0x153e2678460868f 0x13f22abc4330941 0x7443e4455b8286 0x118c24685ba83a3)) (q (w 0x16ea051c09f0146 0x112c24481130152 0x145421780a30892 0x121432d4005800a) (w 0x1429f8695133e 0x1472002c42f0d56 0xdcc22383e50a96 0x145421780050f92))) (q (q (w 0xe2c2a58264800b 0x11b428a842f000a 0x28e2828462800b 0x3f2045c4070115) (w 0x1ba403080e9109a 0x4f446b82470496 0x2a600b86ed0d1e 0x4f4054884d0205)) (q (w 0x2aaa054c6ed0d1e 0x106437786770286 0x13f2089c40b082e 0x4e427e41438296) (w 0x124c244c40b0897 0x44e08989df0dde 0x123637784930fd9 0x123429fc13f0d1d)))))) (q (q (q (q (q (w 0x11d44bb448d8dde 0x121c24681a50afb 0x123608983dd0986 0x1f22125c24b0689) (w 0x20142d6c4170ebe 0x7ba246c3dd091a 0x44c1ee854106da 0x196a0f7c805091a)) (q (w 0x50c347448d834a 0x130c243846108ea 0x12342d683850dde 0xf740d284930816) (w 0xcfc373448d8226 0x130e0a284fc867f 0x1aac1ff84870af9 0x119a243c3dd034a))) (q (q (w 0x69423a848701e6 0x124c2058142834b 0x40a243c1a50d1e 0x159c0e5852b04fe) (w 0x168c2d3842b0bae 0xb940a3843d0886 0x12d4376884d11f6 0x108c3e4867708fa)) (q (w 0x1ba424386ef082e 0x44c37b83dd0926 0x1a3c24686f103de 0x1d843ad4113834a) (w 0x1b420a3c3fd07f2 0x15e412d41a5901e 0x104c03c83a483df 0xd8c23a84fd0816)))) (q (q (q (w 0x1ff42f0843b109a 0x96e25882dd02a2 0x215a13fc7b90f2d 0xdac1d6827f0aa2) (w 0x10d403983ff083a 0x23144bb80f3001a 0x11c416e86ab026e 0x1be213fc4e5070e)) (q (w 0xb7413f836b8fca 0x90437c427f8962 0x9fc5108a37099e 0x21342f0427f8de2) (w 0x176c2de89c68847 0x133c37c825b0702 0x185c0a884f90fca 0x175418d827f0dde))) (q (q (w 0x9fe16e84b10846 0x96e13f838504b5 0x96c3778a3706d5 0x12c4211827f070a) (w 0x5241a0425b85ba 0x9fe379868f109a 0x178a1b5c4d914cd 0xd4a211c5a70a26)) (q (w 0x1294225442b8042 0x179430886ef0897 0x44c20586e70b96 0x19dc52986ee890f) (w 0x1f2420c8417091b 0x44c0b586ed0816 0x107420f848c8b8f 0x1bb420584870b8e))))) (q (q (q (q (w 0x1c8a243c11302d6 0x1bb2246c5771056 0x1bba225c16b0896 0xf7c2e3844b08ba) (w 0x1b9c2058113090e 0x64c32e84f48897 0x6222ec4710c22 0x23a42f285b10a9e)) (q (w 0x1e44d3868e8033 0xeac1b180190826 0x1174377844b0746 0x1b9c0b5801f0dda) (w 0x52c3f84019891a 0x1a3c27ac4a5090f 0x1be400c84750a9f 0x117437786ab1526))) (q (q (w 0x66373816b0dda 0x183437c84d90c8d 0x1b9c22e86ef0032 0x1a3c09f816b0dda) (w 0x1be4419867710f2 0x1f241ff80190c1a 0x1174377844b0d56 0x6543d240198dce)) (q (w 0xba42bc852d0106 0x8240c286f9066e 0x183401785eb0de2 0x16bc28985150a4a) (w 0x158c1b4865d07d2 0x20b2017c01f0ada 0x82637c808389b2 0x29dc4af42e98c1a)))) (q (q (q (w 0x191c26784d90df2 0x1aac25282e90272 0xf04373816b0dda 0x1174377802f0032) (w 0x287200cc44b0dce 0x1214104802f8c1a 0x124c37386ab0b96 0x155c37842098032)) (q (w 0x13142b185130a2a 0x7c37986e90872 0x1034208848d09de 0xdb41ff83a285d3) (w 0x2a6219bc46d11be 0x53c347867708ea 0xba41b484fd0286 0x1bb42778493098a))) (q (q (w 0x204a0a1c6ab066e 0xeac233805501ca 0x10f20a7c8790d1e 0x88a174c43b0856) (w 0x172401783ab899e 0xcdc37681430df2 0x112c37386ab0412 0x36c37740198032)) (q (w 0x1b9a00cc6e70032 0x1fc4377414381b6 0xe92104c4930266 0xee633d836d0772) (w 0x153a104c1430411 0x1bb4419867702b6 0x2a4c37c820902d6 0x1b9c0a186ef0d56)))))))) (q (q (q (q (q (q (q (w 0x234c2d082148857 0x5ac37684d90be6 0x183437c848d0412 0x1bcc37481330856) (w 0x152c37886e7003e 0x8260a186ef0032 0x225c2d084110aad 0xf34219442b8be6)) (q (w 0x124c250843b09ee 0x17cc21585a10b46 0x20cc33b808509b2 0x7c35586f30dd2) (w 0x1bbc00c854b0de2 0xf042e383eb0286 0x123410486e7076e 0x2141dc86ec810b))) (q (q (w 0x171c1c081430dde 0x2a4a042c3b70782 0x21437c82098c1a 0x1bb2042c6e70d56) (w 0x141446f83b98446 0x1aac2e4802f099e 0xf360a186ef0dce 0x85423d80f30a7d)) (q (w 0x17e42d085c505f6 0x1bcc37486ed107e 0x2a2c0b5442b803e 0x169c27882e88897) (w 0xba651a82150d92 0x21422584d90855 0x1bbc00c854b0de2 0xf3437c848d0286)))) (q (q (q (w 0x134427982e8810b 0x10cc25085a10be6 0x1a3c3e68411081a 0x21423684750dda) (w 0x1bbc1e686f9091a 0x642a586f10286 0x7c2ea86f30dd2 0x247417485f28033)) (q (w 0x21646982150b42 0x11c4377836b0031 0x1ab414885ba8287 0x158c1e6c7c9086a) (w 0x14542a5853d0b0e 0x11762e483851056 0x11a21e6c5c90799 0xd7a23dc5b90522))) (q (q (w 0x68404a85210062 0xacc0e281c10392 0xc651285fb052e 0x78447b80870359) (w 0x21e2e487c70812 0xc54249856f0999 0x8b401888170e82 0x16ec21b8455010e)) (q (w 0x9fa018c5c908f6 0x10640184087894a 0x14c42d3837b079a 0xc6c35581950a5a) (w 0x224433b846d0dda 0x11d423886ef0b92 0x11743788019003e 0x50c37c85630a0a))))) (q (q (q (q (w 0x147405488a68063 0x3402a8371074e 0x39407a80f70202 0x1bbc347815708da) (w 0x6400f847508e2 0xacc47b8314812b 0x11a42dc87a9053a 0x6418d86ab012a)) (q (w 0x1be42b1850508ea 0x1b4204ac0310286 0x8d412387e10056 0x1594248859b0156) (w 0x271c28e85bb0846 0xe4422983ff0a56 0x2541bd8381070e 0x1aac2b185050062))) (q (q (w 0x6400f846d0dda 0x1be422e86f10b92 0x235410a402b8286 0x1bb437986e90a26) (w 0x1bbc347815708da 0x6400f847508e2 0x50c37c845d0de2 0xd5c0bb87dc8063)) (q (w 0xad42b282f70a46 0x91c3dc859b064a 0xac2a8839b0da2 0x1be422e86f10062) (w 0x7c51a86f30286 0x6423a868f02ae 0x11c4377846d0dda 0x15ec043402b8baa)))) (q (q (q (w 0xac2bb882b0de2 0x1bb43478157146a 0x11c423684750dde 0x14143e3402b8032) (w 0x1724355856d0ade 0xc62bb848d0df2 0x124c30489190bd5 0x172427d84fd099e)) (q (w 0x18242498810810f 0xc9416282fb065a 0xc40438597064e 0x156437785c90636) (w 0x642bb848d0df2 0x1be42ac86ef028a 0xc600c8577091a 0x10bc0b588dd1515))) (q (q (w 0x235417440878056 0x54432384fd081a 0xc437986e90926 0x1bc400c80870dda) (w 0x2562ea801f08ba 0x83c26782f50c11 0x17ac1f481510c8e 0xc6c2b68369083e)) (q (w 0x6404386ed0b92 0x144c14785ba8153 0x1824230837b0a56 0x25405485050146) (w 0x224433b80310056 0x117437880190b92 0xcec36840a3803e 0x10640a782fb0aa2)))))) (q (q (q (q (q (w 0x14143e483ff0c12 0x224433b802b0d56 0x10d400f80190b92 0x2e402f40ab8146) (w 0x6f40db80210182 0x5dc404843b048e 0x1dd429184930da2 0x2ac2b683690152)) (q (w 0x1bb405184270b6a 0x21c2e488910cee 0x3202fc01f0032 0xac0378049118a) (w 0x642e488910cee 0xbdc1f340a3803e 0x166c208840d0266 0x89c12389eb0132))) (q (q (w 0x15442c7847d0da2 0xe941d6838107fe 0xc401586ab0dd2 0x642e488910cee) (w 0x117402f8a25003e 0x2662ea85050146 0xd8c04c840b0985 0x6404386ed0876)) (q (w 0x11841bd852a8133 0x262051c4270b4e 0xac28280a3094a 0x1bc404386ed0062) (w 0x17aa04cc01f08ba 0xedc2b6858f133a 0xc6c02f80950132 0x17e22e80190b92)))) (q (q (q (w 0x10f439389d51099 0x28c08784930266 0x139417d895d066a 0x1bbc2ac80470c16) (w 0x1bb4018802b00be 0x11743788019010e 0x8b429e405f803e 0x16441c285150a96)) (q (w 0x1a41d240878b16 0xdb421586f0812b 0x1e443c83a50a96 0x6426c87eb0cee) (w 0x17c37c80310056 0x1684279883e8133 0x14ac042831d0b3a 0x112c37886ed03de))) (q (q (w 0x1ba41bd8381070a 0xc400c801f0de6 0x2162ea805f0df2 0x107c3e485cb1519) (w 0x102c08986770832 0x7c26c80990fd6 0xc6c30a86f90062 0x1bbc042805f0032)) (q (w 0x13541ec86c8810b 0xcfc27d859909a2 0xb1401140998dd2 0x16f42e285e90c86) (w 0x136427c85f30926 0x55c04c8411081a 0x1bbc30a80850d1e 0xc6c00f86f30dd2))))) (q (q (q (q (w 0x17c37c80310032 0xc140f740238baa 0x2161bd83850de2 0x2884347813d0d75) (w 0x133c042846701ca 0x8c14086ed14ce 0xac018805f0df2 0xeca00cc01f0032)) (q (w 0xf8c433401f89ca 0x2612011c45b074a 0xedc504402b80e6 0x4fc37481a48063) (w 0x44c285405f8d1e 0xe3c23240858a1e 0x9b407a82988133 0x10bc23689348153))) (q (q (w 0x2e603988ac8157 0xa9c37382450689 0x1bdc368826d10aa 0x1f4039877f0d2a) (w 0x10bc05580790032 0x21203cc0b908de 0x2e627280858c1e 0x26dc1b98a9d088d)) (q (w 0x13a426788890dde 0x3cc217846f08c6 0x354055835c8227 0x1b9c15383c3022a) (w 0x11bc23280790d56 0x1d4a03cc42f01e6 0x1be4182898f099e 0x1bda03cc0790226)))) (q (q (q (w 0x1e603c80ab8032 0x118a089c4bb0f91 0x7442f7842f0062 0x50e1dd83b7085e) (w 0xeec1db842f03a1 0x69603c853e829f 0x3940a786ef01fa 0x2bc03c868f0286)) (q (w 0x394417414393e6 0x52c4f980af01fa 0x12420a7c0790d1e 0x2aa050c4470142) (w 0x1a3c0a784cf078e 0x138c3e4414f80f2 0x39443941b789be 0x2bc347813501fa))) (q (q (w 0x1bbc0db89f300f2 0x50e2368143029e 0x22ec51e84e90899 0x18342f282f1061a) (w 0x12ac37b85c90eda 0x50c37c80790d56 0x173c4e3414f8926 0x10742d687c9036f)) (q (w 0x183c1d8850707f2 0x50c37c846b09ca 0x6f40a786ee837b 0x12ac37b414f8926) (w 0x13940e0c6ef0032 0x252a0e2c1430df2 0xb2c30d83270602 0x172445541c982ae))))))) (q (q (q (q (q (q (w 0x112404f802483a3 0x11ac44489bf133e 0x50c37c81c1085e 0x722012c493038a) (w 0x12d4089412f825e 0x18220e0c16b0227 0x8bc2c841c588ae 0xdbc19589248393)) (q (w 0xadc102822483df 0x82e10583e8841f 0x89607380e913f5 0x1fa113c0e71361) (w 0x9fe21f843d07a6 0x2452140c3890905 0x1b8c1238549117a 0x84446c889d0e12))) (q (q (w 0x14540c6851f0aca 0xa34313428f8a96 0xa72141c2670506 0x8be0d4876b045e) (w 0x10dc2dd87e9129d 0x7ac008851504ce 0x9f44e441eb83ca 0x7ac141809f0ea2)) (q (w 0xafc2e682bb057a 0x14540f284370b76 0xb7437f41e584ce 0x17642eb84b103d7) (w 0x29414785bb0b7a 0x84414388d901a2 0x63428b851f0aca 0x99c28a81a903e6)))) (q (q (q (w 0x72213ec1e50022 0x29414e85bb0bfe 0x14f42008267013e 0x27e28a827d0a76) (w 0x63428f8211050d 0x7cc07a822e814b 0x440f2809f014a 0xd6a008c2670a2a)) (q (w 0x29429080350502 0x441338515031a 0x147c1758574813f 0xd448f8377050e) (w 0x3201ac51506b6 0x7cc01a85210322 0x14f424581a9013e 0x1454140801104ce))) (q (q (w 0xddc2b94011870a 0x148a004c1910012 0x236201ac19106ee 0x27e41282e7031a) (w 0x99c400870f10fd 0x462a58010814b 0x340d5851514f5 0xa6c13382b2831b)) (q (w 0x12ec21041c9853a 0x9ac10141e5896a 0x36606880d88407 0x1e2a108c4790779) (w 0xc8c2ee821b07a2 0x8be48685c3064e 0x29d213ec5431499 0x138403642838c1a))))) (q (q (q (q (w 0x36606b80d880db 0xcd2146c5cf0a51 0x13ac0a3428f88e2 0x27e187809e828f) (w 0x99215bc55506ad 0x3bc1a742658716 0xaf620e85ac8577 0x8a052c8530149)) (q (w 0x23e411740238b62 0xafe1b483ac845f 0xba635080c70ded 0x6fa175c0070629) (w 0x11fc2ed42f183f2 0x209414a42f58b82 0x164c27b42f7853e 0xb8c3b4430d92d2))) (q (q (w 0x152c1b88520863b 0x14542a5877c8657 0xcee0a3850e866b 0x5ca1a2c5451119) (w 0x11d44a941738862 0x34c0668662869f 0x202208cc11906af 0x1cc1a1435b815e)) (q (w 0x35c08a89330687 0x19121aec0f90aa6 0xd7623c835d13a6 0x99c06980cd109d) (w 0x5143f386e28717 0x3cc08c8398871f 0x99c14b82fb071e 0x25a1c7c70901e6)))) (q (q (q (w 0x3cc1574391927a 0x11d44eb41198232 0x99c14c42af81e2 0x3e42a982ae8733) (w 0xece01486628737 0xd5c2a980f31381 0xe3a1cdc0f90736 0x3e42a980f31136)) (q (w 0x22221ddc39b0e76 0xef623980ed086e 0x11cc3c383570221 0xe6c1dd83bd0686) (w 0xecc0e1434381e6 0x70e2318049086e 0x4521cdc38706ad 0x139443d839b0386))) (q (q (w 0xe6e1c7873b01e6 0x1a140ae83910e75 0x4cc3a787bd048a 0x1cec239839a848b) (w 0xd0c3848245071e 0xd7439881190dc6 0x25d40e141198546 0x1cec1568133022a)) (q (w 0x1cc41a1811902be 0x109c14441c386ba 0x57c39d835706b6 0xd7439883430232) (w 0x46623a80f30386 0x1be40e1c97d0389 0x133c1b0847b08c6 0x251407185c3121a)))))) (q (q (q (q (q (w 0x1bcc0d781570946 0x2ac2dc85b30dd2 0x6bc07c82b3052e 0x55c3f341c58636) (w 0x91417d81c4848b 0x13e42678908838b 0x55c0e286ed004a 0x7a645f81e8838b)) (q (w 0x39407e80af0cf5 0x133c40542459212 0x1e4122868e8513 0x1e4347814f0512) (w 0x104c2ad414f834a 0x1b9c3cf8084834b 0x56c3d940858dde 0xab64078354848b))) (q (q (w 0x1492159c80f0b29 0x5143f8434387be 0x136c0968a5a86ab 0x16fc4cd812712d2) (w 0x295c36886e90de6 0x2ac1f581430dda 0x8ac2bb81a90b22 0x50e41583350df2)) (q (w 0x11c415e88490929 0x133c43082968353 0x218c34a896704da 0x1b9c3cf82a70576) (w 0x11cc07986f90d56 0x96c37781430d1e 0x50c34780790dda 0x1a5215dc0190dee)))) (q (q (q (w 0x128c1aa42bd8356 0x1bdc15d86f90dda 0xbec3aa43558032 0x1a3c37c87531502) (w 0x136400c86f70286 0xd5437382bb0df2 0x50e0a1868f00f2 0x1f6215dc60f0519)) (q (w 0xe9a1aac1f30fd2 0x294433b806f0912 0x6a437783710d1e 0xd5e1c280030a96) (w 0x14541c284750111 0x1bbc25183570a96 0x1bdc2a583710352 0x1bb40018019070a))) (q (q (w 0x11a429b86088007 0x6a62e486168113 0x1bba001c0050005 0x1626784e51416) (w 0xd5e27780190c2d 0x29ac1ab84710ddd 0x12040a186ab12ce 0x1437b43578006)) (q (w 0x50c37383570032 0xe4c13682bc800b 0xc2408143081e 0x1bbc2518288857b) (w 0x10dc0c6428989ca 0x1a3c144838508d2 0x1400c86f7057a 0x1600184810286))))) (q (q (q (q (w 0x53c37381c50391 0x1e41cf868f0dde 0xc24080050dda 0xe11586d10286) (w 0xc18881370dcd 0x1f9c36840058286 0xc17d83110dce 0xe00281430456)) (q (w 0x1bb2002c25b0155 0x1e6002868f00f2 0x10342698411025d 0x943dd833f121a) (w 0x1bb437486f30596 0xc6c00c86f702ae 0x9611784fc8033 0x62097c4ab05ba))) (q (q (w 0x663778079000a 0x1437680630381 0x14376842f0032 0x2ac25181a4800b) (w 0x1b9c0a786ed0033 0x1ac42ee4079800a 0xb143ff85e10042 0x13bc152825911ea)) (q (w 0x128c2ea80790cee 0x134c26b814f0dda 0x1952010c0050dce 0x1a3c02f813f01c6) (w 0x70a02fc6e90de6 0xe4c23489770b66 0xc440798755081e 0x1be4010805f00f3)))) (q (q (q (w 0x133c26b84d309b2 0x14373814f0dda 0x1bb4251882c8043 0x8400286e7029e) (w 0x53c1dc40218156 0x85202fc0050dce 0x169c2eb85430b26 0x1bcc52284fd0b46)) (q (w 0x4cc00186f10dd2 0x19dc25280ab02b6 0x1b9c0a786ed0042 0x6402f84d3000a) (w 0x14373814f0dda 0x863aa857c8033 0xbe4102858f113d 0x2141a4834d09ce))) (q (q (w 0xc35583110c1e 0x1b9c15386ef01b6 0x17e00c80050f3e 0x136c09684dd14b5) (w 0x1e2c178859a810b 0x13741838309016e 0x1c8c4ec812709b6 0x1bc437486f30b7e)) (q (w 0x1437380db0dee 0x643778003100a 0x2134466868e8157 0x17c05cc0b914d6) (w 0x2ac37c83110c1e 0x643778471099e 0x2e2055c0050dce 0xc44307805f09ca))))))))) (q (q (q (q (q (q (q (q (w 0x1bc405582410df2 0x1437380db0dee 0x64377800308e2 0x6f403181128007) (w 0x1bbc00286e7085e 0xe00186ed0032 0x6da002c151025d 0x7ec30e40198782)) (q (w 0x255202fc5990b3a 0x7e412440ab8a96 0x1e9c2b0879909f6 0xc9440d836b1202) (w 0xa05cc305028a 0xbbc001411385ce 0x4be1e983d4825b 0x1cc20a1c493090d))) (q (q (w 0xa8c052414f894a 0x6de0ab8326831b 0xa0dec1ef0751 0x26400640118022) (w 0x70642d883e8133 0x320e1c4e90031 0x11d40d38385012a 0x71627489f8812b)) (q (w 0x20720e4c3ef09f9 0x7ee18e82e30956 0xd02102c26d0019 0x128c4a280e309ae) (w 0x2152071c13f018e 0x3413681a7086e 0x11d415781e710c6 0xa7c00141e781e6)))) (q (q (q (w 0x3dc07a800c842b 0xa3c1d884ca8457 0xedc1e0838109c6 0x92606387ee845f) (w 0x3d4424835107fd 0x1364186425988e2 0x1e2a12dc4a30fbe 0x1a82144c3070612)) (q (w 0xffc23441198232 0xaf601383be855f 0x25ca163c2c70eb1 0x21f400642cb8b4a) (w 0x99c06980cd01e6 0xb2e165827485cf 0x1ea204cc22b0131 0x26604c800d0356))) (q (q (w 0x221a177c5871355 0x29bc4aa42f190ee 0xe2443b83a885f3 0xcfe16e86e2861b) (w 0x3c0b743498da6 0x13ac3df416f8026 0x13040b7434d8b0e 0x137c21043578972)) (q (w 0x11c4288850b083a 0x284224410f821e 0x1efa050c5cb0972 0xd6e275875b0802) (w 0x74422384e906e5 0x1834217835b14e6 0x1c7433d435d8d4e 0xdae1bc883886c3))))) (q (q (q (q (w 0x1b621b9c6470db1 0x108409c864711be 0xa0c16c84cf09d2 0x18d438e833886f3) (w 0x3cc2378393081e 0x238432b4339885e 0x23b402680f508b2 0xce434681fb0006)) (q (w 0x133c1b98311085e 0x3f21b9c3790dc6 0x289a1c4c68d0dfa 0xe2436c842f06ea) (w 0x13407280f50cae 0x1a340fd800311da 0x1b8c188837300f2 0x262432b437386f2))) (q (q (w 0x23b4026826701ea 0x1360fd8003053e 0xdcc26383390d1a 0xde4371831109de) (w 0xc44026429f8272 0x1341c486d8809b 0x7ec00188ed01ca 0xde4371831101f2)) (q (w 0x13ac210404d8272 0x134346807909d2 0x22e4001404d853e 0x13602686e480f3) (w 0xa344f0841d0841 0x1b6c37283110c1e 0x13941d0429f809a 0x1b9402686db0c1e)))) (q (q (q (w 0x51c14684208673 0xce4307850307ba 0xa36372804d0db6 0x4d418887f714d5) (w 0x13436d84e50c1e 0xa3408743398dca 0x1b9402686db0c1e 0xa361c28aac821f)) (q (w 0x57c34686fd0671 0x43e02686db021e 0x139411781e50a0d 0xa7c02686db0c1e) (w 0x1b9408786d906ba 0x1b6c08786d908ee 0x794411404d809a 0xbfc1a0410f885e))) (q (q (w 0x1b7c37e89a7094a 0x1fc402641e58d1a 0x43a117c4ab0272 0x8bc36d842f00c6) (w 0x8be1b0868c821f 0x184414781930841 0x1b8c46f846d097a 0x121c026410f821e)) (q (w 0x5ac249810f0db6 0xe044fb410f845e 0x10bc49a810e8327 0x10dc32b410f88da) (w 0x8be353822b055e 0x1bc33a89951399 0x1a3449c804d0bde 0x8bc36d895508ea)))))) (q (q (q (q (q (w 0xf0407d840507fa 0x49429c8281076e 0xe1402685ef0d4e 0x136405c41258a2a) (w 0x232434486568173 0x1082117c42f1376 0x195c117802713ea 0x118441c8689126a)) (q (w 0x19ea117c46d085e 0x1184242822f088a 0x8be0b5846d085e 0x8ba147c4cf130d) (w 0x1444ac422f8702 0x3cc4bb881908ce 0x9a6134800280a3 0xa7e2c088fd0b39))) (q (q (w 0x2a120ffc1ff0f81 0xa157c149017e 0xa1400141818302 0xbfe3a88002850b) (w 0xa176c2ed0005 0xa1c00140d781ae 0x38613880e0850f 0xa066c0cd0005)) (q (w 0x34c00140d181a2 0x61e0c3800281a7 0xa150c2a10005 0x99c00142a38546) (w 0x6260c4800284cf 0xa0c8c1910005 0x1fe400142f385e6 0xd7613887f48673)))) (q (q (q (w 0xa1b0c89b0005 0x1c1c00143738dea 0xde6442800286eb 0xa1c4c8590005) (w 0x23b4001438f906a 0xe6e48880028723 0xa1cfc76f0005 0x1f2c00143a18ece)) (q (w 0xec63c88002874f 0x37a005c2710015 0x254400140df84e2 0xee64e980028767) (w 0x22521ddc55d0005 0xccc00143bf84e2 0xf1e44e80028667 0x1a0a155c2ab0005))) (q (q (w 0x291c00143cd84e2 0xf561388a9687a7 0xa198c3310005 0x9c4174409f813e) (w 0x296052800285d3 0xa01ac0350005 0x9c410540098012 0x36606c80028417)) (q (w 0xa138c2f70005 0xe2c00142f78732 0xb9e17380028717 0xa08cc1190005) (w 0x1f44001418d831a 0x10fc2d588028007 0x6e00e801b0733 0xf3400ec5150655))))) (q (q (q (q (w 0xcae43685150a96 0xa2626e84db0511 0x4a6094812b0ea5 0x251a095c0e503b9) (w 0x166c16882b511fa 0x25a44cd81bf1322 0x181a0dfc5bf024e 0x1d920d4c6090352)) (q (w 0xa2e023801f0516 0x24ea0f1c41703c5 0x1d7c00c42d188e2 0x66272850f03c6) (w 0x67e235842f033d 0x2561c289e90129 0x161c0b282930c11 0xe1423085b108ce))) (q (q (w 0x10bc23688dc82cb 0xf6615182fe879b 0x47e18c811f0cd9 0x1d9218cc9611315) (w 0x12ec25a801304de 0x12415e401382d6 0x10bc1b687b1074a 0x5bc0f183ff09c6)) (q (w 0x12ec25a8471000e 0xffa009c01302d6 0x1a42024c4b7097e 0x4c37f80f303ba) (w 0x102c055426f81ca 0x3cc11586910f9a 0x20aa055c26f0e02 0x1394271826f810e)))) (q (q (q (w 0x11c40558466857b 0x402055c2bd070a 0x26f44b1805507ea 0x21ec47180e50456) (w 0xe14238875f02ca 0x2ae055870b057a 0xcea0c6c0f30319 0x91c3de42bd89ca)) (q (w 0xf74264433b826e 0xb8c255881e87bb 0x12ec3c4838287bf 0x1a454d836d02e6) (w 0x10bc06e816d001a 0x106446d417388f2 0xd5c24283dc8707 0xe1c0c98467074a))) (q (q (w 0x5cc034847901e2 0x11e406e816d001a 0x3761b6842f1536 0xe0a027c04f0859) (w 0x8ac1c840f180ca 0xe84068800c82db 0x11b449a80d18cf6 0x24dc13b4173885e)) (q (w 0x18ac4f841938362 0x32400986db0dbe 0xb5c1ef82731446 0x169400986db0956) (w 0x4c36d84ab0bb6 0x32602686d305ae 0x15820d8c2270201 0x1ebc064427389b2))))))) (q (q (q (q (q (q (w 0x263a064c0130db6 0xec42ea892d090a 0x4c064846f01ae 0xfbc45040c9885e) (w 0x176c2e084fd000a 0x55c1a484ab000b 0x324346810f0da6 0x175400986db0daa)) (q (w 0x1b8c1178a728193 0x141a064c16b0192 0x10cc1bf40d783c6 0x15e42cc83ed0822) (w 0x1f8c096410f8a86 0x1b6c08785650bd6 0x16f42d1804301b6 0x150c10f883f0382))) (q (q (w 0x32436c86d50dbe 0x166c10083208087 0x2804369410f8486 0x10e12086e30086) (w 0x2e636a86df0171 0x1b4c06480970db1 0x742117c043009a 0x906353860b09ca)) (q (w 0x1b641a486fd0791 0x5fa13bc6e30192 0x92c33a827709ca 0x1340bfc6e30da6) (w 0x1b6c02186e50482 0x152c0924043845e 0x1b6404b86da845f 0x1b7411786d30192)))) (q (q (q (w 0xda412c40978086 0xbe417883a30cae 0x1a9c3af847103c6 0x8be1c2854b0a2a) (w 0xff401483430849 0xdc44aa83a9154e 0xc341ed82f08053 0x145442480290cae)) (q (w 0x8bc1c2882b0a96 0x1b7411780968053 0x1f5c37240438086 0x10d4234829109b2) (w 0xe1419a8515099e 0x265204bc22f0db6 0x14542b184210616 0x25c11786db0a96))) (q (q (w 0xd7400842418086 0x90437184a3024a 0x25c01484750d1a 0x10c2a5822f0db6) (w 0x25da014c0c90db2 0x5dc1cc409788e6 0x31c28e851f06c6 0xa7c11081c6824b)) (q (w 0x137402142218af2 0x90408e85188483 0x15e40df89d90ad2 0x32436c86d50dbe) (w 0x9062df80290dba 0x92e26d84dd0769 0x276415a83090c7a 0x1b5436f8579024e))))) (q (q (q (q (w 0x1f7c2df85db0402 0xa436e80430482 0x168432584a08483 0x96649585f503be) (w 0x71e47e8219038d 0x9641108a6513d9 0x43e2bc8305021e 0x1b6c08780db0da5)) (q (w 0x1b8c26c84db09ba 0x10c36a86df0482 0x9f2087c0290dba 0xc92087c10f0052) (w 0x1b6c0ac8771111e 0x2a9c0f18675151e 0x82c00441598816 0x5fc30b40098ada))) (q (q (w 0xe041ff89c70012 0x1a9c0ac83710b6a 0x13436985b1086a 0xa436e810f0dca) (w 0x19d2004c043099e 0x1cc037868d02a6 0x119c1d280e500aa 0x133c1b881590012)) (q (w 0x13436986e50086 0x1b7408784350b62 0x25941af40098052 0x133c35384370012) (w 0x77434640098086 0x118c07280c90db2 0x25dc02184cf0012 0x2602184cf0012)))) (q (q (q (w 0x1b640f284a50391 0x13436981570192 0x11c436d868d021e 0x26021800908ea) (w 0x10401f85430a5d 0x89c21d81010b4e 0xd0406288f106a6 0x11a2014c3b50caa)) (q (w 0xe7201fc43701ea 0xd429180cb02ee 0x131432b83e507c2 0x7144b288c50b6a) (w 0x1b6423a80f312ee 0xd0201ac0c90012 0xd434686fd146a 0x1b7c32384cf07de))) (q (q (w 0x1b6405c86e50926 0x54406484ef0012 0x24249815109fa 0x168c4d980a2806b) (w 0x124c04140418af2 0xd4369804d0012 0x1b6419f8174806b 0x17d2021c5d50192)) (q (w 0x1342bc883f0262 0x8bc36e843d0b46 0x2424980350db6 0x1082026c0c90db2) (w 0x39425f84b70eca 0x1b4c0218a330dc6 0x2424986fd009a 0x1b6c06486d90d1a)))))) (q (q (q (q (q (w 0x18bc1514043806a 0x10c37180c90db2 0x14427f81e6809b 0x10c238822f0012) (w 0x13602680350db6 0x1d9407689e50cad 0x12dc0248421082e 0x11c400486a7097e)) (q (w 0xd436d80430476 0x2bc1434009809a 0x182c03680d6806b 0x22021c47109ca) (w 0xc54518404d8562 0x88c34b40518e92 0x1a8c06d869909b2 0xf52036c67b0622))) (q (q (w 0xffc4db84610372 0xdb40b58a9106ae 0x37c217846d11be 0x1b6345809f00da) (w 0x15dc2bc882b0d35 0xbec35085bf0bea 0x1b603683110d46 0x2205cc8470011)) (q (w 0x22644ff40c9878e 0x21c48a40d78cde 0x12ac0a740df84ca 0x43e0c4800881db) (w 0x4c61db83c10989 0x5b20a7c1d70011 0xf944814153813e 0xa120acc12d073e)))) (q (q (q (w 0xe420bac0cd04d2 0x14cc0798177813e 0x20e252808282ff 0xe920c4c0f30765) (w 0xc622f8031078a 0x6e630782ab0665 0x22033c0670011 0x69c00641c983a6)) (q (w 0x237c05083fe83a7 0xada050c387085e 0x86c01641d787a2 0xc9c01e8323055e) (w 0x2fc16a810301fa 0x82e06083c883cb 0x8660a2813d0d31 0xdd43c1820d0671))) (q (q (w 0x8be305804705d6 0x18243c5857714d9 0x104427c84cf09a6 0x5ba120c4fd081a) (w 0x25b212cc4e909d6 0xb4c375878b117e 0xb1401a4265828a 0xd62518a150886)) (q (w 0x620b2c4eb02c9 0x1724017401988e2 0x9a61338270805f 0xb9a138c2a30715) (w 0x1eb412e42778546 0x25623a809484bb 0xcda0c6c17f0319 0x8740e3427d800e))))) (q (q (q (q (w 0x87616b82ca838f 0x262011c4510045 0x31400d40998456 0x31612980088037) (w 0x22129c2550011 0x60400441838306 0x93e12780088303 0x2212ac54d0011)) (q (w 0xa9400442858aa2 0x1de03b8008850f 0x2203dc07b0011 0x1c4004407d80fa) (w 0x1ae035800880e3 0x220c3c1870011 0xa8400442918552 0x6760ce8008853f))) (q (q (w 0x220d1c1a30011 0x62c0044185830a 0x1d603a80088317 0x220d0c1a10011) (w 0x73400441cf839e 0x260ea8008839b 0x23020d6c1af0359 0x37437f41af892e)) (q (w 0xa860d0866083ab 0xa96084810b029d 0x13f41f782f50049 0x98e2d58262804b) (w 0x2922154c07d0011 0x28640f242ab8522 0x320f2c0bf05aa 0x5240f242b18342)))) (q (q (q (w 0x103c2d980888597 0x2882044c7550726 0xb9e49186090a6e 0x2d605a851b0c45) (w 0xe60c583710071 0x3217ac56d0659 0x3be525811701de 0x3be07780670019)) (q (w 0xbe60d080f70535 0x45a169c2d31169 0x39450f407780ee 0x32186c9b70617) (w 0x21c1fe82f112aa 0xe14415854b0a2a 0xbc64b88630810f 0xc861d083310cf9))) (q (q (w 0x2a414b83170359 0x1a400681a704da 0x3cc08a807300fa 0x18c42758466865b) (w 0x7160e286bd07fe 0x17f439d837514c1 0x6b417d80531472 0xeec1d982ff0faa)) (q (w 0x7141db86bd0546 0xb544e142ff81e6 0xbfe38982fe8667 0xbec14b825f1051) (w 0xe140de43378646 0xc440b641bd84aa 0x111c1ee83a482db 0x25c431888df06ce)))))))) (q (q (q (q (q (q (w 0xd061e6833f885e 0xd061a0838701a1 0xf341b3839505e1 0x1cec109801485e3) (w 0x7160e288df0687 0x71411580270f61 0x1144c54349885e 0xbc41a48321070e)) (q (w 0x117c0508342808b 0xd0419f86bd038a 0x24a022c3cd008a 0x11040ed84cf032a) (w 0x68c3d440938af2 0x71614880f31502 0x2a414b82290359 0x220edc26d01ea))) (q (q (w 0x80e14d82990406 0x9ac14d819d03e5 0xe9a0f9c70f062a 0x9b42074229821e) (w 0xb3e1678a8284d7 0xcba135c0eb04d5 0x1ee2178c1a304aa 0x72218ac13705ba)) (q (w 0x83c0e741c98406 0x82431841cf852a 0x29e20acc6bd02b2 0x2fc50f827501ca) (w 0x205c1168a61058a 0x70c0ac83111482 0x44c0ce82688643 0xebc1bf411385da)))) (q (q (q (w 0x1f0c03f864b0a5e 0x110c28d80010b4e 0xb343f7817b0fc6 0x151c06581b305be) (w 0xac4d7800c8003 0x5ba015c43700a6 0x63203fc4bf096e 0x36c37f418d84e2)) (q (w 0x74603f81d084d3 0x13940038271869a 0xd6c0a3802a85bf 0x13942ac807f080e) (w 0x1c021804908e2 0x63c1bb88ae8057 0x8ac2c483550ae2 0x181c2d785b102de))) (q (q (w 0x186415d8a6b05de 0xb8c0d940498622 0x1a8434b88c70962 0x63e08980c8828f) (w 0x181c1c285b31101 0xc4455682871096 0x208419142ef89ca 0x1c4006432f84ea)) (q (w 0x8340a7406780ce 0x60c1584071840e 0x60419c41838406 0x3ac06680a48407) (w 0x1e5c1c480ee81d7 0x34c15840ef84ce 0x1e5c07580a50776 0x1bfc0588690840f))))) (q (q (q (q (w 0x68407b82f68163 0xbcc101420d853e 0x8f41da4203853e 0xac60fc831e847b) (w 0x3ac083810501dd 0x3be1488229040e 0x1c3425581eb0009 0x156407982b8800b)) (q (w 0x2692082c473003e 0x45c14b813305f6 0x25c14880f30b72 0xef4033847309ca) (w 0x2061488080820f 0x45e04b84271151 0xbec09b856f07ed 0x172400f804700a2))) (q (q (w 0x14aa028c0070c16 0x48c14b41eb86fa 0x25c04085b90266 0x81e239829101e6) (w 0x7c02387cf0579 0x19c10342f38c16 0x5ba103c4e5077a 0x1a6430682830642)) (q (w 0x36c35042f78e76 0x109c267857c863f 0x4cc38087e30c8e 0xc8416a83368643) (w 0x204099829101e6 0x25b2190c47500fa 0x8f41934337881a 0x222c18082fd04ca)))) (q (q (q (w 0x1c5c51a83370c86 0x66c10c823d91aa 0x195400d822684cb 0x235419b8a350206) (w 0x31c38b80b1027e 0x66c13280b18d22 0xdc03042658642 0x235c00d803d044a)) (q (w 0x86408180fd150a 0x1c041df86990e2e 0xde190819b04ca 0x89c03081410c71) (w 0x1c5c00d88d701d2 0x3f40638a85058e 0x18609e80c70206 0xda015c60b0055))) (q (q (w 0x231c35b40e9820e 0x7c02180630926 0xdc4057827a8087 0x3414280750072) (w 0xe63508965118a 0x139401c819b00c1 0xdc074804308e2 0xac08b87088073)) (q (w 0x18601c803709ca 0x10c031c62f0e11 0xde01b803900c2 0x27c201cc7730759) (w 0x2bc16a89cb1042 0x11d414880f3065a 0x3a616b873080c3 0x18637f80610e51)))))) (q (q (q (q (q (w 0x1cb40ab870d03c9 0x1bfc39480610d2e 0x3a41034061806e 0x7ac05b402b8056) (w 0x127c25985a90396 0xc74167821d005a 0x86c12180bf002a 0x5c09e8323064e)) (q (w 0x1cb44b288c5001a 0x1cc42a184710e1a 0x1a5c23884e505e6 0x1bfc39580610056) (w 0xdc37f82d5006e 0xae0a2823c802b 0x1637f81510009 0xa5403c819d06e5))) (q (q (w 0x80c38782eb0456 0x54016c267053e 0x3b40144037800e 0x55c51a88d5066e) (w 0xdc39d81190e42 0x32014c19b002a 0x83419680d3019a 0x9201bc4750f2e)) (q (w 0x23fc25184f905ba 0xb741054025826e 0xdc012869900c3 0x1d0a014c0150052) (w 0xa439a802d004a 0xa82012c007002a 0xcb415580d3019a 0xa614f826708ea)))) (q (q (q (w 0x6041298773029d 0x1ec4a284cf0e72 0x185c25181a50cf2 0x99c357802d0e12) (w 0x1a44380813f053e 0x9600a80250052 0xa6003818d146d 0xf4c07d858f1261)) (q (w 0x67400384e5050a 0xb6133829f052a 0x324016820f029d 0x1d414f8007050a) (w 0x834462800d030e 0x54012847109ca 0xb9409781ca804b 0x168c21480a311f6))) (q (q (w 0x30442084b10886 0x8d402a814e805b 0xb1405783270206 0xa7c08780c90452) (w 0x33600a80ee806f 0x3a6149820f0399 0x1a5c0a48285006d 0x9437f8015019a)) (q (w 0x93c1168008802b 0x17240b388170c06 0x1a82004c0070c1a 0x29840b74025827e) (w 0x1c30682090386 0xcdc46a811a806f 0xa92066c13f036a 0xcb40f98183018a))))) (q (q (q (q (w 0x9ac23a80f303ce 0x3b6143800700fa 0x28d4081801b0199 0x1c409240ef827e) (w 0x39402a81f30b6e 0x58a038c0fd0206 0x1c189800900f6 0x2614280ed050e)) (q (w 0x1c203dc62f0d41 0x18bc39d40718296 0x2403d8071020f 0xa1c1888007118e) (w 0x2600a828501da 0xd1c44182c51419 0x18342e48283102e 0xe0417740718622))) (q (q (w 0x54004860f155a 0xde09680368013 0x540048007031d 0x3b614280ec8013) (w 0x2fc0fd80710e61 0x1ca414380ed0d2e 0xbba004c0150012 0xa14004860f01f6)) (q (w 0x19fa004c015000e 0x8412284cf1352 0x12a2038c47501e6 0x240c740ed8296) (w 0xb7a004c015000e 0x2ac34840158c16 0x3ee0d183348157 0x13a426240098012)))) (q (w 0x293c0178a7714c2 0x742017c60d000e 0x9c208bc4e50c16 0x1f1a092c4e50c16) (w 0x4b60f083170fe6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150190462955015562681613667344390),(1,869295895099056180),(2,954868682508214356),(3,163),(4,17114497064),(5,116558232870965),(6,9798992004),(7,119860593524871),(8,1892404),(9,1843413),(10,140204712976609),(12,140754602959008),(13,382835107062423557),(14,15503491205),(15,1148557008637272270),(16,122058744250521),(17,77380587512256293554987144),(18,1134990677303369761),(20,140202833289268),(21,477434892520005685),(22,549710664049122481449833349145),(23,9408979015306223190209),(24,628941248031092341038784839816),(25,139649050722388),(26,53803250067910460447424564),(27,1148557008637009972),(28,65289668987535727815819304),(31,14899789971),(32,972847345480556627),(33,77078356088885526475218997),(34,9408848402669953089561),(35,140204712927422),(36,77380661335269082932977826),(38,106115288473640),(39,109414159106183),(40,1148557008637272129),(41,122056059502727),(46,22541666254865),(47,2231327531125035324546893402669072),(48,68725181521945),(49,1135012664918409269),(51,84122438541352),(53,9195020328),(54,106115691118616),(56,64080189738572892684951636),(58,9195003944),(59,65288783381669163635449896),(60,846777896961876020),(61,1134990674685763608),(62,10268778536),(63,139103322218702),(64,972865490711019560),(65,8523620437),(66,2576128491667215149109412842774553),(67,139653480644754),(68,77077544396099896600633494),(69,16040190086),(72,548888),(73,7969822184645858230375),(74,127007553257625),(75,123709958013081),(76,1040450273527611524),(77,1032299),(79,106115691200564),(80,9335052419175860986018),(81,8191327206726672638035),(82,864792293592432692),(83,8560226107788530851973),(84,12349390995),(85,1040455221866856512),(86,10335977619),(88,524944610704630372057838256181),(90,122407133819733020384477188),(91,37782953658532082238308398),(92,15973802024),(93,50583239565331),(94,22542136057861),(97,238708374114467845),(98,106114751766568),(100,12616892456),(102,262472607915915075425845583876),(104,14295285812),(105,84122639835188),(107,45944494303102277114994712),(108,959348643239198744),(109,16980385985),(110,1745049),(111,9371990951566763557074),(112,954845044417790005),(113,4612163453319907811353),(116,472950223541132554774550478888),(117,864792293793751092),(118,6510190617),(119,32040113270980228549910548),(120,972891332120027271),(125,1892392),(130,1148557008637272217),(131,1135030257842823221),(135,11073388584),(137,869298642803392552),(139,1148557008301572258),(140,138546787024920),(141,262470492037476332790977060868),(142,8523825199),(143,7969858211244323930136),(145,105007723020320),(146,1148557008704381090),(147,563017031013433421),(148,69827377242135),(149,10134134809),(150,77078245372369748754710678),(152,123160135106767),(157,22541666271249),(161,121504558489625),(163,1135023664530890776),(167,8560118009300698333224),(169,106113744797748),(170,436871705521209361),(172,77078356061860083171852340),(178,140203236458703),(180,139103322153108),(181,1802453),(182,140200685633588),(183,14631420108),(184,69823350775833),(185,1744948),(186,828752501658509364),(187,106113744945204),(188,29140078370836),(190,88253540411941717050294276),(191,12953264180),(194,11611185192),(196,11745304628),(197,11074052136),(200,11074052148),(201,17614360195763416514307347751828004868),(205,107),(206,11745419304),(207,1013430877068894414),(208,11208286248),(209,15503515688),(210,6510313489),(211,15503401107),(212,9408911457463387553982),(214,1035923583015108649),(215,68725987041312),(216,14647012049694654267396),(217,414377898989232148),(219,436884902009765913),(220,77077507516122546184650804),(221,53332018733109),(222,8523368656682185981992),(223,38388006954238243437871170),(224,572014334193680454),(225,140754603000027),(226,15503401000),(227,572014334193311791),(228,8560118003802200670248),(231,574461306762596789910957735976),(233,127003861762180),(234,105563384610880),(235,4575283467173465800748),(237,1035929079231070249),(238,5704458262),(239,1769972931565568044),(241,15101280465),(243,12349341849),(244,1010196854899879903752865988640),(246,68723839246377),(247,127007888810146),(248,562985691710398505),(251,29140346839060),(253,68725986730009),(255,572013780746477605),(258,12013584516),(261,68725181480985),(264,959367885968556165),(265,1744989),(266,12953526324),(268,123155503390753),(271,572014334193680422),(272,572014334193565743),(273,6510329941),(274,262463238002884740209696759812),(275,1787965337627713540),(276,101165002293288),(277,1237124),(279,9408979012005003542580),(280,21104030009140724628202379155176013868),(281,9371954914522065059990),(283,571992889958408224),(284,105007722922009),(285,15100747911),(287,35737148137504),(288,23295470196743294827232088308804702732158799036448),(290,7969862735735947444369),(292,414377898519330841),(293,15053115179580162408514),(295,106114751782952),(296,869296994543485073),(298,15638257704),(299,127008492896406),(300,17114587340),(301,69827377766485),(302,869295894830612630),(305,3136185211349763145732),(307,1466420),(308,1139534415010627648),(311,17047544014),(313,8523620411),(315,127003861884980),(318,1139538263705034960),(319,3136315798696392441860),(320,127558852821127),(322,1908776),(323,12953526312),(324,38387305910391853193617452),(325,1148557008637272249),(326,140203236532417),(327,122604070166590),(328,12416393256),(335,12415565864),(337,12416393268),(340,8560118009300832690216),(342,2150145887743429896153079233118233),(343,35737685041177),(344,57179973853229),(345,2150145887743429963707073643675673),(347,4575283464424686731308),(348,131406136729750),(349,140202833830081),(350,9445881507353825239200),(351,1044953874766078088),(352,68727664451629),(353,1040455223477944527),(357,477417848747499545),(359,68723436593172),(360,1044962122244161672),(361,35738289086509),(364,140204712902849),(371,5172638446277362911346158613094553),(372,9297843628468399939605),(374,106115557072948),(376,15503769640),(378,9335061428573602054332),(379,631418941535295017229818495072),(380,104465953775656),(383,631418941535285988036572618793),(385,14966071388),(389,10133872665),(390,972892982124912665),(394,8389140521),(396,7969952820925654663303),(399,1013416029232005144),(404,1148557006153711769),(405,1139537712472424501),(406,1148536664584560788),(407,55616122018262019586916372),(408,972894630654926900),(409,68725181521973),(410,1892518),(411,6510207008),(413,8523358249),(414,35738289143825),(418,572016533216559145),(421,104465551376537),(423,127008492429462),(424,123709756735638),(425,3911115110478942609412),(427,139103053717710),(428,69825968529475),(431,950348591616016516),(432,140200685781044),(434,200665972908036),(437,118761551200389),(441,1139514621251829812),(444,101166815035444),(454,1013428677306949767),(455,828760197904244788),(456,106115623993396),(457,1148524018992881814),(461,139101174267956),(464,14295277620),(469,14966071381),(476,10268745780),(479,8264825944947502260245),(481,959367885968531592),(487,53330676514857),(491,5608377720134768689176),(492,104463873523764),(494,1135030266232520913),(495,68725986730004),(499,37480722203628425615786028),(504,59380607868976),(505,38387453524891683795820582),(511,119860459266210),(513,69825498456117),(519,1148524019798188182),(525,9298172442926566744188),(551,120960574496901),(573,122059079704743),(579,69825498677273),(588,15053020599040118112288),(596,6510190624),(634,69825498619929),(646,869295895099048086),(666,9999425558),(684,140204713033953),(687,292763115857453076),(689,139103792021709),(693,1639378441399271468),(702,14899888281),(705,314470321470415540720478142508),(710,139654017630382),(711,131407076245678),(737,68725651284027),(760,1157564200911634496),(783,1787965337157812228),(785,1823994134176776196),(786,1842008532686258180),(791,8389304373),(796,1783483730447679532),(797,1819512527466643500),(798,1842030525603495980),(799,131407076188334),(803,53332622876704),(810,14610298737421724516418),(818,7674638256168252850309),(824,81920126033942),(829,1745044),(836,118760544575635),(863,69825297277007),(867,1144037465621504206),(875,262463237818372264576912883718),(905,4362510377),(907,5704802357),(911,8523358261),(924,77380661294714143345311906),(942,4685968447862754230310),(943,15503991003),(945,1153061709319864540),(946,15101190294),(952,60480052396080),(955,101709120864280),(956,7969952820925654245509),(957,1017919075747627048),(962,68010120926460533521105029),(965,262470492037476332793191841836),(967,109412279795844),(969,104465953898643),(970,105007722922016),(988,35738154770464),(998,69825498578969),(1007,69827377856604),(1009,53332018872373),(1014,114905475416096),(1021,67623992074260),(1025,382835108740366361),(1030,117104498688032),(1031,14647097636780345917465),(1037,69823350931488),(1039,563000534983155732),(1042,106115691282594),(1044,46733606690866),(1045,1949927),(1048,414377900465627161),(1053,68723839205401),(1055,69827176489054),(1060,14497136787),(1061,140204511600833),(1063,7342632901535245418628),(1064,139654017376430),(1076,1040435979876712623),(1077,103912372674645),(1085,1148541614534738070),(1092,1148541614534836374),(1115,468396903651024913),(1119,15053020599039849799746),(1122,14899937427),(1125,50583642480660),(1127,53332421550148),(1128,69825498669088),(1130,53332421550112),(1131,46731391868947),(1135,16980287693),(1139,8301755493232384573575),(1141,14227628085),(1143,53332488593440),(1151,68725986992195),(1154,572016533283668015),(1156,14899912854),(1157,138548599619708),(1159,382828510462550021),(1170,15503892630),(1172,14227832899),(1173,69826370846779),(1178,14497235079),(1180,1044949476047913093),(1184,122408425186410819356295234),(1191,9371990951566763212966),(1202,14899937415),(1204,69827377872990),(1211,122060287918233),(1221,118761551610006),(1223,14899912857),(1225,1008889885857849365),(1229,69827377872958),(1231,990910679573217413),(1232,29139205824534),(1233,53329870921750),(1236,6510329873),(1238,35738289086505),(1243,118761350357142),(1245,972894631594926228),(1246,8302007723402040770693),(1247,122060287918215),(1250,35738154770457),(1254,53332622385169),(1255,1777731),(1260,69827377815614),(1269,495453138984640553),(1272,53330676531260),(1282,1035911484024823841),(1283,7969880750134456926341),(1288,139654017433777),(1295,3556974614),(1296,123709957914777),(1298,16040902799),(1302,69826370871355),(1305,35735805804564),(1306,53332018831392),(1307,140202833658009),(1309,55617155035930145912463380),(1312,140204713033921),(1313,131407076245671),(1319,9408979015304142626978),(1325,2150158272886700134584117446836249),(1328,1153061709319610556),(1329,307042076550432525621431648300),(1332,7181180969),(1333,1153061707239112854),(1334,495453137709432877),(1336,126458870440032),(1348,495453139051847728),(1352,1139531116745236676),(1360,238713322386694149),(1364,69826371108911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612047 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa5c304863f08f5 0xbfa096c12d0536 0x864156412f88ea 0xefc0b1c55f0283) (w 0x1c44123812f0d32 0x4be0cd80090376 0x59e5208a430725 0x60609f890f0199)) (q (w 0xeac2be84270fc5 0x6020c1c19b0162 0xeac16c41818e2e 0x18a0c1c12f0306) (w 0x82031c183025e 0x861d580630622 0x943508a350301 0xfc1cb88c480c7))) (q (q (w 0x1960378065001a 0x8403180e3028d 0x86004819b0306 0x4b42758167020d) (w 0x3cc153840f0b66 0x843808311000e 0x70c17b406f825e 0x1c042f785d50be2)) (q (w 0x84097806f020e 0x212c38987088043 0x41427280970b62 0x6b2037c0210012) (w 0x13c304829d045a 0x1be317806e809f 0x11c17d81370649 0x4f42af82ac81c7)))) (q (q (q (w 0x38c35082e9020b 0x38e0048717048e 0x66c07180430e11 0x10e317806f0042) (w 0x9444858a250cc9 0x29ac30381610836 0x212c18886850ba2 0xc7c063805d01b6)) (q (w 0x70c2728009000e 0x1e1202ec0210c1e 0x1ea071c16104a2 0x28c28384931062) (w 0x181c2bb847103c6 0x70c2a384e50622 0x1742ea80210c1e 0x10e004806f0086))) (q (q (w 0x13c38182fb1359 0x3cc2d885b91096 0x1762728a37012e 0x2712028c0510041) (w 0x1a6c028874305ae 0x10c004802100ba 0x4ec071868080a3 0x1744072822b144a)) (q (w 0xaec1888a6b0c0e 0x144381860f1096 0x17434d84e5000e 0x8602180090042) (w 0x7e30582bd003d 0x10e079834f0041 0xca2028c7130011 0x293c530405d82b6))))) (q (q (q (q (w 0xeac2f785f10e02 0x13ac274816f00a2 0x10e01080070086 0x1c24028c3110111) (w 0x1cec1d580f30056 0x10e0cd80210086 0x79a028c0f300a1 0x18bc021406f854e)) (q (w 0x18c01780b08087 0x10c00480210056 0x58a015c62f0336 0xbc0104063848e) (w 0x1ec031870080f7 0x1a640cd80090e2e 0x41c021802b077e 0xe1451b402b8056))) (q (q (w 0x18e173834a8087 0x10e01580430041 0x5601580150041 0x1c2203dc2470209) (w 0xba43a3807b051a 0x8400a86a10e42 0x5602180090056 0x5600a81ed0011)) (q (w 0x1c055860f0091 0x10c01584e50042 0x152c2b14015802a 0x31c03d40218a2a) (w 0x3cc3ca82968057 0x10e13382a3026e 0x540048049848e 0x12c26780528113)))) (q (q (q (w 0x4e414c84f9035a 0xa8c0c480f3094a 0x240bf870104ce 0x292025c0150112) (w 0x5fc15180f304ee 0xada025c0150096 0x17ac098858f042e 0x18242bb859b0aca)) (q (w 0xc9416282c905f6 0x54425487b9047e 0x17240048549048e 0x52411f814080a7) (w 0x12c02987110d32 0x14e0048a69048e 0xc6c27c849305e9 0x1052044c7b9058a))) (q (q (w 0x80432f88b707e2 0x50440782b103fa 0x1ee412387110d32 0x224051c5490432) (w 0x133c12c82190796 0x24534804b00a6 0x15ac1b288ce80a7 0x166c206820107ce)) (q (w 0x235452d40898ee2 0x28d4044857b014b 0x1c840ab81b7121e 0x14c39d86a10e86) (w 0x242a4824714d2 0xcdc05240538096 0x1bec0048089946a 0xdc052c13f0e0a)))))) (q (q (q (q (q (w 0x5402585ef07ae 0x70c0ac403780a6 0x2ae2f787010be2 0x2aa058c13f0111) (w 0xde00a8053006e 0x2ae3a387210111 0x14c1eb80370e76 0x54004804b0bde)) (q (w 0xdc39d804b004a 0xad41808240806f 0x24a4029c32505f6 0x166c2b285eb0926) (w 0xb1417d81a90aee 0x91c18d87b9064a 0x1724004854914d2 0x292082c04b0432))) (q (q (w 0x17bc08283d7005e 0x29601b804b002a 0xdc052802104b1 0x39421382568043) (w 0x124c4c980fd087a 0x15dc2cd85650bd6 0xb1418d85c90352 0x91c19282fb0f72)) (q (w 0x28a052c5490d32 0x28e39b82590796 0x2405182190149 0x28e01080370096) (w 0x84051802f0e01 0x940554021806e 0x12c010873b0d42 0xc0405b40218012)))) (q (q (q (w 0x18142de85d711aa 0x13f417d84cf07de 0x23fc123832509f2 0x185c0a284a30b86) (w 0x842ea80090636 0x2594069835e804b 0xa8c4bb832d118a 0xbe00a800708ea)) (q (w 0x1bec34887050111 0x6441a98034806f 0x99c0b6801711aa 0x13f4208840d0336) (w 0xbc09c80370946 0x2400a8021004a 0x9601084a30606 0xbe0bf80490e01))) (q (q (w 0x91c3dc82db0281 0xd634c87370e22 0xde380812b06c1 0xd60178699006a) (w 0x1a6401a8137006d 0x840048015005e 0x540148021804a 0x7e092801e804b)) (q (w 0x1a42017c1b90e11 0x3f201ac6a1062a 0x2f411f8325044a 0xbc123813d0182) (w 0xbe00480070e42 0x18437d802d0e05 0x183c01a802f005b 0x1c2388019003e))))) (q (q (q (q (w 0x13940048549002a 0x440cd80250042 0x16c40274019802a 0x7e272888910f6) (w 0xd4017c28b045d 0x240108015000e 0x4600a8011004a 0x99c51980e5003d)) (q (w 0x91c19282fb0182 0x940178708804b 0x442388133000e 0x2400a80210032) (w 0x4423884e5005a 0x9600480210a92 0x40402a89bd0455 0x594233816f01ca))) (q (q (w 0x139401283850ebe 0x4423880190266 0xbb403c40118042 0x854133816d0e72) (w 0x54003860f09ca 0x1ca2008c0210022 0xb540048011079e 0x14c09080fc802b)) (q (w 0x2f411f8325044a 0x4dc02187b90d2e 0x1524386872d002a 0x172400482470e52) (w 0x1200ac0110e62 0x1ca400a80110636 0x18343b140058022 0x4fc27c84930ada)))) (q (q (q (w 0x26a433f805d0d2e 0x96416c84cf0022 0x144096401585b2 0x103c2d982a70622) (w 0xa9c038401981e6 0x1952010c0110622 0x2cc30f862503d2 0x2a8408080fd00ae)) (q (w 0x23ba012c1af066e 0x46c012402d894e 0xb45508337035e 0x1c343968025827e) (w 0x8434b80150e62 0x5600480110e52 0x5b40728671071d 0x541338361042a))) (q (q (w 0x4439480210d2e 0x1600880050dfe 0x562ac82b9022d 0x7c417d8063003d) (w 0x16c42dc80150e62 0x3cc00c80970dfe 0x139400384730052 0x11c1238238802b)) (q (w 0x91c41d401984d2 0x5434b80190e62 0x660088009000a 0x22c09d80e30cfd) (w 0x174407280f70456 0xaec1888a6b0c0e 0x6437f860f1096 0x4400380150d2e))))))) (q (q (q (q (q (q (w 0x1600284e50012 0x1182004c0f307b1 0x10bc46f82590142 0x1e3a008c46d000e) (w 0x1f410884650786 0x11b4217829101e6 0x664d186a0802b 0x1d4142818b029d)) (q (w 0x39400c873a803f 0x144c780111212 0x207c057836a8023 0x242411582e30956) (w 0x46008800508da 0x4434c846d0089 0x342008c005131e 0x14217846d137e))) (q (q (w 0x4600280130022 0x3200cc0d50019 0x1a82010c22b0f26 0x374002402991be) (w 0x19ec05783de805b 0x13ac274816f0052 0xb6002802d0022 0x3643c783dd0631)) (q (w 0xd9c4dd8331088e 0xb423683a111be 0x5bc2728005085e 0x1c00884eb09d2) (w 0x44267880c805b 0xb6016813f000a 0x11b406e80450d31 0x44272802d000a)))) (q (q (q (w 0xb625287328023 0x14b2017c185029d 0x21a01ac5a70332 0x10e1c280379092) (w 0x67a022c15d00ed 0x8c2023c4df09c6 0xd440b740498b02 0xdca025c4710eca)) (q (w 0x1c1ff404f800e 0x14e003882480a3 0x7ba02ac007013d 0x1c427405d800e) (w 0x18e003878e80c3 0x54a038c00702ed 0x1c0744077800e 0x22600381bc810f))) (q (q (w 0x73a045c0070225 0x1c00a4097800e 0x281c1fd8094800f 0x3cc04c834f0466) (w 0x560d3838508ea 0x1ba017c285005d 0x11cc1c6406f82be 0x11c25d816e812b)) (q (w 0x812023c98f09c6 0xc3c1278869003e 0x95428a8281129e 0x33c00c401f8346) (w 0x2a44078816e8033 0x27e20c816e8133 0x1ae03a806b0019 0x9e2050c1f914d9))))) (q (q (q (q (w 0x1cc2051c1f703fe 0x28405140a584d2 0xb843fd82c08147 0x28e2bc80a28157) (w 0x3fa059c1690149 0x1e2a05bc1030252 0x25a42bf80491196 0x126167863d0496)) (q (w 0x1d3a067c0110e89 0x4438540d18022 0x356008873c81a7 0x143206cc0110e49) (w 0x2342071c0f504da 0x9342cf88bf027e 0x18ec15b8941139a 0x3a60ef86410c7a))) (q (q (w 0x9cc07484110f99 0x17e544805e81d3 0x23c04680c30361 0xadc2cc859b049a) (w 0x2360ef86410c72 0x2e43a180db0e69 0x164126805e811f 0x4d450f8103044e)) (q (w 0x2fc0478577011a 0x3a40ef86390c82 0x15dc183892a80b3 0x1660748059011e) (w 0x1642c084d91551 0x163442882f080bf 0x16410b805f011e 0xb3413a40598bde)))) (q (q (q (w 0x250424c405f84c2 0x3b402f863d0c76 0x40a046c0bf0296 0x1ca201ec0fd007a) (w 0x3ec067408f814a 0x4406d873c814b 0x16405240c381a2 0x1c0c28a877a80b3)) (q (w 0x1660cd82cb00b2 0x1c5c03580890e19 0x1c544e783851092 0x28143f6827c8113) (w 0x2960b584930972 0x1cac074c0c701dd 0x1cd42a08089014a 0x22402c870301b6))) (q (q (w 0x3ec04482cb0e86 0x50c4cf40598336 0x332052c42f08da 0x294395813f146a) (w 0xbe4071800d002e 0x36c02982870e6a 0x33c3a180890e06 0x3ec0ec81f5055e)) (q (w 0x84c243401780b2 0x14c058872a80a7 0x5c38180db0e6a 0x1c5416587150336) (w 0xc2c49240538336 0x22620f809e80b3 0x341b880a70039 0xa041fe8405007e)))))) (q (q (q (q (q (w 0x1454415854b04de 0x14c00ec3850022 0x164058873280a7 0x3640cd870b0186) (w 0xcc19540598022 0xce008843900ba 0x164019802b0e65 0x5c02980cf01b2)) (q (w 0x1de2015c19b0022 0x5543e686850816 0x11b4072890b0e76 0x3441c289250026) (w 0x1cc427a80d08067 0x11c401b40338066 0xe1400880330e76 0x5e01580170e86))) (q (q (w 0x8840e38a631209 0x12a446880a3011a 0xae2a180bf0296 0x5ac07289b706ad) (w 0xce236842f1346 0xaa01bc19b0055 0xcc0cd801711d6 0xac07487328057)) (q (w 0x4401988eb0336 0xa1c18580928057 0x4c236870114e2 0x5f440140338a4e) (w 0x188c31680c704c6 0x40c01e801b11ae 0x14e09a801b818e 0x23a02cc033011e)))) (q (q (q (w 0xce01980590e2e 0x11b40b5830d06ad 0xfcc2984059885e 0x1274257858306a6) (w 0x17604e80bb087e 0x169c31d85850a59 0x64c02e827f0c46 0x2684081803d1542)) (q (w 0x151c063805f02f2 0x164047819b026a 0xc243ae40598066 0x1762a38585032e) (w 0xcc2a3835900b1 0xcc06180d28067 0x5c015871f0067 0x6e09e801a80b3))) (q (q (w 0x1c5c38880130e19 0x1cf40098732811b 0x23400d408f8022 0x26c03d8033011e) (w 0x23402c808f018e 0x6e00b802b0066 0x6c00b8721006d 0x1cc4009873a8057)) (q (w 0x14a015c01b0056 0x4d440740338e42 0x1d1c390805f0c72 0x151c06380a3018e) (w 0x5c015803300ba 0x5e00d80d10036 0x14399401b83f6 0xce07d87348057))))) (q (q (q (q (w 0x18bc00980fb0e55 0xce00d80170066 0xb041ac8289107d 0x15e42a189d9024e) (w 0x5c01980378b7e 0x18bc00d808e8067 0x66c019801b802e 0xdc021872a8067)) (q (w 0x14e39684710bde 0x16c02b84ad0169 0x47405b863b0092 0x1c5c05582cf0336) (w 0x16fc0198053018e 0x1cd2024c013002e 0x17bc23680370086 0x273c02140538336))) (q (q (w 0x14c01b80250e2a 0x1cd2029c5ef0336 0x15e2bb85831056 0x15c4cd808512d1) (w 0x1afa02bc49b095a 0x5ec214835309ba 0x92421e84430ace 0x2ac16780570fbe)) (q (w 0x66c4758729018e 0x23ac0cd802500a6 0x5c024803300a6 0x12940d940178036) (w 0x4c19986968037 0x3140174013802e 0x1a6c3bb801e804b 0x1a7400980370d22)))) (q (q (q (w 0x4e00b80110d46 0x4c18f871f0d21 0x4e00b80110d46 0x1a6c142851501bd) (w 0x10bc236869d006e 0x1a6426c82230d2e 0x5c00886a30026 0x11840448030803f)) (q (w 0xdbc02889b7074a 0x8425c835700ea 0x1b4143816b126a 0x10bc23684030d22) (w 0x1a5c00f80290d42 0x4c34c84d90446 0x4e00b80110d46 0x1ac21b82c304dd))) (q (q (w 0x9543af81e305a2 0x1a6a00fc4710022 0x1a740218021806e 0xa600b80110d46) (w 0xf4418282d3056d 0x1741a289eb145a 0x91c021869b0af2 0x1524014831f0d22)) (q (w 0x1a8c34c84710026 0x32014c0170022 0x35c01f80651272 0x15dc1fe81ab080a) (w 0x152c415833504de 0x5c0088029070a 0x84017c0130a92 0x5c00886a30d3a)))))))) (q (q (q (q (q (q (w 0x2243bc800c8043 0x2a4404c80510d12 0x11b446f867b06da 0x1f8c01a80008063) (w 0x1a5c34e8091094a 0x1a6c2bc80d70062 0x152400886a3005e 0x5c01086a10026)) (q (w 0x78c15f40018052 0xb5419e40138096 0x3cc0228681060a 0x33c00084730522) (w 0x57c02681e6802f 0x7c00b87030002 0x5c0e28734802f 0x37400040178002))) (q (q (w 0x100450882a8803f 0xbc414881a30172 0x7c00282550002 0x100c32386fe8043) (w 0x204099800709b2 0xa6000847500fa 0x2a41bd81950a61 0x2c07c811f1092)) (q (w 0xa4423a807d022a 0x5c2bc800701e6 0xe2005c0010052 0x78c03e800b140e) (w 0x11d4148870106a2 0x1c7c00080f30052 0xbe38f87008017 0x45409980af065d)))) (q (q (q (w 0x407982910102 0x20a4033873308de 0x44000825f04da 0x11cc022403185aa) (w 0x27c40a680d50d0e 0xc414b82fb0646 0x4400580d305aa 0x2e00080f30522)) (q (w 0x2c0148543002d 0x150403e80128053 0x4e00080f306a2 0x6a018c4750001) (w 0x454399873d015e 0x1f4003801305aa 0x2c018802901a6 0x407982910022))) (q (q (w 0x191c049872a8017 0x3cc148813909b2 0x4e0008021000e 0xa440098093002d) (w 0x202009c00101e6 0x2c000815f00fa 0xb40d28686802f 0xa4400382450037)) (q (w 0x1cf4005800101e6 0x11d400880170026 0x9412e40078002 0xa4403e81c9033a) (w 0x1504005800101e6 0x2b40314007800e 0x13b4363848f089e 0x10e40ea400b931e))))) (q (q (q (q (w 0x1bfa009c4030002 0xbc00984030106 0x262c4db800a8027 0x4400080f3085e) (w 0xb406581b28017 0x1cf416a800b0e66 0xc0436b400b8022 0x24400c803b0646)) (q (w 0x66c000800701f2 0x6ca00bc2d5015e 0xb5400b8733005a 0x1cf40a2800b015e) (w 0xc400980d30022 0x4e38980068017 0x133c00bc1c10e05 0x2314010c1a706f6))) (q (q (w 0x2a012c00d1092 0x2a014c0010476 0xb600080f311ce 0x4c31780470dfd) (w 0x2c23980f306a2 0xdec00b402f8002 0x14240108848802f 0x1cc0f1807f001a)) (q (w 0xd44008870b0eca 0x4005847301e6 0x86009802f0e12 0x11cc0798111005a) (w 0x8a016c00b0002 0x78c4b289350a02 0xd4404a800f00d2 0xbc384847301e6)))) (q (q (q (w 0x3e00580010026 0x17431e824b0381 0x26f41bd83850e06 0x17c23980f90122) (w 0x12c1e5800702f2 0x1c14008870b01e6 0x8e00580010026 0x32c0008473004a)) (q (w 0x1c24059802d001e 0x44385800b005e 0x69c0ed40258026 0x1c0008073001a) (w 0xb40078025021a 0x5c424400f8002 0x142407081d3099e 0x1d940f1802300fe))) (q (q (w 0x2c23980f306a2 0x44385802f0e12 0xa400c80af0026 0x76a005c001001e) (w 0x1c01180e103a6 0x42c0148019015e 0x2e000800f0016 0xa400581090041)) (q (w 0x1a005c001001e 0x1caa005c00b0a92 0xa9c04987350106 0x4079800b08ea) (w 0x1bc000400f803e 0x6c39e40138016 0xa9c1228011001e 0x4079800b08ea)))))) (q (q (q (q (q (w 0x4c00a8013003e 0x2c0088001054e 0x5cc000c0070a92 0x43c1428096800f) (w 0x4064829f04ce 0xe6c0c880768017 0x684005400f8002 0x4600082148017)) (q (w 0x13a009c00104cd 0x41bc40158002 0x66000838e802f 0x1e200dc0010721) (w 0x41dc401f8002 0x8e00080548043 0xa012c0010231 0x415140038002))) (q (q (w 0xb6000810e8053 0x1c2017c00102fd 0x414f40318002 0xd600081748067) (w 0x8a201bc0010191 0x403b40398002 0xfe00080ea8077 0x22021c0010115)) (q (w 0x1435140018002 0xb140098a3a8013 0xcc01c80af006e 0xd40064045826e) (w 0xd6019802d0042 0x14022881b0d45 0x4dc01b82c5000e 0x21a002c00b006a)))) (q (q (q (w 0x5c14a822b004e 0x5e0198013033a 0x5c00a820b0e11 0x10c01a86910dfe) (w 0xe401680070016 0x1401b82c50066 0xd1405081d6800b 0x1ee411b8a2d0ee2)) (q (w 0x142a28247026e 0x1c395802b0af2 0xb74091400b803a 0x2e00581370002) (w 0xac00581710d2d 0x12005c007000a 0x4dc11f40158676 0x400482b3000a))) (q (q (w 0x1c06c832505f6 0x91c005819b026e 0x2882005c015000a 0x4c010802900c2) (w 0x1bfc0178696802b 0x1c0200bc00b000e 0x5c005802f0106 0x3c12d80248043)) (q (w 0x2c01086910d32 0xa3c00a4017802e 0x401f870305f6 0x2c00e802f0052) (w 0x15a4144821e8003 0x16fc0df8195024e 0x15142bc829513b2 0x1a6c0118011063e))))) (q (q (q (w 0x66c00b80010d22 0x2c002801d0026 0xbc00440018122 0x4005800701a6) (w 0x3429a80188003 0x38c00d80e501ee 0x1bfc01180110006 0x40058013000e)) (q (w 0x1bec05887008007 0x2c2004c00b000a 0x7c435873b0e42 0x24008800f0076) (w 0x40cd80050026 0x11c402040098006 0x2f401e80e704fe 0x1c0c06081dd026a))) (q (q (w 0x142a4801d0016 0x360958030800b 0x40018009000a 0x2c00680d28007) (w 0x1c001802b0002 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612047 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1085 21),(R u101 Z1996 101),(R Z3258 u123 123)⟩,⟨(R u14 Z262 14),(R Z1336 u122 122),(R u37 Z2287 37),Z3911⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u15 Z1561 15),Z2471,Z4070⟩,⟨Z920,(R u107 (R u100 Z1796 100) 107),(R u56 Z2815 56),Z920⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1142 21),Z2052,Z3322⟩,⟨(R u65 Z437 65),(R u91 Z1422 91),Z2340,Z3938⟩,⟨(R u14 Z690 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R u114 Z2591 114) u122 122),Z4099⟩,⟨(R u91 Z970 91),(R u100 Z1861 100),(R u57 Z2923 57),(R u91 Z970 91)⟩⟩,⟨⟨(R u1 Z92 1),(R u56 Z1195 56),(R (R Z2142 u58 58) u170 170),Z3546⟩,⟨(R u14 Z472 14),(R u85 Z1493 85),Z2372,Z4004⟩,⟨(R u15 Z785 15),Z1651,Z2647,Z4149⟩,⟨Z1017,(R u101 Z1895 101),(R u57 Z3111 57),Z1017⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1242 57),(R (R u107 Z2217 107) u123 123),Z3699⟩,⟨(R Z510 u78 78),Z1518,Z2411,Z4029⟩,⟨Z823,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z823⟩,⟨(R u85 Z1060 85),(R u101 Z1936 101),Z3192,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1107 85),Z2009,(R Z3263 u123 123)⟩,⟨Z336,(R Z1340 u122 122),(R u101 Z2310 101),Z3920⟩,⟨Z602,(R u15 Z1573 15),Z2483,Z4077⟩,⟨(R u114 Z924 114),(R u100 Z1801 100),Z2850,(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1166 85),(R u57 Z2070 57),Z3351⟩,⟨(R u65 Z446 65),(R u91 Z1428 91),(R u14 Z2344 14),Z3983⟩,⟨(R u15 Z730 15),Z1634,Z2610,Z4115⟩,⟨(R u91 Z980 91),(R u100 Z1868 100),(R u57 Z2927 57),(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1201 56),(R Z2166 u122 122),Z3639⟩,⟨(R u14 Z476 14),(R u14 Z1503 14),(R Z2379 u78 78),Z4013⟩,⟨(R u14 Z789 14),Z1655,(R u60 (R u56 Z2665 56) 60),Z4159⟩,⟨Z1023,(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),Z1023⟩⟩,⟨⟨(R u100 Z176 100),(R u121 Z1271 121),(R (R u107 Z2222 107) u123 123),Z3854⟩,⟨(R u15 Z517 15),Z1530,(R u107 Z2420 107),Z4036⟩,⟨(R u21 (R u1 Z842 1) 21),(R u114 (R u100 Z1750 100) 114),(R u56 Z2768 56),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1065 85),Z1957,(R Z3207 u122 122),(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1111 85),(R u56 Z2025 56),Z3306⟩,⟨Z400,(R u91 Z1381 91),Z2325,Z3925⟩,⟨Z613,(R u91 Z1586 91),Z2487,Z4085⟩,⟨(R u114 Z929 114),(R u100 Z1846 100),(R Z2856 u120 120),(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1171 85),(R u121 Z2096 121),Z3501⟩,⟨(R u14 Z460 14),Z1437,(R u14 Z2348 14),Z3990⟩,⟨(R u15 Z743 15),Z1642,(R (R Z2619 u59 59) u179 179),Z4122⟩,⟨Z992,(R u37 Z1880 37),(R u121 Z2940 121),Z992⟩⟩,⟨⟨(R u65 Z130 65),Z1216,(R u107 Z2197 107),Z3661⟩,⟨Z495,(R u14 Z1510 14),Z2385,Z4017⟩,⟨(R u14 Z793 14),Z1659,(R u114 (R u100 Z2689 100) 114),(R u14 Z793 14)⟩,⟨Z1038,(R u37 Z1908 37),(R u121 Z3144 121),Z1038⟩⟩,⟨⟨Z181,Z1288,(R u107 (R u100 Z2254 100) 107),Z3898⟩,⟨(R u107 Z547 107),Z1541,Z2437,Z4043⟩,⟨(R u85 (R u65 Z868 65) 85),(R u114 (R u100 Z1754 100) 114),(R u114 Z2798 114),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1073 85),(R u37 Z1961 37),Z3231,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1130 21),(R u100 Z2044 100),Z3317⟩,⟨Z404,(R (R u91 Z1391 91) u123 123),(R u14 Z2333 14),Z3931⟩,⟨Z617,(R Z1603 u79 79),(R u114 Z2579 114),Z4091⟩,⟨Z946,(R u100 Z1854 100),(R (R (R u56 Z2880 56) u64 64) u184 184),Z946⟩⟩,⟨⟨Z87,(R u56 Z1189 56),Z2117,Z3521⟩,⟨(R u14 Z466 14),(R u85 Z1481 85),Z2361,Z3996⟩,⟨(R u15 (R u14 Z781 14) 15),Z1646,(R Z2641 u123 123),Z4136⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1890 101),(R u121 Z2944 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z152,Z1225,(R u107 Z2203 107),Z3670⟩,⟨Z505,(R u14 Z1514 14),(R u15 Z2392 15),Z4023⟩,⟨Z797,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z797⟩,⟨(R u21 Z1048 21),(R u37 Z1913 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1048 21)⟩⟩,⟨⟨(R u100 Z185 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2264 100),Z3903⟩,⟨Z565,(R Z1551 u78 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4049⟩,⟨Z894,(R u114 Z1758 114),(R u56 Z2811 56),Z894⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1103 85),(R u101 Z1997 101),(R Z3259 u123 123)⟩,⟨(R (R Z294 u69 69) u78 78),(R Z1337 u122 122),(R u37 Z2291 37),Z3913⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1562,Z2472,Z4072⟩,⟨Z921,(R u100 Z1798 100),Z2823,Z921⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1156 85),(R u100 Z2055 100),Z3325⟩,⟨(R u65 Z440 65),(R u91 Z1423 91),Z2341,Z3939⟩,⟨(R (R u14 Z693 14) u142 142),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R u114 Z2592 114) u122 122),Z4100⟩,⟨(R u91 Z971 91),(R u100 Z1865 100),(R u57 Z2924 57),(R u91 Z971 91)⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1197 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3560⟩,⟨Z473,Z1496,Z2376,Z4006⟩,⟨(R u15 Z786 15),Z1652,(R u60 (R u56 Z2652 56) 60),Z4152⟩,⟨Z1019,(R u101 Z1896 101),(R u57 Z3112 57),Z1019⟩⟩,⟨⟨Z172,(R u57 Z1245 57),(R (R u107 Z2219 107) u123 123),Z3756⟩,⟨(R Z511 u78 78),(R u14 Z1519 14),(R u107 Z2413 107),Z4032⟩,⟨(R (R Z825 u78 78) u79 79),Z1712,(R u101 (R u85 Z2746 85) 101),(R (R Z825 u78 78) u79 79)⟩,⟨(R u85 Z1061 85),(R u101 Z1937 101),Z3198,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1108 85),Z2011,Z3293⟩,⟨(R (R Z352 u69 69) u79 79),(R u91 Z1373 91),(R u101 Z2313 101),Z3921⟩,⟨Z603,(R u91 Z1580 91),Z2484,Z4078⟩,⟨(R u114 Z925 114),(R u107 Z1808 107),(R Z2853 u120 120),(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1167 85),(R u57 Z2074 57),Z3491⟩,⟨(R u65 Z449 65),Z1431,(R u14 Z2345 14),Z3984⟩,⟨(R u15 Z731 15),Z1635,(R (R Z2615 u59 59) u179 179),Z4117⟩,⟨(R u91 Z982 91),(R u100 Z1869 100),(R u57 Z2928 57),(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1202 56),(R Z2167 u122 122),Z3644⟩,⟨(R u14 Z478 14),Z1504,(R Z2380 u78 78),Z4014⟩,⟨(R u14 Z790 14),Z1656,(R u114 (R u100 Z2676 100) 114),Z4160⟩,⟨Z1026,Z1905,(R u121 Z3137 121),Z1026⟩⟩,⟨⟨(R u100 Z177 100),(R u121 (R u91 Z1274 91) 121),(R u107 Z2250 107),Z3866⟩,⟨(R u91 Z541 91),Z1533,(R u107 Z2425 107),Z4037⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1751 100),(R Z2778 u50 50),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1066 85),Z1958,(R Z3209 u122 122),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1112 85),(R u56 Z2031 56),(R (R Z3311 u120 120) u124 124)⟩,⟨Z401,(R u91 Z1384 91),Z2329,Z3926⟩,⟨Z614,Z1588,Z2488,Z4086⟩,⟨Z930,(R u100 Z1847 100),(R u56 Z2862 56),Z930⟩⟩,⟨⟨(R u65 Z69 65),Z1180,(R u121 Z2100 121),Z3506⟩,⟨Z462,(R Z1446 u124 124),(R u14 Z2349 14),Z3991⟩,⟨Z777,Z1643,(R (R Z2620 u59 59) u179 179),Z4123⟩,⟨Z995,(R u37 Z1885 37),(R u121 Z2941 121),Z995⟩⟩,⟨⟨Z139,Z1219,(R u107 Z2198 107),Z3663⟩,⟨Z499,Z1511,(R u15 Z2386 15),Z4019⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),Z2700,Z794⟩,⟨Z1039,(R u37 Z1910 37),Z3155,Z1039⟩⟩,⟨⟨(R u100 Z182 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u107 Z2256 107),Z3899⟩,⟨(R u107 (R u91 Z548 91) 107),Z1544,Z2444,Z4044⟩,⟨(R u85 (R u65 Z873 65) 85),(R u114 Z1755 114),Z2799,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1131 21),Z2046,Z3318⟩,⟨(R u1 Z408 1),(R (R u91 Z1392 91) u123 123),Z2335,Z3933⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1606,(R u114 Z2583 114),Z4092⟩,⟨(R Z957 u27 27),(R u100 Z1858 100),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z957 u27 27)⟩⟩,⟨⟨Z88,Z1190,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3524⟩,⟨Z469,(R u85 Z1482 85),Z2366,Z3999⟩,⟨(R u15 Z782 15),Z1647,(R Z2642 u123 123),Z4139⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1891 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z155,(R Z1230 u120 120),(R u107 Z2207 107),Z3689⟩,⟨(R Z506 u78 78),Z1515,(R u15 Z2398 15),Z4025⟩,⟨Z820,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z820⟩,⟨(R u21 Z1052 21),(R u101 Z1932 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1052 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1326,(R u100 Z2267 100),Z3904⟩,⟨(R (R Z586 u28 28) u140 140),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4065⟩,⟨Z897,Z1765,(R u56 Z2812 56),Z897⟩,⟨(R u21 Z1080 21),(R u101 Z1986 101),Z3246,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1104 85),(R u101 Z1998 101),(R Z3260 u123 123)⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1338 u122 122),(R u101 Z2304 101),Z3916⟩,⟨Z592,(R u15 Z1563 15),Z2474,Z4073⟩,⟨(R u114 Z922 114),(R u107 (R u100 Z1799 100) 107),Z2824,(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1157 85),(R Z2061 u120 120),Z3327⟩,⟨(R u65 Z441 65),(R u91 Z1425 91),(R u14 Z2342 14),Z3981⟩,⟨(R (R u14 Z694 14) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R u114 Z2593 114) u122 122),Z4101⟩,⟨Z972,(R u100 Z1866 100),(R u57 Z2925 57),Z972⟩⟩,⟨⟨(R u65 Z116 65),Z1199,Z2161,Z3613⟩,⟨Z474,Z1500,(R Z2377 u78 78),Z4007⟩,⟨(R u15 Z787 15),Z1653,(R u56 Z2654 56),Z4153⟩,⟨Z1020,(R u101 Z1898 101),(R u57 Z3117 57),Z1020⟩⟩,⟨⟨(R u100 Z174 100),(R Z1256 u27 27),(R (R u107 Z2220 107) u123 123),Z3816⟩,⟨Z512,(R u14 Z1520 14),(R u107 Z2414 107),Z4033⟩,⟨Z830,(R (R Z1735 u36 36) u50 50),Z2753,Z830⟩,⟨(R u85 Z1062 85),(R u101 Z1939 101),(R Z3205 u122 122),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1109 85),(R u56 Z2019 56),Z3294⟩,⟨Z372,(R u91 Z1375 91),(R u101 Z2316 101),Z3922⟩,⟨Z608,Z1583,Z2485,Z4081⟩,⟨(R u114 Z927 114),(R u107 Z1809 107),(R Z2854 u120 120),(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1168 85),(R Z2086 u43 43),Z3495⟩,⟨Z455,Z1432,Z2346,Z3987⟩,⟨(R u15 Z734 15),Z1640,(R (R Z2616 u59 59) u179 179),Z4118⟩,⟨Z985,(R u100 Z1870 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z985⟩⟩,⟨⟨(R u65 Z128 65),Z1203,(R Z2168 u122 122),Z3645⟩,⟨Z488,(R u14 Z1506 14),(R Z2381 u78 78),Z4015⟩,⟨(R u14 Z791 14),Z1657,(R u114 Z2677 114),Z4161⟩,⟨Z1036,(R u37 Z1906 37),(R u121 Z3138 121),Z1036⟩⟩,⟨⟨Z178,(R u121 (R u91 Z1277 91) 121),(R u107 (R u100 Z2251 100) 107),Z3868⟩,⟨(R u107 Z542 107),Z1537,(R Z2432 u79 79),Z4039⟩,⟨(R u21 (R u1 Z849 1) 21),(R u114 (R u100 Z1752 100) 114),(R u114 Z2796 114),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1068 85),(R u37 Z1959 37),(R Z3210 u122 122),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1128,(R Z2033 u36 36),(R (R Z3315 u120 120) u124 124)⟩,⟨Z402,(R (R u91 Z1389 91) u123 123),Z2330,Z3927⟩,⟨Z615,(R u91 Z1592 91),(R u121 (R u114 Z2516 114) 121),Z4089⟩,⟨Z936,(R u100 Z1848 100),(R u56 Z2863 56),Z936⟩⟩,⟨⟨(R u65 Z70 65),Z1182,(R u121 (R u107 Z2102 107) 121),Z3517⟩,⟨Z463,(R u21 Z1449 21),Z2356,Z3992⟩,⟨(R u15 (R u14 Z778 14) 15),Z1644,Z2627,Z4134⟩,⟨Z1008,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z1008⟩⟩,⟨⟨Z141,Z1220,(R u107 Z2200 107),Z3665⟩,⟨Z500,(R u14 Z1512 14),Z2390,Z4020⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z795⟩,⟨Z1040,(R u37 Z1911 37),Z3158,Z1040⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u107 (R u100 Z2258 100) 107),Z3900⟩,⟨(R u107 (R u91 Z554 91) 107),(R Z1547 u78 78),Z2450,Z4045⟩,⟨(R u85 (R u65 Z875 65) 85),Z1756,(R Z2803 u120 120),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1076,(R u37 Z1970 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1133 21),(R u100 Z2048 100),Z3319⟩,⟨(R u1 Z421 1),(R (R u91 Z1393 91) u123 123),(R u14 Z2336 14),Z3934⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1614,(R (R u114 Z2588 114) u122 122),Z4093⟩,⟨(R u91 Z967 91),(R u100 Z1859 100),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u91 Z967 91)⟩⟩,⟨⟨(R u1 Z90 1),(R u56 Z1191 56),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3525⟩,⟨(R u14 Z470 14),(R u85 Z1488 85),Z2367,Z4000⟩,⟨(R u15 Z783 15),Z1649,(R Z2644 u123 123),Z4140⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1892 101),Z3105,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z158,(R Z1231 u120 120),(R u107 Z2211 107),Z3690⟩,⟨(R Z507 u78 78),(R u14 Z1516 14),(R u15 Z2402 15),Z4027⟩,⟨Z821,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z821⟩,⟨(R u21 Z1057 21),(R u101 Z1933 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1057 21)⟩⟩,⟨⟨(R u100 Z187 100),Z1328,Z2276,Z3905⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u15 Z1556 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4066⟩,⟨(R Z906 u50 50),Z1784,(R u56 Z2813 56),(R Z906 u50 50)⟩,⟨(R u21 Z1081 21),(R u101 Z1987 101),Z3247,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1106 85),(R u101 Z2000 101),(R Z3262 u123 123)⟩,⟨Z333,(R Z1339 u122 122),(R u101 Z2307 101),Z3917⟩,⟨Z595,(R u15 Z1569 15),Z2482,Z4074⟩,⟨Z923,(R u107 (R u100 Z1800 100) 107),Z2849,Z923⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1159 85),Z2064,Z3328⟩,⟨(R u65 Z443 65),(R u91 Z1426 91),Z2343,Z3982⟩,⟨(R (R u14 Z697 14) u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2594,Z4102⟩,⟨(R u91 Z979 91),(R u100 Z1867 100),(R u57 Z2926 57),(R u91 Z979 91)⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1200 56),(R Z2164 u122 122),Z3632⟩,⟨Z475,Z1501,(R Z2378 u78 78),Z4008⟩,⟨(R u14 Z788 14),Z1654,(R u60 Z2656 60),Z4158⟩,⟨Z1022,(R u101 Z1901 101),(R u57 Z3118 57),Z1022⟩⟩,⟨⟨Z175,(R u121 (R u91 Z1265 91) 121),(R (R u107 Z2221 107) u123 123),Z3817⟩,⟨(R u15 Z513 15),Z1527,Z2416,Z4035⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1749 100),(R u56 Z2767 56),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1064 85),(R u101 Z1941 101),(R Z3206 u122 122),(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1110 85),(R u56 Z2021 56),Z3300⟩,⟨Z373,(R u91 Z1379 91),(R u101 Z2317 101),Z3923⟩,⟨Z612,(R u91 Z1584 91),Z2486,Z4082⟩,⟨(R u114 Z928 114),(R u107 Z1811 107),(R Z2855 u120 120),(R u114 Z928 114)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1170 85),(R u121 (R u107 Z2093 107) 121),Z3496⟩,⟨Z459,Z1434,(R u14 Z2347 14),Z3988⟩,⟨(R u15 Z737 15),Z1641,(R (R Z2618 u59 59) u179 179),Z4119⟩,⟨Z989,(R u37 Z1873 37),(R u121 Z2939 121),Z989⟩⟩,⟨⟨(R u65 Z129 65),Z1213,(R Z2169 u122 122),Z3651⟩,⟨Z489,Z1507,Z2382,Z4016⟩,⟨(R u14 Z792 14),Z1658,(R u100 Z2683 100),Z4167⟩,⟨Z1037,(R u37 Z1907 37),(R u121 Z3143 121),Z1037⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1280 121),(R u107 Z2253 107),Z3895⟩,⟨(R u91 Z546 91),Z1539,Z2435,Z4041⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1753 100),(R u114 Z2797 114),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1069 85),(R u37 Z1960 37),Z3211,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨Z35,Z1129,(R u100 Z2042 100),(R (R Z3316 u120 120) u124 124)⟩,⟨Z403,(R (R u91 Z1390 91) u123 123),Z2332,Z3929⟩,⟨Z616,(R u91 Z1597 91),(R u114 Z2571 114),Z4090⟩,⟨Z943,(R u100 Z1853 100),(R u56 Z2869 56),Z943⟩⟩,⟨⟨(R u65 Z71 65),Z1187,(R u121 (R u107 Z2106 107) 121),Z3519⟩,⟨(R u14 Z465 14),(R u85 Z1475 85),Z2358,Z3995⟩,⟨(R u15 (R u14 Z780 14) 15),Z1645,Z2639,Z4135⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1889 101),(R u121 Z2943 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z149,Z1222,(R u107 Z2201 107),Z3668⟩,⟨Z501,Z1513,(R u15 Z2391 15),Z4021⟩,⟨Z796,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),Z796⟩,⟨Z1041,(R u37 Z1912 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1041⟩⟩,⟨⟨Z184,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2260 100),Z3901⟩,⟨(R u107 (R u91 Z558 91) 107),(R Z1550 u78 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4048⟩,⟨Z883,(R u114 Z1757 114),Z2806,Z883⟩,⟨(R u21 Z1077 21),(R u37 Z1972 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1140 21),(R u100 Z2050 100),Z3321⟩,⟨(R u65 Z434 65),(R u91 Z1421 91),(R u14 Z2339 14),Z3935⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R (R Z1627 u28 28) u160 160),(R (R u114 Z2589 114) u122 122),Z4094⟩,⟨Z969,(R u100 Z1860 100),(R (R (R u56 Z2885 56) u64 64) u184 184),Z969⟩⟩,⟨⟨(R u1 Z91 1),Z1193,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3545⟩,⟨(R u14 Z471 14),(R u85 Z1490 85),Z2369,Z4003⟩,⟨(R u15 Z784 15),Z1650,(R Z2646 u123 123),Z4148⟩,⟨Z1016,(R u101 Z1894 101),(R u57 Z3106 57),Z1016⟩⟩,⟨⟨(R Z163 u36 36),Z1235,(R u107 Z2214 107),Z3691⟩,⟨(R Z508 u78 78),(R u14 Z1517 14),(R u107 Z2409 107),Z4028⟩,⟨Z822,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z822⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),Z3188,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u14 Z258 14),Z1331,(R u37 Z2278 37),Z3907⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1557,Z2465,Z4068⟩,⟨(R Z908 u50 50),(R (R Z1787 u36 36) u43 43),(R u56 Z2814 56),(R Z908 u50 50)⟩,⟨(R u21 Z1083 21),(R u101 Z1995 101),Z3252,(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
